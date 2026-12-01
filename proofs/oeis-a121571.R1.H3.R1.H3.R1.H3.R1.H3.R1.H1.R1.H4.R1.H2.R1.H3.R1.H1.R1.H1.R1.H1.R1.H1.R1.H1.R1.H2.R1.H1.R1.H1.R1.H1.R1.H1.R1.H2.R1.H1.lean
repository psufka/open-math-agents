import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  · have below : ¬ (cut ≤ i) := by omega
    simp [partBits,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,
      Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,low,below]
  · have upper : cut ≤ i := by omega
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
    · simp [eq,parts_join]
    · simp [eq]
  have consecutive := ref_congr cap (mergeRows l r) (keepRow x rank) hi same 6 (by decide)
  change (lookup (ref cap (keepRow x rank) hi) 6).testBit q = _
  rw [← consecutive,ref_merge _ _ _ _ 6 (by decide) q h]
  rfl

end R87SeedPartition


namespace R87SeedMask
private def seedBits (values lo hi : Nat) : Nat :=
  (((values >>> lo) &&& (2^(hi-lo)-1)) <<< lo)

private theorem seedBits_at (values lo hi q : Nat) :
    (seedBits values lo hi).testBit q =
      (decide (lo ≤ q ∧ q < hi) && values.testBit q) := by
  by_cases lower : lo ≤ q
  · have exactIndex : lo+(q-lo)=q := by omega
    have upper : q-lo<hi-lo ↔ q<hi := by omega
    simp [seedBits, Nat.testBit_shiftLeft, Nat.testBit_land, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, lower, upper, exactIndex, Bool.and_comm]
  · simp [seedBits, Nat.testBit_shiftLeft, lower]

private theorem clipped_seed_exact (actual reference lo hi q : Nat)
    (fit : lo ≤ q → q < hi → actual.testBit q = reference.testBit q) :
    (seedBits actual lo hi).testBit q = (seedBits reference lo hi).testBit q := by
  rw [seedBits_at, seedBits_at]
  by_cases inside : lo ≤ q ∧ q < hi
  · simp [inside, fit inside.1 inside.2]
  · simp [inside]

private theorem clipped_seed_zero_outside (actual lo hi q : Nat)
    (outside : ¬ (lo ≤ q ∧ q < hi)) :
    (seedBits actual lo hi).testBit q = false := by
  simp [seedBits_at, outside]
end R87SeedMask

namespace R87SeedPartition
open FourthQuotientCount R87RankSplit

private def intervalSeed (a b : ℕ) (rows : List ℕ) (rank : ℕ) : List ℕ :=
  (List.range 7).map (fun j => if j=rank then R87SeedMask.seedBits (lookup rows rank) a b else 0)

private theorem intervalSeedAt (a b : ℕ) (rows : List ℕ) (rank j : ℕ) (within : j ≤ 6) :
    lookup (intervalSeed a b rows rank) j =
      if j=rank then R87SeedMask.seedBits (lookup rows rank) a b else 0 := by
  simp [intervalSeed,lookup,List.getElem?_range (show j<7 by omega)]

private def intervalBranch (a b cap rank : ℕ) (lo hi : List ℕ) (q : ℕ) : Bool :=
  (lookup (ref cap (intervalSeed a b (ref cap [1] lo) rank) hi) 6).testBit q

private theorem intervalBitsJoin (a b c values : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    R87SeedMask.seedBits values a b ||| R87SeedMask.seedBits values b c =
      R87SeedMask.seedBits values a c := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_lor,R87SeedMask.seedBits_at]
  by_cases lower : a ≤ i
  · by_cases middle : b ≤ i
    · have beforeMiddle : ¬ (i < b) := by omega
      simp [lower,middle,beforeMiddle]
    · have beforeMiddle : i < b := by omega
      have beforeEnd : i < c := by omega
      simp [lower,middle,beforeMiddle,beforeEnd]
  · have notMiddle : ¬ (b ≤ i) := by omega
    simp [lower,notMiddle]

private theorem intervalBranchJoin (a b c cap rank : ℕ) (lo hi : List ℕ) (q : ℕ)
    (ab : a ≤ b) (bc : b ≤ c) (bounded : q ≤ cap) :
    intervalBranch a c cap rank lo hi q =
      (intervalBranch a b cap rank lo hi q || intervalBranch b c cap rank lo hi q) := by
  let x := ref cap [1] lo
  let l := intervalSeed a b x rank
  let r := intervalSeed b c x rank
  let target := intervalSeed a c x rank
  have same : ∀ j≤6, lookup (mergeRows l r) j=lookup target j := by
    intro j hj
    rw [merged _ _ _ hj]
    dsimp only [l,r,target]
    rw [intervalSeedAt _ _ _ _ _ hj,intervalSeedAt _ _ _ _ _ hj,intervalSeedAt _ _ _ _ _ hj]
    by_cases eq : j=rank
    · subst j
      simp only [if_pos rfl]
      exact intervalBitsJoin _ _ _ _ ab bc
    · simp [eq]
  have result := ref_congr cap (mergeRows l r) target hi same 6 (by decide)
  change (lookup (ref cap target hi) 6).testBit q = _
  rw [←result, ref_merge _ _ _ _ 6 (by decide) q bounded]
  rfl

private theorem firstInterval (cut values : ℕ) :
    R87SeedMask.seedBits values 0 cut = partBits false cut values := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [R87SeedMask.seedBits_at]
  simp [partBits,Nat.testBit_land,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_comm]

private theorem lowerInterval (cut cap rank : ℕ) (lo hi : List ℕ) (q : ℕ) :
    intervalBranch 0 cut cap rank lo hi q = branch cut false cap rank lo hi q := by
  unfold intervalBranch branch
  have eq : intervalSeed 0 cut (ref cap [1] lo) rank = seed false cut (ref cap [1] lo) rank := by
    simp only [intervalSeed,seed,firstInterval]
  rw [eq]

end R87SeedPartition
namespace OMACheckpointPartition
open FourthQuotientCount R87RankSplit

private def rankWindow (rows : List ℕ) (start stop : ℕ) : List ℕ :=
  (List.range (6+1)).map (fun k => if start ≤ k ∧ k < stop then lookup rows k else 0)

private theorem rankWindow_at (rows : List ℕ) (a b k : ℕ) (within : k ≤ 6) :
    lookup (rankWindow rows a b) k = if a ≤ k ∧ k < b then lookup rows k else 0 := by
  simp [rankWindow,lookup,List.getElem?_range (show k < 6+1 by omega)]

private theorem refAppend (cap : ℕ) (seed left right : List ℕ) :
    ref cap seed (left ++ right) = ref cap (ref cap seed right) left := by
  induction left with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,ref,ih]

private theorem rankWindow_split (rows : List ℕ) (a b c k : ℕ)
    (ab : a ≤ b) (bc : b ≤ c) (within : k ≤ 6) :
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
    (ab : a ≤ b) (bc : b ≤ c) (within : k ≤ 6) (bounded : q ≤ cap) :
    (lookup (ref cap (rankWindow previous a c) suffix) k).testBit q =
      ((lookup (ref cap (rankWindow previous a b) suffix) k).testBit q ||
       (lookup (ref cap (rankWindow previous b c) suffix) k).testBit q) := by
  have eq := ref_congr cap (mergeRows (rankWindow previous a b) (rankWindow previous b c))
      (rankWindow previous a c) suffix
      (fun j hj => rankWindow_split previous a b c j ab bc hj) k within
  rw [←eq,ref_merge _ _ _ _ k within q bounded]

private theorem checkpointAll (cap k q : ℕ) (before suffix seed : List ℕ)
    (within : k ≤ 6) :
    (lookup (ref cap (rankWindow (ref cap seed before) 0 (6+1)) suffix) k).testBit q =
      (lookup (ref cap seed (suffix ++ before)) k).testBit q := by
  rw [refAppend]
  have eq := ref_congr cap (rankWindow (ref cap seed before) 0 (6+1))
      (ref cap seed before) suffix (fun j hj => by
        rw [rankWindow_at _ _ _ _ hj]
        simp [show j < 6+1 by omega]) k within
  rw [eq]
end OMACheckpointPartition
namespace HighBand
open Finset FourthWindow FourthWindowCheckpoint FourthQuotientCount
open FourthExchange FourthExchange.Numeric

private abbrev rank : ℕ := 6
private abbrev ceiling : ℕ := 755499007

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

private def lowWeights : List ℕ := [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]
private def highWeights : List ℕ := [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]
private def modelMask : ℕ := 0x10000200000000080000000000000000000000000000000008000000004000000000000000000880008000000000800004000000040000000000000000000000000020000002000000100800000003000010000000000000000400000000100000000000010000000000000000002000000000000000010000000081000400000800000800000000004100000000002000010000204000080000080000000000000000100000000000000041000000004100004000000400400880c0000008000000100000001000080000000000000000000000000400000000100000002000000020000010000000040008000000000010900000000000000000000002000000000800000000000000000000000004000000000000400000005000000000000a0400002000000088000000000000000002000000000000000004000000000000000000000000800000000000000080000000000000000000002000000000000000042000000000080000000000000004000400000000000200000000002000000000000000000001030000000800000000000000000100a4020000000000000000000000000000000800000000100008000000000000000000000000000000020410001000060000000800000000000080000004000000000001020000000000020000008008040010200001000100040000000100000000000000000001108001000000000400000004000020000020000040000040000800000804000080000002010000080200402000000000048000018000000000010000000000000000200000000000000000010000a000000000000000040000000000000400400000010080000400000000000000000000000000210020000000000080000440000000204000010240000800000000004100000080400000000800000000000040000000080008000800000000000000080400000000000000400000020000020000000080400000008010001000080000000240000000000000000000000000000000000000000010000000020000000200040000000400000000000000040000001000000000000000080000000000004004000800014000000000100400080000020000000000000008000000002100000000022000000800000000008004000100001000000002020021080040000018004000000008040c000000880080080000000100100000100008000001000000000000000000210000400c0000000008004000000000120000080000004000000000000900000000000802000004040010400000000000000020000000001000024020000010400008000000001000040000020200000000008104000000200000000004040000100000042000080000000000000000002840020008800008000000000001240000000000000000000000820000000000080000000050000000000000000000000000000000000000000000000000002000002000000000000000400000000000001000000000080000000000002000000000050000000000000000000080008000000400000010400000000000000000000002000000000200000008002024400000000084000040000048000000004000000000000000400000400014000000000000000000000000000880000000200000000000000000000000000000000440000000004000000000000000000000000000200000000000000000000000000000001000000000000000000020010000000000000000000008020001000000004000000000002000000020080000000000008000004000000000000000080100300000000000000000003100000400000000000000040000000000020000000000000000100000800000000000002000000000000400000000080000000010000000000000002000000200000000000200000000080001000200000008000000020000000000000000000001000000000840000000000000000000000000000000000001000000004004000008020000080004000080000000000810000040000000000000000000001000020800008000010000050040001020000000000000000000400100002000000040000040000000000000000000010000000008201008000002000000000000000000000000000000001000002000001000004000200000000000002000000000000000028040000200000000000000001000004402001000102000400000000010100000100000000200880400000010200080000000000803020000000118c00000000000000000200002000018000000c000000012000000000000440210000000008000000000000000000000001000000004080010001000000000000000040000000000800020000000000002000200000000000c000000000060000000000000000c000000000008000010000012200200040000000000108000000080000000002000000000000200000000000202000000044100000000000000000100000000001000010000000000000880005000000008000001000000000000400000000000000090008000400000000000001000001000000200100000400400008001000000000020000005000000000000000001000080040000000100000000000000040002000000000000000000000000040020004000000100000000440220000000000400000000800004000000a100000000000000400002000000080000099000000000001020002000000000080040000000010000100002000000800000000008002200100000000c0000200000850020000000000000000000000000000000010400000000000800000000000000008000004000000010000010000008000000000000020000000800004000000000000004000000000200010c000000020000000000008002000000000000200800000200104000000000000000000000001000000000000000002000000200008000001002010000000200000200200000000000000000000008000000000000000000000000100000200000021400000001002080000000000040000100020008000000000a00000000000108000802000000000002000440000800600000000000100000000000000401000000000088000000a000880400000008008002000001040000000000400000000440000024000001100040000000220000000000000a0004000000000000000002001000484000000100010000000000000250000000008040000000000000000000000000010000000080000080008000000000000820000000000005000000000800000000001020000000000004002000000000800020000000000000000000000000110000000410016000040400000400000000000001000000002000000000000040200000120000000800000001000100000000000001000000080100004000001000040820400000000000080100080000000000008000000000000000000000000400000000000c020000000000000000102000000000000200000000008000080000000000041000000480000000000800009000002000000010200400000200000004000000200100001002000800000000000100041000000000100020000000020c000800008000800842000020000800400024000000000000000000040080000000000000000000000000000000000000000000004000000000000000000000100000000000000000100000000000000000000002000001040000000040000000004000004200000000000000000000080180000000000000000000080008100000000001000060000000800000200000004000000000000000000400008000000000000000040000040001020000100000010000000000000000000018000000000020000000000100184000020000010000000000000000080000000000400002000000000000000000000001000000000000000400000800000000000004000002000000040000008180000000409000800084000000000000000000000000100000000000000000000000800000000000000000000000080000010000000000100100100040040000000000000200000000000020000000040002000000000080000000000008200000000000040000000000000000000000000000000000c04080000000000000000000000000000000000000000000008080001c8000000000800000000000000000000000004000000000008040400000000000008000000000000000000000000000000000200004000000000000010010000000002010000800000000000020000009000880020000000002000000000000000000000000000010008000002002000000000000000000000400400000000004000000400000000080020000000000000020000000000000000008010000000000000020080040000014000000000000000000200011420000040000400400000004000000006000c0000000000840000001000110100020000008000011b80010000000000000001000089000000002000000000000040000000000008010300001000020000000000004500008008800040020000000200080084000020160010000010000000140000045000000000000100050000100000000000000008000020000080002080000400200000000000040000000400000000000002004000040000000000000100000000100020040000000008000000008000000200000220000000000005000000000000000080000000082000000040000020010000000000002000200000000208000000000000000000020201000000000088000004000014000100000000000000000040000002000000000000000040000400400040244100000000004820022002000400100080000000000010000800000000000000800002400008000010000000010080006000000000400000000000001000010002000200001400000000000200000000000200000040800000100000001000000000000006000000002000900009001802040000200000000001000000200000008008000000200000004004000000000010000000000002000000000000010010000100005000000000400000000008090004088000400800004008000000000000001000000002004000000000000000000000000010000008020800000000040000000000000200000000000000001101000000000000000000080000008000100000000100000000008000000d000000000400020000000200044000000000000000000040000000100000200000000000009800100200000000000400000008800080000000000000100000080000000000000002081000004101000000000000000000000000000008000000100000001400000000000000440000000000000000004800000000000020004040000000000000000002000000000000000000000000048400100200200000800002000001000000000000000008000000000040000000001080040000000000000000000000000000000000008000020000000002000080104000000110000000000000001000000040002000000000000100000000000000000000000000004000800400000020002000000008000400000000000000000084008000020400000000000000004000000000000400040000102000004000000000040000000000800000004000000000002000404000000820000000000000000001000000000000000000000040010100000000000000000000000000008000000000000200002000000000080004000004000200000208000040000080004000000001400000000000004000000402000800000000000800004000000000001100000000000040400000030000000010020000400004000000001004040004000200002200004018001100800000400000100000000000000010010000000001000020000000004000000020000800000000000400000000000040000000010040100000000044001004000208080000000002000000000000000400000000000000000000000000008000000000000000000100000000010800000000000000020004100000000000000008004000080000000000000010000000010000000040000000000000100000006000000000080000000000002040004000000000400000000820000000000400000000000000000000000000004000000000000000000000000000000000000000010062000000000000004010000000000002000000000004000000000a00001000000001000000010020000000000000000000000004008000000000000000000000000000000008000000000000000000002000000000800010080020000000000000002000000000000000000000000000040000040000000010000000400210400000000000000400000000000800800000000000000400000000000000000000000000002000000108000800000040000002000000802000000000000000000000000001000008000040000000100000000000000000000000001000002002040000000000000000008000000000000000010200000200000000100002000000000000000400000020800000000041100000010000000500000000000080002000000040040000000000420000000000000080000400008010000020000000100000200888000000000000001012000000400100000000000000010000000000000000000000000000000020000000000010000008000000000040000000800002000100000000000000000000400200000000000000020080000000000000000000200000000002080000011010000000000400000020000000000000000000000000000000000400000000080000000a000000000020000000004000000000000000800010000040404100008000000010000000040000000000000000020000100000000200000000000001808002020000100008004000000000008002000000000000040000000004800001000000010008004000012008000000000000000000002400000000000800800000000012000000000000400000400000000000000000000000000000010000000000000010000000000000000000000000000000000001000010000048040000000000000000000000000000000000000004020020000000000000000000000000000000010000004000000000000800000000008000000000000000002000000002000000000800000012000000000000000000000000200000000000001010000002000000100000004000000400000000000000100000000200000020001040000000000004000000000000800000000000000000000000001000088000000400008000000040000001000000080000008010000000000000000802000000000000000000000000000000080000010000000100040000000002200000000000000000080000000204000000004001080800000000000200001000000040001001000000000000000000080000000000000400201000000040000001000040000000001000000000000000000000000000080000000000000000000000000000000000000020000040000140008000000000000000000010008002008000000800000000000000000020000000000000000000001004000100001000000000000000000001000000006000000000200000000000082080000000400200000000000040000200000000000010001000000000040800000480100080000000000100000000020000000000208000000000000000100000000000000008000100000000000000000001000004004000000800000000000000000000008002000000000000020001280040000000000000001000000800102000000010800000040000000001001000000009000000000000040000000000000000000020000040000000080000001000010004000100040000000000000000000000000000000002000000844080000200000020000000000082000000000012000200000000000400000040000041000000404080200012000040002100000000004000000040000000040010000200000008001000c00000000804120000000000800000008000008000000000010020000000000004000000000002000001000200000010010000002000080000000000000000000000000000008000000000000000000000000000110000008000000000008000000000000000000000000040002000000808004000000100800002010010004000002000100002000002000000000040020000c500000000000020000240000000000000200000000001000020000000000000000000080800100000800000000400000000800080010400000000000040000000200008000000002000100000000000020020000000000000000100000001610800000000101000000000000001000000001000000004000000020000000000000010000000020002000200000000000000000000000000000000100000000000088000001000100000000000000400000050000880000201000000000000000004000010000100040000000000480000000000800040080080200000000000400000000000000000000000000000000080000000080000000000000000080000000000000000000000000000000000050000000010000000000001000000000080000000000000000000000000000200002000000100000020000000000000000000000000000000000080100008000000008000000000005000000000080000000000080000040000000004000000000000000000810000000000000000000800000002000000000000000000000011000008000000080000020000000400004000001000002000010000080000010080000000000000801000140000000400000100000000000000000004004020200001000000000000000000200000000001000800110000000100000000000000000000000000200002000002020100000080000000000000000000000020000300000080000000400010000400000000040000000000088000000000000000000002000000040000000000000020010800100000000000800000000000420000000000001008000000000000000200000010000000082000001000000000000000000100000040100000000040000000000000000000000a000080000080000004000200000000000000800000000001180000000002000000100000000000000000000000000025020000000000000000004000040000000000000000004040040000008010000020000000000000000000000000000000000000000402000000000000000000000000000000000080004000000000000000001000000000000044000000000000800000000008000000000040000000000000000000000000004002004000000020100000000000000000000000000020800000000000000040000000000000020000020000000000000020010000100000000010000000001000000020000200000220000000008040008082000000020000080000000000000000000801000000001000000020001000000000000044000020200108a0000000000020000081002000002000210000000000040010000000011004800000000040000000000818000000000440000000000000440000042000000000008608000000000021000001088000000000000000000000000000000000000040020010000000000000000000150000000000400000004000040000801001000080000000000000000004000000010400000280000000000000000000001000000000800000000080000800000000000020000200000000480000000040000080000000040000000004000104000400000220000000000000000000000004020000000000002000090000000008000000000001000000001000000080000008000000000010200000000001000000000000020800000000200200000000000020000002000000000040001000000000004000010000100000000000000000000000100000000000000108000024020000000020000000000000000000080000030029000000080000800010000260000000040040000000008040000000010040000120000048010040002008000000000000000000080000040000000000000001204000000000000010120000880002800004020000000000400000000000000000020000000000000000000100000000000045000181000000000010401010000000000000040000001000009010008000000000010000020000800000008000000800000002000000008000000000000820000000000004000000000100008000000000000004000000c00000000000040000000002000000000800000100004002100000040000000000000000000008000004000000040000800000008080800008100000200000010000a500042000004000000011000000040000000000000100000020000024000000000200014000000800002100000000010002000000010010000000400040000100000008000000000040000010008000000000008000000200000000088003002000000200000000000040000000000000000000000000000102000000400000000200000000000000080010000000000020000002000004004000000041080200000800000400000810000000000101000020011000000020408000008000000000000000040000000000000400010004000040000000000400000000000080002000000003000000000000002000000000000008000200020001000000000000000000000000004000000000000000010000000002000000000800000008000000010000000001000000000000004042000100000000000000004000000000000030040001000802000000001000080000001800000200008002002040000000400000400000000000021000000000000200100400001000000000000200000000001040c000000000000000000000080120040000080000080004000008002002000000000000004000000000004000200120000000000010084000000800002000400001020000040000000000000000000000000000000600000000400000000000000100000020000400000020080000000000200000020000000800000008000100000020a000000000000000000000000000000001001000000000000000000000000000020000000008000010008000004000004000000000000000000800000000000000000000080000100000000000000000000400000000000000220000200000020100000002000000000200000000008000000200000000000000000010000080000040040000000000008000004000100000000000200000000100000000000020000000001004500000000000000000000040000000820080000000000000000000000000000000000000000012000000000002000000000000021000000000000000000400000000000000000040000000000040000000000000200000000800000040000008000000180000000000000000000000002008000000000000000000004000800400000018000000000002000000000000080840000000000000040000000200000001000000000000000000000000000000000008100000000000000000000000000000040020000000000000000020000080080000000000020000000000000001000000000000041000000000000004000010000000000000000000000000000000000000000000602020800000000002000000002000008000000000200000040000000000000000010000000040080000000000010000008000000008000000004082000000000400000000000080000000000001000000000000000020000000000000000400000040000000100008010800000000000002800000000200400080000000010000408000000000008000000000000000400100000004000001000000000040001040001040000000020000000400000000000040000000088000000008800000800000002100000000000400000000000000000000000000004000000000000019000004000802000000000000000000080020000000040020100200000000001800000200100080000001040808000000000000000010000000000000020020000000000000000000000000000002000000000000000000100010000000000000050000002000408180040400100000000000000002000000401000000000000004000200000000000000800001080000100200020000011000000000024010000000000020000000000000000000100000000000080400000008010080000000004080000000000000000800000000000000000020800001040000080200000000000000000000020008000000002000240000000110000000000000080000000800000020000020400000000000000010000000000000000000000040000000020000001008000000000000000000008000000000000008000000000020000000000200000000002020000000000200000800002000000000000400000000000000000000000000000000000000000000000100000000000000800240000000000000000000080004000000002000020000000000004000000000000000000004000000001200040002000000000800000000000000000001000000000000104000000400000000000400400000000000001000000000000a0000080000000000008000004000000000000000000080004000000000000000000000000004400050000000010200000000002200000000000000000000000000002080000040000000000000200100000000000100000000000001000000800000024100000000000080000000000010000000000000000000000020000000000000000001040000000000000220000000000400004040010000000220000040100000000028100000000000000000000000000040000000000000400000000000000000800000000000000000000000020080080000000080000000002018000000000000800000000000010000000000020040800000000000040000010000000002100000000008000018000000020005000000004000000000000000000000040002400100014002220000000010010000000002000000000080000010401000000001000104000000000040c0000000000008000000000000100000002401000000000000000011000000040000000400008000000000000200200000000008000000000000000000002004200000000000000800000080000100020008000000000100040000000800000100400000500020000000000200000000004000000000000000800000080000000000010000080000000040000020080000460000000000000040000000000000180400000042220080000000000000000000000000000900080000000040000010000000100020080000100000000000000000003c00000000000800100600000000000020000088000000000000200000000000068040000000000000000018000000800400040000000000008000000010000400028000040000000010408000000020006800000004000200000000092000000000010000000000000000000000000000000000000000000000000200000800000000000000000000000000001000000104000000010100000000000000002001000400000000000000000000000200000010080000000000000210000000000840080040000000000000800000000000004000000000000000000000004000000008200802000004000000004000200000000000000000010000000000002000002000000080000000000000000000000000000000000001002020000000408000000000000004000000080000000000200000010000801000000000400000200800000100000000000010008100000080018100c000000000000820000000000004000000000000004008000000082204000008000000000040000000000000000000000000120004010000000010001000000000000200000000000040000000000000000006010080000080080200000001004000000000000000004000010000001000000014000005000000300000800000000840000000000001000008000008008000000000000000000008000000400000000000001000000000000200000000000000000400000001000280000000000010000000000000000080000000000010000000000000004000200000080200000000000000100000000001000000000001100000000000000000000000000000000000000000000020004000004000000000000a00000000010000000000000000000000000008000000100000000000200002000000000800000000040000000000020000000001000080008000000000000001000000001000000000000810001000000000040a000000000080100008000000080090000002000000004000000000000000000000000000000000210000002000001800000000000004000c200000008000000800000000400000000000004000010028000010000000000002000000000008000000000000800000000000000000000000000000000000000000000000000080020120000000000000000004000000000000000000000000000020000000800000000000000040000000000080000000081002800000000008800000000100000000000000000000000000000000040080100000000000400000800000000000400000000100008000000000000000000010001000000000000000000080000000100004000000000000010000000000002000000200200000040020000100000000800000000010004200000000000000080000000000000000004040100000000080004008008000000400000000000000000000001002000000000000000040000000010000000040000000000000000080000000008008000000000000010000001102000000000000001100000000000000000000020000001020000000000000020040000000000000000800000004000000000000000000000000000000000000000000000000000000000080000000400000800000000000000000000900050000000000004000002000000c800000000020000000220000000000400000000000000002040100000020000000a0000000000000000800000010004000000000000002000220000000000040000000000001000000900000000000000000000200000004008020000000000000000000000400000000000000000000000000000000000008004020000088000000000000002040001001000000000000020000010000010000040000000008000100000020001020000008010000000000000000080000000000084000000840000010000000100002008000020000002000000040000200040000000200010000000000000000000000000000000000000080002000000004000100000100000000000000000000008000000000000000000110110000000000000000004000000800000400000010000000000000000012000100001800000000008080000040000000204020000000000000000000001000400100000000041000000002000300020000024020000040000000000008000001020000000000000000000024080000000080040000000000004000000000000010000004002800100000000000000000000000000000000000000000080000002004000010004008000000000001000000040000000000000000000000000100000000000000000000000000000002000000000080000020000000000002000800200020000000200004000000008200000000010000408000000040000000000008004000000000000000000000000000001000000000010020000000040000000000000000000000000000001000000000000000000000001000200000000000040100000a0000000020003000000000000000020280000000000000000000010014000000000002040000010000008400040000000000100010100000000120000600002008000001000000020000000200800000000100000000020000000008104000000000080000000000000080000002000280000010000000000000000000000000000040000000000000000000000012000080000000001000000000000000000002000000000001200800000000000100000100200002000000400000000000000000110000045000002800200000000000400040000000000000002004801000000000000000000000000010002000000080040100800000000020000000000000000000010000800000000008000020800420004001000201404000000000a000020800000000002000040000020000400000000000000010000004000000000002000000000000001002000000400200000002000001001004002000000000000000000a000840000000020000004010000100000000800000000400000000010200000002001002000000000000000100000000000000000000000000800000040000001080000000000004000000000001800000040000000000008000000000000000000000000040000000080000002000000000000000000000000000000000008000000000000000000000000000200000000002020000080000000048000000000000000000010000000000004000000000000000000000000000001000002000000000000000000000000000000020000000000000010108000401000000400004004000000002000800000000000000000000000000100000800000000000000004000000000000002810008000000000000000000400000020000001000008040440200000000000800000800000000000000000000000000080010000200000000000110a40000000100900080000002000040400004000000000000008000080000000000000200400000000040000000000000000000000000000400000000000000000000000400010000000080000000000000040000000100000000400000000000000000000001000000000000001010000000000000000000000000000000020002000800000000000000000200000008000000001040002010002000000080810000000000000000000020000000000001010000208000001000001000000000000000000000001000000000000000200020000000080000000000002000000000000000000000000000000000000040000000000000000000000000002000000005000000800100000080000000000008000000800000000010000000000000000000100004000000000020000002000000000000000000000000000000000000000020002040000000000000008000001000000000000000000000001000000000000000000000000000000000000000000000000000000800000000000100000000000000000000000000000000400000800000000000000040000000000000000000000000000000002000100000000000000004008020000080000000000000001400000000000002000000000000100000000200000000000000002000240088040006000800000000002100400000008000040040020000000000000000000000000000000800000000000000000002800000000000040000000008000000000082000000100000040000080000084000000000000001000000806800020000000040000001414000000000000000000000100000000000000800800000000000000008020000000000020220000084004040008000200000000004060000000000000000000000800400000000000000002001000000000000004000000000104000000420000000000001000090000004200000000120000000000800000000800000000200000000400002000001000020000800000000000400000000000000000000000000000000000000020000000000000001040040000000001000000000000000000000008000000000000080000100000001008000000000000000000000001000000000080000000000001008000000000000000080020080000000021000000000000000000000200000000004000000000000000000400000000000808040800004000008200000000000000000000000000400000000000000000400001000200000000000800000002000100000000040080000000000000000a0000000000002040002400040080000004000000000000000000200000400000000014020000010000000080000000050018020000000010100000000010002080000000000400000000000000400000120000004000000000000000000000000200000000000a0000000000081040000000800004080200000000802004000000000000000000000040000000000008100000800010060100000080000200000000000000000004000000000000000100000010000000004000000010000000000000020000400000100000000010008005000000000020000000000004400000000002000088000000500100000000000000000800000018000400000000000000000008000000000000000000000000010000000000023000002000003400002080000010100040100000800000000000080000000000018000000080000000000000102000000000000000000000020000000000000000000000200000000080000808000000200000000000040000000000000000000000000000008000010100000000000001000000000008080010000000000100000000000000000000001000000004000000400000080000000204000000000040080000000000000000080000000000000000000000000000000003024100000000000010000040002000000000100000000000020001000000000002000100004000000000100000000000000800000000000000000020001000020000000004000000000000800000100000000800020000000040000100000000000000000200000000000000000000000200000000080080000000000001000000000000080000000060020800000000000000400008201000090000000000004000400000020000000000010082400000000010000000000000000400000000000000400000008000000000000000000000000000000000000080004000000200020200000000001000004080000000000000000000004000010080080000000001000000000810800000000100000000000000c00020000000000000000300100000040000080000000000008404020020001000082000000000440000000000008000000080000000000000000000000008000010020000001000000000000002040000000000000140000001000020000010000000000000010040020000e0200000020000000000001200000004000000a0002000000004200000000000000a00000000002000000400000100010000000000002040800000000808000000000101000000000000000000014000100000000000000008000c0002200000000000000400040040000008028000040000000060101000000004040010080008000000000000008000000800000000008000000000000008000000006000000000000014001000000002010000000000002000080000000100000000000200000000400400800000000020010000000000000000000000000000100000220000000404400000001088100000000002020000000000a140840000000000000020000000000100080208000000010000000000000001000000000000000000000000000000000000000000000000000000000000400000001000000000000000210000000000002000000010000000000001100000000000400000040000024000000000c100000000000030000000000000000200000000000000000004020000000040000000000000000000000008008000400000000000200000000000000100080000004000000000000000000001040000000008000080000000000480000400800000000000000000000020000000000000080000000000010000000000010000000004000000000000000020008000120000000080000000000000000000000000000000040000000000000000000040000000000000000008000400000008008000000000000800000000000000000000000000000002000000000010040010800000002110010000000000000004000000000000000000000000010000000000000000008000000000000000000000000010801000400040000000000000000000000000000000010000000000000000000400000000040000000000000000000000000100000000000000000000008000000000000000000000000000000000000100000001000100000000001000000000000000800000400000000100000000080000000020000000000002000000800000040000000000000000000000000000000000000000000001000000000000000000000000000000002000000000000000000000000080000100000000004000080400000000000884800800000000000000000000010020000000100000200000800400000800000000004104000c0000002002000000000000100000040000000000000100000000000020000800000001000800580100000000000010000000020008000000000090000000020000002000000000000001000040000001000000000000000000000012000004000000040000000000008000001000000800000400020100010800000000000000000401000000000000000000000000000000000000000000000000000000020000040000000000000000000000000800000000000000004000020000008000000000000100400400000000001001000000000000000000000000000000002000000128000000000102000002200040000000000004000002000000000800000200001000000200000000000000080020000000402800c4000000000000000000000000000000000000000200400000020000210008000000000000000008000000000000080000944000000001010000009000000000000000000000000000880040004002000000500000448000020400001000000000000400000000000000000000000080040000000000000000008080000040100080000000001000000000000080000000040080000900040100000000000100000000800020000000000000000000001080000000000000000000000002000000000800200020000000200000000000000000000000000000000000100010000000000000000000008000000000020000100000000080000000008000400000100000000020000000000000000000000000000400020400000000000010004001000000008000000000040020080000000800000100000000000000000000000000000000000000000000800000002000000280080000000000020008000002000800100080000000000000200000000000000000001420000000000000000080000000001000200000000000440000040000000020000001000000104800000000000000080000010000000a0000000000000a000800000000000000000000000000000000000000020010000000000000c000000000000010000000400102000000000000000000042000040000000000a00000000200000000028001000000800400000000000200000000004040100000000002001000040800000000200000000000010800000000020300002040000080000000000010000000400000400800000000000000000000000000080000000000000000080000000000000000000000001800000800000000000000000000000040000000000020100000000000020040000000000040000000000040000000000000000000000000000000000010000000000020008000000000008000000041000000400000000000000000000000804000000000000000000010040080000000000820000000000000001000000000000000001010000200000000000040000000018000800000000000000001000800208040000000000020002000000004000000000082000000000010000000080000000008200001004000021000004000800000000c000000004000000000000000000000000420208000000000800000080020008400004000008004010000000080000000000000000400010000800011000000080082200000000002000001400000000122000000000000000010400000000000000000000000000100000000000000000000000000008000000000080020000000204004440000800200000400000000000400000000000000000000000000000000000000002110000800000000000000000000000000020000000000004000000020000000001000000000000000000000014000002000000000000000000000000000004000008800000020000000010000a00000000000200000000000000000000000000000000082000000000004004000000000000000002000440000000002004000000040000000000000000000000008000000020000000000000000000000000000000000000000000000008000000000400000000008000000010000000000000200200000000000000020240008000000000000000000000000100000000000040000800000000200010000020000000000000000002010008001000000000000200000000000020001000000000000008040801004000000000000010001004400002001000000000000002001000000001040000000000010000002000000000000008000000002011000000000000080000040000000800041012400200000400000000000000000000800000000200000100000001000000000000200000008010000800000000000100000000000000808000007000000000000001008080400200008000000000000880000000000120408000000001005000000000000000010000000000000000000400000000200000000000000000020000000000000010000000800000000000000100240000000020400000400000080004200080000000000000044000012000000000020000000000000000000000000020080000000000000200000008020000002008000100000000010001000000022000000000000000000000000000000000000000000000800000000000800000800000000040000002000000000000200004000000000800000000000000000000408010200000009000000000000800000000000000002008080010000000000000000000000080000000000000001004010080101400000000000000004000000014000000040000000010000008000020000000020000000000004000000080002000000000008004010000000020040000008004000000000000000000020000400040002000000800100008000000000001000000404000004010000000800000040000088000008000000000000000000002000008000000008000000000011000000000004000400800000000000000000000100204002000000002800100000000002000080000000001000000000020000401000000000000004000000000000800000000000000000000000c0000800800000000000001004400000000000000000000000010110000000000000000088000080000000048000008000008000000000000000000800000004009008000000000040020800200000000000000000022008010000000080000000400000000000000000000000000000000010800000008002000000000000110000000010000000000000000000048080012110000000020000000000000010200000000000000010000000000000a000000000000040000000010000000008000000000082000100100000200100002000060000000004000000800000000000008000000000000040800000000000000000000000200000008000010000012800000000000000008820080000000080000502000100000101c00000000004082808000800000a800002200200002000000800100000000100000000004c400000900000000000000000000200004000000008000800004004000002000a00020042000000000004000000000800000c00000080200000000408804000000000002000000700000000000000400000010000001000000000000600000000000000280000000000000200000800000041800000004800200000000000000800000000000100004000000000040000000010201010800000000080000000000000000000000000000000000000080022000000000000000001000402200000000000000000000000080008000000000200000240000000000480000000400010000004040000000000000000000000000400000000008002000000000000000018000000001000800000020000000000200000100002005000000001000000410000000000000000000000801100080000000000800000000000000200000084000400120400000000000000080008000800010000000000000000000000000080000400002200200000400000041000802480000000808000000000000000000100000000000802000000000400000000000000000000400400000000000040000000000000000000000000000008000000000000000000000000000001004100000010000804000000000000000100000000200041300020000800000100000000000000000404000000000000000000000100010200080000400040000800080008000000800000000088000400000000000000000004000000420000040000001000200040000000000001000008020000000a0002000000000004000400000400000000400000000000110000000000020004040000013001000000001c080000000600010000200000000000002022000000008000000000002002000100100000000008000500001000119080010200000044000000010008800200101000082000300000000020000810000000000100090000010084010000000000000000040002204000000004000000002200000000200008000008000000020000001000a04000000004408400000000800000200000000001001000080600000600100080000001020000000000200000000000400000000000020000000002040000400000000100002000080020080020000000000010000000000000440000000008008000000040000010200020100000000000030000020010000040004000000802200000020000000000000000000000800010000000000000000000000002008000021000200000802000010000000200000402004000000000000000080000000000000040000000000100040000010400000000000000080008000000000000000000000100100000000000050000000000000000000000000000000002000000000000002001000001000000000000000400000100000000000000020000000001000100000000004000000000000800044000004000000000000000000000200001000208400000000000000600000002000000000000008000000000001000000000000000010000000000000000000200000000000000000000000000000000000000011000000040004010200200000000000000000000000000000000000000000080020000080000000080800000040010020000000000000000000000014000000000000000004000000000000000000000000000000422020200000000000004000000100000000001000000000004000000a000004000002000000000400008000008400000008000000020008090000000080000400000011100000000000280000000000000484001000000080000001000000400100000020000000000000080002001080000000004000000000000000000000000000000000000200100000000000002200300000000000000005000000008008000480000000002000040000000010000000000000120000000002000004000000040000000024000000000000082200080000010000040011000000001000000000800000000000200000000040000000000004000000000080400000000004000000000200000000000040008000000000040000020080002000000820000200000000000280004000000000000004000000000008000000000000000000040000000002000214800000000000000000240001080000000000000000020000101000000004000000400040000100000002000000008008200000040080000000000008200000040000040100001000000000041000000002000000002000004000000000200018000000c00002004000002000000000004400000290000000000000000000400000000000000000000000000040000844000000000000080000000020000100000000000000000000020000000020000080000440008010000200100004000000020180010000000000000000001000000400000000000000000020000008000a00000000000000800000800000000400002000001009010400000000000040000000000008004000000009000000200000000800200000000202000000000000400041000000004000100000001000000000000000000040200010000000000804202000008002000400000000400000000000000000000002000400000100000000000000000800000000010000000000000000080040200000000000800800000000000100000000000000080000000000000800008000000002000000400000000000000000000100000000000020000000010200000000000000000020000100000000000000000000010000000002100000000000020000080000000000000000000000080000000000000000000020008000000100000000000000000000000800000000000000000000000000000000000000000000000001000000010000000000004000000000000000000000000088000000008000000000000010000000084000000000000000000004001000000000080000000000010000000000000000000002000000004000420000000008000000200000400000180000000000000000004000000001000000000040000000008000000000000000000000000002008100000000118000000000001000102000080000000400000000000000000000000000400000000000000210000100000020000000000008000000000800000000001000000000000000002000000000000000002800a0000002000000402000002000000000000000000400000000000000000000000000000000010000000000000000000000000000000010000000000000100020000010000000000008000000000000000000000000810000002000000000000020400000000000000000c00000000000040000000000200000000020000000000000000000100000000000200000040000000100000050000000000000000000000200040000000000000000000000000000000000000000000000000000000000000000000002000000000060000000000002000001000002000000000000000000000000000100000000000800000000000000000180080000000000001000000000800000000000480400000000000028000000800000000000100000000000200000000000000401800020000200000000500000000000080200000000000000000040000000000000000000002000000000000000000000000000010000000001044002000000024000008000000000000000000000000000200000000080000000000c00000008000000000000000000000000000100200000004100400000000000080000000000000020000000000000000804000100000000000000200000000000006000000000000000200000400820000001001000000000100200000000020000000000000110000000040000000020040000000000000000001000000000000000080000000000000a0000000010004040004000000000000020000000008000000008001002800004000000000000000000000000000000000008020000000000084000000000000000000000000000000020000000000000004000000000000000000000000000080000000000020001000041000000000000400000000000000000000000000000010000800000000000000003000000000012000000000000200000000004000000004000000000000800000000080000000000000042000000010800000000200000000000000000000000040000400000000000000000400000100000011000020000014200000000000200000000020404800000002000100220900000000011000000000000001004000000400000000002810000000004000000000002000040000000880001000000002000100000000400000000000200000020100000000040000400000000108081000004020000010000200000000000000000000000200000000000048000000000000100004000000000000080040000000000000000000000000000010000800000000000000000000000000c00040000000000000000000000000000000000000800040000000000020000000000000001000000000008000000000000000000400000000000000800000000000000000000008000000000001000000000000000000000001000000000000000000000000200000000000000000000000008400000000000000000000000000001100000040000000400000000000080002000000000000000000080000000400000000000010202000000000000000000000000000000000000000000001028800080004000000020000000000002000000000000000000000000000400000000000200010000400000002000020800000002020000000000000000000000000000000200200000048010805000000600100000000000000000000000000000000000000000014002000000002200008400000000001000040000000020000000000000000200000000080000080000400000000000800000000000100000000020080000000011400000000010000000000000000000000000080000800000001000000000000800004004002000002500000000000000000000000000000000000000000000000000020010000040000000004000000000004000000000000210000001000400000000000000000000000200000000000b000000000000000000000020004000000004000000040000000000000000000000000400000000000000000000000000000000210008240000000000001000000000000030000000000210000000040060000000000000000000000002000000000000004020040000020020000000000000080000000000010000000000000000020000400000000040100000000000000000000000000000000010080000004000000024000000000080000000000000000000000000000042000001000200100010000000120000000000200000000000020000000000000000000000581002000000000000000000800400000000000000000000000000000008000000000000001010000000000000080000000000080000280400000000400000000000000004400000500020000000a608000000000800000000004000200000000100000000001400080001204000200000400800000002041100001200000200000000e000000000000028200000000005010000000000000000000440000000000000100000000000000000040000000000090000000000000000000008200004000000000100080000000000000000000000000000000000000000000000000000008000001000000010000001004000000000000042000002000000000000000000000000000000040000000000000000002000000000200000000001000000400000000000000000000000204000000200000000000000000000000000000000000000080000000008000800000000080000000000400000010000000800000008080000000000000050000000000000000000000000000000008000801100000400000000000000000008000000000000001000000008000200000000001000000000000000000400000000002000800000000204002000001000000400400000000000000000000008000000000000004000000000000000000000000000020000408000000000000040402000008000000000000000000200000000000000000008010000000008000400000000000000000800000000000002000240000000000000000000000000000000000800000000010000000000000000000000000000000000080000000000404000000000000000001040000800000000800000000000020008000000000000000010002000000000040000008000204011001000080000500000000000800000400002000000000000000000000000000000000000004000004000400000c000006008000000c002000000000400400541000210000000000000000100000000000000000000000000000000084000000010000140400000000002002100010000000000000000000080000000008000200002000000000000040000000010100010000000000000000000000000000000000000000005000000000008008000000000002020000000140004000000000000041200000000000000000000080000000000000000020000022001000000008000000006100000000000000000000000000000000100000000400000000000000020800024000000010200000000000000000000000800000001000002000000012000000000000006000008000000000004000000000000000000000000000008400000000000000200800000200020000000020000000000000000000200000000001000800400000008100201000000004080208000000008000002000000000001200000060000000000000010000000000000000000000000000010000000000000000002000288000008000000000000000000000120000000000000000080001000002040000004000000000000c0000000000002000000000000000000000200000000004008000000008400000000010080004000000000008000000000000000004000000000000134000000000002400000010000002000001000000000001010000000000800200400000000800000000102000000040000040000000002000000004000000000000000000002000000002040000000802040200000008000000400000000000000000000000000000400000000000000000020400000402000040002000001000000800020010008000000020000100002000000010000000080000000000000000000000000000000000040000000000010000000000000040000200000000008000400080000800000200000008000000000000020000008000004000000000400000004000000000000800000000010000400000000000000020020000804000020002000000008000000000040000000000000000001000000000000000004000200080800000042000000000000000008000000000000010000000000000080001000100000000000000000004001000000000c100002000000000a00000400000000000000000000010000020000000004000000000000000000002000000000018010000000000010100000000000040000000000008000100000000000000000000000000000001000001800000000000000000004000000000002080040000200020100000040000000000050000000000000400020000000000020104000080000000400000200000080002040000000080000010000000800000000000000000000000100000200008000000000000000000000200000000100000020000800000000010000200000000000000000110000000010000000002000420000020000000200000000028000000000000000000000040000000008042000000000000000000000a0008000040120000000000004000800000200000000000000280000000000008000000400000000000000100000000000000000000000000000000800000000000000000000000008000001c008000000000000000000000000800000000000008080000002000000020000000000000002000001000000080000100028008000000000000000000000020000000000000000204000100000000002000000080000100000020020000000040000000000000000801200000000000012000040000010000000000000000000000000000000000040000000000012400000000200000000090000000000000000000000000008000000800000400040000000000000002100000000000820000001000000008002000020000000c004000000000000040800000800010000000002001000000400010000082040000000000028000000000001080010000010010000010000000000000000000000010000000000000000000000108020200000000000000000002011000000000000002000001000200040000040000000000000000000000040002000200000001000800000000000002040100000020400004000400000000000000002008100000000000800004000000000000000000000400080001011000000000000020000400002000000480020008000002000001000000000000000000000000000000000000000800400002000010004000400000000000000003000000080022000000000202000000000000808000000800100000000100004000000080000000001000000000000004000800800021800000000000000000000000000000000000000800002000000000010001000000008040200000000008000000001000000000000000000000000000000400040000000000000200000000000008220000000000080002000000000000400000000000100000000000100464000000000082000800000000000000c8000008000300000040000000000000000000000000000000000008000000000004000000000000000001000000080000480000400000000040000c000000000000000000000000000040000000840000800000000000000000000000000100000010000400100000080010080000000000000000001020000010008400048000000080000208000000200000000000040000000010009000000000080000000000000002000000080000000000000000000000900001000400022010000000004400040040800000000040001000000000000000000000040000000000000000000000801000000000004000000000000000000000000000000000008000000000000000000020400000000000010000020000002000000000000000000000000500000000000000400000000000200000000090000008000840c00041008000080000000000000000000000000000000000000080002000000000000010000014000000000180080001800004000000400010000a00400000000040000108000004102000000600800000000000000000400000000000000000000004000000000100000000000000000000000800000000000000000000c0002000080010000000000000000000000002000000000020000000000001000100000000004000000000000808000004040000002100000000400000000000000000000000000000000200802000000000000008000c00000001000000000000000800000c1000000080400000400000102000000000000000200080000004000000000200000000000000000000000000002000000000000000000000000000000000804000000004010000000000001100400000000000000000000080000000000000000800000000000084000008000000440000000000100000000000004001000000000000000000010000000040008000100000000800000000000000808000000000040000001000000000000000000000402000000000001002000800800200000000800000000000002000000000000400000000100000180220000000000002000000000000000000000000000000000080000000000000200000000000040000000000400000004440000080000000000000000000000000000000000000000200000000200000000000040000000040000000000000000000000080000200014000000020000080000001000008000000000400000000000000000000000000000010000000000000000020008000000000010000100000000000000000000200080000000000000100000000200000000002000020004000000000000000020000000000000200000090000000000000100000000000800000010000200800000020000000000000000000000000100000002000000000000000000000000000000000000000000000000080000009000004000000004000040000000800000000000000000000000000020000000000800004001000000000000400000000002020000104000100000008000000001000010000000000000200000000000000800200000200000008000000000000000000000000000000008000000000000000000000000000000000080000000000000008000000002040400000000000000000008000000000020001000000000000000000000008000000000000000000500000000000000a002000001000020000000000004000010008000001400000000000000001040000400000000000100000084000080000004000004000000000000000001000000002010000080000802200000000000000000000800000000000040000000000000400400100000008400020000000800200001000000000000000000200100000000010000000000000000000000c000000100040088008000000000000020000000000040100000000008000000000100000000000100000000000000000000000000800001000000800000000020000000000000800000000000000000000000000000002080000100010000008a00008140000000000208002000000000000000000002000000000000008000000000018000000000000004800002000000000100040000000000001020000004000200000000000000000000000000000000000000006001000000000000a00000000000000000000000021000000000080000000020080000000000040400000000000040000000000000000000001800000000000000000010000000000000400000400040000000802000800000000000000000800000000000000000000000004000100000000000000a00000002204000000000002000000000000002000000000180000000000000000000100000000002000000000000000000400000081000000000000200000000000040000000000000000010000000000000002000200000000000000000002400000000000102000000000000000000000000040200000000000000001000000480004001000000201000000001000000000400000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000080100000020002408200000000800000482000000000000040000100000000000000002000000000000000800000000000000000021000800000000000000000000000000000000000000000000000000000000000000000000004000000040000000000000002000800000000000000000040000010000000000000000000000004100000000000200220000000002000000000800000000040000020000000000000000001000404000000002200000000080040000200000001804020000000000000000000000000010000000000200000000000018000000000800010000000000000800000040000000000020000000000000000200000800000010000000000000020000001040110080000000020010000000000080000000000000000000000000000000080000080000001100000000000000040000038001030000000000000000000000000001000000200000000800000080000000100040820000800000000000000000800020000010080000000000000000000010000000002100000000220200000000008000000000000020000000000004282000000000081020000200000000000000000000000000000000000000000200000406440000a000040010000000200280000002000004001400001000810000000004000000000000800002000000000080000000080800000000000010000000808000001008010000000000040008000800000110000000000020080004000000000000000000001800000000000000000000010000004000008200000008000200000000080080000000000000000000000000001080000000800000000810000000200000000000000008000080000000000000000002000000000000000000800041000000000000000000000000000000000001000000400100000020000800000000400002000000000200400010000000200000000000000008000000000000000000000000000082000000000080000050000400000000000004008000000000000000000010000804000000000800000000000000004200000800800800400000008010001000000820000000000004000000000000080000000000000080000000000400000000008000000080001000000040000010000000100100010104021000000000000000000400000000000000008000000020042030000000000004000002000000004020400000000010000000080000000004000000000000000000000010020010000000000010000008000000000000000100000101000000010000000001000000800100800020000010002000008008000000010000000000080000080000000800000000000000000000800000000000000000000008004000800000000000000000000010000c0004000010000000000000020004000080002000200000000020000000000000000000040400000000000000010000000000000000000400000000000000000000000004000000010400200000100020000000200000000002200000000000000000080000000004000000000200000040000000200000100040000000000000080001000400000001000000001040200010000020020100000000000000000042000000060004000000004800204000008000000000020000020000000000a0001000000000000004000204000000000000800040000000102080040000000000000100000002000020000000000020001400000002000000000000000000000000000010000000000040001000000000000000280010000008000040000000000000000000400000000000800000000000000048000000001000008000810000800000000000000000000100000200401000000000000000000000000200020000001000000000001200000002008000000100000000000900004000000000000000000000000000000000000400000000000000000000000000000c00000002000000000000000400000000100400000010000080000002000000000000200200000000000000000000800000000000040004100000000140000000400020000000000000200000000000008004000000200000020000000002000080004000000010000800000000000000000000000040000000000002000402000082000000028000804000000000000000000004000000010000000003000000800000000000000005020004010000000000010000002000000040000000000001000000800001000000000000000000100002010800000000000040000002000400000200000801000000000000200020000100000000000000002000000000000000000000000000000000020000000000000000000480000080002000000000000040000000000000001000000000000000101000000000004000200040000000000000000001000014000000000000000000000008000000000000000004000000081c00000400020000000000104000004002000000000010008000000002040000000000400000000000000000000c00400000000000000000800000000001002008000000000000000108000000100800000000100c0000000000000000500000000180000000014000000000000000000000000000000000000024100000080000080008000200000000024040000204004000024000000080000020004000020000000000000000000004010002008010000005800040040000040000008000000000080000410100000000000200002000000000000008000000410805400000000000000020000000000000000000000088202000000400000000000000000000000000201000000000000000000100000000000004000000012000000000000001000000000180000040800000000000004000000000280000000020000000800000140004000000000200000000000082000000000000000008000000080080000008008000200000000000049000000000001000048000000001011004008000000100010000100000001080000000008000000000041800020000000002000000000000400000000012000242000000000000800000000000012001000000440400000000000000002100000000200000000080010000000400000000000004000400000400000000000000000000000000004000100021000000000810200000000000400800002000000100000024000000000000004000000000000000000000000000000410000000002010002000003008000000004001000120000000000000400000000000000000000000000000002000000008000000020000100800000000000000240000000000000000000000002020003000000001000000010000000000020000000000000004000000100000000002008000010000002000000001000200000200002000008000000008001000002001100000000000040000004001002000000004200000000001000000000000000000000800000400001000000000010001800000004101000000010000000000480000200000001000000800000a00000100000000000000000020002100008000000800000000000000400000804000021020004000040200000000000400000000002002000004000200000800000000000000040000000000000000000000000000000800000e000000800000000000000000000000000080004080200200000000000000000000000000000000000000000000000000000000000000000000000000000008430000000800040000000000000010000001a000000000000080000801002000001000000000020028000020000040000030000000000008000008800010000008000010120400800000040000000000408030000000000000000000000000000021000002000000000002000000000000000000000010000000100000200000000010400000081000004000400106000800100000800000000008000000080000000000000000000000001000000010080084000000010010800000000000000000000000000020000000000010000000000000001000000000000020010000000080000000000000000000000000000000000000000000000000000100000000000000000000000008000002000000000000000000000000000410000000000000000020400000008000000000000000000000000000000000000000000000000000800000000000001200000080000000004000000050008804000000000040000040000000000000004000042004000040800000200000440010000102020000000400000880000008008018008480000000000001000000000000200000008000100000005000400000001010000008006c0200400000000000000040008000040000000000000400000000000000000010100000000000000000000000004000800000010084000009000000100000002000004100000000008000000c00100000000008040000040000040000000000000000000000000000000000000100000210000200000000000000000000000000000040000000000000000000000001010000000000080000020008002000000000080000000000000000002000000000000000000000040100210000000089001000000000020821000000200002010000000000001008002000000000022000004000404000000000000000000000000000020020000000010000001000000000000000080000000000000000000040000800000000040000048000010000000000000000000000000000004020000100000000010000000008002000000000820040000800004001000000000810008000000400000000800008000000001000401101000000011000300020000200000000000000004200c0000000001000280020000200008000000000000000a000000000100010401000008425000000000080004011200000000800000000000000000004100000000000000000000002000002000000000000000000000000003400000000002008000000000001000400001000000000001008000000000000000002000000000000000000000000000001000000020000000000410008820010000000000100002000000000002800000000800002000202000000500048800000000000100400008000000000000000020000000000000000040000000000000000210002000000000800100000008100002002000000040028000020002000000000000000000128000000000000000080000000000000000000000000000000000000000000000000008040020000000080040000000001000000000080000010000000400020000400000820000000000000000108000040800020000000400001000000000006000000080000000010003000000000000000000000020200020208000000000040001000008000000000000000000000004000010000000000000000000000000000000201000000010000090010018000000000001000000000000000000000000004000000000010000000000000800000000010000000010000000000000002000200000000000000001001000000000000000040880000000000001005000100000004000004020000800000000000000000000010801000000000000000000010000000000000082000000000000000000000200000100000008000000000000400000000000000000000000000000200000000000202000000000000000080000000000800004100000000001000000000000000000000000000000000000010400080000000000000000000000000000100000008000002000000020000004000000000000000000000000040000000000000082004000000000000020000000000000010008800000000000000000000100000000000000000000000000200000000000000002000000000000210100200000000000000000008000000040040000102000000000000000000002000000000100000000000000040000000100040000000000000020000000000400400000000000004000080000000040800000800000000200000002000000400000000000100000000000000000000020010000000000000000000000000000002000000000200000000000000800200000000000000100000040004002000000001020500000000000000000004000000200000000000000000040840020000000000000200000080000000000004000000000000000000000000000000000010000410000000000000001000000000002020000000000200000000000000002400040000024000000000000000000000020000000010000000000000000000000000000000040000000800000024000000000000080002000000000000000000000000000004000000100000040020800000000000001000000000000000000000412000000080000008000000000001400100001000000000000000001000841100000000000000000000000000010000000000000000002000000000000100000800000040000000000000000000000000000002000010000000000004000000000004000100100000000004002008000000000500040000400000020012000000000002004500000000000000000000000000004020000200080100000800000008200000000000000800000000000102000000000000008002400000001000001800000001010200000018000000101000000001000000048000020000000800000000000000000300000000000000000000000020002000000040000000120080000008000001004000000002800000000000200000100400000100000000000002000000000000000000001008000008000000010008060100000000000000080000800200000000000010000000000000082008000000000000000002010100100000000040000400002000004084002000100000000000002000000000000000000000800004840000080800000000000000000000000000000000000000004000100400008240020001000200000004200000000000000a080000000000000000000000000400000000000002000020000000804000000000000010008000000002000000008000000000000000000000050000000020000002000000008000000000000000000040004000000000000000004000040000000000000000000000000000000000008000000000000000000000000000000020040000000000010000000000000000000000000000000000000000000000000000004004000000008020000200010060000400080000000000800000110001001002002000000001000000000000000100040000006400000000000004800000000000002040008000080400000020001001000000000000024000100080020800000000000000000000010024000000004000000011001000000020800000000100104000000c0100040000000000000001800000040000802001000000000500000000000000000040000000000000000000001000000180000000001080000000008304000800010000000000000000000000000400040000000000100000040000000000034100000000040000000200000000000000000000000040000150000000000000000000000010000010040000000000000000000000200000000100000000000004000000000000000000000000006204000000100018400000000000000000200000000000004061004000080000000800000080000000100000000010100004002000020000000400000c90000000000011000000000400000000002000400000001008002010000001000000000000000000000000000000000000000000000088000000000000000000020000004000000000000000000000000000000000000008002000000800000000000000180000000000000000800000000000000000000100400000000000201000080000001200100000400000002000008000000000000000000000000000200100000200004000000000004200008100200000000000800000000000400800000280000000000000000400000000000000008000000000002000400000020000001002000002001200000000000b0000800000000000000000000000080000000000000000004000000000000400000000000040000000000000000000200020010002100004000000008000000002001000000000000008000000000000000000000001000000000000000004000000002002800000000090200000000800000000208000000000000000000000280000000000000000000000080000000000000000000010000208000000000000000000000820000010000000000000000040001002000000000000000000000000010000000002000800200000200000000010041000000000002000000800000000000106000000000010000000000800000000264001000000000000004000000000200800000400000000008200000800000000000001048000000000000000002000100000000000001000000000000008000000000000400000000000000000008200000004800021000000000002400100000000000020000008001010500004000001000c000000000000a200000000000844020200000000005000000000000000000000000000000010000000004010000900000000040000000380008000000000000000000100000120080000008000000040020000000000000001000800000000000000090000001000000240200000000148000000100000000000000020002400000400080000000000000000000000040000000004008400010000010000000000080000000002001040080001010002002000000100000100040000002000000208000000000000000800000001000000080000004002000200000808184000000a0000041004000000008204000001000000000001000000000000000400000000200000200008000000000800001008000800000080400002000080000001400000000400080000400424c0000000000004200000010000050000088004006000040210000000000140040000000450008000000000000004000000000000010000800000002228000800000004000000400014010040000000401000000040000000000020000040000000002010000010880000000200000000000800880000000000000000400000000000000050040000000000008000002000204004000008000000000000004000020000000000000080000000000411c40002010008000001000000000000000000080000000000000500c0080000000040000200000000000040000000000004000010000040800000000000000010000000000000000000040081002004008000000000000220060000000204002000000000000000000000000000100040000400002000000400000080000000000000000000080020004001020000001000000080000020001010000000000000000000000000000000000000000000000000010088000000000000040000000000000040000000000000000080000004000000000400c00000000000000200000090000000000000002000000200000800000400040000000000000000800000000000000000000000020000000000000000004000200400000000000000000000000000000800000000100202000010001040000000000000000000040000000001000000000000000000001000020000000000000000000000010000000000008000400000040000000000000008000000000800000100000100000000000000004008000000000000000100000000080000000000040000002800200000000000000000000040000000000000000800000004000000100000000040200004000000000000000001000000000001000080000000000000000002000100000000000000000100044000000000000000200200000000000200000004000000000840000000000000000080000000004000010000000000000000002000440000000000003000000000080220020010000000000000000000000000000000000000000000000000000000400000000000000000080000000801000000400000200000000000000000004040000000000000000000000000000000000410004000000800000110000000080000000008000200200100800400000000000000400080000000001000000000000200000000000080008010000000000010000000000400000000200000000000000000000000000020000000000100020200000002000000010002000000000000008020020000000000008000000000000004000000100100000400000000000000000000000000000000020040004100000000004000000000000000000100000014000004000200082500100000020080001090200000000000800000100800000000200200000000000001101000000000000000000420000000000041000000000000200000c00003000000000000000000000800000000020000000000180080200000000010000000000200000000010010000000004000000a00400000000000020008000000000000001080001000000000000000000000400002000040000000401000000400000000000000000020102000000020200000000000000000000020040000000024000000000000080000000000004000002000000000000000000000000008000001000000000000040400000800000120020000000000002000000000020000000080020100200004000000010808000000000100000000010080000004008000080100000000000200040010000040000000004000000000200000000000000000000002000000200000000000000000000000000000008000000000000000001000000200000004000000000000800000000000042000000000800040000000008000000000000020000000000000002080000000000000009000400000000008000000200000000000000000000000000000000000800000040002082000000000000401000000000000100000000000000000000000000000000000000000000040000000000040000000000000000000000000000c04000000000000000001040004000010000000000000000040000000000000000000000001000000001000008000400000000040200000000400040000000000000000000000000000000020000088000000000000000000000009001100000010000000000009004200000000000008400000000000000010004000000001020000100800000200020012000001000000400000000000000200000008200000000000000100000000000000000000002003000000000000000001000000000000000000000000000000000000100000000008000020000400000000000100000000000040001000002000302000002100000100000000090000010000000020000000010020000000002040000000008000000000000100000000000000000000000000000000002000000000000000000000000000004000010000000000000000100020000000000400084002020800000000000000000040100000000000000000000000000000000008400000000000021000201000000e801400000000040000080000004000000a00000000000100000000000010000000000400000000000c00000000000200000000000000000000000080000000000000000000000000000000008000000000000000401000140000000020000100000000000020000000000000000000020000000000000000000000040000000000000000000000000000000010100000000002040000000000008040000001000000000001000000000000000040000000000001000000200000000000000000000000010040000000000000000000004000010800000040100000000000008000000000002000008000000000000080000100040000000000000000000100100208400000001000000084000000000000000000a00000000000000400008000000100000000008000000400000000000000004010001000000200000000000000008000000000000082000800000000000000a0000000000440200c000400200400000000000000400000001040081000000000000a000000000000010000000000104000004000000000000000000000000000000000040000000800000000000000000100000000000000000000000000800000000400000000000000000000022080000000000000400001000000010000020040000000000000000a00400000000000000080012000000000000000000000000000010080000000020000000010000000000001400400000000000000002000000080000400000200000000000200004008000000000000000000020000000004004000000000000000000000000000010000000000000040000800000000400000000000000000000800000000000000000100400000400000000440001200002000000a00001000000880400000000000004000000000000000000800000000040000400080000000000000202000080040000000000000000000080010030020200800008080000000000000004000000000000000000000008000200000000020000000000804000000000000000041000800000400008000000000000000000010600000000000001002000400000200801000040000000000000400000000000000000000000000000000100000000000040000000100800000440008000000000000000141000000000000000400000002000000000110000000000000020000000001300000000000000200000000000000000800000040000000000000000000020020000000000000003000000000800000800000000000002000000000040000000002000000800000000000000000000000000000000100000000000000000000000080000000000008000000000000000102000000004000000000000000010080000000000000000000000000000000001000000402000000000000008000000000000200000000000000000000002000000040000000000000000200000000000030000000000000000000204000000000000000000000000000000000000000002004000000000000000000000000000000000000200000000104000000000000000000000000000000000000000000000000000000000000000610200040000000000090004000000000800080000000000000000000000000000000000000000001000000210004442000010008080000000900000000000000000000400000000010000000010000000000000000000000000004014000084002000000000000010400000000000000004000000000400000100200000000000010000000000000000200800000001000041000000000000042000008000000000000000018000000002800200000008000000000001000001000000004820000000000802080000000000000000000000000000008000000000000000000000000000800000000000000300000000000000000000000000000104000000000040041000040000000000000000000000000000400000010000000140000000102050000200002000080002000000000000000000000000420000000000000000000000000000001000400000000000000000004000000000000000000000000000000000000000000000040000011006000000000000000040000400000000000000000000000000000040000000000808000002000020000040000804002000000000000000002000808000800000010000080001102000000000000000400080000024000002400808000000000000000110000000000000000000020000000100000000000000000000000000300000000000200000000000000024080800400000000200008000a000400000000020000000000000104240000000000000000000000000000600000000000002020000200000000000000010000000000000000000000101000006000010400000000100040200000000008000000801a0000400000000400080000002000000000000004000100002000000000200000000000000000100000400000000000000000000004000020001000000000000002200002000000000000c0100000080040000000000000000008000000002000000000000000400000000040020100000010018000000000004080000000081000000000000000010000200000000002000000000008000000000040000000000020100080200000020480000008000400004000000000080000001000000000010000000000802000000400000000000000800800000800800000000000402000000200400000000000000000088000000440080000000100000040000000001000000000100004000000400000000000006004000000000000000100000000000000010000001000000000800200000100020820000000000000000100000000000020109200000000000000002000000008100c004002000000010000100008800000000000002000000000000400000000000000000000000000000009000000000120000000044002000002000000000000000000000000200000000000000000400004000000080000000000000000000000040000000000000001810600010000000000800008000000100000000220000010080000100400840000800001000000000000200040000000010000000000000000000000800000000000000000000000820000000008000080020000020010000000004000000000000000000000000010000010000001002000000088100000000000000000000000000400100a0020004008009000000000000000008000000000020000000000000000010000000000000040020000000088000800000000000800010000000000010000000010000090000400000000220000000000200008002000000000000000000200000000800000000002000001000000000001000000080000004200000000040800001000040000000004c000000000000240220000000000800000000002004010200000000040000008804000000400000000020100002c0000000040090000200000000000000000000000000040000000020040000000000200100000000000020000000400000000004000000011000080000000800020001000000000000000000010000000000800000000000004000000220000000000a080800000200000001810000000000000080000000000000808300010300000000000000000402000000000000000001011000000000080000000000040200000000004040000000000000000000800008000000002918420000000600000090000004000000000000000000040040008000000080000000000000000000000000200000000010000002004000000000000000000000000000000000000000000002000002000004000000400000000000200800000000200004000000000000004000000088044000000000000000000040000000020000000000000000000000000200000000000a00010000000400000000000000000200000000000000000410000000000000004000080000000008000000800000000000000000000200800000000000000000000000000000400000001000045000000010001100000000000000000000000000000000018210000005200000000500000000005000000000000000420000000000100880000000280500000100000082880040802000080000000000000001000080000008000000000000100000000000002000000200000000800000000000002020200000000882000100010008200000000000040002000100000000000400020202000000000000000000000800000008000000000000000000008020000400400400000000020380000000000800000000004040000000000080040810000000000000020000022000000000080000001000000000040000000000000100000300000020000000008000000000020000000800001000100000400000000000000000010000000000000001100042004000100000004080000000000220480000008008020000000004000000000800400000000000040008000000000800000040000000080000000000400002020000021000000008000200200004008000000000001000000000404000020200008401040100800040004000000000000000000180080002000000000040008020000400001000080001020008010000200008000810000400000000004000001000000800000200010008000002000000020110000000004000000000000000000080800000000001001880000080000004000001000000a00000000000000000000110000000000104000000000004080000003000000000001000100000008000000000024020100000000004000010000010000000200000200000000000000000000006000000000000000001100000000000020000010000010000000000002000280080000114000000000000000000000000800000000500000010002000000000000000000000000400020404000004000000200010000000000800120000000100004000000200000400000000004000000000000010020008000000000200000000000000000000000008000000000000040000000000010008000000000000008000000000000800200000000000000008000000000400000800000000000000000000000000000000001000000000000400000000000000040000000400000000000000000010004000000000000000002100000000400000000000000000080000000000000000010000000000080000000001004000000001000400000200000020204000000000000040000000000000100000000000020000000000000000000000400420000000000000000080004200000001000000000000000000001000000000090000000400400040000000040000004000000008002008000010000000000000000000000000000020000020000140800000000000000048000000000008004000000000000009000000000000000800011440800000100000000000000800800200004004000000002010080000000002000000400010000000000080080000000000000401004000000000400200008000000040000000000000008001828000000000000000000000000001848400009000000000004000040000000000000600800200200080000040000010408000000002040000000001008000040000021100050000000000400100000000080020408000001000000000044000000000100000000080000001040008000000a800000028000800000000000000000200800400040000000000000000000000400000000000501004000008000800208000000000000200100000000200000040000000080000001000100000000000000100000002000000008000000008040000020000800000000000023010000000000400620000000020000000000010200000000002042008000002008002000000000020004000000000400a00010001001104000000000804000000002000800010000000000000000000800000000000000900010000000000000000000000000004010000000400000000200001000000000020a0000800040000880000200000000000102800000000000100000000008000240000040000400000020100000000000020000000000040000026000001400004010000000010082000000800050000000000008040000080000010000000000000000040000000000080000000000100010000000000000002000000000100000001000000100000100000800000000000042104000000000040000010000000000000100180400081000000040000200200020000000000000010400000000080000180000000200000000004040000000000000000200000000400000000000040000080120000000000100400000000000100000000000040000020020200000000000000000000000000000140000000000000000608000810000000000000000010000000000020001200000000080000000000000010008000000200800000000200004000000000000000000800000000000000000000000000000000000000000000000000000008000000000022000000100000000000000000000000000000000000000000000022000000000000008020000800010000001100000800000000000000008008080000000000200800200200000008000080010020000000000002000000000000000800000020100000000000000400000000000080000000000400000000000000000000000000000010000000000000000000000000800040080000400210000000002000000000000001000000040080000000004010000000000000000000000000000000000000000000000000080000002000000020000000800000000000080001000000000000000030000004000000000000000000000000210000000040000004000800100000002800000200000008000000000101008400000000602000000000080008400020088001000000000000002000000040008008000000001800000804000000000000000000010000400800400000001020000020000000000000000000000800000040080200001200010000000002000000400000000100000000000000000104040004100020000000000400100000040080080010000041000200004000000040005000202000000000000000000000008000000000000000000000000200000000000000000000000000400000000000000000100000000040000000000000000000008000000020100000480000000000000000010000100800000044000000002000000080000000000000000000400000400000004000000000000000000004000000000000000200000000000000000084000400000000000000800000000000010401000001000000200000000000000000000006000000000060000000000000000000000000800000001000002000000000000000001004000000000200000000001000001040100000400000002000000004000000020000000000000000000000000000000000200000800000008080200000000000000000220000004000040000000000000000000400000000000800800000000000000000004000000100000080000000000000000028200000010000802000000000000040010000040000000000000180000400040020002000100000012000010000000000001000000080000002000000000000000000000001000000000202004000020010000800020000800000000000000000440000000000100000000000000400020000400280008000040000480000000102000008000000000000000000000020400000000000000004000400000000000000010000000000001000000000000000800000200000000000000140000000008000000000000802000000000600010000000001000100000000200000000000400002040040080000000000200000420000001800008000400000000000000000020080002000004080000000090010200000000003004000000000000000000000000002000010000040088001000000081000000020020000080008100000100000000000800000110000200000000000000100000040000010000000000010001000000008000000002001060000000000004011000000000001000000000020000020000080000000000000000000000000800000000000000000000400000000000000000000000000000000000000200000000400000402800000000000000000000004000000008000000000000000400100000000000000000000000040200000000000000040000820000200000000001000880000000000100000000000000100000000014200000000000040000000000808000000400000000000080000040004001218000000000840000000010002000000000008000008002000200000000000001002000010000000000000000000008000000020110000000200000000000000000000000000001000200000200000000000000000080400000004000000008000000600800000020000002020000008000410800000000000000000000090000400000080000000000000000000000400000000000001400000008001200000000000000408000000000000000800000000000000020000000040004000290000180002080000400000000000000840000008000000000000000400000000000000000008100100000080000008004000000000000010000000000002008000000000080000000000000200400000100040000000400a000000000000000000004000000000000004000000020100100000000000000000048000000000000000000000000000000000000000001000000000000000000100002400000040800000000000000400000000000000000000000000000000000000000000000000084000004000000000000000000000002000000010000000004000004800000000000000001000000000000000000000000000000000000400000000000000000000000000000000000100400000000000108000000000000000000044020000400000000000000000101000000000100002000000000000400000000000000000000000800000800000001010002000001000000400000000200000000000000000100000000000000000000000040000000000000000001100004302000000000000000000000800010008002000000000000800000100002000000000000000020001000000000040000800000040000400001000000000000040000000800020020090100000102004000000220000000081000800208000000100000000002000a0010400080000000800000000000021000000400000000000000000040000000000000100000004000020000000100000000000000000000000000000000000000000000000000008010000000000000000004200000000000000000000000000000001000000001080001000200000000088000010000000000000300000000000000080000000012000000000000000000000000000000000000008002000000000002000020000000040000000000000000000000000000000000000000800000000000000000000000800820400200004100000020001000000000000000000000080000002040000000000004001000000000040080000080000000000000000040000000000020002000000000040008020000018001000000888010000000000000000000020000000010000000000000100004040010000000000000000000000102000800000000000000004480200000100c002010000000800400000000000000000000000800004008000200000000010c00040000000000000000000000082000080000000000048000000000000000000000000100060008020000480000000000000000000200000180000000000001000000001000000000000000000020000100000000000400000000000800000000004002000004004080400100008000000000000000000000000000000048000840200000040000000010020000000000000100000000000000000080001000000004000000080008020000100020000000021000000001000080000000000000040000000000000000000010000000484040100020000000003040040000000000000042000000002040000000010000020000002000000000000000010000001000000000000004000800000000c000000000000010000000000000000000000000a0000000000000000000000000000000001020000000000000000000000000004000500200000100010000000040000080000000000000000802010002040010080000040000000000000104000000000080000004c00000000000001400200040000200000000000000000000000000200c000000400000080000000000000000000020008000040000840100000020000020810040000000002000100000008000028000200400000000000001000000000104200400020000800004000004000000010000010020002000002000400000000000000040000004000020a0000180008000060000810000000008000004005000001010000000020000000000000008000040000000004000000000000000000000010000000800100000000000000000000000010000000000000000002200002040000000000000000000004000000000000000000000008000000000004000000000020004000600000000000000000000800000000000000000080004040020020000000005002000000000000000080000000000000000010000000880800010080000000000000000000040000040021080000004040000000220002000001820000000000010000008000000000010001000000082000000000000000000000101000000000000001000000820001028000000001040400210004000000800000000400082000000040080400000000000000000000000000000200100000000000800001000000000200000000000012000000000000000000000040001021000020080000000000001001000000000000000000000000000000000401000000000040200000000008200000000002400000800080100008000000800000000100040000000000400000100081080020400000000001000000000000000020000000000000080000000002010100080000008040000000000000060000000000000000400000000000401000000000400000000100000002000102000000000200000000000000800100800000900000000022400002000000000000000000000000000000020000000000000004810200000000000040802000000008100000000000000000000010200100010000000400400000000000000020000000001001000000000001400000000000200000004000010800000000000501000400004020400000002004008000001000000000020800220000000000010041100003000000108000000440040000002000000112004000800c004100000000000c0008000001000000000000000000100000000000000000010208000008004080001000000010000020010292000800002011200000000000040000000000000004000200701000000200000801024803000001004002000000840c00400000000000100000040000001000000000000020400008000400000000000001620602000000200000048000000000000000000000004000000200000020001020000880100004000008028000800000008000000000000a0000000000000080002002000014000000000000002000000002000000000000000000040000000000008000030001000020004000004000000400000000100000000000018000001800000800002a0000080001000002604000800000001000000008102000000040000040000200180000100000020016020001000002000000000000000002100000000000001000800000000000000008010000400000000000000000000800000000000000000000000000008000000000000500000000080000000020000000004000000000020400000080000000000000000004000000002000002000020000000000002080040000010000800100002000400420004008000000000009800000100000000040000000000000000100000002000000000000408200000100001000001000000000000010000040022400000000000000020000004000000000200000000000000000000000800088604000000000040000000004000000000000000000000000040000000002004000442084408080400000111000100020001000020020010000004400190000008000010000000000000000000000020000200000000000200800000800000880100000000100000002800000000000000000000000000000804000000000400000001000000000000000000000000000440000000000080000000000000000000100002000000000020000020000000000000000000000000000000000000000000800000080000000001000001000000000000000000000000000000000040000000c0001a000000000000000000008000000000000000000000000000200200000000000040000000000000200000000080000000000000000008001000000000000800800000000000008000002010000004200000000000000000000000000002000000000000000020c00000021000000000000004000000001000800000000000080001000492000000000001000000400000220000000010000020000042000000000008100000002000020000000000820404000000000008001000040000002004000000001000801000000080002000000000001008022000000001000000800000004000000800000000000000000000000000000000000000000000400040400100000001000000000004000080000000080000000000040000000000020802000000000000000000000001000000040001000008000008000006000000008000000000200000001000000000000400000000000000000008400004000000000100000000000010400080002080281001000000200000000010000400000000000840000000000000000000480820000000000002002000000000c00800000020100000000000000000000000004400100000000100000000000002402000000000082020000000000000200000000000880800000400300300040040000040004008010000000400000000000000000000200008000000000801040000000100000000000000000000000000000000004000000080000c100000000000820001000000200000200000008001000000000000008000100400000000000000000000000000001080000000000000000000000c00000100000000010020000000020002000008400000000000000080088000000000000000000000400000050000000000000000000000000000000000000001080000000200000002000100000402000400000020000320001000000140000000000000100020000040020010000000000000000000200008220000000010000804044000000100010040002004100000006000000004400000080002000000200000000000000000000080000002000800a000400080000400000810000000000000100001000000000400080008000481000c001000000000000000000000200000000000102000400000200480001000200001080208000000200000000000010000000000040000004000000010000000202000000020000000000120000001080000000000040000000000000400000002000000000000020080000000002000002000000000000000004000008000020480000000000000000880400000020010000000000400000824200000000004000000000001000000400000001000000800000000804000002008010000000000000000000020400000008000000000000080000000000100000000040000000000000000000840000000400400000020000000008000000000880000010008000000000000200020000000010000008004120040800000010009006800002000100010000000020002100000100000000000000000200000800008000000000000000000000000000080020100000100200000008000040002000000000040000000004000004008000020008000000800000000000000000000000000000002800000000000008000000000009000000000400000000001000a000002000000000000010100020001000001000100000000400000480002000000000000000000000000000000000000000000004200000a0000010080000080000010800011000000000002001001040000000000000002000000000000000000000000000280000000000100100000c000400000000100240000000000018040001000000000000004000442000000800c0020a0000000000310080000000001000004000000000000000000040100000000000000090000800000000000002000000000000000000040000080000000000000000000000400000008800000000000000000000000008000000000001000000008000000000000100000000000000000000000000000000000000002100000000000100004400000000040043000000000000004000000000000000102008000000000100000000000000000000004000000000000000000000020000000000000000002010000000800100000000000400000000000001000000000100000000010084000000000000010000010020000001004400000000200100000000000000002000000000000000100100000000010000000000010000000000000000200000000000000040801000000050000800001000040000000000040000000000200000000000000800400020080000000000000000000000200000000000000000000401100000000000000000000800040000000000000800012010000000000000000000000000000000000422002000000000080900000000010010004000000000008000000000008000000400000000000000000000010008e00800000000000012000000408040200000000008000000000000000000000000001000400000202000000000000000000000080000004000280000000000000008000208100040000018000000000040040000000000000000000000000000000000410000000000000002040000004000400000000000100000001400000000000000080000000000000000000000002000000000000000020000000000000000200000000000002040002800000000020000400000042000000000028020080000000080000000004000020000000000000000001000000000080020080000000000400002000000000000008000010020881000000000002000000000040400020000000000000000200000000000000002000000000000020001800000000080000000000000000020000000010000000000000400004000000020000000000000000080000000800000000001040000000000000000000000000100010220000000000000008000000000002000800000000000000000400000000002000080000004000002000010010400000000002008000000000000000000100000000000008100000003000000800100001000000000000000100000000000001000001000002000000000020214080000012000000004008000000000004000000000400000000000000004004000800000000000000000000200000450000000000000000000000000040400000800000001000000000000200000000080000200000000000000000000000000000000000012800000000000000000000400000001040004002000000000000402800000000000000300000000011000000010020000000000000000000000010041000000000200009000000100000002000000400000400000000000800800000000180000020000000400000100000080200000000000000000000000000000000a800800000001000010000000000000000000000000000000000000000000000001000000000000000000080000000040000000008000000000000044000000000000400002100000000000084010000000000000000000000000000000000100001400000002000000000000000000400800000000000000008000011000000000001000000000000004000000000000800020000000000000000000000400020000000000000000000000000000008800000000000000000000000000001000000000000880000100002000000000000000000000000280000010000000000000000400080004000001000200000000000040100004000001004400000000200080008000040800000000008104000000000000000000000000000000004000000000000000000000000002000108000000000000000000200002000010000000000000100000000000000200000000000000400040000000000000000000000000000008000000000000100000002000080002000000000080000000210000000000000000009000010120000008000000000400080000000000000000000100000000a00020000000001000000800000000000000001000080400000000000000000000000040000000000020000000000010200000000200800000400000000040000000000000000000000000000000000000080000003000000000000000200800040000000000000010008000080000000000000000004000000000000000080000000000000000804000000084000000000080000000080000000000000404000080000000000400000200000000000000000000000000000000000000000000000000000000008000000000000000000000000020000000000010000000000000000000800084000000000000020004000081400000000200040000000000000000800000000000100008000000000000000000000040000048000002000200040000000000000000802018000000100000200100008004000000000000000000008400000000000000004020000001020000000000000000000000000000080000004000000000010004000000000040000000000009000400000000000010000000820020000000004000004000204000c00000000000008000000000000400000000000003000000000000200000001000000000400000000000000000000000000000200000000004000400800001000860002100000000000400000000c4000000000000080000000802000004000000000002000004400000000000000000000104000000410000400002001000000200000220a000000040000008000000000000000000000002000900000000000040800000000000004000000020040000003080000000000000000000000020001001000800000000020203000000000000400000000000000000000000000000200024000000000000080100000000000020004008106000200000004000002000000002000040000000004000100000008000020000000000000000100020000020000004000000000010000120020000000041800000000140000800000000040000002000000000000000800000000004000000000000020001000000000000009000000000000000000000000000040000020000000000000010000000004080000200080000000000000000004000000000000000000090000003000000000000000002000020000000000000080000000000008000000000000020800001000004000000800000000000000000000010000000000008000201000000000000008000800204000002000000020000010000000000018000400001000000000000400000000000000010000002000000000000000004002004000000000200000000000000c00400000000100040002028004000000100000000000000000080000200000000000102820000000000100000800000000000000000240000020042400100000100420020010021000000000000000000000000020000005240000000000000800000010000100000000000000020000040000400200000001040000000000000000000000000000020000080000000000000080030000000000000008000000000020000000000000000000000000000002000000000000800002020000000000000200000010000000000040000000004020400000000000000004000400000000010000000020001020000000000000000000000200020000000000000220000000000020000020820000000000000000020000000000000000800000000000000000000000000014401000000020000000000000080000000000000000000040008000000400000000000004000000000000000800000000000000000004000400000000000000000000000100000000000800200000010000040008000000000000000001000000000020000000400002000040040000000008000000000000040002000000000000000000100002104004200012000002000000000100001000004400000001010000000400000000004000000000000208000000000000000000080000008000000010000008000000000200120000044002210400000000400880000000000080000000c0000080000000000200000800040000008002000000000000c020002000000002400000000000100020000000000001000000000000000000000012100200000000200000800000080900100000000000000000000200000010000002000040000020000000000400010000080000000000000040080500000000002000410000000000201040001000000008000000040000000000001000000001000040000000000080000000800000000080000200020100000000000000000080000000000000000000000000000800100004000800400400004000000088000000000021000040022201000000080000000004000000100240000400000000010000000001000800004042180000000200100000000200020000000000000000000000000004000000000000000000000000004004100000000040800000500008004100000200400800204000000000000080000000000001010200100000402100001000000000000000000000004000000000000c000000000400020800008000004002000020010000402000000000100000020002000000000000000000002000000401000000000000000000040040000200000000200000006001000000200400004010000800000800000100010000000000000000000000000090009000001000000000000000000000000000000000000000000020000000000000000000000000000020009040001010000004100020000000000000000200000100001800000400000000000004000000400004010004000000400000000000800000000000002000002000000400000008a0000000000100400000000800000000004000000004010000040000000000200000000000009000000410000100800040008000000040004000000000000000001000080040000000000000000004002000000800010000000000002000000000080000000010000000080000000308000000008000000000000000400000000010800000004000800000001000000100000100000010000000004000004000000200000000010000000000000000000040000000000800100080000010000000200000200000000100400000000000020020400000000000001400000004000200008000000000000000100000000000000400000000008440010000001000000200000000000000000200440008000200000000000000000000000200000000000000001000000000002008000000001000000000000010002080000000040000000021000004000000000000084000000000008000a000000a0000004000000800000000000046000000000008c0000001000000000001000000000000004080000008000000000000000000000800001000001092000040000000400010000000000000000404000008000000000000052000000000000000001200000004a00000000010010000000000000000002000000200002000010000000400018000000009000000000000200000000000104000000000001400000000000080000000000400004000000000000000800000300000040000202000000000004000000000004000410040000000000000002004000000000800000000000800000000004000400020008000000004000400000000400000000000401000000000001200800001000200000020000000000080100204000200000000000000000000000020040000000000000000000000000000800060000000002008000080200040000000000001000000400008000000000011000110000001000000100000000008000000000208084000002000000810000208000002000001000800c0000100000000000000000000080000000000000000000000080000044000000200010000000040000000000000000000010000000000000000000000000000000004000000800000800000000000000080000800000080000000000000000000000004002000000000000100020408000000000000000000010000000409020000000000000000000081000002100000000100000000005002008000010000000420000000000088000000100200000082000002000000020200008008000000001006000000000000010000000000008041200000020000010000088000000000000000000000000001000400020000000008000080000000000010200000000000000000000000000000000000000600000000050000020000000000040000000000040002200000100200040100081000000000100400000000000000000082020200000000800000000042000000000000000000000800000200000010000000000000040000420010008040400000080008000000000000000000000001000000000100020000010080080000000000000800001200000080000000000000000000000008004000000000820000800000004000000000000800000000000000000000000c00002010008000000000000000002040008000000000800000000400000000080000000000000000000001000000000000000000040000000000000000110000008000000000900000000000100000000000002000000000003000000000000000004000000050040802000800000000040000000000802000001000802800000000060400000000200000000000000000020000000000400000000000000004000208000c0002200010080000028020000400200000000000000800000000000000000100000000000000400000004000080000000400004001000020000000000000080000000040010400000000000c0000000048008000008001000000084000000000000800200000000202000200000000200200010000000000000000000080004000000000000000200000000100000008000000400000020000080300004000400020000200008000080200000400000000000000000100000000040000210000000000002004000000000000000000000002800000000000000400000000000400000000000000000000000000000008000000000000020000000000000000000c0000000000000008000008000040100000000000200200040000000000002000000000800000000000000000000000000050000000000000000008000000000000000000010000000400020000000000000000000000020000000000000000000000000420101000040048000000000020000000000010801000000000000000001000000002000000000000000000000000000100000000000000040000000000000020000000000004000000000000000000000000000000220010000000080820000001002200000000040000012000000000000000000000000030080440000000000200040400400000000040000040000000008000000200200000800000000800a040000001080008200000400001000000000000000000000000000000000010000040000012101000100000000000020000008000080000000000000000000000000000000004000008001000000000000000020000000000000000000000000000090000000000800800000010102000000000000402000000000000000000000000080000400000000010000000000000000100000000000000000100000000800000000000480000000000000000000000000000000000000000000100000000000400000000001100000000008000000000000000400000008010000000000610000000000042000200200000000000440000200000001040008000000000040000008200002010000000000000000000000000820840000000008080000000000010000000000000000400000000000040000002000000001000002000000000000000000000001000000000100000010000000000000000002040000000000420000002000000002000000090c0000000000000000001000800000000000000000000002100000000010180400000000000080000000000040005000001000020000000000010000000000000000000080000000010000002000000008000200000000001800000000000000000800000000080000020040000200000000000000000000000400000000200000000000000000000000000002000000000010000000000000000000088000080000000000000000000000000000000000000800000008000080000000000001000000000000028000000000000002000018100000000001800010000000000000020000000000100000020000008001000000000020000000000004400000001100000000000000000000002004000400000000000000000000000000000000200000000000000000000020000010400000000000000000040000000000001000000000030000000000000000000000000000000820000000000000080200008100018000000000000300001000001000002080000000000000010000800000000000100000000100000000200000000000000000100004000090000400000000001000000000000000000000000000020080000000000001a0000000000004000020000000000000000000000000010001800000040000000000000001000000002000000000000000004000000000000000000208000000040000000000000000000000000180020000000020008000000400000002000800000040000020000000100a0000000000100000000000000000000000000008000001000000000000004000000004000a0000004000000000012000000000000100000000000000000000000000000000020000000000000000000000002c00020800000000000080000000000000000000004000440810000000000000000000000000000000000000000000000000000000000000000000200000010000600800000820100020000000000800000000400000000000000000000000000000200000000020001000000000040000000000010000000000400000000000000000000001000020000000800000000000000000000020000000000000000000000000000000000000000000000028000000000801000000000800000000008008020000000000000000200000081000000000000000000000004400000040000000100800408040001000000000000000000000000002004000000000408000000040001000021000000000000002000000000000000000000040000000014200000000000004000000000080000100000000004000000000000000100000000000000c1000000004098200000020000000100040010000002080000000000000800080000100002000000012000400000000000000100000100000008080100000004000400000800000004040000008000000000000000000080010000000000200000000000000800000000040140000001200000000000000000000000001000800000200200000400040000800008100000000000002000080000000000000000000000000020000000000000080900010000050000000000000000001000000200000000000000040000000008000000000000020000000000004000020000000000000100040000080000000000002000008000004000020000000000100000000008000000000040080100400820000000000000000000000208000000000000000000000400000000000000000040100004000000000000000000004000000008008240400000000020000000010020000401000800000000021000000000000004000000000610400000000110000000400000000000801000000000002202010000000c2000000000000000000000400000000008600000400000101000000000000400200000000080000000200000000000c000000000001000001a00000000000000800000000000000000000000000080000000004001000000000000000000000800000000000000000000120040014040010000000000000008000400000000000000043000000800008000000000000000008000000000000000000400000008000400400000000000001000010000000200000000000000200000242000000a2000800000010800000000008000000000000000000001000800100208000002000000010000000000000000000000201000000000000000000801100400000008000400000000000040000100000000000000400000008000080000800000000008000000100200000000000000000040000400000080000000000020104000000010000010402000000002000000080800000040082004000100800000000000000008000000000000200000300000008000000000000010008120000000001000010000800004000000002000000000000000200000000002000008100840000000000000000000000000001000000000000000020000000000000000100008000000000000000000000200002000400010000000000080040000000000028020008008000000000400080000000080000008000000800800000000200000000000000000000040000000200000000420000000000000000000000000000000000000040000000000000000000040000080000400000800000022000000200020000020000008080002000000c1020000000000000000000000000000004800000000400020000000001000004400200200000000000800000000000000000000000000000000000000020000040000000000400000001000001100400000000200000000000000400000000000000000040040000000000000000040000000000000000000002000000008000802000040000000000800000010000000000000000000000000004000000010000010000000000002000000000000000c200000000000008000000000080000000000000000400000000000000000000000880000000000000080000000080000000010000000020000100000000280000000000000000000000080000000000000000040008080002000800200210010000000140000000800002001000000008000000008000010000200000000000000000000000000000000000000200000000000000000000000000000000840000000000000404000001000000000000000200000010000000004000000000000000000000800000040000000000000000000000000000000000010040000010000800000000a00000000000000000100001000000000000000000000040010210800000000000010400000000000408000000000001000000000000004000000020000000008810000000010020000100000408000000000020002000000000000010000005140000000002020080000400000000000000000002000000000080002000000000020008001000000041800200000000000000400000012004000600000000000000000800000000000000000000000020000000000000000000000001000000000000000000000010000000000000000000004004000400000000000000000000000000004020000000000000001000000200000000801000004000000800000000000020000020000000000000000002000000000000000000440000000000001100000000400200000000000200040001008000000000000000200000000014000000001000003040000000000000000000000040000000000000000000000040104000000008008000000008000000000000000000000000000000000002000000000100000000004008000000000010002000000003600000000000000000000000000000000004000400000000208000410200000000002000804000000800100000000000200000000000000800000000000100004000000000000000000000000000000000000a40000000000000001000000000002000000000040000000000000000000000000000400000000000000000000000000000000002000000000000100000004080000000000000000000004000000080000400000000040000000000000200000000000000001800020000000000000000010000000000000800040000000000068000000100101000001000000004000000008000000000401040001000080020000040000400000400000000200002400000000000100000000400000000000000000000080000000000000200080000000000200000202000000000000400000000000000000004000000000001000000020800000100000000000000400000000000020000000000002100000000000000200000000000200400000000000000000000000000080000001000000a0000008000004000000000000000000000008000000000000000080000000014080000000000010000000000102000080000000000200000000000020000000004000000000000000000000000000000000000000000000000000040000000000000080000000000000400000008040000000000000000000800000000000000001000000010000000001001000000010020020000000400000080000000200000000002000800000001000001000000000000000000000000000000000000000000000000000041000000000008000000000010000000000080000000000000000000000000000000000000200000000000000000018000002800200004800000000000000200000000000080000000000101000002000000000000004000400000080400000000000000000000400000001000000000000000000000000000000080001000080420040220080000000000808020000020100000001000000080040040000000000000000081000000000000800000000000000000000000200000400000000000000000008800000000000040000000000000500100000010000000002000000000000000000000008000000000000040000000000804000000000000010208000000000000000000000400000400000c08000000080000000000000000000000080000000000000000040000000000000000000002040000000010000000000000000000000100000200000402000011000000008000000000000800000000000008010000000000000000000000000000000100020000000000000000000208000c0100000000800000000000000008000000000280828000000000006000000080000040040000000000000000010088000000000000800000000080000000000000000001000000000000000200000200000000400000000010000000000000000000000002000000002000000080080000000000000000000090000000000000000200000000000000002000000000000000400000000000000400008000000000000000000400000000000000000000000080000000000003002000100000000000000008000000000000000009041000000000000100000008000028020000000000000000000008000000000000080000000400000000000100000000000000002000000000200000000001000011001080000000000000000000000000000000000000001000000000000000008000800000180000000002062000040000000000000000100009000000000000000000000000000000000000000000000040040000000000000000000000000040000800000000000000000040020000000000040020000000800000000000000000000000000000000800000000000000000000000000000000000800000000000000800800020000000000000000804020000401000000000000000000000000000040000000000000000100000000000000048000208000000008001000000000000002000000000000000000102000000000000020004000000000000010000000000002000200200000000800000000000000004000000000001000000000010000800410000080000000000000000000800000000000000000000000000000000000000000000000000210000000002000004000000040000000000000044000000000020400000100000002000000000000000000000000000004000000020000000100000000000000000000000000004400002120040080000000004000000000000000040000000000000020000000000000000800000000000000000000002000000000420804000020080400000000400000000880081000000000000a0000000000200080000000000000000000000000000000000000000000000000000000000000400000000002002002000201c0000000000000210800001000000104000000000000100000000800001000000000000000000000000000010004008040000000000400208800000000009000000004000020100000000000020000101000000420000000000002000000600000000000000000800000020000000000000000000000000000120000000004000000024000004000000000000400000002200010000000000000000000000000000020000000008000000000400000000000000000000008000000000000000000000000084000001000000000000202000020000090000000020020000000000060000000002004110000000040022000040000000004000004000000000000000100000800000801400000000000000020000020002000000000800008800000000001120000204000000040000000400008000000000000020020000000000000000200800000001000000000000000000200800000002008200200000000000040000000000800000000000000000000000000000000000008000000001000100000400000000000000001000000000200000000004000000000080010000000002002000000000200200020080000000000000400000001000000000000000000000400400000000000000100200000000004000000000040000000400000000000100000000000000000000060000000000000000400028000800000000080000800000200000000100000000000000001000000000000004200000000000100080000000080000000000000000000000240000104400000000000000000000200000020000000000000400000020000000400000880000000000010030000800000000000000000000080000000000000000000000800000240000000080000000200000000140000000000100100000020000020000000000040000000042000000000000000000400000000000000102000000000020000000000000080000001000010000000000000000014020002000040000000000040000000000040000000000000000000000020000000080000240000000008000000000004102000000000000000000000000082000000000000004040000000000210000800000002000000040010000000010000100010000000000800000000001880100004000000000000000000000000000000000000000000020000080040008000000004000080000040000000000000000000000010000000000000140040080000008000010000000000003000000000008000000000400000008000000000000000000600000000400000210020000480000000120080020000000080012002300000000000000c0000000000018000800004000000000008000000010401200008000000000000000020010000100000400000000080200000000000000000000000000000000008130000000000000000000180408400000000400000000000080000400000000008000000000000000000000022080000000000000000020000100000000000100000000000000000088000000800010400000002001000800000000020000000000000000000001000000008000000040000000000008000000000000002000000000050000000000000000400c008000000000000000004000100000000010000080008800000000000000000000080803000008000000000000000000840004000100800000000080100044000008000000200000100000000000000000000000000008000002004000000000000000000080004200000000200000002000046000020000000411000000000002000000000000800010008000000000800000100000008000000000000000000000000000200000000000000000000100008010020000000000080000000000008000010001000000000000200000000000000000004200000010000000000000000000000000000000010000000000400000000000000000000004000000000040000000000002024000000010040000000000020000002000000000000000000000403000000000000000000000200000000000000000000000020004000000000000200000000000000002000000000000000000000004000000000000000000100000080000000001000000000000000000000000404000000000008000000004000000000000001000000010008000100000000000000000000000000000000000000090010000000000040000000000000800000000001000000010000000010000080000000008100200000000000180000002000000200000000400200000000000020000000000000000000500000000000001000001080000000000000400000000000000000000000000000800000000004200000000000000000000000000000000400000020040000000000000020000000000000000000000080000000000000000000000000020000000020000102000000000000440000000000000100020000000020040000000000000000000400002080000000100200000000000001010000000000800000060080000000000004000000000000040000000200008000000000800000000000204000002000000000000000020084000008100000001000040000000004000000000000000000000200000200000090000000000080200000000000040000000000004000000012000040000000018200000000000000000000000000000000000000c00000011000100000400400000000004000000000000008000000000000010000801000000000002800040080000400000000000000002000000000000000000004000000000080000000000000020000000000009000000000001000002000000000000000000000008000400000000240000000000000000100020000000000004800004000000000100000000010000080020000040000008000200a0000000400000000000000000000800008080001000000040000000840000000000000102000400000020000000020000100000000001000808000000400000000010800000000100020000000000060002000000000a20000002000000000000002200000000000000000000400000000000000000001001000400000005000010040000800000000000000000010000000000000048200000000000000814080000000100000000000000000008080000000000000004000000000000400000000000000100000000000000000000000000000000010400000000000000002000004090000000000000000001000000000010000000001400000012000000000000000000000408000000080000008080000000000000009000020000000224000000000004800000040000000400000000200000000000000000000080000000000000000000000020020000000000001000000800000000000100010000000000000000000000040000000000000000000040022000000000000400808000008000080000000004021000000000000001a0000004006404400000400440080000000001000004000000200000000a0080000000420008000004000200000010002000000840000000010000040000000000000100008010000020000000800000002000100200100000000000002000000000000400000000080400000011400001008000004020000400001800040000000004000000000000040000000108020000400000000800000000100100200600001000000000000000000400000000040000000000000000000000000000020000000000000000400000000000400008020000000000002004000000000600000000080000002080000020000000000000000000000000000000000040000000004000200000000880000000000000004000000000000000000000001008400000002000400000000000000080000000000000000008010008000000000420000000000000000200000000000000080008000001000000000000000000000020020008000000000080004000000000000000000200000000018028200000000000000000000000000004000000000020000000000000000000400200100800000002000000008002000a0001100000000000000002000000000040010000000000000000000001000000000000000000001000800100020004000000000080a040000000100100800000000000800000000000000010000000000001000042000020004000000000000a40080000000000000000000000001000004040000000000000000000000000000200000000200000000000010000000000010800001000000000000000000000000000100000000001000000008000000000400000000000000000000200104000000010000000000000000000100000000000001000000800000000000000000000010200010400000080080000000000008000000000000000000100092400000000000a00000000000000110000020200000008400000000000000010000004000000000000008000000000100000000100000000000000000000000010100020001000104800010000000000000002000000100400000000000000000804000000480000000040090001044000000024000000000000000000000000000000000000200000000000000020000010000210000000000000008000000000001000004004000000000000000007000000014000020400000000000000000801402000800000010008000000000001040400000000000800000000000000000000000040000000000000000800000000000040000000000040000000000200000000000000000000000014408000080000002000000400000000000000020004000000004020000000000000400000040000008000000000002000000000000000000000000000000000000000000000000080000000000000010000400000000200400000000000000000000000000000002000200020000080200400000000010000000000200100008000000001000800080000014000102001000a00000400100000000000000000000800400000000000c0801101000000000000400020000000080000000000040000001005000004801000200000000000200000100000000420000000000000100020000200000000000000022000000022008000001000000060000008000000000000000400000010000800000000040000000000008000000000000000000000000000000801000040000010000000000000000000000400004000000000001000000000000020000800000002000000000000000208000000000000000040000010000000000000090000000000001000000000000000100000000000000000000010010000000200800000000000000200000000000000002000000000000000040080000000000000000000000000000000000000910000008000006000000000000000002000000120000000030000080000000400000000000000004000001000100000000000000010000000000221240100010000008800800008000100100000000002000000000000000000000020040020000000000000000500000000000000000000010000000000000000100000000201000000008000001004000000018000000809010001400000000000000004000001000004000010000001000040000084000000000080800000000000001000220000001008800042000000004000000000000400000280040001020000001840204000000000c00010000000000002000000000000000200004000004008000000000000000000000008004200004000000000140000004000000400020000000080000000004000008000041000004020000000000000000001002000002000000400400200000000828000000010020000000040000000000000000000081000100001000000000400000000000080000000000000010000000000000000000040000000000002404000008000002000010000200000000000000008000000410800000000000000000001100000040000004400001000000800000200400800000000821000000000100200000000001028000000000004000400401000000010000000000000040000300000008000000000000800000000000000000004000400000002000000000000000000200000002000000000000000000000000000000000008000000008800000001000000000100000000008000000000004000000900000000000000000000000000040000000000000000000000000000480000008000000200200000000040000000000000000000000000000002090000a000000000000020000000000200000008000010004000400000000000200400000010004004000000000000400000000042000004000000008000000000001000000000000000000000000000010000000000000000000004000000000008000000000000002004000000000000000040008000000000000000000000000000004009000000010000005000000004000800000800000000000800004000000004500000002000000000000000200000000000000000000020000000000000000000000020000000000000000008080000000008000000000000000100000000000000000000000000000000000080820200010000000000000000800000000100000000000400100000000000002000000000000000000000100000014000002000013280000000100000200000000000044000010000000020080000000000000000200000004010003008800000000080000008200102000000000100000204100000400000000000001000000000000000000000000000000000800082000000000100000010000000000000004800000000000000080000000040100000000000000040000000000000000400000000000080000000000000120000000000000000000080000000000000000000000200000000000000000000000000004000040000000000000142000040000020000000000400000000000000000000000200000000020000000000000080000000000010000800000400000000000000000000000000002000400000000002000000000000000000000100000000008004804000000000000000000000000000000028000000004000400004000000004080200800000100000000000000010000000200000000000000000000000000010000000100000000000000010000200000000000400000000000010000000000000010002000002000000800000000104000100000000001000000000000000001000001000000004020100000000800000001000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000200000000000100000000100000000000000000000000000000000000000000000000000000000000000000400000040120008200020000000000000000008000000000000000020100000000000000000000000000000004000000008000000000000000000000000000000000000020000000000000080000004000001000000000010000000000000100000000002800010080000100000000000001220000000000000000010010040000000000004400000080000000000000080000000000800000000000020040000000010002000002000000000000000000000000000000000000000100000000001000000000080000000000000000000000000000000400000000000000000000000400000800000000000000000000400000000002000000000200000000000000004000000400802000400000000200000000000000000080020000000000000000400002000000004000000000000000000000000200000100000008010000000000100008102000000000000000000000040010000000000000008000000000000000010000000000000400000000000000200000008000000000000000004000000000100000000000000004001002000000000400000004000000000000000000800000000040100000800000000012002000000084008400000000201000040100000000000000000000000000040000002000000020000000000008000400000000000000040000000000008210020000400000000000104000000020000020000004000000000000000000000000000008000800000200200000000000000000000000000000010000000004008000082000000000000011000000800000000000000000000030200088000000000000008000000040000002000000000010000000000000000000100000010000020000000000000000000000000100000000000200000020002020000000012001000a0c0000000000000000080000080000000000001000000000000002000200000400880000000000000000000000000000004000000000000800000000000400000000000000000000000000000000088000000001000000006000000000000000000800000000010001000000000008004000000000010000000000000040000000000008000000000000024000000000024008000000040000000000000040000000100000000000000000008000000000000000000000200000024000000048400000000803000000000080001000000400000000000000000800000000020100000010000000800000000000000000000000000000000000010000040000008000000000020020000080002004110000002004000000000090000000000000000000120000000000000020400001000000020004004000020020000800008004000000000000000000100000400002000000000080000000000000004000000880000000000000000020080000000000008000001000000200000000000000000204002000000000000000140000000000000000000840000500800000002000000060000000040000020000000020000000100008800040000000000000100010000000000000000000000010000080000100402000200000000040050020000400000001800000000008000000000080000000000800000080000000000000200000008080001010000000001000001000040020000020000000000010000008000000008000000000200020000000000006000000000000048000000000400022000000000004000000400000000040010000000000000000000000002000000000000000000200000004200000800000000010100000001000000000000400210000000000000000000000000000000040000000800000800040000000000000000080c000000000000000041010000000000000000000000000000100002000000c00000000100000000000000000000080000000000000000000010000400000000000000000000020000000000000400000010100000001000000000000020010000000000200004000000000000800000080000000180220000020000020002000010000000500000040000000000040000000000c02004000040000000000420000081000c0000000120000021000004000000000000001400000000000000000000000000000000010020000001000800000000200000000000000800000820400100200008000000480000200000008000000001000000008000080000000200088000040000023000200110000020000800000000008000000000300000000000000000004000000004000002000000000000004000000000000000000000000401000000000004000000000000000240000102000400100001000002000000000004004000000100000000000000100000000000000080400000000000000000000082000004008008000000000000100010000000000000020000002000000000000402280000040000180000000002000000000000000000000200050000020000400044004000000000800000000000000000000000008020000000008000082000000000010000000105000000800000000080000100100000000018000000000000000100000010000000000200821001000000000000000001080000000000000000001000100000000010004008000081440000040002008000000000000000080080000800000000200000800001440008800000000000000400081080000014600000000000041100010208010220000000800000000020102010010000100000000000000000000001000000002024000002000000000000000000800000d00800000002000000000000002000401040000008000004100001000000800000000108000000080200000000300000008000000010000000080000000000c00010000140840004000000100000020000020000000000000008000000400000000022040000000000090000000000010000000000000000000000000000000000001000200000000000000004000000000001000000000000000000000000000000000400000001000000200000000401000000000008000050000000002000000000000100000100000010010001442000000000090200000010000000200040000000000000000000040000000002040010000000004080280080000040000000000000100000000000000000000400000040040000004800200080000000000080000401000000000100010080000000000000000002000000010014000800000000000010000000000000000000000000000090800000000000020cc000000000800000800040002000000000000400040000010000000120000000100020000080000000100000000000002000000008000000000000820080000000004000600000000000040000000000001000000000000000200000000200000000000000000000002000800000000200000000000000000000000000004000100000000000020000040008000012000000001000000800004000000000000000000000000000000000000000000000000c0040400000000000100040000000420000040000000040000000000000000000000000042000200000000000000010100000400000800000000000200000008400000000000008000000000000100008000040000010000000000000800024002000a0820000000000008000000040000020000010008004000020440000800000000014000000000000000100000000008004000000000020021000000004000000000808000000002000000000020002000080000000000000000000001000000000500000000040000002000000000604000000001000000088000004000000000001000000000100200000400100000000000000000000400000000000000008000000000000000000000000000200000800000000004002000000040000800000000100000000000000000000400000800000000000000000000060020000004000000000000800000000000010000000000000004000020000000000000000000000000000000004880000000000000000000000000000000000000000000080010000400000000000000000000000000000100100000100000008000018004000080000020008000000024040000000000000000000000020000000400200800000200000120040008000000000000000000000010000422000000000000000000000000400000100000000000000000000400000800040000000000000000000008000000000000000080000000000000000020080000000000a0000000000000008000000000000000000000004000000020000000002000000040000020008080000000080100000000000008100000001100004000000000000000800000081400400000100000000000020000000000002000000004000000204000000000000000001000000100040000000000400000000010000000800000880040000000000000000000800000020000100000000000000000000000001000000000050000000000100100000000000000000000008040100200000000000002000000200000000000000002000000100040000000000000000000800000010000000200000000000001000000020400800000000080200000000010000000000000000000000000000001000000080040000008000000000000000000000000010000000000000000008000000001000000000100000000000000080000000200000000001040000000002000100000000008000000020001001000000100000000000018000000000000001020000000400000000000000000011800000004100000000000000000000000000010000000000000400000004000000010000000000000000000000000010000000000000a400000000000000020000000400000520000004048000000000000004000000004030050800000000002000000400000000008000040000000014000002000000000000008000000000021000000000010000000000008000000000040200000000000000000000002000000000800800010800000042004010040000800000000000000000800000000000000005000000020000000400000080002100080010000000000400000400000400000000000000201000000000000000000040400000000000000010000010000000800000000000000010000000080000000400008000000000000000000004000000008200000008003c0000000010000020000000200000400000000000000040010020200080000000000000000000000000000000000000000000008008220910000000060000010000004000000801000080010000000000000000000000000000400000000000000000000002000001c0000000000000000088000000000000000000002000000020000000000008000400000001004000040000000018004000800002000000000008000000000022000000080000000000000000000000000000000000000040000000000000240200000004000002000000000000000800200000100002200000000040000020000000000000000000800000000000000200000000000000000000000000000004700000004200000000000000400000002400000000000000200000000000000000000810480100004000088000000000000000000000000000100000080000001040000000000000100000000000020000000000000000000040001000000000100000000002020000000040002000000000000300100000400002000002008000000800000008000000000000020000000000200000000000000040000000082000020000000200000000000000000000000400010000084000000002100000000010000100000000000000000000000000000000000000000000000000000002002000206000000800000000000100208080000400401100002000000200000000000000000000000000000000000000000000000000000008020001000000000000000000a4000000000000200000000000000000000000000000800000000000200040000800004002020000004000000000800800002000000000000000000000000041000000000000100000022004020000000008000200000000000000000008100100000001002000080000000004000000040001000000000000000001000000000001000000000000000000200800800000200000200000000003000000000000000400000000000000000000000000000104000000000000400090010000180000810000008000000001400000000020000000000000043000000000002900000000100028000500000000000000000800000000000000010000000000040000000000000000000000000000000000000000000000000000000000000000000000001000401000000000000000000000000000002000000000000001001000000080020000004001000010000000000800200000000000000000000000000000000000000000000000000000000000004040000080000000105000a0000000080000000000000000000000008000000000800000800000080000000000000000000000002000004200000000100020000000000000000000800000010004200000100000000020044080000000000000200000000000040008000000000004010100000000000080000000000000000000000008000000400600002080000080000008004000000001020000000000080000000000000080000000020040010000014400000041000400001000800000000400000000000000100000400002204001000000008000000000001200008000000000020000000000000080010000040000000000000000040000000000000200204000000000080040000000000000000000040000001000000040000400000000000000000100000000000000000020000000000000000080000000000000000044000000000080101000000000000100002020000000002010000000000000000000001000100010000000040000000004000000000000000002040240000000400000080000000000000800000000100004000020020010000104000020000000000000000000000040000000000000000000000020240100080080000000000000000000000000000000000000000010000000000000001000040020000000008040000000000400000000000000000200000000000801000008000080000000000000020000024080000000100000000000000404004000004080000012000000080002290000000040000002000000000000008040010000100008001

theorem shared_reference (base : List ℕ) (ws : List ℕ) :
    referenceRun base ws = R87RankSplit.ref ceiling base ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [referenceRun, R87RankSplit.ref, ih]

def onlyRow (s : Saved) (k : ℕ) : Saved :=
  (List.range 7).map (fun j => if j=k then rankPair (row (unpack s) k) else (0,0))

private theorem onlyAt (s : Saved) (k j : ℕ) (hj : j≤6) :
    row (unpack (onlyRow s k)) j = if j=k then row (unpack s) k else empty := by
  simp only [onlyRow,row,unpack,List.getElem?_map,List.getElem?_range (show j<7 by omega),
    Option.map_some,Option.getD_some]
  by_cases eq : j=k
  · simp only [if_pos eq]
    cases (unpack s)[k]?.getD empty <;> rfl
  · simp [eq,empty]

private theorem trimOutside (x n q : ℕ) (upper : n ≤ q) :
    (FourthWindow.trim x n).testBit q = false := by
  unfold FourthWindow.trim
  split
  · rename_i zeroRight
    have exactIndex : n+(q-n)=q := by omega
    have bits := congrArg (fun v : ℕ => v.testBit (q-n)) zeroRight
    simpa [Nat.testBit_shiftRight,exactIndex,show q-n+n=q by omega] using bits
  · simp [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,show ¬ q<n by omega]

private theorem clipExactWindow (win : Window) (lo hi q : ℕ) :
    (expanded (clip win lo hi)).testBit q =
      (R87SeedMask.seedBits (expanded win) lo hi).testBit q := by
  rw [R87SeedMask.seedBits_at]
  by_cases within : lo ≤ q ∧ q < hi
  · simp only [decide_eq_true within,Bool.true_and]
    exact clip_bit win within.1 within.2
  · simp only [decide_eq_false within,Bool.false_and]
    by_cases reached : max lo win.offset ≤ q
    · have high : hi ≤ q := by omega
      have outside : hi-max lo win.offset ≤ q-max lo win.offset := by omega
      simp only [clip,expanded,Nat.testBit_shiftLeft,decide_eq_true reached,Bool.true_and]
      exact trimOutside _ _ _ outside
    · simp [clip,expanded,Nat.testBit_shiftLeft,reached]

private def cutInterval (a b : ℕ) (s : Saved) : Saved :=
  (List.range 7).map (fun j => if j=2 then rankPair (clip (row (unpack s) 2) a b) else (0,0))

private theorem rankInterval (a b : ℕ) (s : Saved) (j : ℕ) (hj : j ≤ 6) :
    row (unpack (cutInterval a b s)) j = if j=2 then clip (row (unpack s) 2) a b else empty := by
  simp only [cutInterval,row,unpack,List.getElem?_map,List.getElem?_range (show j < 7 by omega),
    Option.map_some,Option.getD_some]
  by_cases eq : j=2
  · subst j
    simp only [if_pos rfl]
    exact unpack_pair _
  · simp [eq,empty]

private theorem selectInterval (s : Saved) (ref : List ℕ) (a b : ℕ) (lo hi : List ℕ)
    (known : ∀ q, q ≤ ceiling → a ≤ q → q < b →
      (expanded (row (unpack s) 2)).testBit q = (lookup ref 2).testBit q) :
    Exact (R87SeedPartition.intervalSeed a b ref 2) lo hi (cutInterval a b s) := by
  intro k hk q cap lower upper
  rw [rankInterval _ _ _ _ hk,R87SeedPartition.intervalSeedAt _ _ _ _ _ hk]
  by_cases eq : k=2
  · subst k
    rw [if_pos rfl,if_pos rfl,clipExactWindow]
    exact R87SeedMask.clipped_seed_exact _ _ _ _ _ (known q cap)
  · simp [eq,empty,expanded]
private def checkpointSaved (s : Saved) (a b : ℕ) : Saved :=
  (List.range 7).map (fun j => if a ≤ j ∧ j < b then rankPair (row (unpack s) j) else (0,0))

private theorem checkpointSavedAt (s : Saved) (a b j : ℕ) (within : j ≤ 6) :
    row (unpack (checkpointSaved s a b)) j =
      if a ≤ j ∧ j < b then row (unpack s) j else empty := by
  simp only [checkpointSaved,row,unpack,List.getElem?_map,List.getElem?_range (show j<7 by omega),
    Option.map_some,Option.getD_some]
  by_cases inRange : a ≤ j ∧ j < b
  · simp only [if_pos inRange]
    exact unpack_pair _
  · simp [inRange,empty]

private theorem selectCheckpoint (s : Saved) (ref : List ℕ) (a b : ℕ) (lo hi : List ℕ)
    (known : ∀ k, k ≤ 6 → a ≤ k → k < b → ∀ q, q ≤ ceiling →
      limit lo k ≤ q → q < limit hi k →
      (expanded (row (unpack s) k)).testBit q = (lookup ref k).testBit q) :
    Exact (OMACheckpointPartition.rankWindow ref a b) lo hi (checkpointSaved s a b) := by
  intro k hk q cap lower upper
  rw [checkpointSavedAt _ _ _ _ hk,OMACheckpointPartition.rankWindow_at _ _ _ _ hk]
  by_cases inRange : a ≤ k ∧ k < b
  · simp only [if_pos inRange]
    exact known k hk inRange.1 inRange.2 q cap lower upper
  · simp [inRange,empty,expanded]
private def omitLo0 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi0 : List ℕ := [16738384,16738445,16738455,0,0,0,0]

private theorem omitGood0 : Exact [1] omitLo0 omitHi0 seed := init _ _

private def omitGroup1 : List Step := [⟨10,[0,0,0,0,0,0,0],[16738275,16738394,16738455,0,0,0,0]⟩,⟨61,[0,0,0,0,0,0,0],[16737988,16738336,16738455,0,0,0,0]⟩,⟨119,[0,0,0,0,0,0,0],[16737564,16738107,16738455,0,0,0,0]⟩,⟨348,[0,0,0,0,0,0,0],[16736746,16737912,16738455,0,0,0,0]⟩,⟨543,[0,0,0,0,0,0,0],[16734342,16737289,16738455,0,0,0,0]⟩,⟨1166,[0,0,0,0,0,0,0],[16731660,16735508,16738455,0,0,0,0]⟩,⟨2947,[0,0,0,0,0,0,0],[16726798,16734607,16738455,0,0,0,0]⟩,⟨3848,[0,0,0,0,0,0,0],[16718872,16730646,16738455,0,0,0,0]⟩,⟨7809,[0,0,0,0,0,0,0],[16712436,16726681,16738455,0,0,0,0]⟩]
private def omitLo1 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi1 : List ℕ := [16712436,16726681,16738455,0,0,0,0]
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

private def omitGroup2 : List Step := [⟨11774,[0,0,0,0,0,0,0],[16703878,16724210,16738455,0,0,0,0]⟩,⟨14245,[0,0,0,0,0,0,0],[16685246,16718123,16738455,0,0,0,0]⟩,⟨20332,[0,0,0,0,0,0,0],[16655089,16705578,16738455,0,0,0,0]⟩,⟨32877,[0,0,0,0,0,0,0],[16630275,16687966,16738455,0,0,0,0]⟩,⟨50489,[0,0,0,0,0,0,0],[16596801,16680764,16738455,0,0,0,0]⟩,⟨57691,[0,0,0,0,0,0,0],[16548610,16654492,16738455,0,0,0,0]⟩,⟨83963,[0,0,0,0,0,0,0],[16514247,16632573,16738455,0,0,0,0]⟩,⟨105882,[0,0,0,0,0,0,0],[16457837,16620129,16738455,0,0,0,0]⟩,⟨118326,[0,0,0,0,0,0,0],[16378420,16576163,16738455,0,0,0,0]⟩,⟨162292,[0,0,0,0,0,0,0],[16279286,16540712,16738455,0,0,0,0]⟩,⟨197743,[0,0,0,0,0,0,0],[16108157,16477029,16738455,0,0,0,0]⟩,⟨261426,[0,0,0,0,0,0,0],[15935998,16369583,16738455,0,0,0,0]⟩]
private def omitLo2 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi2 : List ℕ := [15935998,16369583,16738455,0,0,0,0]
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

private def omitGroup3 : List Step := [⟨368872,[0,0,0,0,0,0,0],[15835908,16304870,16738455,0,0,0,0]⟩,⟨433585,[0,0,0,0,0,0,0],[15723328,16269493,16738455,0,0,0,0]⟩,⟨468962,[0,0,0,0,0,0,0],[15604131,16192290,16738455,0,0,0,0]⟩,⟨546165,[0,0,0,0,0,0,0],[15470932,16150296,16738455,0,0,0,0]⟩,⟨588159,[0,0,0,0,0,0,0],[14975155,16059091,16738455,0,0,0,0]⟩,⟨679364,[0,0,0,0,0,0,0],[14427436,15654519,16738455,0,0,0,0]⟩,⟨1083936,[0,0,0,0,0,0,0],[14043558,15511372,16738455,0,0,0,0]⟩,⟨1227083,[0,0,0,0,0,0,0],[13715220,15270641,16738455,0,0,0,0]⟩,⟨1467814,[0,0,0,0,0,0,0],[13129349,15183034,16738455,0,0,0,0]⟩,⟨1555421,[0,0,0,0,0,0,0],[12518580,14684770,16738455,0,0,0,0]⟩,⟨2053685,[0,0,0,0,0,0,0],[12040710,14572265,16738455,0,0,0,0]⟩,⟨2166190,[0,0,0,0,0,0,0],[11265601,14206900,16738455,0,0,0,0]⟩]
private def omitLo3 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi3 : List ℕ := [11265601,14206900,16738455,0,0,0,0]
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

private def omitGroup4 : List Step := [⟨2531555,[0,0,0,0,0,0,0],[10556338,13797156,16738455,0,0,0,0]⟩,⟨2941299,[0,0,0,0,0,0,0],[9765366,13497637,16738455,0,0,0,0]⟩,⟨3240818,[0,0,0,0,0,0,0],[8728577,13006184,16738455,0,0,0,0]⟩,⟨3732271,[0,0,0,0,0,0,0],[7988835,12460848,16738455,0,0,0,0]⟩,⟨4277607,[0,0,0,0,0,0,0],[6721178,12266442,16738455,0,0,0,0]⟩,⟨4472013,[0,0,0,0,0,0,0],[5411991,11193191,16738455,0,0,0,0]⟩,⟨5545264,[0,0,0,0,0,0,0],[4681678,10957255,16738455,0,0,0,0]⟩,⟨5781200,[0,0,0,0,0,0,0],[3928548,10462878,16738455,0,0,0,0]⟩,⟨6275577,[0,0,0,0,0,0,0],[1945294,10204125,16738455,0,0,0,0]⟩,⟨6534330,[0,0,0,0,0,0,0],[0,8479624,16738455,0,0,0,0]⟩,⟨8258831,[0,0,0,0,0,0,0],[0,6434399,16738455,0,0,0,0]⟩,⟨10304056,[0,0,0,0,0,0,0],[0,5674964,16738455,0,0,0,0]⟩]
private def omitLo4 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi4 : List ℕ := [0,5674964,16738455,0,0,0,0]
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

private def omitGroup5 : List Step := [⟨11063491,[0,0,0,0,0,0,0],[0,5279878,16738455,0,0,0,0]⟩,⟨11458577,[0,0,0,0,0,0,0],[0,4458057,16738455,0,0,0,0]⟩,⟨12280398,[0,0,0,0,0,0,0],[0,3143419,16738455,0,0,0,0]⟩,⟨13595036,[0,0,0,0,0,0,0],[0,2682611,16738455,0,0,0,0]⟩,⟨14055844,[0,0,0,0,0,0,0],[0,200430,16738455,0,0,0,0]⟩,⟨16538025,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨18176960,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨19934794,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨21817143,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨22473252,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨24530581,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨25978498,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩]
private def omitLo5 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi5 : List ℕ := [0,0,16738455,0,0,0,0]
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

private def omitGroup6 : List Step := [⟨26726033,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨30708545,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨37011975,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨38978966,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨39991354,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨42075163,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨50015053,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨53741324,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨60409697,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨61814515,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨64697512,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩,⟨69209634,[0,0,0,0,0,0,0],[0,0,16738455,0,0,0,0]⟩]
private def omitLo6 : List ℕ := [0,0,0,0,0,0,0]
private def omitHi6 : List ℕ := [0,0,16738455,0,0,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def omitState6 : Saved := eval% run omitState5 omitGroup6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitEdge6 : run omitState5 omitGroup6 = omitState6 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem omitGood6 : Exact (referenceRun [1] [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) omitLo6 omitHi6 omitState6 := by
  have fit : fits omitLo5 omitHi5 omitGroup6=true := by decide +kernel
  have checked := run_exact omitGroup6 [1] [25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] omitLo5 omitHi5 omitState5 fit omitGood5
  rw [omitEdge6] at checked
  exact checked
private def insertLo0 : List ℕ := [0,0,0,0,0,0,0]
private def insertHi0 : List ℕ := [133383678,223040606,309010343,389664004,465252032,0,0]

private def selectedState : Saved := cutInterval 0 16738455 omitState6
private def selectedRef : List ℕ :=
  R87SeedPartition.intervalSeed 0 16738455 (referenceRun [1] lowWeights) 2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood0 : Exact selectedRef insertLo0 insertHi0 selectedState := by
  apply selectInterval
  intro q cap lower upper
  have pinLo : limit omitLo6 2 = 0 := by decide
  have pinHi : limit omitHi6 2 = 16738455 := by decide
  exact omitGood6 2 (by decide) q cap (by simpa only [pinLo] using lower)
      (by simpa only [pinHi] using upper)

private def insertGroup1 : List Step := [⟨75588028,[0,0,0,0,0,0,0],[113563185,208971706,298628634,384598371,465252032,0,0]⟩,⟨80653661,[0,0,0,0,0,0,0],[90714359,194216846,289625367,379282295,465252032,0,0]⟩,⟨85969737,[0,0,0,0,0,0,0],[68946756,176684096,280186583,375595104,465252032,0,0]⟩,⟨89656928,[0,0,0,0,0,0,0],[42008130,158603684,266341024,369843511,465252032,0,0]⟩,⟨95408521,[0,0,0,0,0,0,0],[8993048,137416651,254012205,361749545,465252032,0,0]⟩,⟨103502487,[0,0,0,0,0,0,0],[0,112495535,240919138,357514692,465252032,0,0]⟩,⟨107737340,[0,0,0,0,0,0,0],[0,89339658,220232875,348656478,465252032,0,0]⟩,⟨116595554,[0,0,0,0,0,0,0],[0,0,205935212,336828429,465252032,0,0]⟩,⟨128423603,[0,0,0,0,0,0,0],[0,0,0,334358815,465252032,0,0]⟩,⟨130893217,[0,0,0,0,0,0,0],[0,0,0,0,465252032,0,0]⟩]
private def insertLo1 : List ℕ := [0,0,0,0,0,0,0]
private def insertHi1 : List ℕ := [0,0,0,0,465252032,0,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def insertState1 : Saved := eval% run selectedState insertGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertEdge1 : run selectedState insertGroup1 = insertState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem insertGood1 : Exact (referenceRun selectedRef [130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) insertLo1 insertHi1 insertState1 := by
  have fit : fits insertLo0 insertHi0 insertGroup1=true := by decide +kernel
  have checked := run_exact insertGroup1 selectedRef [] insertLo0 insertHi0 selectedState fit insertGood0
  rw [insertEdge1] at checked
  exact checked
private def finishLo0 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def finishHi0 : List ℕ := [0,0,150022641,310496266,465252032,611719220,755499008]

private def checkpointState : Saved := checkpointSaved insertState1 4 5
private def checkpointRef : List ℕ :=
  OMACheckpointPartition.rankWindow (referenceRun selectedRef [130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028]) 4 5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood0 : Exact checkpointRef finishLo0 finishHi0 checkpointState := by
  apply selectCheckpoint
  intro k hk ka kb q cap lower upper
  have sameLo : limit insertLo1 k = limit finishLo0 k := by
    have cases : k = 4 := by omega
    rcases cases with rfl <;> decide
  have sameHi : limit insertHi1 k = limit finishHi0 k := by
    have cases : k = 4 := by omega
    rcases cases with rfl <;> decide
  exact insertGood1 k hk q cap (by simpa only [sameLo] using lower) (by simpa only [sameHi] using upper)

private def finishGroup1 : List Step := [⟨143779788,[0,0,0,0,0,24835158,754974720],[0,0,124456749,293802429,454276054,609031820,755499008]⟩,⟨146467188,[0,0,0,0,0,24835158,754974720],[0,0,89182667,270923937,440269617,600743242,755499008]⟩,⟨154755766,[0,0,0,0,0,24835158,754974720],[0,0,55750202,243938433,425679703,595025383,755499008]⟩]
private def finishLo1 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def finishHi1 : List ℕ := [0,0,55750202,243938433,425679703,595025383,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState1 : Saved := eval% run checkpointState finishGroup1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishEdge1 : run checkpointState finishGroup1 = finishState1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood1 : Exact (referenceRun checkpointRef [154755766,146467188,143779788]) finishLo1 finishHi1 finishState1 := by
  have fit : fits finishLo0 finishHi0 finishGroup1=true := by decide +kernel
  have checked := run_exact finishGroup1 checkpointRef [] finishLo0 finishHi0 checkpointState fit finishGood0
  rw [finishEdge1] at checked
  exact checked

private def finishGroup2 : List Step := [⟨160473625,[0,0,0,0,0,24835158,754974720],[0,0,24748543,216223827,404412058,586153328,755499008]⟩,⟨169345680,[0,0,0,0,0,24835158,754974720],[0,0,0,194094223,385569507,573757738,755499008]⟩,⟨181741270,[0,0,0,0,0,24835158,754974720],[0,0,0,177657110,375835493,567310777,755499008]⟩,⟨188188231,[0,0,0,0,0,24835158,754974720],[0,0,0,146498789,365845341,564023724,755499008]⟩,⟨191475284,[0,0,0,0,0,24835158,754974720],[0,0,0,103602679,337974073,557320625,755499008]⟩,⟨198178383,[0,0,0,0,0,24835158,754974720],[0,0,0,59614193,301781062,536152456,755499008]⟩]
private def finishLo2 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def finishHi2 : List ℕ := [0,0,0,59614193,301781062,536152456,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R0 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C0 : rankPair (rankAfter finishState1 finishGroup2.reverse 0) = finishState2R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R1 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C1 : rankPair (rankAfter finishState1 finishGroup2.reverse 1) = finishState2R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R2 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C2 : rankPair (rankAfter finishState1 finishGroup2.reverse 2) = finishState2R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R3 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C3 : rankPair (rankAfter finishState1 finishGroup2.reverse 3) = finishState2R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R4 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C4 : rankPair (rankAfter finishState1 finishGroup2.reverse 4) = finishState2R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R5 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C5 : rankPair (rankAfter finishState1 finishGroup2.reverse 5) = finishState2R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState2R6 : ℕ × ℕ := eval% rankPair (rankAfter finishState1 finishGroup2.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState2C6 : rankPair (rankAfter finishState1 finishGroup2.reverse 6) = finishState2R6 := by decide +kernel
private def finishState2 : Saved := [finishState2R0,finishState2R1,finishState2R2,finishState2R3,finishState2R4,finishState2R5,finishState2R6]
private theorem finishEdge2 (k : ℕ) (h : k ≤ 6) :
  row (unpack finishState2) k = row (unpack (run finishState1 finishGroup2)) k := by
  have point : row (unpack finishState2) k = rankAfter finishState1 finishGroup2.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨finishState2R0.1,finishState2R0.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C0.symm).trans (unpack_pair _)
    · change (⟨finishState2R1.1,finishState2R1.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C1.symm).trans (unpack_pair _)
    · change (⟨finishState2R2.1,finishState2R2.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C2.symm).trans (unpack_pair _)
    · change (⟨finishState2R3.1,finishState2R3.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C3.symm).trans (unpack_pair _)
    · change (⟨finishState2R4.1,finishState2R4.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C4.symm).trans (unpack_pair _)
    · change (⟨finishState2R5.1,finishState2R5.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C5.symm).trans (unpack_pair _)
    · change (⟨finishState2R6.1,finishState2R6.2⟩ : Window) = rankAfter finishState1 finishGroup2.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState2C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match finishState1 finishGroup2 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood2 : Exact (referenceRun checkpointRef [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788]) finishLo2 finishHi2 finishState2 := by
  have fit : fits finishLo1 finishHi1 finishGroup2=true := by decide +kernel
  have checked := run_exact finishGroup2 checkpointRef [154755766,146467188,143779788] finishLo1 finishHi1 finishState1 fit finishGood1
  exact transfer_rows (finishEdge2) checked

private def finishGroup3 : List Step := [⟨219346552,[0,0,0,0,0,24835158,754974720],[0,0,0,20621170,278960745,521127614,755499008]⟩,⟨234371394,[0,0,0,0,0,24835158,754974720],[0,0,0,0,254992564,513332139,755499008]⟩,⟨242166869,[0,0,0,0,0,24835158,754974720],[0,0,0,0,230436291,497159433,755499008]⟩,⟨258339575,[0,0,0,0,0,24835158,754974720],[0,0,0,0,209096847,488775866,755499008]⟩,⟨266723142,[0,0,0,0,0,24835158,754974720],[0,0,0,0,168819087,475819989,755499008]⟩,⟨279679019,[0,0,0,0,0,24835158,754974720],[0,0,0,0,136755965,448498106,755499008]⟩]
private def finishLo3 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def finishHi3 : List ℕ := [0,0,0,0,136755965,448498106,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState3R0 : ℕ × ℕ := eval% rankPair (rankAfter finishState2 finishGroup3.reverse 0)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState3C0 : rankPair (rankAfter finishState2 finishGroup3.reverse 0) = finishState3R0 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState3R1 : ℕ × ℕ := eval% rankPair (rankAfter finishState2 finishGroup3.reverse 1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState3C1 : rankPair (rankAfter finishState2 finishGroup3.reverse 1) = finishState3R1 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState3R2 : ℕ × ℕ := eval% rankPair (rankAfter finishState2 finishGroup3.reverse 2)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState3C2 : rankPair (rankAfter finishState2 finishGroup3.reverse 2) = finishState3R2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState3R3 : ℕ × ℕ := eval% rankPair (rankAfter finishState2 finishGroup3.reverse 3)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState3C3 : rankPair (rankAfter finishState2 finishGroup3.reverse 3) = finishState3R3 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState3R4 : ℕ × ℕ := eval% rankPair (rankAfter finishState2 finishGroup3.reverse 4)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState3C4 : rankPair (rankAfter finishState2 finishGroup3.reverse 4) = finishState3R4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState3R5 : ℕ × ℕ := eval% rankPair (rankAfter finishState2 finishGroup3.reverse 5)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState3C5 : rankPair (rankAfter finishState2 finishGroup3.reverse 5) = finishState3R5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState3R6 : ℕ × ℕ := eval% rankPair (rankAfter finishState2 finishGroup3.reverse 6)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishState3C6 : rankPair (rankAfter finishState2 finishGroup3.reverse 6) = finishState3R6 := by decide +kernel
private def finishState3 : Saved := [finishState3R0,finishState3R1,finishState3R2,finishState3R3,finishState3R4,finishState3R5,finishState3R6]
private theorem finishEdge3 (k : ℕ) (h : k ≤ 6) :
  row (unpack finishState3) k = row (unpack (run finishState2 finishGroup3)) k := by
  have point : row (unpack finishState3) k = rankAfter finishState2 finishGroup3.reverse k := by
    have ranks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases ranks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨finishState3R0.1,finishState3R0.2⟩ : Window) = rankAfter finishState2 finishGroup3.reverse 0
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState3C0.symm).trans (unpack_pair _)
    · change (⟨finishState3R1.1,finishState3R1.2⟩ : Window) = rankAfter finishState2 finishGroup3.reverse 1
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState3C1.symm).trans (unpack_pair _)
    · change (⟨finishState3R2.1,finishState3R2.2⟩ : Window) = rankAfter finishState2 finishGroup3.reverse 2
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState3C2.symm).trans (unpack_pair _)
    · change (⟨finishState3R3.1,finishState3R3.2⟩ : Window) = rankAfter finishState2 finishGroup3.reverse 3
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState3C3.symm).trans (unpack_pair _)
    · change (⟨finishState3R4.1,finishState3R4.2⟩ : Window) = rankAfter finishState2 finishGroup3.reverse 4
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState3C4.symm).trans (unpack_pair _)
    · change (⟨finishState3R5.1,finishState3R5.2⟩ : Window) = rankAfter finishState2 finishGroup3.reverse 5
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState3C5.symm).trans (unpack_pair _)
    · change (⟨finishState3R6.1,finishState3R6.2⟩ : Window) = rankAfter finishState2 finishGroup3.reverse 6
      exact (congrArg (fun xy : ℕ × ℕ => (⟨xy.1,xy.2⟩ : Window)) finishState3C6.symm).trans (unpack_pair _)
  exact point.trans (rank_match finishState2 finishGroup3 k h)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood3 : Exact (referenceRun checkpointRef [279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788]) finishLo3 finishHi3 finishState3 := by
  have fit : fits finishLo2 finishHi2 finishGroup3=true := by decide +kernel
  have checked := run_exact finishGroup3 checkpointRef [198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788] finishLo2 finishHi2 finishState2 fit finishGood2
  exact transfer_rows (finishEdge3) checked

private def finishGroup4 : List Step := [⟨307000902,[0,0,0,0,0,24835158,754974720],[0,0,0,0,86831168,443756867,755499008]⟩,⟨311742141,[0,0,0,0,0,24835158,754974720],[0,0,0,0,25548202,398573309,755499008]⟩,⟨356925699,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,382473901,755499008]⟩,⟨373025107,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,354438833,755499008]⟩,⟨401060175,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,336876729,755499008]⟩,⟨418622279,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,318744070,755499008]⟩,⟨436754938,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,312570951,755499008]⟩,⟨442928057,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,293658512,755499008]⟩,⟨461840496,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,260799859,755499008]⟩,⟨494699149,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,240261428,755499008]⟩]
private def finishLo4 : List ℕ := [0,0,0,0,0,24835158,754974720]
private def finishHi4 : List ℕ := [0,0,0,0,0,240261428,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState4 : Saved := eval% run finishState3 finishGroup4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishEdge4 : run finishState3 finishGroup4 = finishState4 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood4 : Exact (referenceRun checkpointRef [494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788]) finishLo4 finishHi4 finishState4 := by
  have fit : fits finishLo3 finishHi3 finishGroup4=true := by decide +kernel
  have checked := run_exact finishGroup4 checkpointRef [279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788] finishLo3 finishHi3 finishState3 fit finishGood3
  rw [finishEdge4] at checked
  exact checked

private def finishGroup5 : List Step := [⟨515237580,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,219090018,755499008]⟩,⟨536408990,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,211889998,755499008]⟩,⟨543609010,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,189854568,755499008]⟩,⟨565644440,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,167155919,755499008]⟩,⟨588343089,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,151648530,755499008]⟩,⟨603850478,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,143780875,755499008]⟩,⟨611718133,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,94948250,755499008]⟩,⟨660550758,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,52069024,755499008]⟩,⟨703429984,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,43248693,755499008]⟩,⟨712250315,[0,0,0,0,0,24835158,754974720],[0,0,0,0,0,25359446,755499008]⟩,⟨730139562,[0,0,0,0,0,0,754974720],[0,0,0,0,0,0,755499008]⟩,⟨757602647,[0,0,0,0,0,0,754974720],[0,0,0,0,0,0,755499008]⟩]
private def finishLo5 : List ℕ := [0,0,0,0,0,0,754974720]
private def finishHi5 : List ℕ := [0,0,0,0,0,0,755499008]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def finishState5 : Saved := eval% run finishState4 finishGroup5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishEdge5 : run finishState4 finishGroup5 = finishState5 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem finishGood5 : Exact (referenceRun checkpointRef [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788]) finishLo5 finishHi5 finishState5 := by
  have fit : fits finishLo4 finishHi4 finishGroup5=true := by decide +kernel
  have checked := run_exact finishGroup5 checkpointRef [494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788] finishLo4 finishHi4 finishState4 fit finishGood4
  rw [finishEdge5] at checked
  exact checked
private theorem bitViaTerminalSlice (w : Window) (mask a width i : ℕ) (v : Bool)
    (inside : i < width)
    (computed : FourthExchange.GlobalLow.slice w.bits w.offset a width = mask)
    (exactBit : (expanded w).testBit (a+i) = v) : mask.testBit i = v := by
  calc
    mask.testBit i = (FourthExchange.GlobalLow.slice w.bits w.offset a width).testBit i :=
      congrArg (fun bits : ℕ => bits.testBit i) computed.symm
    _ = (expanded w).testBit (a+i) := FourthExchange.GlobalLow.bit_slice w.bits w.offset a width i inside
    _ = v := exactBit


private def canonicalStep (cap : ℕ) : ℕ → List ℕ → List ℕ :=
  fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ cap then y ||| ((if x.log2 ≤ cap-w then x else x % (1 <<< (cap-w+1))) <<< w) else y)

private theorem ref_fold (cap : ℕ) (seed ws : List ℕ) :
    R87RankSplit.ref cap seed ws = ws.foldr (canonicalStep cap) seed := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [R87RankSplit.ref, List.foldr_cons, ih] <;> rfl

private theorem branchCanonical (cut cap rank : ℕ) (upper : Bool) (lo hi : List ℕ) (q : ℕ) :
    R87SeedPartition.branch cut upper cap rank lo hi q =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ cap then y ||| ((if x.log2 ≤ cap-w then x else x % (1 <<< (cap-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[rank]?.getD 0
    let part := if upper then (x >>> cut) <<< cut else x &&& ((1 <<< cut)-1)
    let seed := (List.range 7).map (fun j => if j = rank then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (q)) := by
  unfold R87SeedPartition.branch
  rw [ref_fold cap (R87SeedPartition.seed upper cut (R87RankSplit.ref cap [1] lo) rank) hi,
      ref_fold cap [1] lo]
  all_goals rfl


private theorem intervalCanonical (a b cap rank : ℕ) (lo hi : List ℕ) (q : ℕ) :
    R87SeedPartition.intervalBranch a b cap rank lo hi q =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ cap then y ||| ((if x.log2 ≤ cap-w then x else x % (1 <<< (cap-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[rank]?.getD 0
    let part := (((x >>> a) &&& (2^(b-a)-1)) <<< a)
    let seed := (List.range 7).map (fun j => if j = rank then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (q)) := by
  unfold R87SeedPartition.intervalBranch
  rw [ref_fold cap (R87SeedPartition.intervalSeed a b (R87RankSplit.ref cap [1] lo) rank) hi,
      ref_fold cap [1] lo]
  all_goals rfl
private def checkpointBranch (a b cap rank split first last : ℕ)
    (lo hi : List ℕ) (q : ℕ) : Bool :=
  let seed := R87SeedPartition.intervalSeed a b (R87RankSplit.ref cap [1] lo) rank
  let previous := R87RankSplit.ref cap seed (hi.drop split)
  (FourthQuotientCount.lookup
    (R87RankSplit.ref cap (OMACheckpointPartition.rankWindow previous first last) (hi.take split)) 6).testBit q

private theorem checkpointFull (a b cap rank split : ℕ) (lo hi : List ℕ) (q : ℕ) :
    checkpointBranch a b cap rank split 0 7 lo hi q =
      R87SeedPartition.intervalBranch a b cap rank lo hi q := by
  unfold checkpointBranch R87SeedPartition.intervalBranch
  dsimp only
  rw [OMACheckpointPartition.checkpointAll _ _ _ _ _ _ (by decide), List.take_append_drop]

private theorem checkpointRange (a b cap rank split x y z : ℕ) (lo hi : List ℕ) (q : ℕ)
    (xy : x ≤ y) (yz : y ≤ z) (inside : q ≤ cap) :
    checkpointBranch a b cap rank split x z lo hi q =
      (checkpointBranch a b cap rank split x y lo hi q ||
       checkpointBranch a b cap rank split y z lo hi q) := by
  unfold checkpointBranch
  dsimp only
  exact OMACheckpointPartition.checkpointSplit _ _ _ _ _ _ _ _ xy yz (by decide) inside

private theorem checkpointCanonical (a b cap rank split first last : ℕ)
    (lo hi : List ℕ) (q : ℕ) :
    checkpointBranch a b cap rank split first last lo hi q =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ cap then y ||| ((if x.log2 ≤ cap-w then x else x % (1 <<< (cap-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[rank]?.getD 0
    let part := (((x >>> a) &&& (2^(b-a)-1)) <<< a)
    let seed := (List.range 7).map (fun j => if j = rank then part else 0)
    let words : List ℕ := hi
    let earlier := (words.drop split).foldr step seed
    let chosen := (List.range 7).map (fun j =>
      if first ≤ j ∧ j < last then earlier[j]?.getD 0 else 0)
    ((words.take split).foldr step chosen)[6]?.getD 0).testBit (q)) := by
  unfold checkpointBranch
  simp only [ref_fold]
  all_goals rfl

private def terminal : Window := row (unpack finishState5) 6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem mask_exact :
    FourthExchange.GlobalLow.slice terminal.bits terminal.offset 754974720 524288 = modelMask := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem result (i : ℕ) (inside : i<524288) :
    modelMask.testBit i = checkpointBranch 0 16738455 755499007 2 37 4 5 lowWeights highWeights (754974720+i) := by
  apply bitViaTerminalSlice terminal modelMask 754974720 524288 i _ inside mask_exact
  have clipped := finishGood5 6 (by decide) (754974720+i)
    (by change 754974720+i ≤ 755499007; omega)
    (by change 754974720 ≤ 754974720+i; omega) (by change 754974720+i < 755499008; omega)
  change (expanded terminal).testBit (754974720+i) = _ at clipped
  have dropOrder : highWeights.drop 37 = [130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] := by decide
  have takeOrder : highWeights.take 37 = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788] := by decide
  simpa only [checkpointRef,selectedRef,checkpointBranch,dropOrder,takeOrder,
    shared_reference,lowWeights] using clipped

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem canonicalResult (lo hi : List ℕ) (loFixed : lo = [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10]) (hiFixed : hi = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028])
    (i : ℕ) (inside : i<524288) :
    modelMask.testBit i =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[2]?.getD 0
    let part := (((x >>> 0) &&& (2^(16738455-0)-1)) <<< 0)
    let seed := (List.range 7).map (fun j => if j = 2 then part else 0)
    let words : List ℕ := hi
    let earlier := (words.drop 37).foldr step seed
    let chosen := (List.range 7).map (fun j =>
      if 4 ≤ j ∧ j < 5 then earlier[j]?.getD 0 else 0)
    ((words.take 37).foldr step chosen)[6]?.getD 0).testBit (754974720+i)) := by
  have loEq : lo = lowWeights := loFixed.trans rfl
  have hiEq : hi = highWeights := hiFixed.trans rfl
  have bits := congrArg₂ (fun lo hi => checkpointBranch 0 16738455 755499007 2 37 4 5 lo hi (754974720+i)) loEq hiEq
  exact (result i inside).trans (bits.symm.trans
    (checkpointCanonical 0 16738455 755499007 2 37 4 5 lo hi (754974720+i)))

end HighBand
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro lo hi loFixed hiFixed i inside
  exact HighBand.canonicalResult lo hi loFixed hiFixed i inside
