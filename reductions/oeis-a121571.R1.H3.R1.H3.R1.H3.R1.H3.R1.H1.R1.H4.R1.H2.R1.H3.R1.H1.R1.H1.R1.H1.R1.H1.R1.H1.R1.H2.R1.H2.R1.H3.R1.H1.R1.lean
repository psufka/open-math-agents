import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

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

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
private def oldMask : ℕ := 0x2803e8dc28e04d18229a4af91e0bbb83ce64e775e90101be2832e0288074279f6c1e414b32ed916303d882ac672f78a5b507fb3048ba2388410a43369341bee893303b8e5a47e0630b70847dfb3453d1619006239c39d9cba6ef1ee41ad6d04ebb7a0d4dc6d2eea930034836d4a03118fb9fe9ff316d5629684e46a8192b08af5d934f6a49c4441ab61372ddcc9b627da327d13f2eb3aab89ca84d12704fc0de82d5721094f8c764e93d2acbc416d93c00d56594949e38a405c14e72460aa28b7d25b04a5ca9283307a41800e4cc7467a88344efc388b10129858479df2b0bb80086af6e39a33cd5a80b50303189d1c039cb00b589c53520d217444ad42e1930fc3fcf00202bdde146832f3f9a0c630c32e3e9119502e63ad2078ce0641380a9de631b72c6d9d90cd0628739ba184baec1625964fe64cc97a8be8d98f89546f310ced7740381b64c8c4331334cf1866c76a644b7e290d7491e006e1100e4209af9852c4ed82a3c93669a8727549bac612f02fa9c28891352be3fd463e88ca764395cab847e67202d84b964f751e49ed8ad731888930c130a4a1791e08bd2e339e73cecc2f4e40cf2b0f8ee05891cb24e583657d49f0c578eeda325491e7023113e003ae716e6d7c1af4565146b716bc4c7b4592639139ae4cef5e21c54df5c6cb3619659bdc43c1e604b14682e24cd1842d823c871e2464c166d81b0420fd26fb17aa71cacc05000f83e70e33a6bba00c009a0de744a18942e60843da7c9ee9c810055b88193e522369fd54748e52b619f904d9cc3ff175e5a825c036a28a2b051897741d248ccfb9770b2dcdbe7c0f7b9dcdc405244799c33e2f54316b885744264539e794a13fc88755b9013d5262319dbc5cd32256e2640a8b33685f49969f065db7c61bb44a669660a3d4418d4b6f00718ed81e0471c9f085a4287e518e353d3c9220d2d950a72c03629aad79e89409fe34caecf2166b7f416892c27302745a367e7c608cb10c99e2775594eed3ec29d47016b0ec6e9b98880307898259880c93bec92a8924ce1a4413a6e919546ccb4491ce46467c27c8314bb0c267d30f1bcf0a630271948fcb0631ad1b5ccaf3f7cdabc9b8e850c9b960820d4ef8970f3c3ca84e2d1abe78d5924c1f080d179611d127f99599458b75c1b0e48af60f1040daeb0e6deb25e10d55cc916958188a62eb65619641ca24d1d6667088728336819a0bd808129473101982603d1946adbac43d11b81026026e26400b6dcd7e0548138b89ab1ddb8a3419af63b0b8743298e4c987599b7a722c41810ebb46aeb9900689bed4044326018a79e224a3a7bdd07228402163398287330751bb9ea01652d4931e9b0cc335a21e2ffd7b2398f58b83d23a27519a6d9843815040594ebef887688f9526354de511684dc7bc7159184f7025a732c28719265163ba9fa0226625e33032ed9a401a6136b9172ce38e2af9b904c98077322685efc3f581858bb2bb167572ce55bf12f18d7acff056fae21f3d8574f17f398f3141fd379838ec58416205b92ea906305e30135560059322d9e359e86b3cd0bb64ea342f3235ec59c3cd6033482532d0ec710c1a6544f8daf98708f88a592618475412dc607bb840515517c049860c87e79c6630c88865c8719a50b3c49cf6d3bb06d986b6cdb14c87196029b24e90924b531f018a65c5870d40d354e148513b8544c6a5c87f209e80d2d6e2e60ab0dcd149bde6b06581458e3f59f8ea042e87c1b2009cad3a7a1f625c2fa38860ec00519f22f71b2b92c75f36001b2ffa06c6755cac0c365c7bbcb74802e1b073fad804a0e7e18587cce750c32f01455be448bbc33d49e57512481a7ad361262570b99a6b63b472f012894dfb1f24484c9b2ab01a90e20fd6252cc5f434f2e89efded3d01ee3bb039f385fe4528b5131d594acdf164d6330ed6e33ce1983ec46c7ba71aadf25e7032e290ac047b37899fa8d87dd0e73ed2db06f613a3ef194a741186b12c5a8f9bdbe5318c060320b98cf587b45096398b5d713c47351df2de80d639dd9d257715c7327b989bcbd825529cc54a96cc3759e90d09b7057d8a89c52a694209919ececf81f082608ae3e1aeb35055173ca5394002bdcf2b748ef1cc39a714cb72281b2cc92854f1b60a4f3169938ad4e3cd484bb00f0c663599bb0fec45f9b7b1914c42e513699214d4c37a340a46c8f4ac64bcf8d85c551e30b19f48983c5fb1a9a4c984dce92763c4206e0120b8c0c4bea97633a0ffc76e675e313e1cf438b0bd3d5f84f0126cefd8809e6f3c2069ccfc00b931abd5f88fc13288a56d80f07d5dbe0cdac6661e92579612b3b7659794f3b6ea1a11a5549086218230a1126ec742e38a7bc22c47d4fbcfdc0e7040a38bcd3af055943b3ce00e856e295b1f018c224d194184d4ad33375259d421e710e988584c103678f069a86d287516cc51487f8673ef4b228b3756b1dfda5446448b82dd2e6dffd6bdaeb0e3c5d60b50c67af917ea986c58ac63dc352e4a865cfbd56b11dde4eb31173a53262ce2d4b6c948f492bb07f41bfb1e3374b9984f35028f83a64c86c0b7fa35cf8d6713658e3aa086e1a74029b24b8f3478dc3648abc4272a139b9d3e441cd18a64922e76a43a0899a316030c88caef5593784ba56c319b380cf74e83e415abd45fab66c319af806086716da4ea0e8fe72a5c0f7ac57f628bb190fd41af69e31fd802883f88c9304d980f8a0cefbe87c66839bcde0460e6a94f09c31dda364a71be47cd2ec38728e9de48ac89cadb723550bf40061c40a0dd2db58c8a582f712e2b80cb03c2ff6b1fe586c020555b42581a6c1bb53dc7edefda10d5b8768f1a0f0ccb04589235c70262d580cf3ac45133ccecb9fe333edc2afb011908a5d24ecbf70179c958ff1341438cc3862f8e19c0aa50679f14ad72486cc752a04707c1d4e2b1bb44c13ccb71213c8585cc5e55a0543846001c19d795f9cd72923ff79514ef17c19c386aea52dd92c7590d8c7283f70f3e6d14f95f11cfed137050744d22b867025ba898674e96e6650fb78cc252caf4ea4a32a084945c70f49c4ec5688214c85732b418228b19ef9bf1c47bc5745112ac9674f33fad84b74438b3f492c928ed967cfa41ff94e3a897ec396544cb1129daf24ecd1a431d57fa131343aaef632e75e17fc50a2b2c12f55bb64325291651e68c73f00b90305c300ffc2302920f44c7927083a0c9063a2909348d31021b835ca5b8f0f230c3da0364a727a899c78c0e62379809fba6288730ff95f55ce12e1d948e83ce0c81ea819f47852aa81a7140a5a329dbdfd9bd13e30137cd9067073fbaccd5efd124b1843a42c5a7443c015c6f23185bd498037f6239a5c7c32cb3729939a4b2c38f2a9a27e30be4aaa2b09d4c0a37767967bd311c68a31a4c32645710059850ce102561b2e58bdb3c611b78a907c0193386a8b84c7bf0090f0cd1cdb66930c76bd16a76a524b30b5107ea28dd92690063192f4435582af79f49db89b93830e1b7204710e2b0b76e29c5259904fd8b211539278e08bf0de81e41e602495217d03e43f2abff9a0e9dbf75375659d2265fbb292d28ee306732bdf98bd04c533a1bb0c6a5eb7a83779a40bb90087347ada513ed0b04ad806d3cf37e44364ddb66a5910425de748036d557537eec5b30da8e7251f8619602e2aa6781b7e6fef44d39f320d12dc2a945f478e2562f4988c6982ce25253bf5ad93c07988840780c21273dc3512d4d3061daec5e0b60ce078218867c8768e9f1b3421775fb392e8135647fd74ac9af4577383aafe3d2966b1793cc68171b5bcdf9854e77363b85d8425e368d70b680dd3f49430658c5fb591938cd01f281769c8dd4440c356a19a994716189f4877afef2e1024aeda755122dd69070b461c309b2c4c6cd76213c2d337563b6631ac1e4c45500d18530ddb465fa7afaabf321900fecd26c718679703f491f26de19a6ccb7d973d93270d4bc8fd5c78e845f73eeca3507697737eb9abee1d6e50335ad3f1659a229a9d7c430c0618d79fdccd743f1a24e836fb3af7f028f006226512d35485b4f3d13f458a688d7a64ce684e9a3a5bb11f90ecb9ff2a32ccb47082ee674994b6f10499d11eed0677f5a19bde6ef5933b58f9855e19806a8f9c4e71af9f3d838628f35936cd9c3e89a43cb09b86db38e4f951c26a6f64f9bc9eee444d15b496d746557709918a8bb23b3d1803d367d93719754ce25a6b5c091ddbe6e07c91300e9e7da7089188c98f17b106178ec6c381762f00cf18a620bc6b1fe946411bbfb0802640c0f9f9425463e2718b24d18e3cae12fa8c14c63fcc097106889b1ccbc8358aa976c818c1d06b6d26b9df6fd4231455dcf9fa0f5b0d91b45eaca350f0b850bb37c57228a8eef79e77603b04cd721635cb51cb9459a674e5a8a2b95933495b49a35b32c01084082067af05ec811fc9119acec45e4feaf1dff8ce03ab54929644fbca63b792ebd9769c136c9829bc489e6c11386caf298195632d50ca9c6e99b3c47dcc1a617e0dd1b0f0abaf5c25e60c173c00d2947312770bbbf30e721b73979cc7577cf80d108b32e5b3e914fb8548fa7e0182fa615df1191a6dbe6dcb277b1467a08664801988d9ae7016fb7cb94bb203680fdb0721e50535fc32c5d834a999a8b6452efbfd14e394f998e4b9486bb2a8fe938e8533c20bc730c45fa562fbae9dda4e1c6e366312cdc6ce4c91fe3ea77fdc288556c2cc5d66219f868ce2b849bd697020f1797b7caf2e223f950d6cc9821d561130a422c105a11d6df96e1289efcd1d0f6a8bcc13648df3e6af13e050826117aa888e2e4f76f9a1d6032cd4945d5da8fc3d2b469fd22e32f6833759cfc44a63740fb50d8a2975499264cae739f4871a9a77c756609c284c4cec562385595666655926c1fc46e152195a3a06b29354ba14b7c6461750575dbc5f90b12b21cc185e3e774184ea285f5adbcf88e66a77c944d72c734369f70da21ea1250939fb8a2c24f9dc56da73217af9cd8c0e653740e93f84c4a26c43a35592205d514c07d02e8177253674e14612f22f15fd73a4e607baf2924187ab175de04fc5678b99cee1a4067a03187fa4c3a3cbf49c6e5c6220b0c26aeb272c197ad455603590ab88230d553c07088334ca12a9a124e8ffe68745349bd3d7b3630d09322291363b24d79cb61ec191c4d7ec997d3dd43214f935809eb484807213798458d23fe781380e93450ebf2a9da0f65db7795d04c84dc37f06aaffa0600af818854fa40382899cce946807e9a106dd47006419bc9b84f213529809bc7c32e45df81d617e28393acdc134c735217e5946736f34bf06cc43ff6799b89f467b2522607a916e07d8bdc52f0d04074e5c444ba9c23f731dcdd668732bed2d682f80f9c93cc8847a007106b5b56c865e34d49447a9bb0fb8c4fc3ed827f51c8f1e24e383468aa265106f0c9197850b61419355cea14666832abca23465f63182d3144b54c37af59c7f6318aa0095ece378123193577eb5179db6c883174e9abf5da326839724c9b0260ee959bbef8651062c9725f527f9670181dc70e4f581bcffb4456fe95986afccfdcf101089c4165f790d307f3c2c13704ba61718f2242dee4cf460a85b9810980e59b6a3865dd429aa0978a40ba7c44b5b7045827492a318acd30f932243ac5062d73cd538c68063c85d38ce7592c40730bc1634e6706daa33878a6fa961686cce8ee3126a97b01651b32c9b63c8e208718b58e3a4324501f8c812a22980d9d91256502a951b54adf4e2be83049ce2e6d20c3b69fcae83cd68d84e8e300e327386594751e43201137ce21c74949de6134f26a94ec987cf67f228e5993c8bb85a505afcff576b884de904205a1862990b2cd6e62c81b5958336db98629ab083d8360618828162ae588ba2753bfdae797545b20ee9a55239ec2e2b9b00d06a5333259d3d4c6ea2e1b08c84153869f482f7e46e91b16dcff69cf577093e1df06e0f65bfc73a66d25d1097550677ee3008a78b4601f2993ed7c0b069931758ca2a452e2bc81607dc31615124c493a63a238c33e8358e934ba1cd6f36764b136dc379bb891e72ce2a603213b30cd7448d45398b674ffc7219940f00d66d53038b106e633f30e98e942fb3330cc1b5c4eb34dbebca26e8217c7653de8cc81783bbaade7b56b8f995388ce8eff109d9c1d97be2fdc5ce50e36fed9848649427dfbbec9ff7d49b2fa5def8e9d2161b9b6b0497f551a7bcbadd756cb441ff38eb388fdb15c74caeefc309e8ccd4e85ab9ddbd6e4a367929aa5e49cf619c4d46e23a7319270c13441e01c30ae62a1745335e7dcdec7d086b579eeb34f18f31fbbf90af10a1763eaac6d6791e1f71d669d938d4b3a46ff69e019dcb75ba8e918654ae3c61da38e60ee79abb5d6f899e50c7bb3194f5e237cf9784cc1c08d1d3fc898601f3be709c62d826645b07bf3aa3bd9110bbcaf87b297b2a7f684d110289dbde62abb091dcbd87ae17dd2088a1581be784d13daba124d159c725ef50cc556041866b9ebe64d33c605af3ed11c03e4f781bea11c51800cb8480c663c82fd988f724bca346fbe60b8cae60ca7badd7e94e41ec9c910be3b79a949c841d14efbac788e2e21124f4219964c4005be454cefef3191b9434fcaa712209af2963798dfc8ac0f1356f9ef084b7bca211804de27f777336b972649973ef8ffc2aa22bb19020f6346246b396bf54f43a1508c343c5be46a19b165c3a2801841cdd8602fc97f85af4c65e640bb55659a32e0b90cf867e23da2662d3d12b736a9a81cd0356459340e53240b859105f205d9c288deb884d576dc1762406cce7012bcaf43ecbd18f6496f87dc420de7f6c45d27108601edb8e139bdd75c27c6bbe66d15d0cdc062a3b90d8ab23e59fd33680eaeb78ff9ec8e605f380fdab2e2b07d15b6068268f3b0608fbc641f632a4e6a86fb2efdbd1cd20b60ee9906cc066c3a33cb41cc7d8331a10a45c68c71deb80acd6fbd2534e6ffbc689301d4649f4f87c250524f6faf5568bbd5ba66c61ad32872c71c29d90b9fe93390e0d774dd07fd8e307eadccc3cb15899397b2ae3341baeede0f2d19e3027e5bc1af70e48e971796e13c9aecb858b4833b6497fec935efe0286019136c19b6893b9527a7f6ac86d007b6dbd3dace24b707764c6ac324fbab0cc4a665940388bc967473ac5843f445fa7149dcef20e9b651f1dcfa3714c6a02c2b22ec6a31800b8456a21fab230ce32dc3ce2dcf6e2cdef4d9103538981bec3584a0974157f0d89f51c2fb619c60da6cc12463bcde4b70a53cfe8f01ac04230832e58fc1cf78a299d09eb7665d100be582adc4f1a9da2678bec1bd50e479374c3b04dc541ed23a138a13c82c261d8df2257b0609b8de4a839271b9ecd6646fd91c865b6675d385358d5c4af03469f24a04a60c771f4bcedccb106fe39ae66eb0e518635c6462ec1be0c8f656e789138dff4f513e4ab1bc327b015085f9e01fce9398565de56ef2102dce90e7ed62cb8e6acc7ba51380aced9742132df0b5b4d7352b9fc10b6cf6871b384660acc59543c8c82987c5eed01a0ced2af5bb1adc2a03637e70dc8366a5f71b809a64c076379ebfc3e466093b152b66d99d18078c04c1177d3188f6bee3f3906e98e2673ed845c0cfefdb26b9cc3f46b9675199abcad69291b5b0594a6645e1891dfcac0276b1c79df64823481968dd0ab66f62e4c8e2211ae0e6855a4c9652b121cdf6b94e181401caa60b1e8aad2857fe6364b0025dbfa57c9d00680067ea1e97988a24a3328d32d5095a125da5c2a1f10a8872d29de6862042790f885310270343c8fd226099cb85d18601960b328e22e71a430f9ce800f4bfdbe0b486c803da92a6796011221bab65146b225df26c909d6931192d20a7ed406659a86671a31ec9e8092db062c7b86d79a605f9ad8005ae4e1eb0cb95003a156b01d24c4aeca3e152c504208ff82bdc878c54460b9b12610110770179cbe0602b43244dd72e202d58df887ec6746bb8aa1e3ee17bff3c8a06eccba8c38ddb8eb06659b04fc46f60519e0fc26ddde1334df9cf9021424faccc701534e8e0efbe24e998fb14aaac19fc09ba86108b25992b40e736559951129d31de136b448b9825ce3789c3cec1f8cf3451add33f6e212691dfad7631209a9a2c226734a3a15db76a4014584deb6a043907bac4af738350ae6858ab82b31531d4ffbe83672c6ae8050f3c092a0820cc75a40a8dd1272767a9488a226e97b8f193266d08d42bb58c630230aa1ab3adc26d2c5dcf3bbe4d62ecf8ddf9e6846d11988f5c451c738f4805dfbbbe13c44430765cdbfa4dc9679a3db76b62e14c52b68706ea6e5c675942cd85779044be3cdf52769c046c18a31b012d3be49ae24724f3a1ad0c6282c9cd9bb58648f299b5c8613737058f698eb637f491cd09c66cdb2078067e3fd038e994dc8076233b370cfcde537118abf8b1ec16d3586be43fa31718957d8e2de4845acd40771a32323d65e6f557b4aa06d3aa11012f198c90c4b7f63b43d0fca64ef32b41aa0fb604bc06dae7003bb3099b2cef37208fb0d88c22afb1b66c8a061527388ea76049d70fc17b314c422caa55491fdc761960ccd2c649f5fa8dde4e81243fbf1c025da64c9224a6320e79f43499246ef680fb496c668362063787f8904ad1197ce378fdb234703d8792f6df8d3e086f73d2dc94a0830cc7e3115e2c8651b698c84c8410646d2f3ddd0a417833ae16879ebd027895ccebd3f2cbb0a4fce41e12830ca8af646f09f88b62cabb705c314262066ad9946057b0e10053c68474df760abe63d76556b54ab05982d15531704d752409e326c01c548234fd8434a66dee98b96c994299860a108100f9cf747b77f60ffde41b022d896975a33801ff71743d8f8c1924fc600c1f2d25c78cc09b24d50b9ead0316c87500a3a311e0aeea9062eeb00c06d40cf8074669e43a8216edcebca6b072f9709e300f782905015cfa6f5c33faba07e4b7a1d492146106cda3567c8e68333beba39722073fcb96d717e93c43d31ad233c37e29ad68e40f2dde114ad20ca189943ad82cb2c4aa99fc86265cd9e529bee8ea32054c17861e23b2190e498f772705b949006661a55fd8777effb76d99068e12bb66990c9fcef6334bf449dc168a7689ea728f09af013185dc634109216950e2bc4821dec8661e6f250b981d83c3305bbd25cc2ed74609995786699346c5a989e7a4d13387d83bd51572cb2cc6ef7e4345a3ecc5e676d4bda20ca9437a0358d736249338d96c0191342fded01c49e76da11f09c075e3e9fbb76b225a36887a168cb4936c5b11dd9f79a3fa46dddbcb19e218ca4e2273c4e51b3c5514d4b661f042c2ce11436a4b706d1021555e7dd0eaae37a6848ac4a5dc08e4958af01e369e50d916b30478828c43f4a953735d98be813004badf04711c350318d88ce6b190b2dc005e13eb0a91162cd11447e21402a41579338bddffa05130bc8db68e0163431cb63bab0e1c20b9d927d0c43099db246d1f81d0de46fcba91f031d2e33c6514c87c00605603fdd0be35a030b8b4f926ae3347b5255e1f4ab10309a1e46c27320e8e2cf706f2013a4020225ea17271672079a61bcad9a08f00014157daf54804813cc286564ec962961aca99218647cd2568bb497e70eac4634a5a7c9da7ef22d09e7e9fd43a735820a1d7776b5e0d0df9ae2e8f18e0846ac7d4c2fb5c867cbc3415767dc72cbce8adff3a646fbc5359b21aa9179b521891b24be912d272b16852b2f04f8b8de37e49bd79c43c22d1f7ad59e64c710b7c1b386f9261c13341ccd12e3bc67dc1bcb746af41f1e10aba4e7ef86c1c5500d59cacc7d6680926a636fb3470cb8dca7ea79549ad5d4fb047202561fa28d1b15a5cd99abc071a56aa72530a1f84c8cedca911315141d260433c98d08227927ba2efe44dc1e358d178d9d0245b3f82d426aed83212f30c00a21ef1365bb90aae98021c1df4460356a4c32a2794a3629c658a5aee76785cc166232a11da8526882269b823c6a0276880c251d400a3a23303f26394b5003cab2ebd1408cac5acde34f09110b936f2b9e2580943460366d5a41b090505cfb1a78ae99c3901fcc03ea1023409c2f274326c18b16c4f9adcf11204854707301f8438ac059a0aa0875cd714f2527c1114e29b38980cc144d96d4035d5e0ec82cf0d0d882380724b425ddc40f768f184b0eec92319668791e891e39811886c3a3a10c49c639f0548f6be4a574e392b84c78f22a62c6800834e23204cb2c9a0ccc6271f0797ab4076232f8ad66094294f280a447614a75632d2d786bc1104c39e9cab19338e35c973efdcb0e4adfa6ddd14fc5a2f6712b80ddcf3a952c83988ac6578e8e51cc8f76910b9ed9c2c6c5bf6ebadc774a3a22189596f3c73dde91a7de7107de83dbb276b9368e5e17c1e323999200ca66795567489a864e2725c409da1327e1cb0ae1c4ea2c9a2dc95dbee0755f809cc646a6ae9672ee4c924fd3ae79d2a26cca3385ce571f77c2aa70a4ae97c4f91cd22adbeba9be5d834c787da98d7fdab27285185106b0cb0866e4fe6476179af8a5a66c23498bb58374d77f3b105c44ab92e9364d54d56c6638e9b80f564068da2e6cb151239194d1a20d60c8b7a8a2862396011cdccda53b403a55a221dd16a37c084494c73e7926706e8ba00ce26bba650e7e774ef3687f5d302d1e67a42b44d14692e5522583a8c988784619550a94c7916509f3acc4e203489d45de9752b43840dce54451aa3bf00d111d763d9a2cde292319736c486a6b147de54f32475d763f048ff5f309c9100dc36d0a905142986ea0619bfe646ca127e8902cfa1a09cc187ea5246c1c53f9dca42d953a4d14f9817aa24df02e92eff62fa95cc2c2e8b252d0f963df77e139f78d9a8e7f788b839c3b821002957904c16a0ca00bf83a1869292b4baf6f99e1ec28e225293211845c81c823f9b705dc72227d5659d5044ccf18fbde59474709cf18dea551d1e51380d97c617b4c215da4ddb68e484cda393f3221124ac89c4130926b4244cad62b239ffece17215c34de226c6c33411833d531e9f9d36440e9709eda63d866074bd09cca4e21738822b9be97b5afdf35f362d73039ef9a96f55781fbf810acc830c849560bc305289faac16e334a1a828907cc1aa138f98ee7a204f89c4f61e2a898909d68f573fa4628fbd2fe122a891cf85396b71fa498a24e66a9d52d88525d37459539264be71469040c9fb2a39df18ce2ce1c2b1a380384e4fb0cfd3d82ca45601fcad409cbffe37cd744608f20dd9e158a16a583f5deabfd0b314d85e664cbb27a8954827a276b86beac02e7af802895c22652b8a304a30409926d95ad28dbb2019301d8c3334a346f5b04e8b1a70c911ca796be8218dfa64257bb9d4ce97261165894031e5e0b229fb78858117d294324466ad734fdc49867053c4e9486c0f0c6809796bb2041fc02931ecc147babf5d1c4aca0be52d77f44ea27a09964885f60f3a0027f34e83b70150aec1d00f3fb86b4b12323531a7cdf32d874393040cef9833da12399aa3476a8b4ce8e66bfffe51c42871d6721d90ef1c666203a01cc4b14b991aeadb3aa233c73f26cc40973b9125ee5e22d933d699270609d61e0cea40470be50c358e3b0dc3f1165b7ecc724fdc83e4c58410c00fe0cf87ad49221daa3f0715a313977fd33447b4d5f45907039fa9e56546b092a4fc85498e310d0f4a04e1df0ab1188db8bec116a89c914947a71099864c0375441d986fd87d5bb502088256d1922dd30cb1d51a8c3c459d12595be33c43a66632c0a9f6501f1cfef90b9f217090aa4b4da932e5066059a88bbc87e139a2a481e43f953ac522546b0f31dc6d5e70b906f16e4a375ea4df834cb2c31ceb5641e39513261da75eb18762cf5c46be3925ddc86cf4461c93a660f2127610234e39485d66baf0c962d76299954d268967ed7c25aacf4550a9f8eb146a93f59326b29c122705a4dce3553897100fb827c12133a11b5ccae3093999cd6fe47181fca64c23e7a2990aef0e392828a70e65e43fc6947cbed6ce2f274eed56799fb5a982a7ce3469083460030e684bb3038aa0dd63237e3d747633fc1b23ae0d543ba3202bcf2c055b50c2f8a73b7d2cb8ba17f724b39fc56637e6766ba09c4749d48fff9b1c2fcc36283d654cbea228b3a8da1f4c811dab8b07c33b1d7119623471be35213c867c81dc730850668232d358d64c4fd221bec05526514aab25ddb0ccd4a1c9b3edec827e09fc0c8a0d64799e454f23f032aa258b966726e8a7b9e36f330b91158e4fe779a18a05d837147a149c51e4b9575eb39df8615471aa19c5ca4ddee20a69aa41a7b712510ac1bf35a6166b6a69b21f771a9c84fd37a8818d11462262723a0f43b06ee90f47de2e61ca208c93fadce2b418660457823329e48946320f29c6db405fbc335bccb7fd374ba0b81876aa677c1ea57d8009712abeba1b686e3f07f483d4f38e38a51de8a485fc7e6b1525ec17298862b81492290d467d971c094d0256928cca568953e40ab43e409720e02635e71a089d8bdcb5a27a91c86a4294cfae0c04bca6f831249c2ee5511639fa02ef3e31cb00c8c9133119d2187b425695c2c59a258c4ae93c15c6be03d35acd3cd7f3a32b62984e20d1438c02a66e61d461031dae5470f6ba268d2680beb11a799c6c227de50ef0ee3352d3a0cbaae5b6410ca0921cf3d055b29910e26bd2b147d434b73d513443df704312af4e01cf11ab3b7284e8d770637ea472db451780d469049cb76549e3664692b45938db30b007519a09b26e25f032b1de0ad0b6684d75ed67e34cdba9d84ae0f90a31098cd4c876833cc32766a628ecb4d75461769ce8f851cf94c43f099ef6e736bda255062537753984882713b1b908a1644b46ab2992eeef73243524dd440b3bdebb94e376911406198012d827407196c29698c18abaceb9663770bdfbd85ec624ad1a1ce4a0a31f90e1cc76df331b4c19a468b62473c5b9c766421c314c70e327330588f7acc12449841d664cf2f1d7c4660a3ed8ff36fcc6385b310e9ed4ae01a682df4fb40323c7aa57401942147980db83e41104195b95d882f6869023cc752f2b6b0ccaaf9ddf0c916944d697ee9b9dfa4d117c1953dcba3c06bf04c8457759d197b281b36b6239b72c5c3a63653a55163aee0de149e8fe24f104f17dc169781e6a7b0d7ee6383787f9d1d4491c285b64801c276d19340eb79a3bf3d9c98d3ec9be5b99105c4b234db5c289cd57b18a7c1f87e667e19e1f960577660aec9d4919b0690b91d1f236ec1285ae027e3f639196f2ef19e70b706a12b344410e5cd92ccbe96a447d86884725d1c388c9a3488a82d9cf74115a5019fa4fd96d4af19a1ecd5a35cf2486ca3f900b9e5c82f62ba132c4301c7270c92a160e0180587611a8e4764f1be251608c2aa2ae40ae31622d53a6ffc624461ff86dd76582118e4aa3e84fb20dde08d28a7e6b806414f4a541347b5b417c9c77619558d2b19715308c8a3e8ca6863c844620f6230f3ecc1f32471bf6ced14821433ed1cbc9a65847c9f90660e16cf8b20eca24a5be34cfb6f22b3a22f0d7e4a52222dc354c1812a01e15cf97e0f4a3b0d189733214900cc3f5f38319d0ccb1a407e1de088426afa6a0aa0c75dc33ddb94ca835e336eb9c6482fa4768219e8cc4e2578f7adfc1cb34d0c124e601ef2d06ad5897fc977859c60c4a7a68c6285dc6b526f89290e8f7171f39bdd5640e33629721760c333d09341dc58ff225de4f2a66e17f032d71454d36d7b92c59aac266536694648f1ac7fd49c925c1170999e98492b370a729888f52bab4d989167495615b93f094212e48a84c8225bcb958909766e3b3019abcaf7c652d914e4d2bc0514a7ac4ffee87c71a4f9ae468364ba5c64aea5741fbab982fde781b94b386617d320acc90a6106f5ab30d1af614759a8d826e4aeb59d40f68ef17ff77f10a5068760f83dcc65c4353039df89a723386b28a46bc6f6515818ee4f71f2a427f8ccc552b99df3c59a365c9aa018139dcb0f3ccbbde75785694ae16893376ba13d04de3069b8449839fc39ab87aee4653760ab8db44e946b5ef74b1ddf0f6d1a45992660afffdcb820c9136379e93864cb908c714df3c07678b8f81a075b06b37b8fb4f37434d3e5ccfabb96a3512d455492262ad0b956c56f095fff014a16dbebcbc42e5d56d8699da2c07142bf81cd0a832c1f345c847568df4208b4e5d33b8e8a83a63817610bccd71ec2e8371298844e40f05f58f068dc4a4da893a9686243510ef987cc7b0e74ad8a3d1968eb1bc0ddd90608b6dde3ba7b2302f99906663100e0393458d0bcb85ff90686b31739eccfeb5e13cb1a9954d64a5910956d0ff0aa070bca356f7577cec3ee44126935c8ca2af66e1be80649e605731f04bd6ee3b251d78e74cd02e0e1668cc92abcd9b8ea906e28109a85f84514fb2698cca5fea7379720cebac267d96c5a42854121f54930801ab7aff73792a8ce85521c45ee63592021d93ee868649868de799200098a18e28e11f947851c6f304ca5c927c74fbef5db2f4b0c2dbe40c044ab965f2b22354d6b9352488ce4d6725be9738288c3c148e37d93a4db1808df9846843b0d0d91ce114c37a05ba30028da31f6d8df465c3a60119cb01e326d9071daaab35b73ec25d60ee37249d94997d873681f8b0630c630033ede045613998b4826a247337ab00c4124136b63009a3ee10034b99c48df33399f296c1e2639e398df18542a58a32d3a4ec1eb2cc1c5d5f48e61885a082e678d81a1958772a1e55d39f2eedb309f42e69deb0e77ba1f5bd7127a0aa185f8b47231183fce76a733d20175d675bdd4d694f8f162b3a758441eb152bea308fdce33cf7972c892ca89a31d4fa403f336c1a6f961fd57407309492b28f38b580d80f43562d484d97c3de689b49d58e4f143bae5a6666a36094d5326f3f769cf187ec5a0dc853669900ca3f5ab4372612976a9c8faec1662403c441cf28cbf6fa68386d9bac8dbda77047bb4a930d912e00759a64ef9eed8d09198996c793751858528176c528302ebcc7cae2457fc3daeb39549b00fd6656e21971dca25877c270b5d46241ab2f3c1ec7afe65697a04d16de7d9b345f585e4d222d9c3884e17331098da593247a1026ec7764792f9ced9a4dbf23fdff1b66952511f3cd94fa2c01271fc9d6b34670063dc4d807a08ad5da259177ae40d3bf6aa7a26d841a6f0b66143856e46ab2cc212014236218221c8c8cf451965851d64cdb208510458671e5418b10c1e458c61268f9084330259cd1240e423cf1b60f462fa30abe0888601b4b8b9135440f57658b8a704012081364deb2ed55ab7b57360c7e54e9f63acd7cdb9cae0c990db67f88a09f8aa32a70a135df6ea02995d450e05867a998cdb87f4c1dfb08edcced2755f986da8aa0779b32c7ab230c9145781432d902db818c6aea2eefd605fb2afe91eb9098cc6621702e1e222fa0ed1ad34d5d6617e1d23dda0281bf919f9d05ffe36239470c79f564981efd177c4859b6b13e4e4d969900ff4480e3591b66841d236f7bb6c08f251508baa3cb2424205aeca6c0d0861d1318b36f997334b9da55e987ec8871449e4ac1bdbe2fa3cc115fa9cd2266da6a9ba050481f3369b4b6c3367442a87029a36224e15d43f969821fca124d59890f57fcec0ce7800babb8af30e69e6c877dfbcf67371b2a35622923d39e41be52912b0bec9fcf141322794309ee5e0bfa006c91418de89f91fe6ec03a3e7a4c354a36d95e3fc823521a130109a25ea3219b4a72c6f1219b108f92f4a1d15511d646803e1c918ce69c23ec6b358d6e4760cb568797680039a28e52c7a27319db52b0625047fd80ddfc274eba295c3a6c67929a0af2648321c9180b78514697b7c45faee463e4c90d2667eba1f9a9c238e708db0a44d0171739f677d34ee4337d164f8ae4dfa0af1eb103464f9b348682605a7b627db36e731602ae5c59b8058b74f2084767410f11cb2ce39fa1cb9fdd4ca1a4ab52fcc18631bade6ddd676127c2ee03666cff6c9a44e3f54864f03e848b64ff143e40f358b38201749ddbd01943f842cf75ef0904ed57a47482b479be485ea43e8c065c626d20a9c6c19672c539b00b5e8d0c31879a349cf14ee9c130cf7319a5102249a3ae99375c7d9caccd8a0bbff3eb4323d798a88fea286b472a5d2dfe2156611889bee3f6a8d718952e39fd9b999800dc1bef3c300ca66936d3665d9f7429612bcebca44971523bbba5b9a6088fdc69ad9251905fc9206568601d699b7da518748428e756f91d3b869a34c0e73612d9e42607c1632163e6c7035b001dcce4031312089a6e494504a4973639137cf51e3dd6fd75d6eb5deae14528c100a26ba2d65eb3b8cd9762819835f759cc9db38a39dbfd9109fb8d090e1b670db2cf6be27f3193d9da1e6a9c07b8bc5798732fd94d7cf54e209f286ddeaa42f932cbaa47896229712579c5d243b869e944f0ded344dca64dabc1f0e29c6514d05e9a52e2632da8d347991eeee731e68db544bb655b53a54b4324c1f76df018696a234db90460beac94242f5d0a11d9a480421b0a950ecce28d2a68c149effaa5a8c38d6e6c3e33fbb296c89e46c11bfc6da47d1261d90cf00e293ddcbc0dc97f70313e5f9e0ac796317771eac4f2c5d3907c2776daefe06c9f6e1f720cf1924ccaf731c264ed5e2249918cca90a73c804a693e5c830a178ad4e2a1330c10ee1852b5e19dc7c3bcd8fe1ba0da89fe1b74b87a12610e5fb610178427a766aaa9f9242c35955078f0c0b6d419e4ca1c84d493e4a996ee13293064746635ee0da27bcef07788b54498974131fd215f68516e618d382245267c49a7bccade572752fdfcf70eb6b124ad4fefa251c3c8e36763dc9fe2b4a56c59d3c481820c92ae909ee2af983708fbac78375a302f20c72768bdb0efe8ecef49e721d588e3b703e5b2449e63ab306b1d06a61a167ab5e429db44630b7003906d32be458ee78d736761a86cc1c57193b6fa0d74944d913eca86e41384332d765df7d8c8af6874dfd8e3960df0ee655679a65f60f13dc973fef6f55320213cee869460bd5b8b302d11b409e9669edb6267e140cc82b78cfbf71db314b1861de0107485662998f5c1c72d61984cf39cc8810f2828646f48c1bc0c0859d11751213da6290e1a252fbd6549b21a1dcd4ee1e4751288196ee88f989c0f925411b17c8fae960a0a65304bec4a37ca91ec1045aa0bc474c01264ff64871dc7deb91953a40bc7e3a9587409b86d601cd19cdbeb181236d38dd40a3371586158e8e6386f99d883764b1619201af94fa349b80fb78508a03bded802fb036658ac32ef48479ac4b8c86f5ff5b512efc9217613db311c4ca6065829ae7fadfb1b929dceac893697d9ad760c008cf007afe1a6f8928a976bf14c21a4d3820ed035b92a364f1bf1dd18c4092f847eb62d98a658c71eb8cae18a4f2396f10a2adb44021c5046183880329edd667a70c6909aa9490db5338092266553aa454cc68b917547592c49f320ea73fc9f04522536b875c3627d1f314c346f7332e7238bce517f5905dcf30e7375b513942487721fa49e40be8690f95e964b1171933e4f0c6e1bf083b856b663b602f82e895911e7196c8216463983ace5b2f00b844cda26ac80f7cd31624e8a5fd185069825511d61cd77e7d8336e4dc558e32324c1b8893286cb2b4289898c30380c98395ab1f7833e69ac78e7bd954e0bd25eb3f6adfcd0441666e38013b9d3efa6b7b5d1d3013a148a9e246123c3b3b18328f76e9ba039d28ce5e381cca446423ec9fcd71cd30e4c9119d80a20ad21341f22ed9b3c3845177e113e9587ff076124e9794e80469cf9b12461bec21f76c9d4fb08bb2a1bb070888650c53ab9b8befbd5e1bc4326f823a1c9be9b0528279304ef12355d31a70d6315a9e439a210e0c600e15e65ae84a07ca21cdfc1608354abe12cc4914d194e09bd542559bc75e81fd408a43854c478137a7f73cee15665297159804492b92aca1d048fdcc819a069d116cd9f39cb7ad4f90dc56d86ce3b6d3af00940f6b2110df7d891784dd27cd0a657d6083ddf55c62a758e0dee6e25a75dba5c260f1321bd7c106f2b20ce147ab5c9e36dc1944d0e712b91a8bd818c95a471f8876c673051b79de2bc90c99d3d932820606d8c6c2820a6aded0d061ad31e73645ba3565283382d26439e33e4dc7996894f2c17a0bce560c991205d3d3c3b70d79c9914422695ab1c6aaa35e3a6cdc6e6eabdbab488ea2197050a98f64303649b6b6e44641c714286de24461ba28074870c3128c91258edf7240a3c398e68c3d0ab8e4b445f444e7884e1613652c3b0df14a51ed90c94e52e81379abe0a65184807a84bd4f92299c27ed186e7db22edd925e6b2c28d537bf9e73431006d076f4677f8e8de6c9c3a11fe52d3e73ef09b06dc0236361a844642ee3e611f03f0ccd113d36a5c449c884dd0e4d672f86d8520cf1c75730b8714e614032d5ddadfc798318e198bcc44a7b1779c6da467fb04f19924557dfc8532d033f699012aded727b2c61b7b481bca73d733c8d62df57105e4e93f0c93291a8f92f2906fa868db38d535d9328bf8a2601c73813a05ea11b7bda58aa945ed8723bd9649df3cc80efa5cf3330af186c7e832cd83435b3707e50b62b1524bf1eeeb959eef85790bbad5c67827d9e81d387bf18372d2e8f4dd6ee21993cd6d58da1fcc398b7a5366371fdb66cb6a34cf5860c2b2299ffd008e410e3da088a36546201e101e2d6b3141950996bde486860d98674c3ac2eade74e192a5980daf1da7325b210dd96a798b7ba94f03c31937fbb79400b24cb466602518e957108da9c14732f30d4c1e63617f2456063e74e51324ac6eee2989b86236bcdb3d9d0bc887b6e0406ee9a0794cf1e264a32eddfa4c76cb1bca134d3eff85a62b6053324ce27c66b8714eeceb4be501d95e84452221d1a8d82cdf3653ac1fc606f386cdc3da0fa63659e8cfc48c82a8974c587225969bf01f52aa83719353cedb403e70f20fd523b3d3316cb4eed17eb20985002a41b327257becd07b6f308fc6ce1b46990a2e18c365395e75a7587e79624f3d3ff8032838e28e4af6021dd8f24e51621b941a2ae490d826033523771d159059e56b3bf7914ae532c68808a25cfaaa18a81e1db346890e39000cc24821ca9587baef7739679caf666135147fdc0c67be22bd35a408c75c71bac1817ab1c313ea1926f9b12c99c8a5737af4d71a199ccdb569a94d7e13db7f58b29aa265130f3866863679084387f2004e3241798a7927157901b32f00e7e31ea368c89cac7158581b34ee36bc1dc0c9954eb703985c63c97d80709122881935881eaf4e590a4581b0fb27b63236249d227522f20e73ce03d3bb8f020887d82f59f14d8bd1730396adf854485373ad10f46e926f48487f827e20881c40df207d5fd695df2da8faf5b384194e51b12d4297a02e16e2c72040f4f12e2b1221c70a5ee856e59432e033f5703126254272cc89a5c9b15ec1d4ce2044ef93e215e1e5c1a6a560f4d09e5e20b1e1980470c20d1f9fd96cdf39b39cb8a13a2350f159418712c91a22e9da70b8b30c9882ccfae47cd77d4ed87461725cd3c12094b30f926e46d341e1152609d241a99fe868072a8988f8ca2c27838968bd0468684f959c7ed43209fc8cf0061b559310c476e83a8bac1102751357751444afa32085ddedd88747e5b348db0fcf1664c81be256812c11238c117f1f6101059e28d9108d0091da2f22adebade0fd080599242e4efe20293d0b568c915e8931044257a265f97104057e35a319d5861996a0b78d60c1d12ea81a48568c209a1bfceb2ee3e45115454e6e773ab12c4f8ea22f43918ca6787d20b389984fddbadd90ca6041365111aed18063f8832fb92e0c9dc7a9c62e46e37709a2cece0960b4d66c90ee21d30e0089caec337401caed1793969b347cce2ce397661c9e72d033a77c1206297e2d9a4ea48f5127443878a2e6b6e21fa4c761ca3c53b9cdc15cef9e2e7defcf366ef1f3f502611c659fdb487e04ad1db3e9517f24bd7aa9b934e31662dda9060ca7ad0024d8aab0b19268498886ada0ca0322001dd63b30e0ccc33b4018d549ab842db30b5d462c1b052e10164e76775b32166c350a53bab9c62bae0a60f9d14a4d3302f0ba73b09774d124d080c8e35061581d0f412702fc8f61b71a13297ce7a020165543d85f3aa56d5b198a83a2f08a38cf9c603323b34e61cc55bf91fc58994603293903c25f61343906dcb2ec40831649af099f3641b4e4b6ba32d07a00b28e934d50c53840e972c0bd7006259b2ccfab0ae699a8589f249bd7761799f207a866902b2e4c430f933639f64614adb3cf72c7c617d1b2e295d9af8f96aab14670e2c1760c31dd92f4107088973e1ead067c9355d886b449806aef6f67d78f1c4a9058af32f9cb709db3271c184c9fc31ff011cdd9f87f436326d9660d271cafc15c5e294c5120cac44123372898400ea9e339cb8b506633f5b536e62646f3187e19b1e45562a88896569354533df4a46827033a2d41e859c742e194744760c9d8bbd1487ef8bb825b4272a5755b05906bc46415686d325fa1a4032a9ae053d7b35adf332e7123987adc2ce316d9b75ca9ec01e4ba411c6f4ca11779c7c2f4f3309e9ad48689be98014ce10230c71e2c4ed8d070538c7542c0163198985145461a96394c9a6707238789144e67b93588244e8e22c99d52c962c726b14ec70f71ebeea902fa454464197246bc3b2c31bfe85eaed4491087a90209230f0897fd8ed02b8b2bfaa7764c1507a81eebf1a74df9a235207722afadcc2d8325f90e5880cc8fa0d6ce5c2281b527f816db8286f73306730e8845b8a48dd4cf3663d9b0af9f427635ac79c5ec5ef6904f99eed8923362ab8e6b3efc43941183e4a79996dc50f11b74b54da4488258f932b9c952e7027b7d882454fa7320df4e05c1b8071a3fc52f2e19d3ed676803e453e0922dc43870d092901ef2501607ac8e2cd31b24dbe7dd4322c94cfc0c81379fa981a4ac23e01281cca3b1bc2f44db2a6c20955a721a03b92632b40cb0d20c739a45e61df34331c2798ecb3004b94edeb28e5c93d07492dc02aab3282b4eef76def0d3865413e1953acb04a1c9c74990a49523a17987988258bcf1721a94001678b5acc62780e80a899122423ebb17b4ee7dc314539980e1b9bb0d519ecae4ed3341d82738dc3c0cfb2df811b4f48fcb88f6f700b319d7a70cc227c5ab25b998e1e54acfb9f219b50c54c8e4603e63dcb9b60e96ee7a326fec260f81084098e6e3b5a8815e61fc86fdb980655a1bbee54845926d3a15f029116e237608c9108d3f19ef27ee56100d25c19850e67ca760b10485978bfa6db3ceadf625e1eb8d4125f0973502fa0476370c14bf506d87c8298976fc66642a7b8af6ae8b20c1915e27ef3ae89e25c45bf6a121abd566c75320194fec4858300314c438106e6886ad003640fb02888a4e5cf221eb21cc2da2ec1dde4d492f3315317d383a4c606bd95124cebe40d60d604ba64c9542ed5ee4fbdd8681884592241aa6f00f7b5610fe4c5d0a1421be849390c38027d75ae40faa4e6f44d459a7022d3148c262cee25a83cdaefc400ddb66e96f027382254d0563523be04094cd836b0d900773fb27d8aa0728e9d14865b0e78acc67d0bc1a7746136758b4ad25ea3bd19609c451e45f70868ff79de1e35f610e75c208734e60827031b5b84ad00c7937af8535ecc9230312c0a3bdc28c38e0df444e43711883cd473f03d1a9adc060cd09c04cc8be438a14351a533d6660e144e9108ffc1132c19e2847091264b8f1a57c23fa8db0a1328c0914c15a63690418dee9c675f938f7e88b7ba721cc6fd6de0b81ff91dac675ef18a5f9c2e4b344c18c646e22519be86d9083382a3adf8e62c31e6aa0907c1d13a8b9086ae74bf11953856266102090ca23748f765fc5a447d463f515c4cc26c6ef3774279478791c9ad7e8c6e2201d2f68968582584b8a93f21172389b9dc867322b50179c7a8415ce3915246fdf51629049ce50f25cbbe613f5323723c2ca84f6543f61dae7f12ba058a828bd80e68dd0999d430628f02b119ef5541ecf89b5f015379565856cda38a1bd098a6547c75988fa62abf10bb8a27cde87b1d7cb78b62126222b886a6d11a234809677f25ced96dae2f241fcf03deee6b13b897fff7ec2ca736fbdfdad072419570fa08ea0c726c43a6eae12cd9cd561f39f6ebba03cee49bf8b38cc8e8530c1625b503c2bee53d1d8d5e095118b04cc0217b7d9e2f6f668ce23cf4290a5a5731a3115c2c12171157c1906363182892e948ff3f029e4b449e42d8b309ef597a13b9cc9627ce86e052727346e3e3402f3e5667e7513a8a3878aa16ee4017e8a023741ba551e919fbc158ce3460db375e8ac36ed1f2979e07e3c3ff943bc590a7ff421f5879157ccf60f49e7cc5666ed1a14dbae791b39c10fb57400b5dcd2aaa4cd1a47df06c81de61870b60b37541d877c8b207c9f03ab41b147d376793a46a25a27d065ca9a4661f7b2eddacee62716b978aaeb7fb68f7a35822778e9efd89a4cf39667ff3cc1c62565981af060433b5b565f9f70888c6a9878d486521a01ed90ec9659195ccf24e3370bea12a429f7e0580684f596be90aacc86646dfad1f1b76cdb931a19b65c4030241a5c915677a93bc47ec4489b051959415bce330e30fb1bf72f4a394cb1c41ba6b2d09b3ed212ed1d19df43a30f19c8dd400f61ba36aefb661b16c589f58e613f299b92cc8e732711a44e8e6fba49da0cd4b0ebab6113bc4ffc757a995d117fd023d9ac85666c17403814fe6e9a2070175cd1db20f73c0bfc6af7b3368cf1c4bae7ece999781744779f705496153b600cb0c402e6050596944c2f03c119309cf8dd38e122ed92f3a9b1bd93906e816d1a78aec8e224015d889f307d0d4efb25920aa363f3971491813593b709dc29d72b2accfa2041ce8ee388c7f81bd11976323a6634e8ae8606eeb92d5c951836963e72d561c
private def leftMask : ℕ := 0x2803e8dc28e04d18229a4af91e0bbb83ce64e765e90101be2832e0288074279f6c1e414b32ed916303d882ac672f78a5b507fb3048ba2388410a43369341bee893303b8e5a07e0630b70847ddb3453d1619002231c39d1cba6ef1ee41ad6d04ebb7a0d4dc6d2eca130034836d4a03118fb8fe9ff316d5629684e46a8192b08af5d934f6a49c4441ab61372ddcc9b627da327d13f2eb1aab89ca84d12704fc0de80d5720094f8c764e93d2a4bc416d13c00d56594949e38a405c14e72460aa28b7d25b04a5c29283307241800e4cc7467a88344efc388b10129858479db2b09b80086af6e39a33cd5a80b40303189d1c039cb00b589c51520d217444ad42e1930fc3fcf00202bdde146832f3f9a0c630c32e3e9119502e63ad2078ce0641380a9de631b724659d90cd0628739ba184baec1624964fe648c97a8be8d98f09546f310ced7740381b64c8c4331334cf1866c76a644b7e290d7491e006e1100e4209ad9852c4ad82a3c93669a8727549bac612f02fa9c288913501e2fd461e88ca764395cab847e67200d84b964f751e49ed8ad731888930c130a4a1791e08bd2e239e73ca4c2f4e40cf2b0b8ee05891cb24e583657d49f0c578eeda305491e3023113e003ae716e6d7c1af4565146b716bc487b4592639139ae4cef5e21c50df5c6cb3619659bdc43c1e604b14682e24cd1842d823c871e2464c166d81b0420fd26fb17aa51cac805000f83e70e33a6bba00c009a0de744818942e60843da7c9ee9c810055b88193e5223697d54748e50b619f904d9c43ff17565a825c036a2882b051897741d248ccfb9770b2dcdbe7c0e7b9dcdc405244719c33e2f54216b8857440645296794813ec88755a9013d5262319dbc5cd32254e2240a8b31685f49969f065db7c61bb44a669660a3d4418d4b4f00718ed80e0471c9f085a4287e518e353d3c9200d2d950a72c03609aad79c89409fe34caecf2166b7f416892c27302745a367e7c608cb10c99a2775594ee83ec29d47016b0ec6e9b98880307898219880493bec92a8904ce1a4413a6e918546c4b4491ce46467c07c8314bb08267c30f1bcf0a630231948fcb0631ad1b5ccaf3f7cdabc9b8e850c1b960820d4ef8970f3c3ca84e2d1abe7895924c1f000d1796119127f99599458b75c1b0e48af60d1040da6b0e6deb25e10d55cc906958188a62eb65619641ca24d1d6667088728336819a0bd808129073101982603d1946adaac43d11b81026026e26400b6dcd7e0548138b89ab1ddb8a3419af62b0b8743298e4c887599b7a722c41810cbb46ae99900689bcd4004326018a79e224a3a7b4d07228402163198287330651bb9ea00652d4931e9b0cc335a21e2ffd7b2398f58b83d23a23519a6d9843815040594ebef887608f9526354da411684dc7bc7159184f7025a732c28719265063ba9fa0226625e33032ed9a401a6136b9172ce38e2ad93904c98077322685efc3f581858bb2bb163572ce55bf12f18d7acff056fae21f3d8574f15f398e3141fd379838ec58416205b92ea906305e30135560059322d9e359e86b2cd09b64e2342f3235ec49c3cd6033482532c0ec710c186544f8daf98708f882592618475412dc607bb800515517c049860c87e79c6630c88865c8719a50b3c48ce6d3bb06d986b6cdb14c87196029a24e90924b531f018a6585870d40d354e148513b8544c6a5c87f209e80d2d6e2e60ab0dcd149bde6306581458e3e59f8ea042e87c1b2009cad3a7a1f625c2fa38860ec00519f22f71b2b92c75f3600132ffa06c6755cac0c365c7bbcb74802e1b073fad804a0e7e18587cce750c32f01455be448bbc32d49657512481a3ad361262570b99a6b63b472f012894dfb1f24484c9b22b01a90e20fd2252c44f434f2e89efded3d01ee3bb039f385fe4528b1131d594acdf164d6330ed6e33ce1983ec46c7ba51aadf25e7032e290ac047b37899fa8d87dd0e73ed2db06f613a3ef194a741186b12c5a8f9bdbe5318c060320b98cf587b45096318b5d713c47351df25e80d639dd9c257705c7327b989bcbd825529cc54a96cc3759e90d09b7057d8a89c52a694209919ececf81f082608ae3e1aeb35055163ca5394002bdcf2b748ef1cc39a714cb72281b28c92854f1b60a473169938ad4e3cd484bb00f0c660591b30fec45f997b1914c42e513299214d4c37a340a46c8f4ac64bcf8d85c551e30b19f48982c5fb129a4c984dce92763c4206e0120b8c0c4bea97433a0bfc36e675e313e1cf438b0bd3d5f84f0126cefd8809e6e3c2069c4fc00b921abd1f88fc13288a56d80f07d5dbe0cdac6661e92579610b3a7649794f3b6ea1a11a5549086218230a1126ec742e3827bc02c45d4fbcfdc0e7040a38bcd3a7055943b3ce00e856e295b1f018c224d194184d4ad33375259d421e710e988584c103678f068a86d287516cc51487f8673ef4b228b3756b1dfda5442448b82cd2a6dffd6b5aeb0e3c5d60b50c67af917ea986c58ac63dc352e4a865cfbd16b11dde4eb31173a53262ce2d4b64948f492bb07f41bfb1e3174b9984f35028f83a64c86c0b7fa25cf8d6613658e3aa086e1a74029b24b8f3478dc3648abc4272a139b992e441cd18a64902e76a43a08992316030c88caef5493584ba56c319b380cf64e83e415abd45fab66c319ab8060867169a4e80e8fc52a5c0f7ac577608bb190fd41af69e31fd802883f88c9304d980f8a0cefbe87c62839bc5e0460e6a94f09c31dda364a61be47cd2ec38728e9de48ac89cadb723550bf40061c40a0cd2d358c8a582f712e2b00cb03c2ff6b1fe586c020555b42581a6c1ab53dc7edefda10d5b8768b1a0f0ccb04589235c70222d180cf3a445133ccecb9fe333e5c0a7b011808a5d24ecbf70179c958ff13414384c3862f8e19c0aa50639f14ad72486cc252a04707c1d4e2b1bb44c13ccb7121308585cc5e55a0543846001c18d795f94d72923ef79514ef17c19c386aea52dd92c7590d8c7283f70f3e4d14f95f11cfed137050744d22b867025ba898664e96e6650fb78cc252caf4ca4a22a084945c30e49c4ec5688214c85730b418028b19ef9bf0c473c4745112ac9674f33fad84b74438b3f092c928ed947cfa41ff94e3a897ec396544cb1129daf24ecd1a411d537a111343aaeb632e75e17fc50a2b2c12f54bb64325291651e68c73f00b90305c300f3c2302920f44c7927083a0c9063a2909348d31021b835c25b8f0f230c3da0360a727a899c38c0e62379809eba6288730f795f55ce12e19948e83ce0c81ea819f47852aa81a7140a5a329dbdfd9bd13e10137cd9067073fbaccd5efd124b1843a42c5a3443c015c6f231859d098037f2039a5c7c32cb362993984b2c38f2a9a27e30be42aa2b09d4c0a37767067b5111c68a31a4c32645710059850ce102561b2c58bdb3c611b78a907c0193386a8b84c7bf0090f0cd1cdb62930c76bd14a76a524b30b5107ea28dd9269006319074435582ae79e49db89b93830e1b7204710e2b0976e29c5258904fd8b211539278a08bf0de81e41e602495217d03e43f2a3ff9a0e99bf74375659d2265fbb292d28ee3067329df98bd04c533a1bb0c6a5eb7a83769a40bb90083347ada513ed0b04ad806d3cf37e44364d9b66a5910425d6748036d557517eec5b30da8e7251f8619602e2a86781b7e6fef44d39f320d12d82a945f458e2562e4988c6982ce25253bf5ad93c07988840780c21273dc3512d4d3061daec5e0b60ce078218867c8568e9f1b3421775fb392e8135647ad74ac9af4573383aafe3d2946b1793cc68171b5bcdf9854e77363b85d8425e368d50b680dd3f49430658c5fb591838cd01f281769c8dd4440c356a19a994716189f4877afeb2e1024aeda755122dd69070b461c309b244c6cd76213c2d337563b6631ac1e4c45500d18130ddb465fa7afaabf321900fecd06c618479703f491f26de19a6ccb7d973d91270d4bc8f95c78e845f73eeca3507697737eb9abce1d6e50335ad3f1659a229a9d7c430c0618d78f9ccd743f1a24e836fb1ae5f028f006226512d35485b4f1d13f458a688d7a64ce684e9a3a5bb11f80ecb9ff2a32ccb07082ee67499436f10499d11eed0677f1a199de6ef5933b58f9855e19806a8f9c4e31af9f3d838628f35936cd9c3e89a43cb09b86db38e4f951c26a6f64f9bc9eee444d15b496d746557709918a8bb23b3d1803d367d937197540e25a6b5c091ddbe6e07c91300e9e7da7089188c98f17b106178ec6c381762f00cf18a620bc6b1fe946411bbfb0802640c0f9f9425463e2718b24d18c3cae12fa8c14c63fcc081106809b1ccbc8358aa926c818c1d06b6d26b9df6fd42214559cf9ba0f5b0d91345eaca350f0b850bb37c55220a8aef39e77203b04cd721635c351cb9459a674e5a8a2b95933495b49a35a32c01084082067af05ec811fc9119acec45e4eeaf1dff8ce01ab54929644faca63b782ebd9769c136c9829bc489e6811386caf298195632d10ca9c6e81b3447dcc1a613e0dd1b0f0abaf5c25e60c173c00d2947312770bbbf30e721b73971cc7577cf80d108b32e5b3e914fb8548f87e0182fa615df0191a6dbe6dcb277b1467208664001988d9ae7016fb7cb943b203680edb0721e50535fc32c4d834a999a8b6452efbfd14e394f998e4b9486bb2a8fe938e8533c20bc730c45fa562fbae9dda4e1c6e366212cdc6ce4c91fe3ea77fdc288556c2cc5d66219f868ce2b849bd697020f0797b7caf2e223f950d6cc9821d561130a422c105a11d6df96e1289efcd1d0f6a8bcc13648df3e6af13e050826117a2888e2e4f76f9a1d2032cd4945d5da8fc3d2b069fd22e32f6833759cbc44a63740fb50d8a2875499264cae739f4871a9a77c756609c284c4cec562385595666655926c1fc44e152195a3a06929254ba14b7c6461750575dbc5f90b12b21cc185e3e774184ea284f5adbcf88e66a774940d72c734349f70da21ea1250939fb8a2c24f9d852da73217af9cd8c0e653740e93f84c4a04c42a355922059514407d02e8176253674e14612f22f15fd73a0e607baf2924186ab175de00fc5678b998ee1a4067a03187fa4c3a3cbd49c6e5c6220b0c24aeb272c197ac455603590ab88230d553c03080334ca12a9a124e0eee68544349bd3d7b3630d09322291363b24d79cb61ec191c4d7ec997d3dd432147935809eb484807213798458d233e781380e93450ebf2a9da0f65db7715d04c84dc37f06aaffa0600af818854fa40382899cc6942807e9a106dd47006419bc9b84f213529809bc7c32e45df81d617e28393acdc124c735217e5946736f34bf06cc43ff6799389f467b2522607a914e06d8bdc52f0d04074e5c4449a9c22f731dcdd668732bed2d682f80f9c83cc8847a007106b5b564865e24d49447a9bb0fb8c4fc3ed827e51c8f1e24e383468aa265106f0c9197850b61418355cea14666832abca23465f63182d3104b54c37af59c7f6318a20095ece378123193577eb5169db6c883174e9a9f5da326839720c9b0260ea959bbef8651062c9725f527f9670181dc70e4f581bcffb4456fe95984afcc7ccf101089c4165e7905306f382c13704ba61718f2242dee4cf460a85b9810980e5936a3864dd409aa0978a40b87044b5b7045807492a318acd30f932243ac5062d73cd438c68063c85d38ce5592c40730bc1634e6706caa33878a6fa961686cce8ee3126a97b01641b32c9b63c8e208718358e3a4324501f8c812a22980d9d112564028151b54adf4e23e83049cc2e6d20c3b69fcae83cd68d84e8e300e327386594751e43201137ce21c74949de6134f26a94ec987cf677228e5993c8bb85a505afcef476b884de904205a1862990b2cd4e62c8195958336db98629ab083d0360618828062ae588ba2751bfdae797545b20ee1a55039ec2e2b9b00d06a5333259d3d4c6ea2e1b08c84143869f482d5e46e91b14dcff69cf577093e1df06e0f65bfc71a46d25d1097550677ee3008a78b4601f2993ed7c0b069931758ca0a442e2bc81603d831615124c493a622238c33e8358e934ba1cd6f36764b136dc379b3891672ce2a603213b30cd7448d05398b674ffc7209940f00d66d53038b106e633f30e98a942fb3330cc195c4ab34dbebca26e8217c7653de8cc81783bbaadc7b56b8d995388ce8eff109d9c1d97be2fdc5ce50e36fed9048449407dfbbec9ff7d49b2fa5ded8e9d2161b9b6b0497f551a7bcb2dd756cb401ff38eb3883db15c74caeefc309e8ccd4a85ab9ddbd6e4a367929a85e49cf619c4d46e23a7319270c13441e01c30ae62a1745335e7dcdec7d086b579eeb34718f31fbbd90af10a1761eaac6d6791e1f719649c938d4b3a46ff69e019dcb75b28e918654ae3c619a38e60ee59abb5d6f899e50c7bb3194f5e237cf9784cc1c08d1d3ec898601f3be709862d822645b07bf3aa3bd9110bbca7873297b2a7f284d110289dbde62ab3091dcbd87ae17d52088a1181ba704d13daba124d159c725ef50c8556041866b9ebe64d33c604af3ed11c03e4e781bea11c51800cb8480c661c82fd988f704bca346fbe60b8cae60ca7badd7e94e41ec9c910bc3b79a949c841d14efbac788c2e21124b4219964c4005be454cefef3191b9434fcaa712209af2963798dfc8ac0f1356f9af084b7bca210804de27f777336b972649973ef8ffc2aa22bb1900076346246b396bf54f43a1508c343c5be46a19b165c3a2801841cdd8602f497f85af4c65e640bb55659a32e0b90cf867e23da266293d12b736a9a81cd0356459340e53240b859105f205d9c288deb8849576dc1722406cce7012bcaf43ecbd18f6496f87dc420da7f6c45d27108601edb8e139bd575c27c6bbe66d15d0cdc062a3b90d0ab23e59fd33680eaeb78ff9ec8e6017280fdab2e2b07d15b6068268f3b0608f9c641f632a4e6886fb2efdbd1cd20b60ee9906cc066c3a33cb41cc7d8331a10a45c48c71deb80acd6fbd2534e6ffbc689301d4649f4f87c250524f6faf5548bbd5ba66c61ad32872c71c29d90b9fe93390e0d774dd07fd8e307ead4cc3cb15899397b2ae3341b2e6de0f2d19e3027e5bc1af70e48e971796e13c12ecb858b4833b6497fec135efe0286019136c19b6893b9527a7f6ac86d007b6dbd3dace24b607764c6ac324fbab0cc4a6459403889c867473ac5843f405fa7149dcef20e9b651f1dcfa3714c6a02c0b22ec6a31800b0456a217ab230ce32dc3c62dcd6e24daf4d9103538980bec3584a0974157f0d89f5142fb619c60da6cc12463bcde4b70a53cfa8f01ac04230832e58fc1cd78a099d09eb7665d100be58281c4f1a1da26783ec1bd50e479374c3b00dc5416d23a130a13c82c261d8df2257b0609b8de4a839271b9ecd6646fd91c864b6675d305358d5c4af03469724a04a60c370f4bcedccb106fe39ae66eb06518635c6462ec0be0c8f65667891385ff4f513e4ab1bc307b015085f9e01fce9398565de566f2102dce90a7ed62cb8e6acc7b2513808ced9742132df0a5b4d7352b9fc10b6cf6871b380660acc59543c8c82987c5aed01a0ced2af5bb1adc2a03637e30dc8366a5f71b809a64c066379ebfc3e466093b152b66d99d18078404c1177d3188d6bee3e3906e98e2663ad84580cfef5b26b9cc3f46b9675199abcad69291b5b0594a6645e1891dfcac0276b1c79df60823481968dd0ab66f62e4c8e2211ae0c6855a4c9652b121cde6b94e181401caa60b1e88ad2857b64364b0025dbfa5749d006800678a1e97988a24a3328d22d5095a124da5c2a1f10a8872d29de6862042790f885310270343c8ed226099cb85d18601960b328e22e70a430f9ce800f4bfdbe03486c803da92a6796011201aab65146b225df26c909d6931192d20a7e9406659a86671a21ec9e80925b062c7b86d69a605d1ad8005ae4e1eb0cb91003a156b01524c4a6ca3e052c504208ff82bdc878c54460b9b12610110770179cbe0602b43244dd72e202d58df887ec6746bb8aa1e3ee17bff3c8a06ec4ba8c38ddb8eb06659b04fc44f6051980fc26ddde1324df9cf9021424faccc701534e8e0efbe24e998fb14aaac19fc09ba86108b25992b40c736558951129d315e136b448b9825ce378982cec1f8cf3441add33f6e212691df8d7631009a9a2c226734a3a15db74a4014584deb6a043907bac4af738350ae6858ab82b31531d4ffbe83632c6ae8050f3c092a0820cc75a40a8dd1272767a9488a226e97b8f193246d08d42bb58c630230aa1ab3adc26d2c5dcf3bbe4d62ecb8ddf9e6846d11988f5c451c738f4805dfba9e13444430765cdbfa4dc967983db76b62e14c52b68706ea6e5c675942cd05779044be3cdf52768c046c18a31b012d3be49ae24724f3a1ad0c6282c9cd1ab58648f299b588613737058f698eb637f491c909c46ccb2058027e3fd038e194dc8076233b370cfcde537118abd8b16c16d3586be43f231718957d8e2de4845acd40771a32223d65e6f557b4aa06d3aa11012f198c90c4b7f63b43d0dca64ef32341a20fb604bc06dae7003bb3099b2cef37200fb0d88c02afb1b66c8a061527388aa76049d70fc17b314c422ca255491fdc761960ccd2c649f5fa8dde4e81243fbf1c025d864c9000a6320e79f43499246ef680fb496c668362063787f8904ad1117c6378fdb214703d8792f6df8d3e086f73d2dc9480830cc7e1115e2c8651b298c84c8410646d2f3ddd0a417833ae12879ebd027895ccebd3f2cbb0a4fce41e12830ca8af646f09f88b62ca3b305c314262066ad9946047b0e10053c68474df760abe63d76556b54ab05982d15521704d752409a326c01c548234fd8434a66cee98b96c994299860a108100f9cf747b77f60ffde41b022d896975a33801ff71743d8f8c1924fc400c1f2d25c78cc09b24d50b9ead0316c87500a3a311e0aeea9062eeb00c06d40cf8074669e43a8212edcebc86b072f9709e300f782905015cfa6f5c33faba07e4b7a1d492146106c5a3527c8a68233beba39722073fc996d717e93c43d31ad233c37e29ad68e40f2dde114ad20ca189943ad82cb2c4aa99fc86265cd9e529bec8e832054c17861e0392190e498f772705b909006641a55fd8777effb76d91068c12bb46990c9fc6f6334bf449dc168a7689ea728709af013185dc634109216950e2bc40219ec8661e6f250b981d83c3305bbd25cc2ed74609995786699346c5a989e7a4d13387d83bd51172cb2cc6ef7e434583ecc5e666d4bda20ca9437a0358d736249338d16c0191342fded01c49e76da11f09c075e3a9fbb74b225a36887a168cb4936c5b11dd9f39a3fa46dddbcb19e218ca4a2233c4e51b3c5504d4b661f042c2ce11436a4b706d1021555e7cd0eaae37a6808ac4a5dc08e4958af01e369e405916b30478828c43f4a953735d98be813004badf04711c350308d888e6b190b2dc001e136b0a91162c911447e21402a4157933895df7a05130bc8db68e0163431cb63bab0e1c20b9d927d0c43099db246d1f81d0de46fcba91f03192e33c6514c87c00605203fdd0be34a030b8b4f924ae3347b5255e1f4ab10309a1e46c27320e8e2cf606f2013a4020225ea17271672079a61942d9a08f00014157daf54804813cc284564ec962961a8a99210647cd2568bb497e70eac4634a5a7c9da6ef22d09e7e9fd43a735820a1d677685e0d0df9ae2e8f18e0846ac7d4c2fb54867cbc3411767dc72cbce8adff3a446fbc5359b21aa9179b121891924be912d272b16852b2f04f8b8de37e49bd79c43c22d1f7a559e64c710b781b386f9261c13241ccd12c3bc65dc1bcb746af41f1e10aba0e7ef86c1c5500d59cacc7d6680926a636fb3470cb8dca7ea71549ad5d4fb047202561fa28d1b15a5cd99abc071a56aa72530a1f80c88edca911115141d260433c98d08227927ba2afe44dc1e358d078d9d0245b3b82d426aed83212b30c00a21ef1365bb90aaa98021c1df4460356a4c22a2794a3629c658a5aee76785cc166232a11da8522882269b823c6a0276880c251d400a3a23303f26384b5003cab2ebd1408cac5acde34f09110b936f2b9e2580943460266d5a41b090505cfb1a78ae99c3901fcc03ea1023409c2f214126c18b16c4f9ad8f11204854707301f8438ac019a0aa0875cd714f2527c1114e29b389808c144d96d4035d5e0e882cf0d0d882380724b425ddc40f768f184b0eec92319668791e891e39801886c3a3a10c49c639f0548f6be4a574c392b84c78f22a62c6800834e23204cb2c9a0ccc6261f0797ab4076232f8ad66094294f280a447614a75632d2d7863c1104c39e9cab19338e354973efdcb0e4adfa6ddd14fc5a2f6712b80ddcf3a952c83988ac6578e8e51c48f7691039cd9c2c6c5bf6ebadc774a3a22189596f3c73dde91a7de7107de83dbb276b9368e5e17c1e3239992008a66795567489a864e2725c409da1227e1cb0ae1c4ca2c9a2dc95dbee0755d809cc646a6ae9662ee4c924fd32e79d2a26cca3384ce571f7782aa70a4ae97c47918c22adbeba9be5d834c787da98d7fdab27285185106b0cb0866e4fe6476179af8a5a66c23498bb58374577f3b105c44ab92e9364554d56c6638e9b80f564068da2e6c3151239194d1a20d60c8b7a8a2862316011cdccda53b403a55a221dd16233c084494c73e7926706e83a00ce26bba650e7e774ef3687f5d30291e67a42b44d14692e5522583a8c988784609550a94c7916409f32cc4e203409d45de9752b43840d8e54451aa3bf00d111d763d9a2cde292319736c486a6b147de54f324755763f048bf5f309c9100dc26d0a905142986aa0619bfe646ca12768902cfa1a09cc187ea524641c53f9dca42d953a4d14f9817aa24df02e92e7f62fa95cc2c0e8b252d0f963df77e139f78d9a8e7f788b839c3b821002957904c06a0ca00bf83a1869292b0baf6f99e1ec28e225293211845c81c823f9b705dc72227d5659d5044ccf18fbde59474709cf189ea551d1e51380d97c617b4c215da4ddb68e484cda393f3221124ac89c4130926b4244cad62b239ffece17215c34de226c6c33411833d531e9f9d36440e9709eda63d866074bd09cca4c21738822b9be93b5afdf35f362d73038ef9a96f45781fbf810acc830c8495409c305289faac16e334a1a828905cc1aa138f98ee7a204f89c4f61e2a898909d68f573fa4628dbd2fe122a881cf85396b71ba498a24e66a9d52d88525537459129264ba61069040c9eb2a39df18ce2ce1c2b12380184e4fb0cfd3d82ca45601dcad409cbffe37cd744608f20cd9e158a16a583f5deabfd0b314985e664caa27a8954827a276b86beac02e3af802895c22652b8a304a30409926c958d28dbb201930158c33342346f5b04e8b1a70c911ca716be8218dfa64253bb9d4ce97261165894021e5e0b229fb78858117d294324466ad734fdc49867053c4e948680f0c6809796bb2041fc02931ecc147babf5d1c4a4a0be52d77f446a27a09964885f40f3a0023d34e82b70150aec1c00f3fb86b4b12323531a745f32d874393040cef9833da12399aa3476a8b4ce8e66bfffe51c42871d6721d90ef1c626203a01cc4b14b991aeadb3aa233c63f26cc40973b9125ee5e22d933d699270609d61e0cea40470be50c358e3b0dc3f1165b6ecc724fd883e4c58410c00fe0cf87ad49221daa3f0715a313977fd33447a4d5f45907039fa9e565463092a4fc85498e310d0f4a04e19f0ab1188db8bec116a89c914947a71099864c0375441d982f983d5bb502088256c1922dd30cb1d51a8c3c459d12594be33c43a66632c0a9f6501f1cf6f90b9f217090aa4b4da932e1066059a88bbc87e139a2a481e43f953ac122546b0f31dc6d5e70b906f16e4a375ea4df834cb2c31ceb5441e39512261da75eb18762cf5c46ae3925ddc86cf4441c93a660f2127610234e39485c66baf0c962d762999549268967ed7c25aacf4550a9f8eb146a93f59326b29c122505a4dca2553897100f3827c12133a11b5ccae3093999cd6fe47181bc264c23e7a2990ae30e392828a70e65e43fc6947cbed6ce2f274aed56799fb5a982a7ce3469083440030e6043b3038aa0dd63237e3d747631fc1b23ae05143aa3202bcf2c055b50c2f8a73b7d2cb8ba17f724b39ec56635e4766ba0984749d48fff9b1c27cc36283d614cbea228b3a8da1f48811dab8b07c13b1d3119623471be31213c867c81cc630850468222d358d64c4fd221bec05526414a2b25ddb0ccd4a1c9b1edac827e09fc0c8a0d64799e454f23f032aa258b964726e8a7b1e36f330b91158c4fe771a18a05d837147a149c51e4a9575eb39d78615471aa19c5ca4ddee20a69a241a7b612510ac1bf35a6166b6a69b21f771a9c84fd37a8818d11462262221a0f43b06ae90f47de2e61ca208c93fadce2b418640457823329e48946120f29c69b405fbc325bc4b7fd374ba0b81876aa677c1ea57d8009712abeba1b686e3707f483d4f38e38a51de82485fc7e6b1525ec17298862381492290d467d971c094d0056928cca168943e40ab43e409720e02635e71a089d8bdcb5a26891c04a4294cfae0c04bca6f831249c2ee5511639fa02ef3a31cb00c8c9133119d2187b425695c2c59a258c4ae93c15c6be03d35acd3cd7f3a32b62984c20d1438c02a66e61d461031dae5470f6b8268d2680beb11a798c6c227de50af06e3352d3a0cbaae5b6410ca0921cf2c055b29910e263d2b147d434b739513442df700312af4e01cf11ab3b7284e8d770637ea472db451780d469009cb76549e3664692b05938db303007519a09b26e25e032b1de02d0b6684d75ed67e34cdba9984ae0f90a31098cd48872832cc32764a628ecb4d71461769ca8f851cf94c43f099ef6e736bda255062537753984882710b1b908a1644b44ab2992eeef73243524d5440b3bdeb3846376911406198012d827407196c29698c08abaccb9663770bdfbd85e46242d1a1ce4a0a31f90e1c476d7331b4c19a468b62473c1b9c766421c314c70e327330588f7acc12449841d664cf2f1d7c4660a3ed8ff36fcc6385b310a9ed4ae01a682df4fb40323c7aa57401942147880db83e41104195b95d882f6869022cc752f2b6b0ccaaf9ddf0c916944d697ee9b9dfa4d117c19535c923406bf00c8457759d197b281b36b6239b72c583a63653a55163aee0de149e8ce24f004f17dc169781e6a7b0d7ee6383787f9d1d4491c285b64801c276d18340eb79a3bf3d9c9893ec9be5b99105c4b234d35c289cd57b18a7c1f87e667e19e1f960577660aec9d4919b0690b91d1f236ec1285ae027e3f639196b2ef19e70b706a12a344410e5cd92ccbe96a447d86884725d1c288c9a3488a82d9cf74115a5019fa4fc96d4af19a1ecd5a354b2486ca3f900b9e5c82f62ba132c4301c7070c92a160e0180583611a8e4764f1be251608c2aa2ae40ae31620d53a4ffc624061f786dd76582118e4aa3e84fb20dde08c28a7e6b806404f4a541347b5b417c9c77619558d2b19715308c8a3e8ca6863c844620f6230f3ecc1f324719f6ced14821433ed1cbc9a65847c9f90660e16cf8b20eca24a5be34cfb6f22b3a22f0d7e4a52222dc354c1812a01e15ce9760f4a3b0d189733214900cc3f5f38219d0ccb1a407e1de088426af26a0aa0c65dc33d9b94ca835e336eb9c6482fa4768219e8c4462578f7adfc1cb34d0c124e601cf2d06ad5897fc977859c60c4a7a68c62859c6b526f81290e8f7171f39bdd5640e33629721760c333d09341dc58ff025de4f2a64e07f032d51454d36d7b92c59aac266436694648f1ac7fd49c825c1170999e98492b270a729888f52bab4d989167495215b937094212e48a84c8225bcb150909766e3b20198bcaf78652d91464d2b40514a7ac4ffec87c71a4f9ae468364ba5c64aea5741fbab982fde781b94b386617d320acc90a6106f5ab30d1af614759a8d826e4aeb59d40f68ef17ff77f10a5068760f83dcc65c4353031df89a723386b28a42bc6f6515818ee4f71f2a427f8ccc552b99df3859a36549aa018119dcb0f3ccbbde65785694ae16893376ba13d04de306938449839fc39ab87aee4653760ab8db44e946b5ef74b1ddf0f6d1a45890660afffdcb820c9136379e83864cb908c714df3c07678b8f81a075b06b37b8bb4e37434d3658cfabb96a35129455492262ad0b956c56f095fbf014a16dbebcbc42e5d56d8699ca2c07142bf81cd0a832c1f345c847568df4208b4e5d23b8a8a83a63817610bccd71ec2e8371298804e40f05b58f068dc4a4d2893a9606243510ef886cc7b0e748d8a3d1968e31ac0ddc90608b6dde3ba7b2302799906463100e0393458d0bcb85ff90686331739eccfe95e13cb1a9954d64a5910956d0ff0aa070bca356f7477cec3ee44126935c8ca2ad66e1be80649e605731f04bd4ee3b251d78a74cd02e0e16684c92abcd9b8ea906e28109a84f84514fb2698cca4fea7379720cebac267596c5a42844121f54910801ab7aff71792a8ce85521c44ee63512021d93ee868609848ce799200098a18e28e11f947851c6f304ca5c907c74fbef5db2f490c2dbe40c044ab965b2b2235496b9352488ce4d67253e9738288c3c148e37d93a4db1808cf9846841b0d0d91ce114c37a05ba30028da31f6d8df465c3a60119cb01e326d9071daa2335a73cc25d60ee37249d94997d872681f8b0630c630033ede045612198b4826a247337ab00c4124136b63009a3e600034999c48cf33399f296c1e2631e398df18542a58a32d324ec1eb2cc1c5d5f48e61085a082e670d01a1958772a1e15939f2eedb309f42e69deb0677a81f5bd7127a0aa185f8b47231182fce76a733d20175d655add4d684f8f162b3a758441eb152bea308fdce33cf7972c892ca89a3154fa403f336c1a6f161f557407309492b28f38b580d80f43562d484d97c3de689b49d48e4f143bae5a6666a34094d5324f3f769cf187ec5a0dc853669900ca3f5ab4372612176a9c8fae81642403c441cf28cbf6fa68386d9bac8dbda57047bb42930d912e00759a64ef9eed8d09198196c793751858528176c528300ebcc7cae2457fc3daeb39549b00fd6256e21971dca25877c070b5d46241ab2f3c1ec7afa65697804d16de7d9b345f585e4d222d9c3084e17331098da59324781026cc7764792f9ced9a4dbf23edfe0b66952511f34d94fa2c01271fc9d6b30670063dc45805a08ad5da259177a640d3bf6aa7a26d841a6f0b66043856e46ab2cc212014226218221c8c8cf451165851d64cdb208510458671e5418b10c1e458c61268f9084330259cd1240e423cf1b607462fa30abe0888601b4b8b9135440f57658b8a704012081264deb2ed55ab7b57360c7e54e1f61a4d7cdb9cae0c990db67f88a09f8aa32a70a135dd6c802995d450e01867a198cdb87f4c19eb08edcce52355f986da8aa0779b32c7ab230c9145781432d902db818c6aea2eefd205fb2afe91eb9090c4662170261e222ea0e91ad34d5d6617e1d23d9a0281bf919f9d05ffe36239470c79f564981efd17744859b6b13e4e4d969900fe4480e3591b66840d236f7bb6c08f251500baa3cb2424205acca6c0d0861d1318b36f997334b9da55e987ec8871449c4ac1bdbe2f83cc115fa94d2266da6a9ba050481f3369b4b6c3367442a87029a36224e15d43b9698217ca124d59890f17fcec08e7800babb8af30e69e6c877dfbcf67361b2a35622923d39a41be52912b0bec9fcf141322790309ee5e0bfa006c91418de89f917e6ec03a3e7a4c350a36d95e3fc823520a130109a256a3219b4a7286f0219b108f92f4a1d155119646803e1c910ce69c23ec6b358c6e4760cb548797680039828e52c7a27319db52b0625047fd80ddfc274eba295c3a6c67929a0af2648321c9180a78514697b7c45faee463e4c90d2647eba179a9c238e708db0a44c0171739f677d14ee4337d164f8ae49fa0af1eb102464f9b348682605a7b627db36e731602ae5c59b8058b74f2084767410f11c92ce39fa1cb9ddd4ca1a4ab52fcc18631b2de6ddd676127c2ee03666cff6c9a0463f54864f03e848b64ff143e40f358b38201749dd9d01943f842cf756f0904ed57a46482b479be485ea43a8c065c626d20a9c6c19672c539b00b5e8d0c31879a349cf14ee9c130cf6319a5102249a3ae98375c7d9caccd8a0bbff3eb4323d798a88fe8286b472a5d2dfe2156611889bee3f6a8d718952c39fd99999800dc1bef2c300ca66936d3665d9f3429612bcebca44971523bbba5b1a6088fdc69ac9251905fc9206568601d699b7da518748028e756f91d3b869a34c0e7361299e42607c1632162e6c7035b001dccc4031312089a6a494504a4973638137cf51e3dd6f975d6eb5deae14528c100a26ba2d65eb3b8cd9762819835f759cc9db38a39dbfd9109eb8d090e1b470db2cf6be27f3193d9da0e6a9c07b8bc5798732fd94d7c754e209f286ddeaa42f932c3aa47896229712579c5d243b869e944f09ed344dca64dabc1f0e29c6514d05e9a52e2632da8d307991eeee731a68db544bb655b53a50b4324c1f76df018696a234db90460beac94242d5d0a11d9a400421b0a910ecce28d2a684149e7faa5a8838d6e4c3e33fab296c89e46c11bfc6da47d1261d90cf00e293dccbc0dc97f30313e5f9e08c796317571eac4f2c5d3906c2776dae7e06c9b6e1f720cd1924ccaf731c264ed5e2249918cca90a738804a693e5c830a158ad4e2a1330c10ee1852b5e19cc7c3bcd8de1ba0da89fe1b74b87a12610e5fb610178427a766aaa9f9242c35955078f0c0b6d419e4ca1c84d491e4a996ee13292064746635ee0da23b8ef07788b54498974131fd215f68516e618d382241267c49a7bccadc572752fdfcf70eb6b124ad4fefa251c2c8e367639c97e2b4a46c59d3c481820c92ae909ec2af983708fbac78375a302f20c72768bdb0ebe8ecef49e721d588e3b503e5b2449e63ab306b1d06a61a167ab5e429db44630b7003906d32be458ee78d736361a86cc1c57193b6fa0d74944d913eca86e41384332c765df6d8c8af6874ded8e3960df0ee655668a65f60f13d8973fef6f55320213cee869460ad5b8b302d11b409e9669e9b6267e140cc82b78cfbf51db31491861de0107085662998d5c1c72d61984cf39cc8810f2828646f48c1bc0c0859d11751213d86210c1a252fbd6541321a1dcd4a61e4751288196ee88f989c0f925411b17c8fae960a0a65304bec4a33ca916c1045aa0bc474c01064ff64871dc7deb91953a40bc7e3a9587409b86d601cd19cdb6b181236d389d40a2371586158e8e6386f99d083764b1619201af94fa349b80fb78508a03bded802fb036658ac32ef48479ac4b8c86f5ff5b512efc9217613db311c4ca6065829ae7fadfb1a929dceac893697d9ad760c008cf007afe1a6f8928a976bf14c21a4d3820ed035b92a364b1bb1dd18c4092f847eb62d98a658c71eb8cae18a4f2386f10a2adb44021c5044183880329edd667a70c6909aa8490db5338092266513aa454cc68b917546192c49f320ea73fc9f04522536b875c3627d1f314c346f7332e7238bce517f5905dcf30e7375b513942487721fa49e40be8690f95e964b1161931e4f0c6e1bf083b856b663b602f82e895811c7196c8216463983ace5b2f00b844cda26a480f7cc31624e885fd185069825511d61cd77e7d8336e4dc558e32324c1b8893286cb2b4289898c30380c98395ab1f7833e69ac78e7bd954e0bd25eb376addcd0441666e38013b9d3a7a6b7b5d1d3012a048a9e246121c3b3b18328f76e9ba039d28ce5e3818ca446023ec9fcd71cd30e4c9119d80a20ad21341f22ed9b3c3845177e113e9587ff076124e9794e80469cf9b0246196c21f76c954fb08bb2a1bb070808650c53ab9b8befbd5e1bc4326e823a1c9be9b0528279304ef12355d31270d6315a9e439a210e0c600e15e65ae84a07ca21cdfc0608254abe12cc4914d194e09bd542559bc65e01fc408a438544478137a7f72cee15665297158804492b92aca1d048f9cc819a069d116c99f39cb7ad4f90dc56d86ce336d3af00140f6b2110df7d891784dd27cd0a657d2083ddf55442a758e0dee6e24a75db85c260f1321bd7c106f2a20ce147ab5c9e36cc1944d0e712b91a8bd818c95a471f8876c673051b59de2bc90c99d3d932820606d8c6c2820a6a5cd0d061ad31e73645ba3545283382d26439e33e4507996894f2c17a0bce560c991205d3d3c3b70d79c9914422695ab1c6aa835e3a6cdc6e6eaadbab488ea2197050a98f64303649b6b6e44641c714286de24461ba28074870c3128c912588df7240a3c398e68c3d0ab8e4b445f444e7884e1613652c3b0df04a51ed90c90e52e81379abe0a65184807a84bd4f92289c27ed186e7db22edd925c6b2c28d537bf9e53431006d076f4677f8e8da4c9c3a11fe52d3e73ef09b06dc0236361a844642ee3e611f03f0c4d113d36a54449c884dd0e4d672f06d8520cf1c75730b8714e614032559da5fc798318e198bcc44a7b1779c6da467fb04f19924557dfc8432d033f699002aded327b2c61a7b481bca73d733c8d62df57005e4e93f0c93291a8f92f2906fa868db38d535d9308bf8a2601c73813a05ea01b7bda58aa945ed8723bd9649df3cc80efa5c33330af186c7e832cd83415b3707e50b62b1524af1eeeb959cef85610bb2d5c65827d9e81d387bf18372d2e8f4dd6ee21991cd6d58da1fcc398b7a5366371fdb66cb6a34cf5860c2b2299ffd008c410e3da088a36546201e101e2d6b3141950996bda486860d98674c3ac2eade74e192a1980d2f1da7325b210dd96a798b7ba94f03c31937fbb79400b24cb466602518e953108da9c14732f30d4c1e6361772446063e74e51320ac6eee2989b86236bc9a3d9d0bc887b6e0406ee9a0794cf1e264a32eddfa4c76cb1bca134d3ebf8586296053324ce27c66b8714eeceb4bc501d95684452221d1a8d82cdf3653ac1f8606f386cdc3da0fa63659e8cfc48c82a8974c585225969bf01f52aa83719353cedb403e70f20fd523b3d3316cb4eed17eb20985002a41b327257becd07b6f308fc4ce1b46990a2e18c365395e75a7587e79624f3d3ff8032838e28e4af6021dd8f24e51621b841a0ae480d826033523751d159059e54b3bf7914aa532c68808a25cfaaa18a81e1db346890e39000cc24821ca94879aef7739679cad666135147fdc0c67be22bd25a408c75c71bac1817ab1c313ea1926b9b12c98c8a5737af4d71a199c4db569a94d7e13db7f18b29aa265130f3866863679084387f2004e2241798a7927157901b32f00e7c31ca368c89cac6158581b34ee36bc1dc0c9954eb703984c61c97d80709122881935881eaf4e590a4581b0f927b63236249d227522f20e73ce03d3bb87020887d82f59f1458bd0730396adf854485353ad10f46e926f48487f827e20881c40df207d5fd695df2da8faf5b384194e51b12d4297a02e16e2c72040f4e12e2b1221c7025ee856e59432e033f5703126254272cc89a5c9b15ec154ce2004ef93e215e1e5c1a6a560f4d09e5e2091e1180470c20d1d9fd96cdf39b39ca8a13a2350f159418712c91a22e9da70b8b30c9882ccfae47cd77d4ed87461725cd3c12094b30f926e46d341e1112609d241a99fe868072a0988f8ca2c27838968b50468684f95947ed43209fc8cf0061b5593104476e83a8bac1100751357751444afa32085ddedd88747e5b348cb0fcf1664c81be256812c11238c117f1f6101059e28d9108d0091da2f22adebade0fd080599242e4efe20293d0b560c915a8931044257a265f97104057e35a119d4840996a0b78d20c1d12ea81a48568c209a1bfceb2ee3a0511545466e771a912c4f8ea22f43918ca6787d20b389984fddbadd90ca6041365111aed1806378832fb92e0c9dc7a9c62e46e37709a2cece0960b4d66c90ee21d30e0089caec337401caed1693969b347cce2ce397661c9e72d033a77c1206297e2d9a4ea08f4127443878a2c6b4e21fa4c661ca3c53b9cdc15cef9e2e7defcf166ef1f3f502611c659fdb487e04ad1db3e9517f24bd7aa9b934e31662dda9060ca7ad0024d8aab0b19268498886ada0ca0322001dd63b30e0c4c33b4018d549ab842db30b5d462c1b052e10164e76775b32166c350a53bab9c62bae0a60b9d14a4d3302f0ba73a09774d124d080c8e35061581c0f412700ec8f61b71a13297ce7a020165543d8573aa56d5b19888382f08a38cd8c603323b34e61cc55bf91fc58994603293903c25f61343906dcb2ac40831609ae099f3441b4e4b6b832d07a00928e934d50c53840e972c0bd6006249b2ccfab0ae699a8589f249bd7761799f207a866902b2e0c430f933639f64614adb3cf72c7c616d1a2a291d9af8f96aab14270c2c1760c21dd92f4107088973e1ead067c9355d886b449804aef6f67d78f1c4a9058af30f9cb709db3271c184c9fc317f011cdc9f87f436326d9660d271ca7c15c5e294c5120ca444123372898400ea9e339cb8b106633f5b536e62646f3187e19b1e45562a88896568314533df4a46827033a2d41e859c742e194744760c9d8bbd1487ef8bb825b4272a5755905906b446415686d325ba124032a9ae053d7b35adf332e7123987adc2ce316d9b35ca9ec01e4ba411c6f4c21177947c2f4f3309e9ad48689bc98014ce10230c71e2c46d8d070538c7542c0163198985145461a9639489a6707238789144a67a93588244e8e22c99d52c962c726b14ec70f71ebeea902fa454464197246bc3b2c31bfe85eaed4491087a90209230f0897fd8ed02b8b2bfaa7764c1403a81eebf1874df9a235207722abadcc2d8325790e5880cc8fa0d6ce5c2281b507f816db8286f73306730e8841b8a48dd4cf3663d9b0af9f4276318c79c5ec5ef6904f99eed8923362ab8e6b3efc43941183e4a799965c50f11b74b54da4488258f93239c952e7027b7d882454fa7320df4e05c1b8071a1fc52f2e19d3ed676803e453e09029c43840d092901ef2501607ac8e2cd21b24dbe7594322c94cfc0c80379fa981a4ac23e01281cca3b1bc0b44cb0a6c20955a721a03b92632b40c90d20c739a45e61df34321c2798ecb3004b94edeb28e5c93d07492dc02aab3282b4eef76def0d3865413e1152acb04a1c9c74990a49523a17987988258bcf1721a94001678b5acc62780e80a899122421eab17b4ee7dc214539900e1b9bb0d5196cae4ed3341d80738dc3c0cfb2df811b4f485cb88f6f700b319d7a70c8227c5a3259998e1e54acfb9d219b50c54c8e4603e63dcb9b60e96ee7a326fec260f81084098a4e3b5a8815e61ec82fdb980655a1bbe65484592693a15f029116e217608c9108d3e19ed27ee56100d25c19850e65ca760b10485978bfa6db34eadf625e1eb8d4125f0973502fa0476370c14bf506d87c8298976f866642a1b8af62e8b20c1915e27ef3ae89e25c45bf6a121aad566c75120194fec4858300314c438006e6886ad003640fb02808a4e5cf221eb21cc29a2ec1cde49492f3315317d381a4c606bd95124cebe40c60d604ba64c9542ed5ee4fbdd8681884592241aa6f00f7b5610fe4c5d0a1421be809390c38027d65ae40faa4e6f44d459a7022d3148c262cee05a81cdaefc000ddb66e96f027382254d0563523be04094cd836b0d9007737a27d8aa0728e9d14845b0e78acc67d0bc1a774613675834ad25ea3bd19609c451e45f70868ff79de1e25f610e75c208734e60827031b5384ad00c7937af8535ecc9230302c0a3bdc28c38e09f444e43711883cd473f03d129adc060cd09c04cc8be438a14351a533d6660e144a9108efc1132c19e2847091264b0f1257c23fa8db0a1328c0914c15a63690418dee9c675f938f7e88b7b2721cc67d6de0b80fe91dac675ef18a1f9c2e4b344c18c644c22519be86d9083382a3adf8e60c31e6aa0905c1d13a8b9086ae74bf11953856266102090c823748f765fc5a447d463f515c48c26c6ef3774279478791c9ad7e8c6e2201d2f60968582584b8a93f21172389b9dc867322b50139c7a8415ce3915246fdf51629049ce50f25cbbe613f5323723c2ca84f6543f61dae7f12ba048a828bd80e68cd0999d430628f02b119ef5441ecf89b4f015379564856cda38a1bd088a6547c75988fa62abf10bb8a27cde87b1d78b78b62126202b886a6d112234809677f25ced96dae2f241fcf03deee6b13b897fff4ec2ca736fbdfdad072419570fa08ea0c726c43a6eae12cd9cd561f39f6ebba03cee49bf8b38cc8e8530c1625b503c2bee53d1d8d5e095118b04cc0217b7d9e2f2f668ce21cf4290a5a5631a3111c2c12171153c1906363182892e948ff3f029e4b449e42d03309ef597a13b9cc9627ce86e052727346e3e3402f3e5667e7513a8a3878aa16ee4007e8a023741ba551e919fb8058ce3460db375e8ac36ed1f2979e07e3c3ff9433c590a7bf421f58791574cd60f49e7cc5666ed1a14dbae791b39c10fb57400b5dcd2aaa4cd0a47df06c81de60870b60b37541d877c8b207c9f03ab41b147d376783a46825a27d065ca9a4661f7b2eddacee62716b978a8eb7fb68f7a35022778e9efd89a4cf39667ff3cc1c62565981ad060433b5b565f9f70888c6a9878d486521a01ed90ec9651195ccf24e3370bea12a429e7e0580684f596b690aacc86646c9ad1f1a76cdb931a19b61c4030241a58915677a93bc47ec4489b0518594153ce330e30fb1bf32f0a394cb1c41ba6b2d09b3ed212ed1d19df43a30f19c8dd4007611a16aef9661b16c589f58e613b299b92cc8e732711a44e8e2fba49da0cd4b0ebab6113bc4ffc757a995d117fd003d9ac85666c17403814fe6e9a2070155cd1db20f73c0b7c6af7b3368cf1c4bae7ace999781544769f705496153b600cb0c402e6000596944c2703c119309cf8dd38e122ed92f3a9b1bd93906e816d1a78aec8e224011d089f307d0d4efb21920aa363f1971091813591b709dc29d72b2accfa2041ce8ee388c7b01bd11976323a6634e8ae8606eeb92d5c911836163e72d560c
private def rightMask : ℕ := 0x8000000000000000000000000000000100000000008000000000000000000000000400000000000000000000000010000000000000000000000000000000000000040000000000000200000000000040080000800000000000000000000000000000002080000000004002000001000000000000000000000000100080000002000000000000000000000000000000000000220000000000000080000020000108008000000000080000008000000000000000000000004004000000000000000008000000084000040000000000000000000000000000000040002000000000020000400000010000000000000000000000020000000400000000010000004000000000000000000000000000000000000000000000080000000000000000000808000040000000002000000000011000000400000000000080000000000000000000200000000000000000000000000200000000000200000000008300000040000000000000000000000000000000000000002a0100002000000001000000000000020000000000000000000000000000400000000000000000100000048000000000000400000000000000000000000000000000020000040000000000000000000000800000000000000400000000010000000000000048000000000000000000002004000000000000000000000000000080000000000000000002002000040000000020000020010000000000000020000000000000000400000000000000000000008000000002000000000008000020800020000020020000000000000000008000000000000001000000400400008000000040100000000020001080002003000000100000000010000000002002004000000240000000000000050000000000000000000000002000000000100000000000000000000000000080200000002000000208001020000000000000000040000000000000004000000000000000000840000000005000000000020000000000000000000040000800000000002000000000000001000080000000000000200000000040001000000000000040000000000000000000800000000008000008000000010000000000000000000000004000000008000000004000000000000010000000000002000000800000000000000000010000000000000000000000000000000000200000000000000000040000000000000000001000000000000000200000000000000000000008000000000000000100000000000001000000000000000002000000201000000200040100000000000000000910000000000020000001010000000010000000000000000000000000010000000000000806000800000080000000000000000800000000004100000800000000000100000000000000000100000000000000000000000000000002000000000000208000000001000000000000000000000000400000000000000800000004000002080000002000010000002000004000000000000000000000000044000000000000000000100020000800000000001000000000000000500000080204000040010000000a000000000000000000084000010000000000000000000000000080000000000010100000000002000000000000000010000000000000010000400000000000000000000000000000000000000000000200000000000000a0000004000100000000000000000000000000000000000000000000000000000000000001000018008000000000040000000010000000000000000000000000000004000000200000100040000010008000000000404000200000000000000000000000008100000000000800100000000404008180000000000000000080000000000000000004010008000000000000020000000000000000000200000040000000000000020000002000000000000001000000000000002000000000100000010400000000000000000004000008000000000000000080000400000101001000000000000000000200000000000000000100040000000800200000000000004000000000000000009200000100000000000000000000000000010000000000040008000000020800000000000000000000000000300808000000012400000002000040000000000000000000000000000000000000000000000010000080000004000000200000000100200000000002000040040000080000000000000000010000000000000000010000000c080000100004000400000000000000000000001000000000000002001001000000000000000000000000000000000000000008400200020000000000000000000000800000000000000000000000000000400000000000000000400000000001000004000000000100000000000000000000000000000011000000800004000200100400008008000000000000000000080200002000000000000000000000040000800000000000000000000000800000000000000000000200000000000004000000040000001000000100000000000000020000004000000000000000400120000084100000000000020000002000008000000000000001002000000000020000010000000080000000000000040000000004000200002200000000000802000080000000000000000000000000000000020000020000064000108000000000000000000000001000008000000000000000000000000000000000001400001000800000000000000080000000000000000000000000000000000100000000008000000000040000000000000000400040040080008000000000000000008022800001000000000010000000000000000008000000000000000004000000000000050000000000402000000000000000000c00000010000000000000000180000080000001000000000000000000000000000000000000000000002000000000810000000000000000200000000001000000010000000000000020001000000000401000000008000000000200002000100000010008011000000000000200000000000000040000000002400000000000000000000000000000000000040002000480020001000400000000020000002000001000000000000000000000000000000000d00000000800000200000000000000000000000000000080000000100000000400000000040000000000005000000000080000000002050000004000000200000000000000000000200000000000008200000800000000000000000000000410000004000000040000000204000000420000010000001000002000000200000000000080000000000000000900082000000000000000000000000000000000002000020000000000000000000000000000000001000000004000400000200000000000000000000000000000002800000000100100000020000000000000000000200000000010000000000000000400040000040000000000000000000008000000040801000000000000000000002000000030000000000000000000000002000100000000004000000000040000000000000000000000400000000000080000000400020000000000000000000000000002000080000000000000000100400000002000000100000000000000020000000000000000000000000000000000000000000000000000001000000220000000000000000000000400050000000400240000000040020000000000000000000000000000000100000000002000000000000000400100000100000000000000000000000000000004000000000000004000000000000100004000000000000000840000000000200000020000080000001000000400400000000040000000000000024010020000000000000210000000001000200000080040800000000000000000000000001002000400000001040000200000020000800000010400000000000000000201200080004000000000000000280004100000002000000020000008000102000000000000400000000080080000001000000000404000204000000000000000000000000000040008000000000000000000000000000000000000000000040000000000400000000000000000000010000000000000000004000000000000c000000000000000000000010000000000000000004000000000004000000000000000000000200000000000000000400800000000000000000000006000000000000400100016000080000000000000050080000000000000000000001100040404000400001a000800000000800000000200808400400004010000000100008000000000000000000000000001000001900000000000002000000000240000000000001000000000002000000000001000000100000000000000000000000041000000000000000005080000019008000000020400040000020000000000000000000000000000200400000004000804000000000000002000000004000000240000000010001000000800080000000048000008000081000000000000008000120010000000000001000010000001000000000080000000020000000000000000402000000000000000001000000000000000000000100000000000000000020800000000000000000000000000001000000000100000000000004000000400000000000000000000000008000000800000000000000000000000000034000020004080000000000000004000000000000000000004000000000000000000400000000000000000100000000000200000000000000000000000000000001000000000000000000060000000000042001000010000000000000000000000000000000100000000000001000000000000000c0040000000020000000040000000000080800000404000000000800000000000000008000022001000010000400080000000001001000000000000800000004000000020000012000100040002000004000000000000000000000002000000000000000200000000000100000000000000000000004008020000000000008110002010000000000000001000000000000000000000000000000000000000000810000000000000000000000020c000000020000000100000084400008000000000100000004000000000000000000000000480040000800000000000000200000000000000000000000000000000000000000001001000000000000000000008000000000800000000000000000200100000000000000000000020000100200000000000000000000000001000000000000000000080000100080000000000000000000201000000020000000800000000000000000000040100000000000000000000000000000000400000000800000020008000000400002000000000001000000000004002000002000000400900000400000000000020000000000000000000010000000004000000000000200008100000000c000010008001004000000000000000000000000000000000000000000800000500020000000000024c0000000000200100000000004000000000000002001000000000008000020000000000000000000010000000002000000000000000000000000100000000000000000080820000004000080000000000008000010028000000000008000000020000000000000000000000000000000100100000000040000000000000400000000000000000000000080000000208000000000001010000000400000001000000100020000002000000000002000000008100000000100000000000020000c00010000000800020000000000000000410000000000000200000000010000000022000000202000000000000000040000002400002020000000000000400000000000040000000000000040000000402001000000000404004000000000001800000008000000000080400000000001000008000800000000000000000000004000010000000010000000000002000000000000100004000000000001200042000000000080000000000000000000000016000000201000000000000008000008000000000000044008002000204000000000000000000020000000000000000100000000080400000040000000000c00010000000000000000004000008000000000000002000000008000000000000000080000000000000000000000000000000008000000000080000000220000000000220000000000000040201000000000002000000000000a04000000000000420000000208000040000000000000000000000010000000000000100000000000100400000400000400000001000080008018000000004000000000000000008000000000080008000000400040800000000000010000000000040000000400000000800000128000000000010000000004000001000000020000000000200080000080000400408040280000000080040000200000000000000000000100200000004000000000000000000400200000000000000000000000001000000000000000040000002000010000000000010000000000020000000000000100208000000000000000000000004000000000001000000000000000000000080010000000000000000000000800000000000000000052000000080000000002000000042000800000000000000000000004000000040000000000000000000010000000000000000400000000000000000000000008000010000000000100000000000008000000000000000000000000800004a100000000000000100000200000000002000000100000200002000000400000000000000000000000000000002000000000200000000000000000000001000001000000000000000000000008000200000002000000000000000000000004000000000000000040010000080000000000000000000001808000000000000400040000020000000000000880000000000010000400800000000001000000000000200000000000000000000000200000100000000020000000000002000000020100000000800004000000000000000000000000000000000002000000000000080000008000000000000080102000804000000000000100010000010000040000000800800000000000000000000000000080400000000000000000100020002000000000000000000002c00000800000080000000000020000004000408000000800000000000000000080400000000000000000000000000000050040000800001000000000090400000004010080000000000000000000080000000000000100000000080000008004000020000000200000000000000400080000000080000000000420000000000000080000020000000000000100001000000000000000010004000000000000000000000400000000000002000000000000040000000000000000000801000000000000000000000000000000008000100000000200000100000000001040000400200800000040000000000000000000000000000000004000000000000000000000040000000000002002000000002000000200000000040000004100000000000000000000200000058200000000000012800000000006000000080000000001000000000100000000000000000000002000000000000000000000014000000000000000004000008000010000000400000000100800000000000000000000209000000000000000000000000000000000400000000000001000000000800200000001002002800000000400000000400000000008000008000010000000000000080000000000000000000000000100000200000000000000000080000000000000000000000300000000000800000000000000000000000200001060000000000010080000000000000000000000000000000000000000000002000000000000000000020004010000000008000000002000002000041000000000010004000000000000820000020800000000000000000002000001000000000000000000000000000000000000000000000000004000080000000000000000400000004100000000000000000000000000200000000000000000000000108000000000000000000004000000000000000000000000000000000013000800000000000000000000200000000000000008000000000000000008000000000000000001000000000000000200000000000000000000000000081000000220000400000000000000000000001040002001000200400000000488050004000000000000000000000a0008000000000000080040000000000000010000060000010000000000000000000000000000800000010000000002000000008000800000004000000000000000000000000800000002000000000000000000004020000000000000000000088000000000000000000020000000080000000000000000020000224040000000000000000000090000000000200000480000000080080000002200000000000000000000000000000200000000200000000000400000000000000000008000000010004000001000004000000004000000400000000000000000100000000008240000000000000000000500000000000000000000004000000000000000000000010000000000040000000000000000000820180000000000000000000000000000000002000000000000000000000000000400000000400000020000000000000000000000000080000000000000001800000000000000000000000000000040000042000002000000100080000000100000400000001000000000000000000000008000400040010000000000000000200000000000000000000000000000000000000000000000000100000040000000010000008000000002002000000000000202000000000000100004000002000000000000010000800020000200000000802000020008400000001000008000000000180000000000000000008004000400000000000000000000000000000020000000000000000000000000000000040008004000000000000000020000000100000000000000000000000000000080000000000000000000000000000000040400000280000020000000000000000000080400000000000400000000004004000000000001000000000000000000000000000000000000100000004000400000010000000000000000010800000000000000000000001000000000000000000000000001000840000000000004000800010000040000000000200040000028008000000008000000000000000000000000000000000000000000000000000080008000000004000000000000000200400000000010000000000020200000400000000000000000000000000080001000000000000000800000000000000028800000000000000000000000020000200000000000040002080000000000800000000000000000000010000000000000000000000000100030800080000000000000000000000000800000000040000000000080000002000000210000000000040000022008010000000000000000000000000000008000000000008000000000004000000000000010000000200002000000000000080000000400000000000000000000000000000000000000000000000008008000000000000000000000000000000020000000000000208000480400000002000000000000000000000100000400000000000010001c00002040000000000200040000002008000000000040000000000000000000100000000000040000000000000000000000000000400000000000000000000000000000000000000001000000000000000000000000200301000080040000000000000010000000000000000000000000000000000000000000000006020400000000000040000000000000008000000040000000000000000000000000000000004000000000000000004000000000000002000000000000000000000080000000000000000000010000000000000000000010040000000020002000000020000000000080100000088000000010000000000000008000000000000000000000000000000000080000000000000000000008000000000000002000000000202000000000000000000000000000000000080000000802000000000000000020000000100000000000080000c0100000000800000000000000000000000000400000000000000000000000000001000000000000200400000000000000020000000002000010000000000180000080000800010004000040000000000000800c1000000000300000000000000000000000001000000001000000080000001020000000000000000004800000000000000080000800000000000000000000000000008000008000000000000000000000008000000000000000000000000004804000000000000000000008000400080000000002000000000000040200002000000000000000000000004000100000000000010000800000000800000000000000000400000000080000000000000000000000000000000000000000000000080000000400000000000001200000000000040000000000000000800004400000000000000008000000000000000000100000000000000010080020000000020000000000000001c01000000000004000000000001000000000010000000000000000000040000000002000800000000000000000000000000000000000000000000000008000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000004000001000000000000000000000000000400000000000000000000000000040020000000000000400000010000000000100000201000000000000080000000202000000000000020000000000020000000000000000000000080000000000040000000000002000000000010040000000040008000000800000000008000004100000410440000001000000000400000000080002040000000000800000000200000001000000000000000010000000000000800000000000040000000110000000000000200000000004000000000000000020000000000001002020000000000080000008000000000000000000000080000000000040450000000040010000000100000800000000000000000000000010001400000000000000004000000000000000000000000000000000000000080020000400008004000000800220000000420000100000000009000000000000000000000880200000000000000000100000000000000000000000000000000000010000000800004000000000000000000080200000001000000000000000000000000010400000400000000000002000000000000000010000010002000040000000010800000000000000000000004000000000000000010004000000000000000008080000000000020000002000040000000000000001000000000000000000000000000000040406000000200000011100000040000000000000000001000004000000000000040000008000000002000000800000084000000000100000000000000000000000400000100000000000000000000000000000000000000000002000000010004000080000000000410100000000400020000000000100000000000000100000000001000000004000000080000000000008000000020000000040000000200000041000000000080008000000000040000010000004020000140840000000008000c0000000000040000000000000400000000040000000000000080000000001020010008080000000000200000040000020800000008400100000000000001000090000000000000000000000100000202000000040000000000000008c0020000040000000080000000040000000000820000400000000000040000000000101008002080300200000001000000000000100080000100000000000200400000000000000000000000000300000000000020000000080000000000000200000800800000000000000000001002000000c800000000004000000000000008000201000000000000000000000000000000000000000000000000200050200000000c00000000000000000000000000000002000080000100000020000000400000000100080000000000000002000000000008800001000000000000080000000000000000000080000000080000000000000080000000000000000000000200000000400050000010000001000000000000000000000000120108200000800000000800000000000000000000000000040101000000000000000000000000000000000000000000000000000a0000000000000000020000000000800000000000000000000002000020000000000010000000000400800000002000000004000000000401100000000000080000000000000400200100004000000000400008000000000120000000000000000000000400000000000000000400000000800200000000000010000000080000000000000000000000400000000020000000400600100000020000000000400000004000000000000000000000001000000000000000000002031000000000000200000000800200000008000000001810802000000000000008020000000000000100000200000000000000088000800200000002000000080008000000000000800000840000000000000000000000000000000000000000000000000000000000001100000010000004000000000000000000000000000000000000010000000000000800000000000000010001000000000000000000800104000420000000000000000080a80800000400000000000000000000020000000400000002000000000100000030000100400000000000080000000000000000400400000000000000000001100000800010000004000000000800000000008000000000200200080000000000018000000000000000100000000000002000020100001000008000400000000000080010000000000004000000000c020000008001000080000000000000000000000000100000000800000000840000000000000000000000000000000002208800000000800040000000000000a00000000000000000000028000200000040008000000000000000000000000000001000000000001000000000000000000000001400000010000000000000000400000000000008000000000202040040000000000000000000000000000000000000000000000000000040000000008000000000000000000080100001008000000000000000000000404000010000400000000100000000808000000010000004000000000000800000000002000000008080000000000080000000000001200000000000000000000000000000000004000000108000000200110000000000000000000000100000000000000200000000020108000020000000001000000080001000000000000004000100000000000000000100000100020000000000020000400000c00400000000008200000808000000000100020020240000000c0800800002000000020000000000000000000000000000000000000000400000010001000000000000000000000000000000000000000000000000000000000000000000000100800040000000801000000000000004000000000000000004000000000000000000040000008000010020000000000000102000800000000020000000000000080000000000000000000200000800000000000000000000100000000102020000000000000000000010000000000000000000000000010010000000004041000000080400000000000040000000000000000000000004000000000400000040000000001000000000000000800000000000000001002000000010004000002000000000001000000000000040000000400000000000080000008024000000101000000002000000100080100001000000000020000000080000060000000000000000000000006008000000000020001000080000000000000000000000000000000011000000000020000000000202000000000000000000000200010000006000000000000080000000000000000000000010000000000080081000000000000000000800000020100000000200000000200200000000002000100000800000000400004002010000000000000000000000000000000000000200000000000000200000000800000000400000004000000000000000008401000000000000000000080000010000000200008000800000100000000000000000010000000000000000000000040480880010020000000800000010000000100000000000000000000000001800000000002000000080000000000000000810000200000100000000000000008000000000000000000080000000000000000002180000000008080200000000004040100000000000000000008001200000000000000000800000000100000000000000000301000001000000000000000000000000000000400000000000000000008040000000001000800080000000000000000000000000000200000000000000000001000000000000000000200000002000000000000410000000000000000000800004008000000000400200000000000000000000000000000400820000000800000000000000000000000000000810008000000000000000000020000000020000020000000000000804000000000000000002000400020000000000400040000020000000208000400000000000000800000000000000000002000020000000010000000002001001100000000010c000000000040000000040000004008002000000000000000800000000000000000020000010000000080000000000014000000080001000800000000800000000000000000000000000000000008000000000000000080200000008000000000200000000000000000000100000006000000001000000000000000200000000080420800000008000080000000000000800000000000202200000000000400008000000000004120000000804000004000000200000000000000000000000000000000000000000040000001000000008080001000800000100040000000000000000084000000000000000020000000000010000000000000800000000000001000000010000000000000010000400000000000408000000000000002000000004180000000000400000000000000000000002000000000020000000008000400000010000000000000000000000400800000000000004004001000800000000080040000004000000200000004000000000000000010000000000000004000000000000000000000000004000000000000000000000000200800000000000040040000000000000001000000002080120000000400100000000000000000000400400000000800000000c0000010000200002000008000020000000000000000000000000000000000000080000000800000000000000000000010000040000000000000000000000200000800000080000100000100400000000120000000000000000440000000001000000000000200000000100000000000000000800000002000000000000020000000000020000000000000000000008000000000100004000000020000040c004002000000000000000000010008000000000020000000000001080000000000010000000000000001400000000000000000000200000000000000000040000000000000000001000000000000000010000000000000000000020000040000000020000000000000000000000000000000004000002000012000000800000100000000000000000004000000004802400004000002008000000000001000000000000002000000000000000000408000000000000801000000000c00000020000000100000000000000200000000000044800000000000100000000000004000000000000000000000000000200000000000000000000000000000001000100005000000000200000000000000000000014000001000000080000000000800000000000100000000008000400000000000000000000000004004000000000040000000004000000000000000000000040000000400040000000000000000048400000000000000000000000000000000000020000000000800000000400400000000080000800000040000020100001000000000000002400000000000000000000001004010000400000000002000000020000000000000010040400080000040000000020800800200000040000000010000000000400000000000000030000000020001000000000000100000000200000000000000000000000000080000100010000800000000000000000008000000004000000000300000000000010000020100000004040000000000000000000000040200000000000000400400000000002010000000000040000000000000200010000000040080000010000000000000000000000200000020000200002000000008000000000040000000000000008002200000000000000000000000000000080040000000100000000010200000000000004000000000000000000000000000000000000000000010000010000000000030000000000000010110000000000400000002000000000400000001000001000000000010000400001000004000000000200000020000800000400000000200000000000000000000001000000000000000000580000000000200802000000000008800000000480001010080000000000000000000000000000040000000040000014400080000000000000000200010000000010000000000000800000000000000000000000800000000004000010000000008002000000080000000000000080000200000000000000000080000000000000000000000000000000000100000000000000000000000000000000010000010000000000000088000000000000000000000000000000000000000000000001000000061240010800000000000000000000000000000000000010000800000000000002000000000000400000000080010000000000000000400000000000000001400000020000000010000000000000400000000000000000000000000040000000000000000000020004020000000000000000000000000030002000000000000000000000000000000001002000000000002000002000000000000000080000010000000200000000000400000080000000000000000080000000000000000000000100000000001000000000000000000000000000080000008200200000000000000008006800000000010112100000000002000000000000000000000000008000400000400000000000400000000000000000000000002000000000060000040080040000000000000002000101000028000200008000000000100000080010000000000000000080000010000000040000002000000000000001800000000000000000000000000000000000000008000100010000000000000000000000000000001008001000000000804010000001000000000020010000000000000000004000000000000004000040000000000000000028000000080000000000000000000000000000000400000000820000000000000100000208000000000000000001000000000000000180000000200011000800000000000080040020000200000800008000000000000000000020000820000400000000000000020000002000000010008c0000000000000020000000000000000000100000000002000000000002000000000000001000040800000000000000000000000000000000000000000400010000000000000000000060020000000000000000000000040000000000000000000000401000000000040000010000000000004000000000800010000000000000000000002000000000000002000000000000000000000420002000000000200000020000000000000000000c20000100004800009020080000000000000002084080000000000000000020000008040080000000000000000000000000000000000000000000000001000000000001000004000000010000000000000000000000010000000000000000000000000000000100000000020000000000000008000010000004000000000000000000000000000000c0000000000000000000020000000000002000010000000002210038000800002000000000000000000000000001000000020000000002800000000000000000000108000000000000000000000200000000000120000000000004002000000000004000000000000010000010040000040000800000000100040000000000000000001000000000000000000000000000040000000000000000000001000800100000000002040000000000000000004100000000000000000000000000000000000000000000000000000000400020020000000080000000000000000020000008000000000000000000000100004000000000004000000200000000000000000000300002800000400000000000020000000000001000000000000040000000000000000000200000040000000000020000001008000000000000000000200020000000800000000000000000000000005000101000200010000000000002000000000028100000004000000000000800000000000000040000000000000000000100200000000000020000200000000000100000100000040010000000020080000000024000000100000000000000000080000000002200020040000000000000004000000000000000000010000000000000000000010000200200000000001000000000000000000040000000000010020000000000000000000000000000000000000200000000000400000000000080000002080008000000000008000100000000000000022000000000000000000000000000000000000008008000008000000000000000000000108000000000000000100000000000080000100000000000000000000000000000000000000180420040000000000000000000000000000000a0008000000000020000000000200010000000000000000000090000000000000000000000000008800000000000000000000000000000000000000004000000000000000000008000000000020008000800000000000800000000000000000000100080000000000000020000020000000800000001000000000000001000000000000000000004000000000000000000000000000000000000000000008000000000000000000001000000800004000000000020000000000000000200010210020000004080000000000000000000000000000044000000080020202000000000000000000000000000080000000000000000000000000000000080000000000000020000000000000000000000000000000004000008000800080000000000010000800000000000002000000080100000000000000000000400100000000000200200008001000000000000000422000000000020000000000000000008000000000000000800000001000880000000000000000c00000000000000000000000000000000000000000000000008400100080000000000000000000000000000000400120000000001000000000000000000400000000000002000100000000000000000000000010000000210000080000008000000000000000808000000000002002080000002100000000002000400000000000000000000000000000000000080440000004001000002000000800200000000a0800000000108000000000010000100000000000000000000000004000000000000000000004000000000100000002000000000000100104004000000000000040020000000100080000020000000040000000000000000000020000000000000000000000200000000000000000000000800000010000000000000000000000c400000000000000080000000000000000000000000400010000000000002900000000000000000000000104000000000000000000001000100008000000000000000000000000000000000000002010020800000000000040080000000000011000000000000000000800040000004000000000000000000008000008002000020000000000002000000000000000800080000000000000000000000000000000000000400200200000000040010000000020000800000000000000000000000000000000000000000000200002000040000000000000000000000000000000000000000100000000105000800002400000000000000040000000000800000000000000000000000002300000000000000000000000500000000000000000000040000042000000000200000000000000000000400000000000000000000008000000000000000000000010080400000000000000000000000000000000000002000000000000000000000100002040000300000000000000000000000010000000084000000000000010000000000000080000080000000240010204000000000000000040080002000000000000004000110000002001000000000000018008000000000000000200004000000000000004080100000000800000000040000000010000000000000000000000000000000000000000000201000000000010000008000000000000800400000000022000000000000400000000a000000000000000022004000000800200000000a00002000000000000000000008000004000400000000000000000000420000000000001004440000000200008008000004000000000000020000000000010002000400000000000000002000001000000000000000800000006080000000000010000000000000000000200000010040040000006000008000000000000000000000008000000000010000000300000000400000020000001000000000000000000008000000000000000004000001000c000000000000002000200000000002020010000000020000004000000000000000000000008000000100000000000000000004000000000005000000000000000000000000010000000002000200000040000000000000010000000000000000000000000000000000810000000000000000200000000000000000000000000080002000000000000000000000000200000021000000200000000000000000009000000000000000000000000110000000000000004000080000000000000000008000000000000000000000001000004000000000004000030000000002000208000008008010000000000100000000000000000000000000100000000000008000000800100001010000004000080408000000000000042200000000000000000800000002810000000020000000000000000000000000004000000002000000000000000000000000004000002002000000004000000000000000000048000000400000000000400000800000000000040000000000000000000000000000000000000000000020000000000000000000000020000010000080000001000000000000000000000010000000010010000401000000080000010000000000001000000000000000000000004000000000020000000000800000000000000100004000000000000000000000000834400200000000000000100000000000020400000000100000000000000000001000000000000000000000000000000000000000000000000200800000000000040000000200000004801000000400000000005000000000000000000000000000000000208800000000000000000004000000010000000020021000240004010000020000000001100000000100000000000410000000000020000000000000080000000000018000080480000000000080a00040c000000000000000000000000000300000001400000000100001000000001000200000000000500000000000000000000000010000200000000000800001200000000000000000008201000000000082000000000000000000000000000020400000200000000002000000000000100010000000008000000008000000000320000000000010400000001000080080000000016000001000000010000040000000000400000000000000000000000100000800000000000004004000000040000000000000000000000000000000000000000840a020080200000000080000000400000000000000000000006000000000800000000000004000000010080002002000000000000000000080000000000200800000000000800002000000000000044000800002040100000400040000000000000005000000000800000000000000000000800000000000000000000000000000002000408080000000001004020000000200040001000200000000000020000000004000000000480000100000000000000000000080000004000080000000010

def H1 : Prop := ∀ (lo hi : List ℕ), lo = [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] → hi = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] →
  ∀ i<131072, leftMask.testBit i =
  ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := (((x >>> 0) &&& (2^(97860926-0)-1)) <<< 0)
    let seed := (List.range 7).map (fun j => if j = 3 then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755236864+i))

def H2 : Prop := ∀ (lo hi : List ℕ), lo = [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] → hi = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] →
  ∀ i<131072, rightMask.testBit i =
  ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := (((x >>> 97860926) &&& (2^(146791294-97860926)-1)) <<< 97860926)
    let seed := (List.range 7).map (fun j => if j = 3 then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755236864+i))

section Proof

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


set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem cover : oldMask = leftMask ||| rightMask := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro left right lo hi lowFixed highFixed i inside
  change oldMask.testBit i =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := if false then (x >>> 146791294) <<< 146791294 else x &&& ((1 <<< 146791294)-1)
    let seed := (List.range 7).map (fun j => if j = 3 then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755236864+i))
  have l := left lo hi lowFixed highFixed i inside
  have r := right lo hi lowFixed highFixed i inside
  rw [←intervalCanonical 0 97860926 755499007 3 lo hi (755236864+i)] at l
  rw [←intervalCanonical 97860926 146791294 755499007 3 lo hi (755236864+i)] at r
  rw [cover,Nat.testBit_lor,l,r,←R87SeedPartition.intervalBranchJoin 0 97860926 146791294
      755499007 3 lo hi (755236864+i) (by omega) (by omega) (by omega),
      R87SeedPartition.lowerInterval _ _ _ _ _, branchCanonical]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
