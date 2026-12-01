import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
private def oldMask : ℕ := 0xed2e7a3e237208cfc1516c8438fa5af0521cb2a0ed63c6d294224b0de898b0a9917ff2f16c1abbc252ed783638e5936910250bcd96cc2a66eeb8a7911b2a1907b4459f4b0334f301a150d30029f923cade702d1065d905511e14a55b6444b74d20928f8e39fc7a101d1450ebc08f0d99ed592f2ae6f8653c4342b5590407c22c592def854dadf323cae97e686c0d914f7c6e34159a65cb96e31937a2da27e2703ab980d07de5738334e58b4c24636d4cde0eea1b1838d61a652ba3bd1fee024331c397a8d7f253e9348e0766ee7a44d1d002fbc268c934745a00e1a03d14a46bffb492cb42bba721c194b80634078fb33dce2ccff60b69c501e243b99b09de69fb621ac4dd2867f6a03889d10ed3f06978d3874dd3c97912fde71e538be8cf3e6407319f38c74c885269d767c96031a81b2c1abedee2e3d0190e2821221c8cd845a12c4f930fa814a4519a0edb6a4908114e0694c213683d00925f7e8e730cc9c76a6f007605a24f2e7e20980e85e1ebf69744f21b00fc73cc4dc2430b7019da2b94417e0d006fca6f3669b20c1346d23291cc9be0fc9bf6e8d6ee5eb26a25a6b4882ed376773b94460bd4079cf4be6016d0898c969696609a7fd82ef421524d07da52e7b003b16997009a081b64f8c74233b050da44a0376c1d99cc6c422aa40644126ef10d39a17ee56aba92fea492f8feaf83c438c5fc592ad04ff27d4131eb44ca851164cdd14fc19d74e8c2c9e33e416b13d0968aed6db1c2ba434fa5f04429d592f26df1b10ec32ee3f769ee896f45b66fbb8495a6ca7d99795286fd867ca8cf7920acef9fbbda82e61be0c90592c4c2f51decfc87c372ac29bb1f44f8be8d72e788bd5a29a57cb952c2d576f8a8237316a6190ad6b5cd0d27367b86814b9f297d1aa1885147bdfda6ba222885bb6cbbd4b639b041216ebbac8899f9ca432e0319dced2cfced70104b3e2c7dd8118f01eb83f9970bc25b6b1672f26ffec7a15a940c9ca6c31196d0bd04591e1fb140acbefd261fe147c0cd5b49b40f7445c2767b11fbc08da9b81e44dd2184ab3252f88650037069bbfeceb0e4906157cf2669b18f01f63e69663c8b12777833011171884f847733d01d8a6406b9741e78349ab4e75a5c0098b022bc2d8e31e41cf46a9dc3ae83ecdbd137ea95ba5727c7cae90401b7f0a38c219742f92c6c8a8b7505db583426e82d33f8c676ab206ffad9a380668631dfdfdb055854c4a0686ab3153e09847e67844a7b9e63a1bc5f88a1ce2c0b2683a1da6653f0dddcdf42a44a3177b0795c73b99b30c98a04357ba19de907697a84cf108a85b3941154959208c2194057e06e4da062928054e1a653a876e648b7e01a46fcb3c0210f40513f39039ef5761745947249b9cca26049693114d8bc282616c8b412c715482977c875a2297338a436149500ee18c62c491845fabf16e314c6c32de34c40a8602015c26ed3c63d61da7e842465b8468cbd26d1aa1c7eae88954d6507bca93563993f7515f150e192cd86ee940710321d2fc03313b9c921f9159be2d1cafe56f1107388b06d55619e3062dd8934c9e07b84aea60832c89e1e0df3186d39272438a5158e25dfd0774831ff0587180153c4dd27cc3686d6dfd03077c90b60801712f0db72c1e8ea1eb8fe19e36ce79e99863a408d28ebb86d0f654051cbe4490fd8f64abf00a002c96b8b5bb494480c715ef8c60ec1ff39884b266f777e0c85b2c18229039990d7702889e241624d816eaed78f40c368e20378e3062e3624439e848e017b4edb55c31d248490fd94739e55db8058c35460187ba4a30dba4322dff8a7f72c0bc8deb674678460a5b38e487608340aee084e018904cc2955dd7dda887de2359b089d24258f9a4987fda3b532ed907f820c30fb26b29d20cae325f824cca4e1cc79045e0a868a31397c95a55c1f632178d6c8936abb2978b7b277833c6f9d67f775f218918e9374b9a88f9ff670d893621097e0570365f65b4083798b4ff596107118164fa9f74ecb0649ed3ed1d213c092014930f099660c10663cb196eb93bcc7b09d1d984207c2170085a35f96a8962244b2c618df9ce04579333131c33c6bd3f591bcd5c95d0395b6c81ce65b63049b9cae77b2608110f64ef3fd133244c77a771533c89ce5cd3f43da34442b0749d976948e31c232079c94c7e5a83ec00647c327bb8d38a99c4118930449214663352996a4ec1618018ee68413431d02cd9d6d0d718ecc2a66320075c2ad85d98348fb04988355b1a01ac932433610dd8ba644f73649c35cf0e364e5946dbfe27698179528c2acead00084e24b9e672d868e2f11e2d29e602915623e1df799a35a179dd8f93ce9240be4ac0fa4240170048859c2c8777d538530d0697a5366c86e3b8256a49d8f4ca7a03e9a15b7cb2327b4d7cb0dda2b07ca514603cb9ffd91fef4f575bbb4a05e032fa32ab0c236a91271eb9465c6f3633839cd7e342d7804dc0d0116135178330f1012b80fcfe4b92a01932d425e8e4ab2c9d835905c4fac7a97f01509df584f2ec76601545903ea903f5a95106cb3572337a6c61b4354ad424ca7267604349948e983c5fe05944fe6008daad4c48d6edc3356a5616f2767b4dd876cb15d889ca4627ba6fd0adcd26dc6e33b49cb2d937e9ae79d336173209ba28e5ee75ab5e4ad00521f1537cdf8ecd16619c167f4923039096c892eae101f0837128d411a91ab7ece3c3ed99bcae46c132ffb35586fc5637770170ce6d10af9cae8dfd92f2b234640e473cfa44768613a76929b7616f51ae1932269d2e3d77bcd1d2b4da8003a81e4ced5b20190b9c965f5d1f4127a81047db46e93d66616dc29bb2167f3135ab2ecea5653419848b92ec409b3981fd157016411c261427b2fbfa10cf86fda701c6eb26c7872b5f018d0b267083dcfeefb0912b5be737c500ed8795629871b7d3d28c38bafdd99ae41553ee9142c249a0ed427561840c4c1aee20d95c1d63224510085fbc80322aa188d5042a661986e8418407fd1a00d27ee02113d7f44468f61ab2ac0d0e743389ea45b4da9ad13a1b176bf314571c5549c6797b1346881b462d0a94eb263c093777cd3546a003d5c58f104538002ffda3f4b12c73ac8162a623ecf1d8ecf0e0b0d7a04a16110b3cf1fcfa443b66bcb1debdd622011adf0c0ab3a3c3c8dfe2ce752b5bc395ed06564b9a852d721d248e9c1a4e727f9869984e493dfd65515c3d65fd91106d966e72beb9cf93a6f7bd8b98f38627577d0d645d8b6284046e5d233e3072aa431c2a577c8389b150b2dfd7a9c578a4d8e3065c1d56c1465181884ed9e2795213bf31fc23905005ac37c1329e01590ae82b5193147a513c73f5a27797ff8e51d1191547736f58aa5c8e9f6edd186f9c330cf42bbe99826c935e30082085047633ab76e5b7d7e3064188b652e571b3b5e64df3ca3ec6ecd67e21c59efdda3e8f50f3555b2ec8e7eb2ca704d37531ef01adf9636d15cf8d920c9ba001f7b058c370cb68efc464b23ae0cc1c44e463ba463d5bb492622c6c944ce11ec12cebcb27338425c4dbce08be5f0d73c021a698078d5835650787688e606cd1f5a5958699437961f16b8cf86210ab009866f653a538be2e6a44200d8c4b0ea0265bf6c57b4526ea3086b066c528c69af0a9d02635f2efb487484f8bfd5523f18eb4ab08fa0c818a0c002e101712d4b18d8c5faa1813d003d0a3837ad89ad0e65b63d03884a27e2bad8c8ac50c03b23c5015254f3ca995cf44fc88788a2883c2ece316cc8bbca487c30cb7ce38712820bec2d6b0e49c1ebcdcb21cf53689d01c418a3e87b24a457343c8975b93e740d11728782cc0912b9eccea5a22bd80843f9d3c79f038052c6b607451f605bacb1231d001f14d63979a2417442792214c92a3fc9f705fe21064de2e9cbc44f08e997326c7c1a6c03b222be9443d3166c92d4dc12f25c29f53857f69faa6c835c41833501bf8959160299b284100c7af52ae176b17d31642462f85be225988c39749c2f4d388e9bc5f4124ff9ac48932360ff2c968bd3a501b8bd8f2307e4dd1196a7e31ec3bee8eafc038c82a74f4dcaeaad30c2a4f7047c130ae41065bd19b66d23db21abe611ac22c9b770db44888e436c3380f5f317b085302b2677a3626cc0e600616a09901483e5226733259d2df60e93ac584b50da69b44d1e487d318b641829cc66434a7138dcfb19b8f28d66cf6306b8f64c69cee5579dd95cfa19a89788eabf213508594ec2ca27c919dac20ae41fbac2bce26e29b41d1e80e3aa70029df85222cfa1caccaea74ae191812a24ebd930b9054930430b93a019e8a861907093f269ec438a51744fe122711f8fc81a834ca97c9cb8cf51923e8bece5811575308fc0e406697b1d903b4e7b1b7b2fc0e59272e381cc48f7b2db367741e55625312fce24231653c49df8792370f943e8b12770cad4cfeacf9802ac9b9706f27e4bf13ce24a2fef78079f62632bf23b4a74da932ef386fce6d0f4cfb3ed301426d9bfe9d33621e573f13f9ac721202c0fe61e40b5997a8190d45dd16748b62cebc04edaf809a63b951346ec27644a15ec1597f49b309a879ff21b605fa86dc2fa41bc100fbd44a2db05981f336432b2b412c8c1f5fe93a099a92e207a36c10c26cf0ac095a78708bff95e04385ba277d0bc8c70c6925787951c7de6a6a94935d1b476083347318e0273d835cf2ee166695f18664ee2229242fd41534832bea0f705c132921ceda24d63493b04c1c610ae133c9c24335b63c75d15ad134101f61546857c88990e0cbc285522c2d1a3eb49b43b5f20d71221e020c80a078b818e51897eae6f94aea037b511e19b740e6d777aa834d15e6aa6307c98a2ace90a8ef25e05df32ef9d40c41bdc5af3f41da3ad334279aa786835d401b79ec42e162065bd9122678b92e31ff447aa218388609cb4eab3d4048aef45f5f88098079a390870617a2a06689f87366ad04f19805e13caa3737c31a775fa708ea858a9282308c3cc1da6d759d954c354ad753e8c3a70c5b2868f004fe0760af71145c967701287a4458e5950106986a90c60f1e024cdecd119e30d3eeb03086603c026c147ace238325f870637dbfdcc205c66f81b9f444784598430fde0825958086ccb067928813c788e5967258103927ac23d8f3014cc185fa79b24e86e514711d21dfa0c67c6f2374934237d1945b869c8b363fc9118ecb369c6510f00bbc6d8bb4868c6297384da9bfbba97524bb2c9541bbf236e5d23ee726b2a40d4e822f6d9480210c0c1489d161884262738aecd226369e24ef7d466c33a018e75cc76b6c03a7adc63c431133881c16203ccbb01b25651461dd33de26e3cee14e1bfa481d94bb475ff01e780b3807cc2666cb75cce3a5f1900fe9ce35f99260fb22ceb8832c04bee9939e03c61d8f8c237628973d15c77997fbf870031ffa794965dc03e4c9b7dc3fd5588170ef3eeb859d0cc974c14cc302612c5841e2c503222b08dd3aa1614ae6cca38700a23122ce74633805d9da811e66b9b3c41c0282ec899829f65c33204104f764dbbd16c23048db356890635826a3511b18ccc464c9418191fa4e137ecc268ed0671d291f81490ee7933f823be74b73ca39a5126643b4793672c82ac371301ccc4a7bb448f85e841a23f1830aed28e7653fb5e9461c32a7bb02c84393721d73e180e89f510201f2e669c65ca13e02e533eeb908d82221f8939c68c65a05192d47b01fbc41819004dcdc4329fb0ddd7621540b138a2254d07388e9eb9c992bd98a58cb5057a9338fc0daa610f7a99524613722ebb6b4c4634033bc65b96e6081f66dd12df1130a09f9cd6a1b2cd599ad6a52902b6c5a34eb4325a79ad63d52b7ca71dc2087f32c1fedcaee97b877adf2062c6334494b691b2765c073ccc3fa2e79eb24d30f7a529b309e00da78dab9842fcff47b4912fa88f08dd0d2553bc7903fc7e29661e74285bbe4cd0aa322919d97004d2104dbd614c8a9e017515dfeb165c9ba0f1d36e5521084e3b8d99b648f914c5ab7b8b2760c8a3e4cbc3301bc1fdd31cd4ce14e932d69bc34ac15286f18450dec073853347be6ede08cfbc4cb48372765510ee9374030f670e5864762b9a910d818b10c5d80048021096818c49f64e8285140d9a6fd3370436f91c5a3f1d2a0a380ce0a11f1d84514132e49d31d166138632458ac18803a6e89ca829c9308f39292f5c116d9f2862aa6ac831328f026311270781f6555abe01a40c665d137f3399702d9a1ae19ecfaa8b7fb19b90cce83bb69d94ee0f1760e19aecc843c426b89c634f4cb900d82660a761aa82a8c211cc3061084d7266d83c0bb522c5d8348b956a8ce04648abfa65b77fd7715ada10c36301af32ce91688031c1185d1c7f6f87e2950e19916c3998c30c5052cdd2e874c18920220bba6cf10730a44d41e03cb75abed837e3afa052da836db2c2fb28bfe4abe7079e7d84f04b4537d898a530232d893d4451af60835ad81544fc8dd7cdf261f23036ed843f2b639e3ca1492d1a738d3ce8b7d0ea15265c0245b8b19ceb051c83ce93897c62f8311830c75a221555c25c4514d387b331021ced07e22822ac450285123fb09b06c1785b94153a0097e5f52f5fe399479f70c536fa0522d60cb74e576a2ff36e63c817c21a7fc8eb85b9b56959c66cf74c38a7b88720624b6ac611fa4a7122c0ac2d415bacca982587960507736e43cea702b9f2c6501f48e7af630e49231f3400a486e271dedcc7aca65a090cb990cc760111df1e4fbe7621b4a5e732e713ce4cd893614e64eb1522cb7e6d9db54c26b345c176442d69b598398498c19a764451dd2cc91801122078d0744239680923061e7345a1c66d202447c8100910751c310d90b61a3a41619e0254c51d7f54c4ce8077463919a596d6593ae20f726bf7ab95ca10d4662043233dba687fdd62cf6061a2edd1da9a19106709fd37c50f3469b885ca04e1b0f82af96e40282aa30f330ee549006808b95d3673b20d985263109ae14cc64eb65b88ce94605b5d87a0842d1c9588739ddf242143b4902f88c296171a3e4c2eee27139e593f741b294842644dfe35d7104451252949bf6f4b6694d11db7a4e665120813e0cc63e36650a38e8efca39a67faef1693b2d54c48cc4823b80114511eb6f118289c436900bccc96c4a6603a999da4812370113f09d90fd5f6d6b0d5ad7092ad5d31c1ad616f1316ecc65b11831dc05e345b4e67ce7a043d7ec1dd16beca6a1c811f8be0760815e5a4720e23ef99b23c8055fcf099f6aa50f65e1146df06b6e6b12f87b34c7476bef1febc6d830d7754018d63b22fd5f0267639b030aa4dadc1058704f994e80b4af38c800f6d4fd9f38cc8e234d493c41935f3502bc42be660f7814b8d3f51997c73d6275c70b7dd39cd895e24df11e9de176fa6271c6a1508624f0175cd906021117945b46b0cda57dc8e395a0521d90ce783c520293a1e206fd9a59610b2698331470035c621636d11c459a5c17fdae1617b650848f9d8d3ca30771023d08e602a8895abbc7d8ab277347e2c49b328bbce588491d537be5f13d70011d701933cd1dc55413c696b3b811d7ebe77444263cc751e35c2181b84c52590e697601a93eb31413709ff63c5f3f171491f50392dca28e68714759a091f09e46a0261fd908d51366cf128d56fb269ba6647a1f310025862860655c0d3813d25933c4f99cd8d2ccb10e29ee01ee87f34ad8d44c93b2a8b7096b49b2fb17c0cd3d4224e38459e34ec6b29f32a40ed5b7ef24ecb1bc02dd2a25d4a9eb9713d8303bdc13fd7f94aa73f5b4fb12f982feaeb1facbdee5813205592d1c9978c2133965346e4071ad2cfaefa9761787986582f3c04bee0364673122af8da680fe107c1fa4fd15c1052f021f62c6a927fc982e23f0a9c59c2ed2250b353bc8eb77656d8429c4b32cf9388d513625aebf197f8c13153389cc83b9e710d24c09276a570131cc32688ae78e5ea46ce4e30173881877b0a318020cf67414e249583cca12688b0b0aa27601c158da80739518472ef285fbc63b0790e7e9e3e0964425246e1926637141289fdcbdcff2ac7fe348a107b6073fa06e3ec3174fb3c37cd8eb8b3220fc557a50a565f284f1e37a6ae0114c09070227ee851ea3d77148e83cc4790e1c93cf1d06b587a3bc836a435340c85a21c0f82c30f99c9b825632310ada254c3be6390d6c3fea3cdafcccafebde8733a8d8218b7728fc858eb2d04dbf0cda6294b189829be8b42df28c69c08ec35871a45fd25fd2cb992e50a3032946f073c653b721c0bce68d212f9717cc624e92915d8a9466477f21b949ad2abcc1c6aad252a50bf278eedde6a78a3e149446672920d09d53cf0eb2387c88676ce8036589d76c94b83a9f61d67be491f0ae48a6b2883e2cd6a9f6aeeb0cd9f20eb5241f95f9a5e329df57631924652a590c68cef9729f1139b3cd23439915c7a06bac4b66190a0512b929c944c29f3b0cfec6512b674de9ae9566e21a11f95ce690976db119d6dd65073bba18c73293362274c642402702089fce499371da2cc90ec77b16c43d51585126ba7d813cd724f19286ca7c73c4f2482a6e4734fa5c7f528595a27d200e812248834b08d4325cc3bece7c5863adea9ba1e479b331793c7acd80689bf2c748d26cb3ad62a6736b0c3cd91de7ac374019dbd9edc07861f4baa3cce2c1535c900e3c26cca06dd2c246b2b68ce63dc61b99c82d77e837abba17a1c1c7518bff5fa4f021732f88a247519f86fdce68ec7f619e2c5358353ff027dda6b55bac8d0b14928b004b99a4c13802758227f4ea4b873a24de31ddb641eb4387ecc36e1ba86d9219ae1c11a992c73b758739f858f12671c144c9dba09ba87881c3262cab9eb3434e8106dddc08404c23cd49e5ce2774777470e426d71336b9dd998e5166b13b18e3c75e9d82e3dfea53fc3b9dbcc72a7eccd9473f676b56872b856f6e0951e78b815ef51c9531ce671721e91cb5c822c49038b05917fe1b7880c067ce8a329a9aaf88df267dc76ce1655748e72c3dd28f250898d05e9da5ca00004fae7cfe7d118cf505447325b1029cf10860331ddb34c4ea13cdca9e8177fcd88cb8e0e525c312a12aafcf6b33626b0b68cb197a8e2a5e1b60d852f41e875719a26c077d878b24369a6e057b2d18d28ca52220b30dd5aea1c4ab66ce866ea9b7bd76ac69229e4ba5b448265788b288d4e61ee1fe63cf007c16649f44a4ea72c3a4b60cd9261961428457a4c915bdad13e5f97b4e112cf8f41fbc9864563e21ff738d0c8256c23ebec0a749973b279b66cf034b4e28ac6a95c90a5721893e4b9077d493dd5173bd75abadce27507b1bfec90a6036ff15cc8c413d7843c4dde67351ebb74dba06a8ba08d9a488ca26f1df28cf3e7418d9fafb875cf7b83addb23a44030a3bb49c6a96111b05b20bc2b329c04963fb0f649f27541a72a4932c4e7a0e53b6fe7ee21d1e11e4fc4dea63627bd90eedf2aad501f68ff7fd3ff0f081bf34d39cefa114cdab62b5b8ab886f0a3f6f8abc76e99b78b100fc00c92a71b8ccb9a66542dbdc8860c3585671e22e5897e44ebaeac22e604bf0add6e49fb0d4cf93ed43a648e40c6bac227b9d7509c2e4460b94df90618f69fb2fbead1b2dbfdc4434f740925a0cd396817b0a80b9a6cc356259e7d603f5e3a39059d32c37785fa458845bbe1d8d0e60013229930cf16cc70cb30dfd6750df665b8fb17cc3220418e9a56784184e0d3866e84920859d164545471c3af2111728b39244ca682f04794581a63e3340119b2c790678f75ae25f39f39928dfe5667e34bd905ce9b70e457c6d85ba2750badcb1cafc0be3bdd680e89363987dc005b04319b5dc684201471b19ba264a22480edd48d0374db115c1b23e419a765f8440e619ae47e90e71a228347aa15e784a166abc23232b27844b8e8d137de2d16ae49d1aa361589e3446a19360142ada669264130dde670499d38c77836519b9f0be21ed5ea0c9364684e75f57dac8d1e84b9111d1b3f00305c6ecaf9fb2df49c3e9c5997a8f987196610f18efaa6e4e03b09471cb7498392c08a8842ff64c435a09937ce03177ad9028917a63fa919cd9b6adf7886e4e62491b261e0a71314615a56a06d398b8b16542b652da304f899b2bb94a694b84c95e65fd51f79eb04c9b077c8e1c5ab79c94d165857e6df8e1e722bde4fd3ae49e0c265b114d08148200fe08c1c8431f11213c55e736b6b3e8ad17ee3065e13b864d0be0d31bb7643fa316cacd9d55d523a030e90679387250bc25fc532219f763d641399f3feba68eb20e58e9b028ada773c0bebb5c03499e7d4fb1e35de366fcb1dad1b87d46218bca3511967c9a3d43b1611493369940002efcf5e5f4440190ce2822bdb6b8bb935430ba938c9222ce2277184769ab8270bf05e1b235658ebfd3350d3e332d293544c22f0190e0a79f3ba5038e41207559fffd8ef26812c9a0b3486eb9a651246d37c010e094d8e24a60455b5c3745643600d2f5fd075af2996008a6795f319604c40b0b325ef00e6439562e90c6c6fb047cfbd87bcf332724b4ac18f07ab15f72fe9e8a1ebb367cf20d693dcb8b358eee335db9385f6f333685fcc93e662de3a359b29eb0670c08a48a72c6271ef0cf20109d2be51987851a8f5acc4ce1a1384dcbd3b2b46d4116d7d2af55441bccc146ccdb25ab855efbd2549bfaa44be64eb7234d6269c5b269ba8af4ac005dc7ced91b62aeb921add243d0e52c88c77fc37ec3bfd5c2de220cf1c6935343f687f1e4fbc323f699ea714b6557f5f21da3cb1e8859e4be169e5f233c2adc8e2a913b934a266684ba201f2267be859eccaf8f33f77fd29cf86d205492358c2cf94bb9b49accae0b10c5095c655da7d93b7830951bd86ccacb6fe2575966bb96b774bc186208a82eb799fa1b86348621d19d896bf537bc7a3a546c24d9d3806cfeea562034a9cc4484d8a8c79c572abb4b3204eec9af605640f3344325bb1a8427c5bf3789b1c4a4ebff1bd07d976c65f57c9d9924945f1e19f18ce5f7c6be55c8f3ad7e03e18963cc0f149913c42c933a33a31a71417c7f31ed5d468652066f6bb47f30540d25e38e2dc61913dd938693d198449b46536ae70338a2d8d6cefbc86ee2107ccf6e1980c67b389d415234a93e13ee58e1992ba75e8edb62c73b61de999c38b328ab88bfa7a10d4382fe286372f1796990e7c27d0d2110065c326795c69e01dcac5ba66f3852ff53611d126ef9771bdb77258677f9046cf90d7f3866a49f0e66c036cccd8c6540398d30672eeb24988680586e67a2ad419321b2b1e0d5d1c486d2e6c1b678f43e993e7b3bb90a56336bbf2261e383295f0efa70707413e93913411a67a985b405d3454da8b5c62c0332b52efe3662d7e3ec4856442a7763b153a92dfe7d968c44e6907212cf8e78b1b1519d7f4468000594749b059644d190d5b0a86112ff7dc64629a296470f6caba6cfbb7d0c43ccb0239049645533d4ac9fd00d03acc7ab2351ae1bf13654c704586601e18f17f930623d77ae6baa35a3aad50a7c671edbc5df2e5a27bd528f48462fbbae33986ee75c8bd3faa608b180ef9337e99661057a6126b47c98f725a9ffe0d21238cdd2cf17453f8dfe5da23e19c310c2f1618f79ce5d4fac73ce0aedecdd0a0ddd4dec88f14faad18c2446bed5ce81d22cf13cc92edf49abb6ac14042d16c4f6876cb1a060b02ac328584cb1a54de94ce665011cc7479364eb988c9f42c69aa60c93f279ad18d40d34de7042c82aff9aa89dd2f79cfc18df9b37ed10c0dc10e0908e3a14d3f4bf429484420fe43608384e6ef1b651ae504932e9ae42926c7c0017383ec49c96a3bda7050b3cb68456a1e4d4ed19555d792c194b56c5b0f2f8d6666737ea4c12d6e9856b0bbaefd6218fba0faef6640cbb068dbe92354803cdbe731e2730c37900f17f0980430e25313578bc30680f37c4139fc4c12568b0954a04b345f8ab984964d9d1fc0b077f7d37f374d8f25d2022312cbc2e15bb3252c8d479a18185adc4a8c1630390887360f2c52ad1126fc93200fc73947116c28b2f485f74e6a709dd2cdacee7e3b16677491b48b2f752ee28c2b0f88547ce2ec01c03c2c993eb7cd80ccf87f65e12c444413249830cb2a0a02e02e18eef000642f800ca6f03f58950c983a143713a491e49a0fb05506e8ce7b261a7ab012cf30951654fc27ce3995dcf6947c1a29f3c6ce02a3248a310b7af2091fc8035681fa9a91950f04a4346c36c1c76742f2a18c41aa63d587b143451510b682b8e499a106b3b28dd32c28442a6cb4629c37c77892be40727f8320da84370f198eacb78f13779ed88268e4108597048372761719c6c840c60976f453342dd0fd4cf8e4cfa246bb160987a6a8315aee19e4b839e5ac20ef1ce2168084c0636c4180110b9d27c0bec26c2ba6f8360d415cd2cb4b57b2eaf952c7c06d0601ac71e3324bd0c1c28476e6a25c5a2318d50e69db6ce4e464a90be47f12ddd10604ce2e2079b14b9a63c93ab1a1bff215e7ac718bf90316b88bfadf64e096723e59a6241347589e75848873e432527803d576800c136af807641c02c063d3ef196c4ac9b64dc3501cde2ec90a21c50f4c0493a1b8ade26e837883be4982640300be8fd70dd3fa0869c418cd42711ca2161e845f53fd44856c030b4982146c978a09f06ecd18030b1a096ca643a7402f8c62fc03a3b6b19a042024a7ded9103f76c25a80f00ee83a8119ee66d95697d70eeecce00a99b19dd4ce8fb75998826cc30bcf9e65c022b76f3b6d96239ed402884b5062397c157580af0a758a923ec2b69b0ea292de7a8c72013927ea32d7cbaa0cc4455d5ea111d2eae97e3d3c69ce8a8bc74b8b0cffdd52e11730e8664cb2809a91569dc6ce53a88752382a9bb18cd2c707e12e598c46204840a08549cea034699000e0fbabcb300994ac26112502daa62aa35cbd8865c87882d551b9154d2a61b43db27d8d5f1f155cc4b6778130ddee887d70e338c01208b2bbc0dad2ca72e5bc01ef09c39eb12664d6a6bbd0582582e66ffc87881f8e683621ca0a990761ce116e88a04e25dd1513464d297813f27082dc27a07cb6988acc01aa9bb636472131bf65c35c2f6c3a145c33551ccd30410c0df6b126e1c5209b236ca30245eee6b0115acbb675412dc473a06ef154db8d9828be22b6b95f0da54712673a69c60037b4f8ac97a499590dbbd5917e0265be60f6669bb94cf99c25c9260eab86c94946714708cc0748833135d6575612f239bef856803479df66fe123a2c3ab6291278500aec8116673261cd8ac9f87bbd49b9ccceae6ee29663196ce996e4d8545253b261dd1e15c32c8e383acd376c033729b536a0b12a5159e4764a72eed9a2ecd772c0ebd269c459c03053d4585b282635bb498a8774f2d2885206eb16729518c8260a625b475dd216327254258367801feff8bd688d2509b3e6e84565558de7eca69a5f0b42596ade247f0b139d64089fd013358cefcab961c8289aea1e7cd01224588120dd32ac411f48e183365a2f41be46428d50441dcd928be4010a24ffd0c49a27546af9cd80eca1431b32a601f406e0865aed69239edb745c2edf72a9fb5a8372bb10011e873638a61d930d7eb76deb0dcb8944f05a4c1d6edc34930c3a2eccdaa7b860bdc3eb43f8bd9f554a284647879392e2186953d0e0183327bf225f819f5acb0409c0b985da075402640075c0d9221d90201782298d28e88973b8d9a23828b7451e246bc907661ac5dc8da0465704cbc3d8272044593444d02f1261c788b17d4966d0612f27e53915992cdfcc7b16c5871b8e3b43fad9aa409be1c30b9c1e2b60426196d9dcf6e33cb5e4b8e6e87bc55bb34b74701a8b2aa0c82373ded188db1e833256ba0d5063664ba367e4aac5f89bd481440025a1b2ea64445652579e46962c22049fadd2f620c35964aceae0b81054b11becc678ebb68a67405680624cd83c96b3940ccb435c24ebbe2c58cf237a1c3d8f20e7134308c16d869232a1a53c3418a76133c4d9c020b676dfd6c6585a26bf1ae0966d76198658438e43bf324ec627579009b8f8cc28a7231b2c58e7b52409314e06ec5dd48848aa4ea32cf1d34d6338149c196cdcf8639bbf622b0effc2a51bcd57be87579b392d83e89ad11140c8f4f2bd2a8bb854cf525e959a5cc8a0a95daac4de627007b43cf27c963e4920ac34e292b101959c9283add0edecaa4eda311a79c0ce07e08e2d8a4d64d5b8930e9a3e08b52c01b521e426603f29cf80d34c098c0fd23c5b5431cfbc47cfeac2bc294e0ad649b1d25bcb233f0d759982e69c89ac4d9c6f9338e895d481e6c00dde6f7d5dd875301975b4ef0f39b72cb40f958b1de3ca050a54e91e78b32f7e306b991fc458e701838ddb643739156ae0ae4c1ff079caffec91245909b58c8042e7914f0025f4798374190ec507a5d112036f16270f694e85188c290ac9cd5ed5deb96ccc8900305638d686faae50b11a4b6f642238a0d821667fa1e9a02b4cabb1d19500be214f343640491501493e1d897dab033783bc61cdfba2497c8a1afc7e1b1e71680258b296c150547e833679384da37d21f2c13b5e05c8fd0c7da7826997bec74dda4767502745d8f44e8a2718086c19c32673de8de378b0931b4afd61cc1a1698d9fce43fa99101e8a610f49882c04764592821a4bcea9e3f2d9a5bce32934cfb4c58d2ac75b8b98bb5a63759fd89720fe2c691b7354eb6bfe7401758577dd5aba58cc63da37c199cc217122319321e0060926074e3fd12f5d33203b86208c1261f2e8ec0706f86b6e91778460d2ee9884dd3314f2f056079046c9c94e307c2bf530318a064816527250f950f348001ed84f3335aa2c81abb515614021900773b04b110a02c67148cb152d302bdc6665ca8c26c268f9052757c1a75eb81f097e9ebb9364e596e51011107c3fae3ed23c619d6f91dcd0aca10efdd3380105186ec1aa4099d4d408a6f1b361628ae18833aa82d210809abf498a45da10461a414db9be80417c08490afa93589f076f0f5c8b91024192e58ab76c18923af116c89864812f1cd4b92cf9eae0997489eb624e59ac81e1e83b09f90880653ba4bd2169c43a6d03c7bec8636c7b1033ab2c989af59e34ee22374220121f52ca5bc94801d545c0a6c46973c4caf66cdbc94cc26e743ac05d5de2410eb0acf407e81e90d05c68ce337038446d63425f85c0b964705bb49230d0443b348ac4209c7199737d494964a35513dc59c6cc8387b9832c4a8654b2c42889187fb61bf939e6113248af069269db7597e0456e905e5a54aa85d8472aca06d2ee08b28598a6107b160cf63a4f324d8119608a006caa431c9ade09e60c61a01c42c4c5861b43b0cbb363ab950d85ff0c6df38c60fe0327299c1d520e3b1ee939bc4adb0499856e4e3b633156a93905a4f33b30cd71e51b317b204e4fd04219f10c5bd659a97ad59c3ac2300ff7a44719174cab5f994373219162c7b2fd8011f7cfb2480b0a44c30078896ccdb8ae8c52c3ba33609c025c9368d8edf9ac23200a23e730660d79a671f32fea5842e64e39f0508cce04201b8cd49a2cd23d60c69aa8a9983038e2c8f61c053eabf4996fedb55331930eb1474d390591a4e80d47355391f9113d242bb40d13ad71679ee9dd348ea7c72842aa1d97d9316a7845c6308430225f7f244ed4db8630f14e061738e9ed2c621fb4dc29052da4bd6adc778332512875cce2def9b18c3aad4d1f164186766009630d886dcea27eb9330f22b8bdc9472df830e5a5215919ce9457829e22000003071a2ad9b2f71633c866a4120b165be0a0000b7121386ce99360b9e30ce1c2c7c38cba3e01c28fe8991ac2dc14ac193fda9644619390805da3f450f1c304cc01226e4d92d902e83164f30ccb49a5b229d12c4e023c801a15c21664a0b506d9b2b4d10038d7acb6047a4ba0cddfb1c7339acd9d2788b35c357a32a532bf9944d10c136e35ec3f8279538b18c1ae5288937a07c29f610778c560f1f62c6432a18c36e139de141686fbc371a98e8d9f794a40ba6f8c4704f69569cde222c16795686c846b1c9d3bd9e8fa2b893c09b8b7c5b26e33ee142d86659040486834442124c5a1e52b19ba4a5754712e81a39549e6330d9851d86d47930b062806edd5975c90f2c89b229e9b4cdae819c320f9fa7d540d9dfa81f448a9a61c867c69e31c1b32dc02b9230426fcbe0233ef9bb3ced7656ad18a9cf869ea2ef376dbe30c83c090c5a443c17c1990fd41f9071fa01c92d645badc52ca748cd8f9de053685a6dcb9162f94a7799eb2a5b026ca612b88f8c502bc62fe1c7b8521b4b223cf9165f9303e0918bc4626c5df5e40aec4cabbe252350291ce90c3106d3174c6186e07a8953869180e3c0968d1389a22c23440dbb21778936179c4815721b1b441aa04640670430cd226d35a11931246ef104830cccb92809045ba4ff27183669b967c76b4224d1b64e8f056015e74d00e102266929d7788018e0045c6c67af65ba4aaca51c6d5ea09d6f7652108511b50f547e2800ccdbdccad69002ffe7ceb4e19538d43813fd4e40bfd395e13939d82c702b3b4699a02c3a5efdd87c09b0a2439b8a8874a19a8d3cab2d5dc5449117f1db37333cb078caf65d62931fc2ae928b6a89d8e9ef73413186be16f63f1f1d8f9a32c193e33f30e48b2e787cc54cb567481e2dde3f4674b5a0d8e9dcb157373d9e6cf3b506abbf05e71bf16b09ea547557b0ba9c2cf63166838c487ea7b45630544f77ef9fe3e81692cd743d98bb00c0733cb76c483eece6942317730c79551fe98cdce90f8ba85976c164db43c9d9ca2eb1a25a0aac702761d81a654e1164ab466d807d64888af4d6cc8434079820d5401301d58c8ec4b3c139128d3307c596962ce0de832f4cf2dedf8d1fd19f1496a2827b3242670c6076f0bc50f04a097610db488ce637f322709324369894cf382ca411e567704909602d9909eb127189126b887aeeb16349ca9c0112370a184ce41046bf11afc9a648d23258c2b06caa56dc284360be471bb243cca6c17419312473ca2361452cc2e867269d1aca343403a03088e427dd3322daf40ae802958ec6fc85619e37f799b21cb3e193cd0e0ec63649bd55042621db2d1e58d0c67148f04d94c105218c3afe1e9a1401f699d23c2da29c88cc73c15a23b4e697d9276959bf280b6429a631ec512493556e8d0c4d00f6c5be18ceac3e7bab86df32e2825835c094fd7bd6308c5a1f38824939d18ae75a31db1ea34c491f44deacee0fb2801f47cca24260dd66dca43e332e7051a635d85d48177003e515788e06fd3472c8d90549f7469fb2d03918ebb573dfa07aaef30c5560cd532f09e3f3f5eb79edb3408637dab2027f13149eeff2681c1094dde6fc7fcc0e4532abc2521379ad4632531b74aec563e9c248c5ca4d071007d07f86ac47a1400e5c822c7cbc998745a2956e51d969f4f5f4304bcee0f4710150c1df6355b9b1907d42f8158afd47caed176f8e84dd2666152b4b0d95ee8b571980dd27bfb3a01e288ca4c71911344bd70c83781188f50750f20938c090c137110d8bd0ec03d819283fc86c2702ec264a8bbf0797b401027b134c7384107e203239738830c772e8971c8678270e91c49c62dec5d1f69b4406b234802c43c92a4a6ef2a8b50ee13f0adca51c69e7e5d232ce1787aa3b884d8572c14c58d19dee4cb84bbbd6f4108047934cc1b0d74293240d1e7a910886f86c2dc160acdc92a17ca8cc23c0d1c241f382a0df6f792ae3ac58c8be1b6e7f42ffd0f51ef386a59066c332061817b4ec6445f51dd8cf03249a0cd5a36b0b925ec3b5524b667e31c8c764a2713eab99220150918c6914241318290e64c51122e0abeaf1e71669b349964e6b511b4296cefe2f2c2bb589ef9e6819ccb0244d6c32308d8ae05a011995df3977ae65958d516c575cb1aacdac04074fbc54bc6a773e8b39e3567ec20296ccd8c484f3390f5c42ce2f7799b1eed82c26d1b38826669fa5b2a494664ff70580fc8ce876b2cb3d986a6a6739f5549c6672834e4bc53641ae310810c1ab22481b2ed8b3c88938ba8186286a6ad11c24cc854b1b8304134d47a2367d8143d3904d82d5eabf169cdd65ecea6eb18870ef186198791aa90a34b1925bf3fb42d2bae9734b8df5c7710356a5c3c9812925dee95162224232b711a8fc53e355c3a44a1a08ff353cd0134f848aba49947c4a18658f5b8c3b788853ee602659988e4be736842844c68366f9a334df812cbbc102b5bc0782688f208e5ece4b1247cd31e4015638a8b916cf7c693049fa04f2566a4960fe3c57f45eccb64b40b15d2a218472673db69e7d2ad0c03eea580ec4abb6aa938575b20f090ad4ef666a61b14cd9a7c1290731c6074001a28b9ee05e296b73212541ca4436b90bc2324a60248c80100496e92080f1833627a3704d89cbf9224b5198246326889a2d476de1d2b6eff801b6f25ab5dd99fd500133045cc897130f51d481604c30bb18e1b4c85931c25ab23c30ceade9bc913224318618c2e7696c5218860f8bf009d3e271eb9ec5b9248aa75a491adc5d06ec8771bc4e8440d62445327445d1877c1310850661b9222c0d11ce9724ce02658e860599baccd32cc3912fea887ade6b843115a211a601abb25412705bdc94aca54a1e32894966fc813c8cba568b13061f3305c8e7cbfa947459bb9845ae91dda71e98565360de418824f311f2b189c06375a5d1cafe832432f0fb260965cd206d502576733621d2ecefd6d8f02f708b00f83b2587a2461d32ce51cce8ce19352cbeca1f64893826c1f01fc9d668e9cd6c7be0a181530e11cda4668e516661b1b8cdb44a0d5fe293874589661198dec1f5c56a8766d9c47f769b688da75cf05f0bcb360ec8fa4b14419da5df881a3d013fd74361708ba0d804ef0d9c841e4a9883891608aa52930ac295e799b3edfccc0c75526db381ee8e4dad11ae0c0b7a33fc0d52f549e774298d5db7a0d6a93219ada259821531d2a27a7ab01b39c23aa4539a26af924668f10dc0de0e9d21435160c20374bef3c54cca270420f45057fb955c9a88a42c44b712658ca1f13fc12225c466005e4fbd6b62e1aa30d788568fd46d48b27c288302415ed14794cd2729cfd8b24a12c3da85ecb122d453a2de92e48d0c77d64e8c05699961deeec1fcb17a74d11a06debb0e1d27565bd468c4056d9170791de6817caa8bfc04ed26c8561dbe9124ce01618d789ebf621671645cd0a7a78034e8d4b558d1842865d520731b97a180ed7b460da58cc5670c871a29de25337457d758c43990ecb281595678f3c7286186c592d5e7ccdad62a60ba3d0f9baa40b0441ada6ecb35a7d01046155b0933ac0827354d1068549f62cd352384e264992a350874e1c537f999819ab666c4fd223992749610f9fc660d937619616c9ad20761924e533702b029133810cf27892f6310ce29e1a53559046ed55e68bfb34c0666a8e36ec1e683551f0c2bf5c200be8898618ba31cbecffc1df636eb98f5c1f4c3282f947c766757261a1cecc63e019ea98480a32c1da409020631a29feaff6fee72cabcd546d3b6e3934ce3f6977dd2f04f71475cf9b835946feb3def9d49e43e856ebd4398c76e23026dbf86b367bac58db00d06160b6bbc011c23eadfc7802361f253dce52c1256e5b97cde6bbe6583928aec7590f2621c6accc9217d4957d1f3b7899168fd3d83d783242a6cca7891acc46b5f307658a01f59e7284ffc79e03aa4ba8698fd21dbf34772019dafec6847d4fda6b2af1ac619fa46b866f511ce1cc24e3c9348f726751f87741db20e26c51f8bb4ce9a7b40b76d627696091b69d20f17f91004da6bc61341a2284a76072c718440c37c4fb3b482f043d9b51e9dcd0ccc133d9920c91d0d27bb6e1ca7cab3f8ee48a332d2f15bbc201b284389e3c45a66a07e814c45a0e5082584a75244c2ee094790df0209b2a2c18639eb39e9923426312fc90f41a8b6f91507b2fd8f7b4de26d44509749928ddebf068a7070af82882d27492b3da280ce2151ab8e55cd387ac9f1ae903eb938f705892cf41f23f77927ce3369328bdc79232c511cc8dd76c7e85bd9d006c033c4c5f62ed834a1102d5c19f29102b2ac81a4212ad8c9c42d96bca1684da07362f8a880d2471be41385a9a7fd9b71b52fdaa2c72221f76792d4310348cdd1f8d1320ba49628233534d3ecc526785f5429dc16f6d630acbb820c4072538910462221019580ae58ce6d72a0cbaff987583fbaa53cfbee01a0ae03c275501c18c8adc74673bd394466b5ccd5c83a2ebd413bc0ddba66680220c87ce5695e5853d52e9be6279dc1d0338cfd6a28bbaa89472da70098e2e1961bd0cf09860071a150e108531f3cfa46d21c3a6cfb24b850bb5298925fedb0573ab28fb526a88f555d08e68e1e859b2cc8d975ab10e099252685a913a09e4ba037041bf2ae21434db39e12c4c21c1eaa9ea0fb00619d828472e65e07feeaee74e1597fc60946cdf2073cfc80cd964a990f1857e91b110cdd565533717a2dccd99310b39e645ae82209e20df867dd7b0a19fc30eb78209deaeb1c49371b347ce3fd108bf36cb612e266b0d80b476d772476356c8718e319270f7596f821cf0ef64a4336588a9db4db36fb19f4a3da413d918c81b44d97d095ede54af56659c5ae00f665a4dd89197a983ce2e65b163db32ef9075ef0061dcfdc67c5f8f719215d500f41f3d2a1809295ee115da5cd146dc6d3ac58e6dadb282bf5146cb9eecd3256afa15c3996c690cce78c02f11ce075b1ac9db8fd76d3650122d550f2b4da380496c708161730cb1eeb6690a70e602422f5aa2dad9ad9b9fc89f1d606c02e8b953adaf835dd91220b06049d11a5d916ca3b4c07ec64da032e01311e9647f01106de7e7dc575434d7b473c46dd910878965165ab00c6d0ffa072294aca5bfbd7aca84ce42b46f13bef9e2491d4ef2a5da7c093b3120e306b21fe1b9dd88fd2362796e252c671f155aac51085f6e4abae88abe26447828d8e6f5d58534d11ec072603d7fe8b8da79158815ac7f397f17489d06c7ded1c23bb621933c1120da40267087318f12eb0ff6864df61e007617157c5e5e31202a806f23c41e3100c0864c9f154015148e4105915d0730e216e8560da3b5e41a08b639c5e413469a0c88eb8032cfca29bffd0f8cbf3860729b275bb30c02f3a07412c7da7af2c259f4c89c5d8f751d2989e4a63011bcc3942bc0dae77f570c19c717b555a2e6b2f5baee5da5b975c91e3dc73963caf14518477972bb7849b66203649f0cc5f212ed03f0450e760f8d78c1212cc610e7447c52c887a119cd9445e0d19b384ca9cd1a2b8d21cb9c6137d9f408823ebb1f3d85c8406cb78be8cf66ed363afb147860923d19f04c236a3230b395cf8ffb4419e48e644216a8bd85cc627a232147f18650ae0c4be99a984867133a0f7ba64fdbbad8ea26d28172dd50c519d13e10b7dc03428806a20cf69c44bd309daa4fc57b5db03f00772319ba2bb70027960b3fbbaf17962848f54c5b81486d39dc5a302e91964ce22e39473de59fda881fc0d1b1c6220f3635b34c415ae3cb7ceb89c7c430c592055ce90e40dfadebec1d7312f6993f7e10a5acf5ce28c93a097e0fce3a6f0f2c29e97f045707a0c89567b27bfb246d17986499dbb84fff3ad9d545c3cdc164729c97821c7318eb877b06b48d59206a85c4b71dde0cba246376f17051bc0e38fa76c2c62e1b50f1285f80193d140951dd2f58d20d02c701d8897997888a74601a9c451c7a8cb016dfc4a6aec724452c0f066b24107760315e4ab24fdb0d1189b7e4fb2442ba61b099ec48c391371037c348e6f9608e94f08dfdea09b4d5a16e907b1331842e4287776b06c288f30e3312e944b8ae97bcc1a0c559728b98d3ad8c437db996c010e657b9079b20981301980cdeeca3b4a18e90f53f75e30be9dc678b21a8f09b4663ae609528e8c7f52a8c9f007b2691d19a0ffe26cab48695642400662581b45f1fb025482a8c388814e1c21c82417243929228c0bf33c31ae88c2efa717eb88782f92779f985174e366215f0ea5162a4119e148c64ea6110d28c42f93a0019866e63522b829d7bc75a11c0b4ad7a350076f0029d6bc6889b925b945e27d39544d9aa0e03f47c84b0eb5151cf91c62c2e0621530d4126c0d9ca6f45b8b403600e14462e90cf6b9044b4e69ba9208f106c436802a08dc3f98cb13111639b205cfb679d732f30f08c64c66c6b325bba5eef1ba6d8fd8ee4a75a71c3a8cda2c333a99102e54c18169bb5cf56e19d44ab499876b32e06ec3b1b7cb794db6c5e7d1cbbd520df87d4437ab24f852c3b27499f1967633e9af786ce624150330c7185ed3111fdb76a5649219a948fa5aa12050e4ef72a923b274c0c230e7509ba025cb580e293d44f877a55bb168d5a2f0b602ebdc652c909b8d340cf2d222a533758a28c91cf2bc99c67c87107f2b08e3a5310e1ddda141ff313c14900e2275898147e18c56823965b46effb23b8e0945ecbf0613095241926558f05e63003de0963d9162a5b741c41294ab35661d57857dc205cb10648679de2b608eb904c3f6d9abee356d16e187194504c962d9919e034d513490171eb0d25a5d90ccac000d030718d08745230933172bce382b07e5bcc4426c5fc449c22427c873e8858100a64f18055d40e37ca7bdaefef29929e50f07e41ca1ca0dd0245e7cdd807cc4e6c11b19247867dd38238c8f2b9c37e16d108655b7dc096a05228130789580b4e6e1b77961180c5d88a13bc2d00ef10d98b04d906483a80a3fb22687b613e41c872d25c0220c62a3979c010cf58c467b2b1bd9688d5e2f4f2203fee07a07b50ecf46d1b30b15a1a60831773318bc207a6883f6620b6b0cb047cc22669a121897ae70ce324b9e1dc06fd29e21088cc7f4ae220488bcccd71253b83f04ba8600f44c90e3ebf29b808da5183b029abbb83b0ab20bfe04b26faf79a196b26fc5671f7dc58a1b57680391ccdf795e93625838e75b66e26b845ea2be99c2fa037d4458148d91224ff413ec5fac2132
private def leftMask : ℕ := 0xed2e7a3e237208cfc1516c8438fa5af0521cb2a0ed23c4d294204b0de898b029917f52f14c1abbc2526978163865934910250bcd96cc2a66eeb8a7911b2a1907b4459f4b0334f301a110d30029f923cade702c1065d905511e14a55b6444b74d20928f8e29fc7a101d1440ebc08f0d99ed592f2ae6f8653c4342b5590407c22c592def854dadf323cae97e686c0d914f7c6e34159a65cb96e31937a29a27e2703ab980d07de1330334e5894c24236d4cde0eea1b0838d218652ba3bd1fee024331c397a8d7f253a9348e0766ee7244d1d002fbc268c934744a00e1a03d14a46bbfb492cb42bba721c194b80634078fb33dce2ccfb60b69c501e243b99b09de48fb621ac4cd2067f6a03889d106d3f06878d1874dd3c97912fde71e538be8cf3e6403319f38c74c885269d747c96031a81b2c1abedee2e3d0190e2821221c8cd845a12c4f930fa814a4519a0edb6a4908114e0614c213683900925f7e8e730cc8c76a6f007605a24f2e7e20980e8521ebf69744f21b00fc73cc4dc2430b70199a2b94417e0d006fca6f3669b20c1346d232914c9be0dc9bf6e8d6ee5eb26a25a6b48826d176773b94460bd4079cf4be6014d0898c968696609a77d82ef421524d07da52e7b003b16997009a081b64d8c74233b050d844a0376c1d99cc4c422aa40644126ef10d39a17ce562ba82fea412f8feaf03c438c5fc592a504ff26d4131eb44ca851164cdd04bc19d74e8c2c9e33e416313d0968aed6db1c2ba434fa5f04029d592f26df1b10ac32ee3f769ee896f45b66fb38495a6ca7d99795282fd867ca8cf7920acef9fbbda82e61be0c90592c4c2f51decfc87c372ac29b31f44f8be8d72e788b55a29a57cb152c2d576f8a8237316a6190ad6b5cd0c27367b86814b9f295d1aa0885147bdfda6ba222881b96cbbd4b639b041216abbac8899f9ca432e0319dced2ceced7010493e2c7dd8118f01eb83f9970bc25b6a1672f26ff6c7815a940c9ca6c31196d0bd04591e1f3140acb6fd261fe147c0cd5b49b40f7445c2767b11fbc08da9b81e44dd2184ab3252f886500370699bfeccb0e4904157cf2669b18f01f63e6966388b12673833011171884f847733d01d8a6406b9741e78349ab4e7525c0098b022bc2d8e31641cf46a9dc3ae83ecdbd137ca95ba5727c7cae9040125f0a38c019742f92c6c8a8b7505db583426e82d33d8c276ab206ffad92380468631dfdfcb05585484a0686ab3153e09847e27844a7b9e63a1bc5f88a1ce2c0b2683a1da6653f0dddcdf42a44a3077b0795873b99b30c98a043573a195e906697a84cf108a85b3941154959208c2194056e06e4da062128054e1a253a876e648b7e01a46fcb3c0210f40513f39039ef5761745947249b9cca26049693114d8bc282616c8b412c715482973c875a2297338a4341495006e18c62c491845fab714e304c6c32de34c40a8602015c26ed3c63d61da7a840465b8468cbd26d1aa1c7eae88954d6506bca93563993f7515f150a192cd86ee940710321d2dc0331199c921f9159be2d1cafe56f1107388b06d55619e3062dd8934c9e07b842ea60812c89c1e0df3186d39272428a5158e25dfd0774831ff0587180153c4dd27cc3686d6dfd03077c90b6080171270db72c1e0ca1eb87e19e36ce79e99863a408d00ebb86d0f654011cbe4490fd8f64abf00a002c92b8b5bb494480c7152f8c60ec1ff39884b266f777a0c84b2c18229039990d7702889e0416205816eaed78f40c368e20378e3062e3624439e848c017b4edb55c31d248490fd94739c55db8058c35460187b84a30dba4322dff8a7f72c0bc8dcb674278460a5b38e486608340aee084e018904cc2955dd7dda887de2359b089d20258f9a4987fda3b532ed907d820c30fb26b29920cae324f824cca4e1cc79045e0a868a31397c95a55c17432178d6c8936abb2978b7b257833c6f9d67f375f218918e9374b9a88f9ff670d893621097e0570365f65b4083798b4ff596107110164fa9f70ecb0649ed3ed1d213c092014930e099660c10663cb196eb93bcc7b09d1d984207c2170085a35d96a8962244b2c618d79cc04579333131c3346bd3e591bcd5c95d0395b6c81ce65b23049b1cae77b2608110f64ee3fd133244c77a751533c89ce5cd1f41da34442b0749d976948e31c232079c94c7e5a83ec00247c3273b8d38a99c4118930449214663352996a4ec1618018ee68413431d02cd9d6d0d718ec82a66120075c2ad85d98348fb04988355b1a01a4932433610dd8ba644f73649435cf0e364e5946dbfe27698079528c2acead00084e24b9e6729868a2f11e2d29e602915623e1db799a34a179dd8f93ce9240be4ac07a4240170048059c2c8777d538530d0696a5166c86e3b8256249d8f0ca7a03e9a15b3c32327b4d7cb0dda2307ca114603cb9ffd91fef4f575bab4a05e032fa322b0c236a91271eb9465c6f3633839cd7e342d1804dc0d011613517833071012b80fcfe4b92a01932d425e8e4ab2c9d825905c4fac7a97f01509df584f2ec66601545903ea903f5a95106cb3572337a6c61b4354ad424ca72676043499486983c5de05944fe6008daad4c48d6edc3356a5616f2767b45d876cb155889ca4627ba6fd0adcd26dc6e33b49cb2d937e9ae59d336173209ba28e5ee75ab5e4ad00521f1437cdf8ecd16619c167f4923031096c892eae101f0837128d411a91ab7ece3c3ed99acae46c132ffb35586dc5637750170ce6d10af9cae8dfd92f23234640e473cfa44768613a76929b7616f50ae1932269d2e3557bcd1d2b4da8003a81e4ced5b20190b9c165f5d1f4127a81047db46e93d66616dc29bb2167f3135ab2ecea5653419848b92ec409b3981fd157016411c241427b2f37a10cb86fda701c6eb26c7872b5f018d0b267083dc3eef90912b4be337c500ed8785629871b7d2d28c38bafdd99ae41553ee9142c249a0ed427521840c4c1ace20d95c1d63224510085fbc80322aa188d5042a661986e8018407fd1a00d27ee02113d7744468f61ab2ac0d0e743389ea45b4da9a913a13176bf314571c5549c6787b13468813462d0a94eb263c083777cd3546a003d5c58f104538002ffda3f4b12c73ac8162a623ecf198ecf0e0b0d7a04a16110b3cf1fcfa443b66bcb15e3dd622011a9f0c0ab3a3c3c8dfe2ce750b5bc395ed06564b9a852d701d248a9c1a4e723f9869984e493dfd65515c3d65fd91106d966e72aeb9cb93a6f7bd8b98f18627577d0d645d8b6284046e5d233e3072aa43182a566c8389b150b2df96a9c578a4d8e3065c1d56c1465181880ed9a2795213bf31fc23905005ac37c1329e01590ae8295193147a413c73f5a27797ff8e51d1191547736f58a85c8e9f6edd186f9c330cb42bbe99826c934e30082085047433ab76e5b7d7e3064188b652e571b3b5e64db3ca3ec6ecd67e21c59efdda368f50f3555926c8e7eb2ca704d37531ed01adf9636d15cf8d920c9ba001e7b058c370cb68efc424b23ae0cc1c44e423ba463d5bb492620c6c9448e11ec12cebcb27338425c4dbce08be4f0d73c021a698078d5835650787688e606cd1f5a595869143796171498cf86210ab009866f653a518be2e6a44200d8c4b0ea0265bf6c57b4526ea3082b066c528c69af0a9d02635f2efb487484f8bfd1523f18eb4ab087a0c818a0c002e101712d4b18c8c4f8a1813d003d0a3837ad89ad0e65b63d03884a27e2bad8c8ac50c03923c5015254d3ca995cf44fc88788a2803c2ece216cc8bbca487c30cb6c838712820bec296b0e49c1ebcdcb21cf53689501c418a3e87b24a457343c8975b93e340d11728782cc0912b9eccea5a22bd80843f9d3c79f038052c6b605451f605bacb12311001f14563979a2417442792214c92a3fc9f705fe21064de2e88bc44f08e997326c7c1a6c03b222be9443d3166c92d4dc12f25c29f53857f49eaa6c835c41831501bf8959160299b284100c7af52ac176b17d31642462f85ae225988c39749c2f4d388e9bc5f4124ff9ac48932360ff2c968bd3a501b8bd8f2307e4dd1196a7e31ec3bee8eafc038c82a5474dcaeaad30c2a4f7047c130ae41065bd19b66d23db21abe611ac22c9b760d944888e426c3380f5f317b085302b2667a3626cc0e600616a09901483e5226733259d2df60e93ac584b50da69b44d1e487d318b641829cc66434a7138dcfb19b8f28d66cf6306b8f64c69cee5579dd95cfa19289788aabf213508594ec0ca27c919cac208e41fbac2bce26e29b4151e80e3aa70029df85222cfa1caccaea74ae191812a24ebd930b9054930430b93a019a0a861907093f269ec438a51744fe122711f8fc81a834ca93c9cb8cf51923e8bece5811575308fc0e406695b1d903b4e7b1b3b2fc0a592728381cc48f7a2db367741e55625312fce24231653c09df8792370f943e8b02770cad4cfeacf9802ac8b9706f27e4bf138e24a2def70079f62632bf23b4a74d2932ef386fcc6d0f4cfb3ed301426c9bfe9d33421e573f13f9ac721202c0ba61e40b5997a8190d45dd16748b62cebc04edaf809a63b951346ec27644a15ec1597f493309a879ff20a605fa86dc2ea40bc100fbd44a2db05981f336432b2b412c8c1f57e93a099a92e207a36c10c268f0ac095a78708bff95e04385ba277d0bc8c70c692578795147de6a6a84935d1b436083347318e0273d835cf2ae162695f18664ee2229242fd41534832aea0f705c132921cada24d63493b04c1c610ae113c9c24335b63c75d152d134101f61546857c88990e0cbc285522c2d1a3eb49b43b5e20d71221e020c80a078b818e51897eae6f94aca037b511e19b740e6d753aa834d15e6aa6303c98a2ace90a8ef25e05df326f9d40c41bdc5ae3f41da3ad334279aa786835d401b79ec42e162065bd9122668b92e31ff447aa218388609cb4eab3d4048aef45f5f88098079a390870606a2a06681f87366ad04f19805e13caa3737c31a775fa708ea858a9282308c3c41da69759d954c354ad753e8c3a70c5b2868f004fe0760af71145c967301287a4458e5950106986a90c60f1e024cdecd119e30d3eeb03086603c026c147ace238325f870637cbfdcc205c66f81b9f444784598430fde0825958006ccb067928813c788e5967258103927ac23d8f3014cc185fa79b24e86e514711521dfa0c67c6f2374924237d1945b869c8b363f41118ecb369c6510f00bbc6d8bb4868c6297384da9bfbba93524bb0c9541bbf236e5d23ee726b2a40d4e822f6d9480210c0c1489d1618842627388ecd226329624ef7d466c33a018e75cc76b6c01a7adc63c431123881c16203ccb301b05651461dd33da26e3cee14e1bfa481d94b9475ff01e780b38074c2666cb75cce3a4b1900fe9ce35f99260fb22ceb8812c04bee9939e03c61d8f8c237608973d15c77997f9f870031dfa794965dc03e4c9b5dc3dd5588170ef3eeb859d0cc974c148c302612c5841e2c503222b08dd3aa1610ae68ca38700a23122ce74633805d9da811e66b1b3c41c0282ec899829f65c33204104f764dbbd16c23048da356890635826a3511b18ccc464c9418191ba4e137ecc268ed0671d291f81490ee5933f823be74b738839a5126641b4793272c82ac371301ccc4a7bb448f85e841a22b1830aed28e7653fb5e9461c32a7bb02484293721d73e180e89f510201f2e669c65ca13e02e533eeb908d82221f8939c68c65a05192d47b01fbc01819004dcdc4321fb0ddd7621540b13822254d07388e9ab9c992bd98a58cb5057a1338fc0daa410f7299524613722ebb6b4c4634033bc65b86e6081f66dd12df1130a09f9cd6a1b2cd599ad6a42902b6c5a34eb4325a79a963d52b7ca71dc2087f32c1fed4aee97b877adf2062c6334414b69192565c073c8c3fa2e796b24d30f7a529b309e00da78dab9842fcff47b4912fa88f08dd0d2553bc7903f87e29661e74285bb64cd0aa322819d97004d2104dbd614c8a9e017515dfeb165c9ba0f1d36e5521084e3b8d99b640f914c5ab7b8b2760c883e4cbc3301bc1fdd31cd4ce14e932d69bc34ac15086f18450dec073853347be6ede08cfbc4cb48372765510ee9374030f670e5864762b9a910d818b10c5d00048021096818c49f64c8285140d9a6fd3370436f91c5a3f1d2a0a380ce0a11f1d84114112e49d31d166130632418ac18803a6e89ca829c9308f31292f5c116d9f2862aa6ac831328f02631127078176555abe01a40c665d137f3399702d9a1ae19e8faa8b7fb18b90cce83bb69d84ee0e1760e11aecc843c426b89c634f4cb100d82640a761aa82a8c211cc3061084d6266c83c0bb522c5d8348b956a8ce04648abea65877f17715ada10c363018f32ce91688001c1185d1c7f6f87e2950e19916c3998c30c1052cdd2e830c18920220bba6cf10730a44941e03cb75abed837e3afa012da836db2c2eb28bee4aae7079e7d84f04b4537d898a530232d893d4450af60825ad81544fc85d7cdf261f03036ed843f2b639e3ca149291a738d3ce8b7d0ea15265c0245b8b19ce9051c83ce91893c62f8111830c75a221555c25c4114d387b331021ced07e22822ac450285123fb09b06c1785b94153a0097e5f52f5fe399079f70c536f80522960cb74e576a2ff36e63c813c21a7f88eb85b9b56859c66cf74c18a7b88720624b6ac601fa4a7122c0ac2d415bacca982587960507736e43cea702b9f2c6501f48e7af630e49231b3400a486e271de5cc7aca65a090cb990cc760111df1e4dbe7601b4a5e732e7138e4cd893404264eb1522cb7e6599b54c263345c176442569b598398498c19a764451dd2cc91801122078d0744239680923060e7345a1c64d202447c8100910751c310d90b6183a41619e0054c51d3f54c4ce8077463919a59696593ae20f726bf7ab95ca10d4662043233dba686fdd62cf2061a2edd1d29a19106709bd37c50f3469b885ca04e1b0f82af96e40282aa30f330ee549006808b95d3673b20d985263109ae14cc64eb65b88ce94605a5d87a0802d1c9588739ddf242143b4902f88c216171a3e4c2ee627139e593f741b2948426445fe35d7104451252949bf6f4b6294511db784c665120813e0cc63e36650a38c8efca39a67f2cf1693b2d54c48cc4803b80114511eb4f118289c436900bccc96c4a6603a9995a4812370113f09d90fd4d6d6b0c5ac7092ad5d31c1ad616f1316ecc65b11031dc05e345b4e67ce7a043d7ec1dd14beca6a1c811f8be0660815e5a4720e23eb99b23c8055fcf099f6aa50f6560106df06b6e6b12f87b34c74763cf1feac6d830d7754018d63b22fd5f0267629b030aa4dadc1058704f990e80b4af38c800f6d4fd9f38cc8e234d493c41935f3502bc42be660f7814b8d3f51997c73d6275c70b7dd39cd895e24df11e9de174fa6271c6a1508624f0175cd906021117945a46b0cd257dc8e395a05219908c783c420293a1e006e99a58610b2698331470035c621636d11c459a1c17fdae1617b650848b958d3c830771022d08e602a8895abbc7d8ab277343e2449b328bbce5884915537be5f13570011d701933cd1dc55413c696b3b811d7ebe77444263cc751e35c2181b84c52590e697601a93eb31413309ff63c5f3b171491f50392dca28e68714749a091f08e46a0261fd908d51366cf128d56fb269b2664781f310025862860655c0d3813d25933c4f99cd8d2ccb10e29ee01ee87f34ad8d40c93b2a0b7096b49b2fb17c0cd3d4224e38459e34ec6b29b32a40ed5b7ef24ecb1bc02dd2a25d4a9eb9713d8303b9c13fd7f94aa73f5b4fb12d982feacb1facbdee5803205592d1c8978c2133965146e4071ad2cfaefa9761707986582f3c049ee0324673122af8da680fe107c1fa4fd15c1052f021f62c6a927fc882e23f0a9c59c2ec2250b343bc8eb77656d8429c4b32cf9388d513625aebf197f8c03153389cc83b9e710d24c09276a570131cc32488ae78e5ea06ce4e30173881876b0a318020cf67414e249583cca12488b0b0aa26601c158da80739518472ef205fb463b0790e7e9e2e0964425246e1926617141289fdcb9cff22c7fe348a107b6073fa06e3ec3174fb3c37cd8eb8b3220ec517a50a565f284f1e37a6ae0114c08070227ee851ea3c77148e83cc4790e1c93cf1d06b587a1bc836a435340c85a21c0f82c10f99c9b025632310ada254c3be6390d6c2fea3cdafcccafe3de8733a8d8218b6628f4858eb2d04dbf0cda6294b189829be8b42df28c69c086c35871845fd25fd2cb992e50a3032946f0738653372140bce68d212f9717cc604e92915d8a9426077f21b949ad2abcc1c6aad252a50bf278eedde6a78a3e149446472920d09d53cd0eb2387888676c68036589d76c94b8329f61d67be491f0ae48a6b0883e2cd6a9f2aeeb0cd9f20eb4241f95f9a4e329df57631924252a490c68cef9729f1139b3cd23439915c7a06b2c4b6619020512b929c944429f3a0cfec6500b674de9ae9566621a11f95ce690976db119d6dd65072bba18c73293342270c642402702089fc6499371da2cc90ec77b16c43d51585126ba7d813cd724f19286ca7c73c4f2482a6e4734fa5c7f528595a26d200e812248834b08d4325cc3bece6c5843adea9ba1e479b331793c7acd80680bf2c748d06cb3ad62a6536b0c3cd91de3ac374019dad9edc07861f4baa3cce2c1135c900e2c264ca06dd2c246b2b68ce63dc61b99c82d77e837abba16a1c1c7518bdf5fa4f021732e88a247519f86fdce68ec7f619e2c5358353ff027d5a6b55bac8d0b14928b004b99a4c13802758227f4ea4b861a24de31ddb640e34387ecc36e1ba86d9219aa1801a992c73b748739f858f10651c144c9d3a09ba87881c3262cab8eb3434c8106dddc08404c23cd48e5ce2774777470a426d71336b9d5998e5166a13b18e3c75e9d82e3dfea53fc3b9dbcc72a7eccd9473f676b56872b856f6e0951e78b811ef51c8530ce671720e91cb5c800c49038b05917fe1b7880c067ce8a329a9aaf88de2675c76ce1655748e72c1dd28f250898d05e9da54a00004fae7cf679118cf505447324b1029cf10860331ddb34c4aa13cdca9e8177fcd88cb8e0e525c312a12a8fc76b33626b0b68cb197a8e2a5e1b60d852f41e875719a26c076d878b24369a6e057b2d18d28ca52220b30dd5aea1c4ab66ce866ea9b6bc76ac61229e4ba5b448265788b288d4e61ee1fe63cf007c16649f44a4ea72c3a4b60cd9261961428457a4c915bdad13e5f97b4e112cf8f40fbc9864563e21ff738d0c8256c23ebec0a749973b279b66cf034b46282c6a95c10a5721893e4b9077d493dd5173bd75abadce27507b1bb6c10a6016ff15cc8c413d6843c49dc67351ebb74db806a8ba08d98408ca26f1df28cf3e7418d9fafb8754f7b83addb23a44030a3bb49c6a96111b05320bc2b129c04963fb0f649f27541a72a4932c4e5a0e53b67e7ee21d1e11e0fc4dea63627bd90eedf2aad501f68ff7fd3ff0f081bf34d39cefa114cdab62b5b8ab886f0a3e6f8abc76e99978b100e800c92a71b8ccb1a66542dbdc886043485671e22e5897a44ebaeac22e604bf0add6e49fb0d4cf93ed43a648e40c6bac227b9d7508c2e4460b94df90618f69bb2fbead1b2dbfdc4434f740925a0cd396017b0a80b9a6cc356259e7d603f5e3a39059d32c37785fa458845abe1d8d0e60013221930cf16c470cb30dfd6750df665b8fb17cc3220418e9a56784184e0d3866e84920859d164545471c1af2111728b39244ca682f04794581a63e3340119b2c790678f65ae25f38f39928dfe5667e34bd905ca9870e456c6d84ba2750badcb1caf80b63bdd680e89363987dc005b04319b5dc684201471b19ba264a22480edd48d0374db115c1b23e419a764e8440e6198e47e90e71a220347aa15e784a166abc23222b27804b8c8c1379e2d16ae49d1aa361489e3446a19360142ada661264130dda670499538c77816519b9f0be21ed5ea0c9364684e75f57dac8d1e8439111d0b3f00305c6ecaf9db2df08c0e9c5997a8f987196610f18efaa6e4e03b09471cb7498392c08a8842bf64c435a09937ce03177ad9028917a63fa919cd9b6adf7886e4e62491b261e0a71314615a56a06d398b8b06542b652da304f899b2bb94a694b84c95c65fd51f59eb04c9b077c8e1c5ab79c04d16585766df8e1e722bde4fd3ae49c0c265b114d08148200fe08c1c8431f11213c55e736b6b3e82917ee3065e13b864d0be0d31bb7643fa316cacd9d55d523a030e90679387250bc25fc132019f761d641399f3feba68eb20e58e9b028ada773c03ebb5c03499e7d4f31e15da366fcb1dad1b87d46210bca3511963c9a1d43b1611493369840002efcf5e5f4440110ce2822bdb6b8bb935430ba938c9222ce2276184769ab8270bf05e1b035658ebfd3350d3e332d293544c22f0190e0a79f3ba5038e40207559fffd8ef22012c9a0b3486eb9a651246d37c010e094d8e24a60455b5c3745643600d2f4ed075af2996008a6795f319604c40b0b325eb00e6419562690c6c6fb047cf3d87bcf332724b4ac18f07ab15f72fe9e8a1ebb3678b20d6935cb8b358eee335db9385d6f323685fcc13e662ce3a359b29eb0250c08a48a72c6271ef0ce20109d2be51987851a8f5acc44e1a138458bd3b2b46d4116d7d2af55441bccc146ccdb25a9855efbd2549bfaa44be64eb7234d6269c5b269ba8af4ac005d87ced91b62aeb921a9d243d0e50c88c55fc37ec39fd5c2de220cf1c6935343f687f1e4fbc323f699aa714b6557f5f21da3cb1a8859e4be169e5b233c28dc8a2a913b9348266684ba201f22673e859eccaf8f33777fd29cf06d205492358c2cf94bb9b49accae0b10c5095c655da3d93b7830951bd86ccacb6fe2575166bb96b774bc186208a82eb799fa1b86348621d19d896bf537bc7a3a546c24d9d3806cfeea562034a9cc4484d8a8c79c532abb4b3204eec98f605640f3344325bb1a8427c5bf3789b0c4a4ebff1bd07d976c65f57c9d9924945f1e19b18ce5f586be55c8f3ad7e03e18963cc0b149913c42c933a33a31a71417c5f31ed5d468642066f6bb47f30540d25e38e2dc61913dd938693d198449b46536ae70338a2d8d6cefbc86ee2107ccf661980c67b389d415234a91e13ee58e1992ba75e8cdb62c73361de199c38b328a980bfa7a10d4182fe286372f1796990e7427d0d2110065c326795c69e01dcac5ba66f3852ff53611d126ef9771bdb73258677f9046cf90d7f3866a49f0e26c036c4c9886540398d30672eeb24988680586e67a2ad419321b2b1e0d5d1c486d2c6c1b678f43e99367b3b390a56326bbf2261e303295f0efa30707413e93903411a67a985b405d3454da8b5862c0332b52efe2662d7e3ec4056442a7763b153a10dfe7d968c44e6907212cf8e78a1b1519d7f4468000594749b059644d180d5b0a86112ff79c64629a296470f64aba6cfbb7d0c43ccb0239049645433d4ac9fd00d03acc3ab2351ae1be13654c704586601618f17f930623d77a66baa35a3aad50a7c6716dac5df2e5a27bd528f48462ebbae33986ee7548bd3f8a608b180ef9337e99661057a6126b47c98772589ffe0d21238cdd2cf17413f8dfe5da23e198310c2f1618f79ce5d4fac73ce0aedecdd0a0ddd4dec88f14faad18c2446bad5ce81d22cf13cc12edf49abb6ac14042d16c4f6076cb1a060b02ac328584cb1a54de94ce665011cc7479364eb888c9f40c69aa60c93e279ad18d00534de7042882aff98889dd2f79cfc18df9a376d10c0dc10e0908e3a14d3f4bf429484420fe43408384e2ef1b651ae504132e9a642922c7c0017283ec49c96a33da7050b34b68456a1e4d4ed19155d792c194b56c5b0f2f8d6666727e84c12d6e9856b0bbaefd6218f3a0faef4640cbb0685b692350803cdbe731e2730c33900f17f0980430e25313578bc30680f33c0139f44c12568b0954a04b341f8ab984964d9d1fc0b077f7d377374d8f25d2022312c9c2e15ab3252c8d479a18185adc4a8c1620390887360f2c52ad1126fc93200fc73947116c08b2f485f74e4a709dd2cdacee7e3b16677491b48b2f752ee28c2b0f88547ce2ec01c03c2c992eb7cd80ccf87565e12c444413249830cb2a0a02e02e18eef000602f800c86f03f58950c9838143713a491e09a0fa01506e8ce7b261a7ab012cf30951654fc27ce3995dcf6947c1a29f3c6ce02a3248a310b7af2091fc8035681fa9a91950f0424346c36c1c76742f2a18c41aa63c587b143051510b682b8e499a106b3b28dd32c28442a6cb4629c37c67892be40727f83205a84370f198ea4b78b03779ed88268e4108595048372741519c6c840c60976f453342950fd4cf8e4cfa246bb160987a6a8315aee19e4b839e5ac20ef1ca2168084c0636c4180110b9d27c0bec26c2b26f8360d415cd2cb4b57b2eaf952c7c06d0601ac71e3324bd0c1c28476c6a25c1a2318d50c69db6ce4e464a90be47f12ddd10604ce2e2079b10b9a63c93a91a1bff215e7ac718bf90316b88bf2db64e096723e59a6241347589e75848873e432527803d572800c136af807641c02c063d3ef196c4ac9b64dc35008de2ec90a21c50f4c009321b8ade26e837883be4982640300be8fd70dd3ea0869c418cd42711ca2161e845f53fd44856c030b4882146c978a09f06ecd18030b1a096ca643a7402f8c62ec03a3b6b19a042024a7ded9102776c25a80d00ee83a8119ee66d95697d70ceecce00a99b19dd4ce8fb75998826cc30bcf9e65c022b76f3b6d96238ed402884b5062397c157580af0a758a923ec2b49b0ea292de7a8c72013927ea32d7cbaa0cc4455d5ea111d2eae97e353c69ce8a8b474b8b0cefdd52e11730e8664c32809a91569dc6ce43a88652382a9bb18cd2c707e126598c46204840a08549cea034619000e0fbabcb300994ac26112502daa62aa35cbd8865c87882d551b9154d2a61b43db27d8d5f1b155cc4b6778130ddee807d70e338c01208b2bbc0dad2ca72e1bc01ef09c39eb12664d6a6bb50582582e66ffc87081f8e683621ca0a990761ce116e88a04e25dd1513464d297813f27082dc27a07cb6988acc01aa9bb636472131bf65c35c0f6c3a145c33551ccc30410c0df6b126e1c5209b236ca20245eee6b0115acbb675412dc473a06ef154db8d9828ae22b6b95f0da54702673a69c60037b4f8ac97a499590dbbd5917e0265be60f6669ab94cb99c21c9260eab86c14146714708cc074883313592575612f239bef856803478cf66fe122a2c3ab6291278500acc8116673261cd8ac9f87bbd49b9c4ceae6ee29663196ce996e498545053b261dd1e15c22c8e383acd366c033729b536a0312a5159e4364a72eed9a2ecd772c0ebd069c459c03053d4585b282635bb498a8774f2d2881206eb16729518c8260a625b4755d216327254258367801f6ff83d688d2509b3e6e84565558de7eca6985d0b42596ade247f0b139d64089fd013358cefcab961c8289ae8167cd01224588120dd322c411f48e183365a2b41be46428d50441dcd928be4010a24ffd0c49a27546af9cd80ec21431b32a401f406e0865aed69239edb745c2edf62a9f35a8372bb10011e873638a61d93057eb76deb0dcb8940f05a4c1d6edc349304382eccdaa7b860bdc3eb43f8bd1e554a284607879392e2186953d0e0183327bf225f819f5acb0409c09985da075402640075c0d9221d90201782298d28e88973b8d9a23828b7451e206bc907461ac5dc8da0465704cbc3d8272044593444d02f1261c788b17d4966d0612f27e53915982cdfcc7b16c5871b8e3b43fa99a8409be1c30b9c1e2b60426196d9dcf6e33cb5e498e6e87bc55bb34b74601a8b2aa0c82373ded188db1e831256ba0d5063624ba367e4aac5f89bd481440025a1b2ea64445652579e46962c22041fadd27620c3596424eae0b81014b113ecc678ebb68a67404280620cd83c96b39408cb435c24ebbe2c58cf237a1c3d0f20e7134308c16d869232a1a51c3408a76133c4d9c020b676dfd6c6585a24bf1ae0966d76118658438e43bf324ec627579009b8f8cc28a7231b2c58a7b52009314e06ec5dd48848aa4e832cf1d34d6138148c196cdc78639b3f622b0effc2a513cd57be87579b392d83e89ad11140c8f4f2bd2a8bb854cf525e959a5cc8a0a95daac4de627007b43cf27c163e4920ac34e292b101959c9283add0adecaa4eda311a39c0ce07e08e2d8a4964d5b8930c9a3e08b52c01b521e426603f29cf80d34c098c0f923c5b5421cfbc47cfeac2bc294e0ad649b1d25bcb233f0d759982e69489ac4d9c6f9338e895d481e6c00ddc6f7d5dd875301975b4ef0f39b72cb40e958b1de3ca050a54e91e78b32f7a306b991fc418e701838ddb643739156ae0ae4c1ff079caffec91245909b58c8042e7914f0025f4798374190ec507a4d112036f16270f694e85188c290ac9cd5ed5deb92ccc8900305638d686f2ae50b11a4b6f642238a0c821667fa1e8a02b4cabb1d19500be214f343640491501493e1d897dab023783bc61cdfba2497c8a1afc7e1b1e71680258b296c050447e833671384da37d21d2c13b5e05c8fd0c7d27826997bec74dda4767502745d8f44e8a2718086c19c32673de8de378b0931b4afd61cc1a1698d8fce43fa99101e8a610f49882c04764592821a4bcea9e3f2d9a5bce32934cfb4c58d2ac75b8b98bb5a63719fd89720fe2c691b7354eb6bfe7401758577c55aba58cc63da37c199cc215122319321e0060926074a3fd12f5d33203b86208c1261f2e8ec0706f86b6e91778460d2ee8884dd3314e2f056079046c9c94c307c2bf530318a064814425250f950f348001ed84f3335aa2c812bb505614021900773304b110a02c27148cb152d302bd46665c28c26c268f9052757c1a75eb81f097e9ebb9364e596e51011107c3fae3ed23c619d6b91d8d0aca10efdd3380105106ac1aa4099d4d408a6f1b361628ae18833aa82d210809abf498a45d210441a414db9be80417c08410afa93589f076f0f5c8b91024192e58ab76c18923af116c89864812f1cd4a92cb9eae0997489eb424e59a881e1e83b09f90880653ba4bd2169c41a6d03c7bec863687b1033ab2c989af59e34ee22334220121f12ca5b494801d545c0a6c46973c4caf66cdbc94cc26e743ac04d5de2410e30acf407e81e90d05c68ce337038446d63425785c09964705bb49230d0443b348ac4209c7198737d494964a21513dc59c4cc8387b9832c0a8654b0c42889187fb61bf939e6113248af069269db7597e0456e905e5a502a85d8472aca06d2ce08b28498a6107b160cf63a4f324d8119608a006caa421c9ade09e60c61a01c42c4c5861b03b0cbb363ab950d85ff046df38c60fe0126099c1d500c1b1e6939bc4adb0499856e4e3b633156a93905a4b32b304d71e51b317b204e4f504219d10c4bd659a97ad59c3ac2300ff7a44719174cab5f994373219162c5b2fd8010d7cfb2480b0a44c30078096ccdb8ae8c52c3aa33609c025c9368d0edb9ac23200a236730660d71a671f32fea5842e64e39f0508c4e04201b8cd49a2cd23d60c49aa888882038e2c8f61c053eabf4996fedb55331930eb1474d390591a4e80d47355391b9103d242bb40d13a431679ee9dd348ea7c72802aa1d95d9316a5845c6308430225f7e244ed4db8430f14e061738e9ed24621fb4dc29052da4bd6adc738232512875cce2d6f9b18c3aad4d1f1641863660096305886dcea27ea9330f02b8bdc9472df830e5a4215919ce9457829622000003071a2ad9b2f71633c866a4120b165be0a0000b7121386ce99360b9e30ce1c2c7c38cba3e01828fe8991ac0dc04a4193fda9644611390805da3f450d1c304cc01226e4d92d902e83164f30ccb49a5b229d12c4e023c801a15821664a0b506d9b2b4d10038d7acb6047a4ba0cddfb1c7339acd9d2788b35c257a32a5329f9944d10c136e35e43f8079538b18c1ae1288937a07c29f610778c560f1f62c6032a18c36e139dc141686fbc371a98e0d9f794a40ba6f8c4704f69568cde222c16795682c846b1c9d3bd1e8fa2b893c01b8a7c5b26e336e142d86659040086834442124c581e52b19ba4a5754712e81a39549e6330d9851d86d43930b062806edd5975c90f2c89b229e9b4cdae819c320f9fa7c540d9dfa81f448a9a61c867c69e21c1b32dc02b8230426fcbe0233ee9b33ced5656ad18a9cf869ea2ef376dba30c83c090c5a443c17c1990fd41f9071fa01c929645ba9c52ca748cd8f99e053685a6dcb9162794a7799eb2a5b026ca612b88f8c5029c62fe1c7b852194b223cf9165f9303e0918b44626c5df5e40aec4cabbe252350291ce90c3006d316486106607a8953869180e3c0968d1389a22c03440dbb2177893617984815721b1b441a804640670430cd226d34211931246ef104830cccb92809045ba4ff27183669b923c76b4224d1b64e8f056015c74d00e102266929d7688018e0041c6c67af65ba4aac851c6d5ea01d6f7652108511b50f547e2800ccdbdccac69002ffe6ceb4e19538d43813fd4e40bfd391e13931d82c702b3b4691a02c3a5efdd87c09a0a2439b8a8874a19a8d3cab2d5dc1449117f1db37333cb078caf65d629313c2ae928b6a81d8e96f73413186bc16f63f1f1d8f9a32c193e33f30e48b2e787cc54cb567481e2d5e1f4674b5a0c8e99cb156373d9e6cf3b506abbf05e71bf12909ea547557b0ba9c2cf63166838c487ea7b05630444f67ef1fe3e81692cd743d98bb00c0733cb76c483eece6142317730c79551fe98cdce90f8ba85976c164d943c9d9ca2eb1a2580aa4702761d81a654e1164aa066d807d64888af4d6cc8434079820d5001301d58c8ec4b3c139128d3307c596962ce0de832f4cf25ede8d1fd1970496a2827b3242670c6076f0bc50f04a097610db4884e637f322709324369894cf382ca411e567704909602d9908ab127180126b887aeeb16349ca9c0112370a184ce41046be11aec9a648d23258c2b064aa56dc284360be061bb242c4a6c174113124734a2361452cc2e846269d1aca343403a03008e427dd3322daf40ae802958ec6fc85619e37f799b21cb3e193cd0e0ec63649bd55042621db2d1e58d0c67148f04d94c105218c3afe1e9a1401f699d23c2da29c88cc73c15a23b4e493d92669199f280b6429a631ec512493554e8d0c4d0076c5be18ce8c3e7bab86dd32e0825831c094fd7ad4308c5a0f38824939d18ac75a31db1ea34c091744deacee0fb2801f47cc824260dd66dca43e322e7051a625d85d48177002e515788e04fd3472c8d90549f7469fb2d03918ebb572dfa07aaef30c5560cd532f09e3f3f5eb79edb3408637dab2027f13149eeff2681c1094dde6fc7fcc0e4532abc2521379ad4632531b74aec563e9c248c5ca4d071007d07f86ac47a1400e5c822c7cbc998745a2856e51d969f4f5f0304bcee0f4710150c1df2355b981907d42f8158af546caed176f8684dd2666152b4b0d95ee8b571980dd27bf33a01e288ca4c71911344bd60c83780188f50750f20938c090c127110d8bd0ec03d819283fc86c2702ec264a8bbf0797b401027b134c7384107e203231738830c772e8970c8678270e11c49c62dec5d1f69b4404b034802c43c92a4a6ed2a8b50e613f02dca51c69c7e5d232ce1783aa1b884d8572c14c58d19dee4cb843bbd6f4108047134cc1b0d74293240d1e7a910886f86c2dc160acdc92a17ca8cc23c051c240f382a0df6f792ae3ac58c8be1b6e7f42ffd0f51ef384859066c332061817b4ec6445f51dd8cf03249a0cd5a36b0b921ec3b5524b667e31c0c764a2703ea999220150918c6914241318290e64c51122e0abeaf1e71669b149964e6b511b4296cefe2f2c2bb589ef9e6819ccb0244d6c32308d8ae04a011995df3977ae65958d516c575cb1aacdac04074fac54bc6a772e8b39e3567ec20286ccd8c484f3390f5c42ce2b7799b1eed82426d1b28826669fa5b2a494664ff70580fc8ce876b2cb3d986a626739b5549c6672834e4bc52641ae310810c1ab22481b2ed8b3c88938ba8186286a6ad11c24cc854b1a8304134d41a2365d8141d3904d80d56abf16945d65ecea6eb18870ef186198791aa90a34b1921be3fb42d2bae9334b8df5c7710356a5c3c9812925dee95162224232b711a8f853e355c3244a1a08fa353cd0134b848aba49947c4a18658f5b8c3b788853ce602659988e4be736842844c68362f9a334df812cbbc102b5bc0782688f208e5ece4b1247cd31a4011638a8b916cf7c693049ba04f2566a4960fe3c57f45eccb64b40b15d2a218472673db69e7d2a90c03eea580e84abb6aa938155b20f090ad4ef666a61b14cd9a7c1290721c6074001a28b9ee05e296b73212541ca4436b90bc2324a60248c80100496e92080f1833627a3700d89cbe9224b5198246326889a2d476de1d2b6edf801b6f25aa59d99fd500133045cc897130f51d481604c309b18e1b4c85921c25ab23c30cea5e8b4913224318618c2e7696c5218860f8bf009d3e271eb9ec5b9248a275a4908dc5d06ec8771bc488440d62445326445d1877c1310850261b9222c0d11ce97244e02658e8605999a8cd02cc3912fea887ade6b843115a211a601abb25012705b9c94aca54a1e32894946fc803c0cba568b13061f3305c8e7cbfa9474593b9845aa91dda71e985653609e418824f311f2b109c0637585d1cafe832432f0fb260965cd202d502576733621d2ecefd6d8f02f708b00f83b2587a2461c32ce41cce8ce19352cbaca1f64893826c1f01fc9d668e98d6c7b608181530e11cda4668e516661b1b8c5b44a0d5fe293874589261118dec1f5c56a8766d9c47f769b688da75cf05f0bcb360e487a4b14419da5df881a3d013fd74361708ba0d804ef0d8c841e4a9883891608aa52930ac295e799b3edfccc0c65526db381ee8e0dad11ae0c0b7a33fc0d42f549e774298d5db7a0d6a93219ada259821531d2827a7ab01b39c23aa4539a26af924668f10dc0de0e9921435160420364bef3c54cca270420f45057fb95549a88a42c44b712658ca1f137812225c466005e47bd6b62e0aa30d788568fd46d48b27c288302415ec14794cd2729c7d8b24a12c1d285ecb122d453a0de92e48d0c67964e8c04699961deeec1fcb17a74d11a06debb0c1d27565bd448c405699170791de6817caa8bfc04ed26c85619b69124ce016189789eb7421671645cc0a7a78024e8d4b518d1842864d520731b97a080ed79460da58c45670c871a29de243374575758c43990ecb28159567073c7286186c590d5e7ccdad62a60aa3d0f9baa40b0441ada2ecb35a7d00046155b0933ac0827344d1068549f62cd342384e264992a350874e1c527f999809ab666c4fd223992749610f9fc660d937619616c9ad20761924e533702b029123810ce27890f6310ce29e1a53559046ed55e68bf834c0666a0e36ec1e683551f0c2bb5c200be8898618ba31cbecefc1dd636eb98f5c1f4c3282f947c766757261a1ce4c63a019ea98480a32c1ca409020631a29beaff6fee22cabcd546d3b6e3934ce3a6977dc2f04f71475cf9b835946feb3d6e9949e43e812ebd4398c76e23026cbf86b367bac58db00d06160b6bbc011c23ea9fc7802360f2535c652c1256e5b97cde6bae6583920aec6590f2620c6accc9217d4957d1f3b7899168fd3d83d783242a6cca7891acc46b5f307658a01f59e7284ffc79e02aa4ba8698fd21dbf34772019da7ec6847d4fda6b2af1ac619fa46b866f511ce1cc24e3c9340f726751f87741db20e26c51f8bb4ce9a7b40b76d607696091369d20e17f91004da6bc61341a2284a76062c718440c17c4fb3b482f043d9b51e9dcd0ccc133d9920c9150d27bb6e1ca7ca93f8ee48a332d2f15bbc201b204389e3c45a64a076814c45a0e5082584a75244c2ee094790df0209b2a2c18639e339e9923426312fc90f41a8b6791507b2fd8f7b4de26d44509749928ddebf068a7050af82882d26492b3da280ce2151238e15cd387ac9f1ae903eb938f705892cf41f23f77927ce3369328bdc79232c511cc8dd76c1e84bd9d006c030c4c5f62ed834a110255c19f29102a2ac81a4212ad8c9c42c96bca1684da07362f8a880d2470be4138529a5fd9b71b42fdaa2c72221f76692d4310348cdd1f8d1320ba49628233534d3ecc526685f54295c16f4d630ac9b020c4072528910462221019580ae58ce6d72a0cbaff986583fbaa53cfbee01a0ac01c275501c1888adc74673bd394466b5ccd5c83a2ebd4133c0ddaa66680220c87ce4695e5853d52a9be6279dc1d0338ced6a28bbaa89472da70098e2e1961bd0cf09860071a150e108531f3cfa46d21c3a6cfb24b850bb5298925fcdb0573ab28fb526a88f555d08e68e16859b2cc8d975ab10e099052685a913a09e4ba037041bf2ae214345b39e12c4c21c1eaa9ea0f900619d828472e65a07feeaee74e1597fc60146cdf2073cfc80cd964a990d1857e91b110cdd565533717a25ccd89310b39e645ae82209e20df867cd7b0219fc30e978209daaeb1c49371b307ce3fd108bf36cb412e266b0d80b476d772436356c8718e319270f7596f821cf0ef60a4336588a9db49b36fb19e4a3da413d918c81b44d97d095ede54af56659c5ae00d665a4dd89197a983ce2e65b163d322ef9075ef0061dcfdc67c5e8d719215d500f41f3d2a1809294ee115da5cd146dc6d3ac58e6dadb282bf5146cb9eecd1252afa15c3996c690cce78c02f11ce075b1ac9db8fd76c1650102d550f2b4ca380496c308161730cb1eeb6690a70e602422f5aa2dad92d9b9bc89f1d606c02e8b953adaf835dd91220b06049d11a5d916ca3b4807ec64da032e01311e9647f01106de7e7dc571434d7b473c46dd910878965165ab00c6d0ff8072294a4a5bfbd7aca804e42b42f13bef9e2481c4ef2a5da7c093b3120e306b21fe199dd88fd2362796e252c651e155aac51085f6e4abae88abe26447828d8e6f5d58534d11e8052603d6fe8b8d279158815ac7f397e07489d06c71ed1c23bb621912c1120da40267087318f12eb0ff6864df61e007617157c5e5e31202a806f23c41e3100c0864c9f154014148e4105915d0730e216e8560da3b5e41a08b639c5e413469a0c88eb8032cfca29bffd0f8cbf3860729b275bb30c02f3a07412c3da7af2c259d4c89c5d8f751d2989a4a61011bcc3942bc0dae77f570c19c717b555a2e6b2f5baee5ca5b975c91e3dc73963caf14518457972bb7849b66203649f0cc5f212ed03f0450e760e8978c12124c610e7447c52c887a119cd9445e0d19b380ca9cd1a2b8d21cb9c6137d9f408823ea31f3d85c8406cb78be8cf26ed363afb147860922d19f048036a3230b395cf8ffb4419e48e644214a8bd85cc407a232146f18650ae0c4ba99a980867133a0f7ba64fdbbad8ea26d28172dd50c519d13e10b4dc03428806a20ce69c44ad309daa4fc57b5db03f00772319ba2bb70027960b3fbbaf17962848f54c5b01484d31dc5a302e91964ce22e31473de59fda881fc0d1b1c6220f3635b34c415ae3cb7ceb89c6c430c592055ce90e40ddadeb6c1d4312f6993b7e10a5acf5ce28c93a097e0fce3a6d0f2c29e97f045705a0c89567b27afb246d17986419dbb84fdf3899d545c3cdc164729c97821c7318eb877b06b48d59206a85c4b71d5a04ba246376617051bc0e38fa76c2c62e1b50f1285d80193d140951dd2f58d20d02c701d8897997888a64601a94451c7a8cb016dfc4a6aec724452c0f046b24107760314e48b24fdb0d1109b7e4fb2442ba61b099ec48c391371037c348e6f9608e94f08dfdea09b4d5a16e907b1311842e4287776b06c288f30e3312e944b8ae97bcc1a0c559728b98d3ad8c4379b996c000e655b9079b20881301980cdea4a3b4a18e90f53f75430be9dc658b21a8f09b4663ae609528e8c7f52a889f007b2691d19a07fe26cab48615642400662581b45f1fb025482a88388814e1c21c82417243929228c0bf33c31ac88c2afa717eb88782d92679f985174e366215f0ea5162a4119e148c64ea6100d28c42d9320019866e63522b829d7bc75a11c0b4ad7a350076f0029d6bc6889b925b945e27d39504d9aa0e03f47c84b0eb5151cf91c62c260621530d4126c0d9ca6f05b8b403600e14460e90cf6b9004b4e69b89208f106c436802a08dc3f98cb13111639b205cfb679d732f30f08c64c66c6b325bba5eef1b86d8fd8ee4a75a31c3a8cda2c333a99002e54c18161bb5cf56e19d44ab499872a32e06ec3b1b7cb794db6c5e7d1c3bd520df83d4437ab247852c3b27499f1967632e9af7868e604150330c7185ed3111bdb76a5449219a948fa5aa12050c4ef52a9023274c0c230e7509ba025cb580e293d04f877a55bb128d5a2f0b602eb9c452c909b89340cf2d222a532758a28491cf2bc99c67c07107f2b08e3a5310e1dd9a141f7313c14900e0275898147e18c52823965b06effb23b8e0945e8bf0613095041926518f05e63003de0163d9162a5b741c41294ab35661d17857dc205cb10648679de2b608eb904c3f659abee356d16e187194504c862d9919e034d513490171eb0d25a5d10ccac000d010718d08745230933172bce302b07e5bcc4422c5fc449c22427c873a8858100a64f18055d40e17ca7bdaefef29929e50f07e418a18a0dd0245e7cd1807cc4e6c11919247067dd38238c8f2b9c37e16d108455b7dc096a05228130709580b4e6e1b77961180c5d88a13bc2d00ef10d98b04d806483a80a2fb22687b613e41c862d2140220c62a3979c010cf58c467b2b1bd9688d5e2f4f2203fee07a07350ecf46d1b30b1521260831673310bc20786883f2620b6b0cb047cc22669a121897ae70ce324b9e1dc06ed29e21088cc7f4a6220488bcccd71251b83b04b28600f44c90e3ebb29b808d85183b0298bb383b0ab20bbe04b26faf79a194b26fc5671f7dc58a1b57600391ccdf795e93625838e75b66a26b845ea2be99c2fa037d4458148d91224ff413ec5fac2132
private def rightMask : ℕ := 0x80000000000000000000000000040020000020000000000800000a000200000000084002000800220000000000000000000000000000000000004000000000000004000000000000000200100000000000000000000000000000000001000000000001000000000000000000000000000000000000000000000000080040000000000000000000000000000000000800001001000400600000000000000044080000002000040000010024000100004024000000000000000000000000000004800000000400800000000000000010000100000000000000040000008000001000000000000000c00000000004000000000000020800000210000000018080000000800000800000100020000000000000000000000000000200400000040000000000020002000000000000000000000000000000000000004000000000008000000000000000000000000800001000400000000000100010000000000000000000000000000c00080000000000000000000000000000040000000000000080002000020000000000000800000200030000000000000008004000842000000000000100000000000060000000010000000080000000000000082000000000100800000000000200000000000020000000000080020000000000000000000000102000800100000800000008000000000410080020010000000000000000000010400000000000000000008000080000000000000000900000400000000000000040000000000000000000000080080040008000010040000000000000000000000080000000000000000000000000000000000000808000000000000001900000008080000000000000200000000000000000100000002000008012000010000000020000000080402000000000000000004800000000000000000000000001000000002000000000000000000000000000001000000080800201000000000000000000000400004800080080000000000000000000000000000000000000000000000000000000000008000000000012000020000002000000000000000403000000400001040000000000000000000000000000000000000040000000800000000000000000080000000000000000000000420000000000000000000920000002000000000000000000000000000000000200420000000200080002000000000100000004000202000000000000040000000000001000000000000000000000000000000000000000001000020040000000000000001080008000100000000000000000000000000000000000500020800008000004004000010000000000004000000000000000000001000000000000000000000000000000000200000000000000000000004800000001000002200000080000400000000000806001000000800000000000000000000000000100400200000000000000100001000000000400100000000000000000000400000002000000000000200000220000000000000000000000000000000000000000002000030000000008000002000020000000000080000100000000000000000000000000000000040000000008000000000000000000000c0000000082000008200000000000000000000280008000000004000000000000000000000000040000000100000000c000000000000000000000004080100000000000000000008000200004800000000000040000000000000000000000000020000000000000000000008000002004000000000000000200000000000000000000001000200004000000000000010000000000002000000000000000000000080000000000400020000800000000000000200000000000014000000010000400000000000080000000000000000000a200010000080000000400000208000020000040000000004100008000000000000000000020000000000000000008000001000100800000001400000000000000000800000000010000000000000000000000000000000000000000000000002000000000000000008002000000000000008008010000000000000000000000000400000800000000000000000100000000000022300000000000020020000000004010000000000000004000000000000000400000080000000000000000000000400000000000000000000040000000000080000000000040000200001028000000000000000000000000080000010000080000000000080000000000000000000000010000000000000008000000000040004000000000400000040000040080010020000000000000000000800000000000800000000000004000000100200000000000080000040000008000004080000000000000008000040000000000000000010000100000000000008000000000200000040000000000000080000600000000000100008000800000000000080000000000010000000000010000000000000001000000800000100000000020000000000000000000001000000000000000002000000000000800000200000004000000000000000000000000002000020800000000800000000000000001000000020000000000000020200024000000000000000000100000000000100000000000008000000000008000000000200000000020000000000000000000001000000000008000006004100200200000000000000000001280000000000000000000000000000000000102000000000018200000100000000000080400010000000480000000000000000000000010000000000000000020008000000020000000000004000000000000000400000200000008800004000020000200000000000000000002000104c00020000010040000000000100000100001000010001100000000000010008000000000004000000000200000000000000000000000000000000040040000008000400000000000002080000000800000000020000000000000000000000040000800000010000000000001000000000800000000000000010040000000000000000400400000000000000000000000020000000040000000000000020200000001001000000008008080800000004000000000000000000000200000000000100000000002000004000000204000000800000800000100080000000000000000100804000000000000020000000000000000000000000000000000000004000110010000000000410000000000000000000000000000004000400000000000000000000000000000000000000002000000081000000000000020000000000000000008020000000800000000000040000000000000120000000000020000022000000000000004000100000000404002000000000000000000000800000004020800010000000000000002000000000000008000000000009000000000000800004020000000000000600040000000000028000004000000000000000000000000000000100000000000000000000000000000000000000100000008000000802200000000000000000000002000000000000000000000001000800000000000040020000044000000000000000000000000000040002000000200800000000800000000000000050010200001000000000000000000000000000000020000000000000000200000000002000000000000000000008000000100000000000200000106000000000800400000000000080200100000800040020000000000000000000000040000000000000000000000200000000000000008000000000042002010000000000000c00000080000000000000000200000000000000400000000001400000000000000000000000000000100000000000000000000000000800020100000000000021000000000000000000000000200020000000000000000001000400000000000000200000000000000000000000000a0000001000000000000000000000000000000000000000000000020800000000008000200000000040002000000000020000008000002000101002000000010000000000000000000000300000000000000000000000000020000000000002000080400040000000000000000000000000000000004000000000000000000000000002000000000000000000008000004000000000000042000000001000024000000000000000001800000000000000000000000000c00000000000000000000000000000000000000000480000000000000000000000000000000000000008000000400400000000080000000000000001000000003001001000200840000040800060000000401000000400000200000000000000000480000000000000080100000000000000000000100000000000000c000002000804800200004000000008000000800020800000000000000010000000020000000000000000000004400000000000000000000000000000000002000000020000000080002008000000020008000000040011000100000010010000000004000100000800000200000000000080000000000220000200000040000000000000000800000000004010000000000000000008000000010000000040000000000000000000000400040000000000000000000000000000100000000000000048000000000000000000000200000000000000000080000000000000000000800000000000000000000000000001000000000000000000000000000000000000020020000000000000000240000000000004004088000000000000000002008000000000000010000000000000000000000000000000000000000000000001000000000000000000000000000000000008000000288000000000000001100000008000000000000000000000000000000000000002000000000000000800004000000000000000000000008400000000000000000000000000400000000000080000000000000000000000000000000000000200000000000000000010000000000010000000000000000000040010001000000000000800000010000100000200000000000000000000000000000000000000000100008000200000000000001000000000000000000008800000000000000000200000000000000000000000000004000002000000000000080040000000000040000000000000000008080000000000002008000040800000100000000100000000000020000000000001000000000000080082000000000100400000000000000000000020000800000000000880000010000000140000000000000000000000000020000800000000000000000000020000000000000020000000200000000440000000200020008000000000800000000000004000000000000000000000800000000004000400002000200000000001000004000000008100000020000000000000000000000400000080000000001000000000000000000000000000000000040000000000008000000000200000402000000000001004208000020020000040000000000000000000000000004000001400100000000440000000000000008008003000000000000000000000040000000000000000400000000000000108100000200000008000000004000000000000008000000000000000008000000020000400000000000000000000800000000020005800000000000000000000000020000010000000040400000000000000800000000000802100000000000400000000040000002000080000000000000800000080000000000010008020013020000000400200000800000004000000000000000001000000000004000000000000000000000000040000000010200008008000000100000000000000000000000200000000020000020000000000000000000000000801000000000000000020000000000000000000000000000000000000000200800000004000000000040000008000000002005000100000000000000040000000000000008000000800000000000000000002000000010200402000000000000000000000000000000000400020008000000000800004000000010000000000003000080000000000000000020000000000000000000000900000000100000001001000000000000000084000020000180040000080001000010000008000000000000000004000080000002000000000000000000000000010001000000000000000000008000000000018003000c000000000000000200040000000300000000000000040000000000000000000401000000044000000000000000000100004000000000000000000000040000000100010000100030000000000000000000000000000000000000100200100400000000800000000220000000000000000000000040000000000000000000000000000000002000000001200500000200020040000000000080400000000010000000000000000000000000000000000000000000000000020000200004000400000020000400000000020000000000004000000400000000001008000000020000000200000000010400000000000000000000000000000000000000000000000000000000000004000000004000000000000008000000000000000000000000002000200002000000000000040000800210c00210000400008040000008000000000080001000000000000000000000000000000000000000008000000001000000000200000000000000000000004000002000000000200000040000080000000000000004000000000000000000000000000000000000000100040024000000000088000000000c00200000000000002000000000000000000000000000000000000000000000002000000000000000000000000000000000100010084040010080000000000000000000000800000000000080000000000000000000000080000000000000000000008400600800000202000000000000400000000000200200000004820000010000000000020000000000402001000000000000000000000000000080000000000000100000120000010014000000000000000000000000000108000000000000000000000000000800200004000000000001000000000000000040080080000000000000000000810400000000000000000000020820000100000000000000000000080000200100000000000000000000004000000000000020000000000002000000000000023000040000000000000000001010000000400000000000000000000000000002002000000000000000104000000200000001400000802000000000100400420000100000008200140001000000000010000000000000000000004000000000000000000408040020000000100000000000002000000000000400800000000000000008004a000008000000000000000000000000000000000000000000000080000000000000001000000800000000000000401000000004000400200000000000000000100000001000000000800000000000000000000000800002000000000000000000000000400000000000000000000020080000800000000040000008800000000000000000200000000000000000000400000010000000008000000000000000000000000000400000000000000000000020021002000080004001000000000010000000000020000010000000080000008000000020000204004000010000000000000000000000000000000000200000000010000000000000001000000100000100000000000000000000000000000000000008100000000000800000000000000000000000002000000800040000200000000001000000000000000020000004000020000000001000000000000000000020008000800000000000010000000000000100020000000000140000800000000000000000000200000000800000000000000010040000000080000000000000000001000000000000001000000000000000000000000000000200000000000000000040000020080800800000000000000000000000001000000040080008000000000000011100080000000000000002000000000200000000020000000800000020000000000000000000000000000140408000800040080000000000020010000c000040400000000000002000000000000000800000400000000000000020000000000002000000040000008000000000001010080000000000000000000012000000c00004000000080000010000000001000000000000004000100000000000000010000002000000800000a0000010080000000040008001010000000120000800000006800000000000000040000000000100100000000000020004000000000000000800000000004000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000200000000010002000000000000000000008400000009010000002000000000020010000000004000100000100000000000000000000004000000010008000000000040082000000000000000000000000000100000200002000000000000100000400000000000044000000000100000000000800000108000010000000010000800000000000040000012000000000100108000000000000080000000404100000000001000000000020200000000a00000800000000000018004002000000000000000000010000000000000040040002000048000000041000000000000000000000000000000000000000000000000000000080000000000000004000001001000000210000000022000000004002001000000000020000000000000100080400800000000000200204000000800000008000000000000c0400001000000001000000000000000000000040000040800000000000000000040000000020080100000000004000000000000000000020000000000000001000080000000000000000000000000000008000000000000000040001010000080000000020000002000000000000000000080000002000000000000000000040000000000000000000000000000000000000100010000000000000000000000000000800000000000000000000000008008000000800000001200800400000000000802000000000000000480800002000000000000010000040200000000000020000000010208000000000000000000000001000080000000000000000000010000000000000820000020080000000004000040000000000000020000000800400000800048000000000000000004000140000000000000000000220000400000000000200000000000001008000000102000000140000001000000800000000000000801000000000000040000200000000080000000000200000000001000000000000000000000100000000000000000000410000000000800000000000000000000480000000000000000010020000000000004000000000000000000100040000000000080000000080000000010000800000000000000004000000000400000000000000000000000000000020800001001000000000040000000020002000000000000000010080000100000000000000000000004030040010000100000000000000040080000000200000080000000000000040000000000000000000000000000000200100044000000000001100000000200080000000080000010000000000000021000404000201000400000000000000001000000000000004000000800000000400000090000002000800000000000000000000002000008000000008100001000001000000000200004903400000000000000000040000000000000000000000000000080000040000000000000400000000000000000000000000000480000000000000000000000000000000000000000100000000000000000000100000000000020000004200000400000002000000009400000008000080000000000000000200000000000000000000000000000000000000000000000084000000000000000000000000000000000000040001000000008000000040000004804002000002000000010040000000001040000000200040801004000000200880020040000000000000000400800000000040002400000000800401000000000000200000808000020000000000001000810080000000010000000000000000000200000000000000000000000000000000000000000000000001000000020000004800000000000400000000000000008000000000000000000040000000000150000000000000000004000000000000000040000020000800000000000028001000000000000000001020000000000000000004400000080000000000010000000200010000000800000100000000000042000000000000000000010000000000000000000010004c20000008400000000000000000000000000000000000000200000000000000000000000000010000000001000004000000c0000800000000000400000000280002200000002000000000000000000000000000000000000000400000000000000000000400000000000004000002040400000000020200000000000000800000000000108000100008000000000000000000000000000000000000000000040000000000004000088000200008000000000000000000000000000000000000000004000000000000000000000000000004000200000000000000000100050000410000000020000000000000000a000000000000000100000000000008000000000004000400000000400000024000000000000000000000000400000000000020000000000000600000000000100000000020004000000000000000000000000000000000000008000000000000000000000010000008000000000000000000002000c20000000000000200000008000080000002000208000000000200000000000000080020800000000000000020000000000000000040000200000000000020000000040000000100000000200000000000400000080404000000000040000000000000100000000800000000100000000000002000004000000008000088000001000000000082000000004000000000001000000000000000000040000040000000000000100000000008000000400000000820400000000000000002400000100000000000000000000000000000001000000000000004000000000000000800000000000000080000000000010000000000000000040000000000100000000000000080040200000000000800000000000000000008010000001000000000000001000000000200080000020000000000010000000001000000000000800420000010000001000000040000000000001040000020000000000000000000002000000000000800080040000084000004000000000000200900000000000000000000000080000000000000000000000000000000000000000000000000100001020000000000101000000408000000004000000220000000000000000101800000000000000000000000000000000006000200000840000000000008128008000040000000100000000000900000000800000020000000004000400000000000100000000000100200000000000000000000000080000402000000000888000440000000000000000040000004000000000000000000000000240400008400000000000000000400000000400000000000000400800000000000000000200000100000000001000000000000000101000000400000000000080000000000000000020000000000020008000400000000000000000008200000002000000004000000000000000001001000040000e00000000000000000000000000000800000000040000002000020800000002000000008004000410400000000000000000000000000000000000000000000000000000000000002000000000000000000000008002000000008000000000004200000000008000100000004000000000000000000200000000000000000000000002012800000000200100800000040000080004100010000000000000020000000202000000000000000000000480000000000000001000000000002000000000000101000040004000800000000000000001000000000000008400000000000000000200000000000000000000000000000000000000200000400000000a00000400000000000000000000000002000000004002000000200000000000000000000002008008840000000000000000000000000000000000000200000004000000000000000000800000000000000000000000140000000001000000040080000000000000000001000000000000410000100000000000000000020000000000000000000000010000000000080000000000001000000000000000000010000000000000002000080000380000000020000000000000000000000002040000000000004000000000000000000000000000000000000000011000000000000000000001000000000000000002000000000000000001000000100080000400000000000000000000080008000000800000001000000000000000008000000000000000100001000000000000000000200800000000000000000040000009000000000000000080000000000000020000000000000000001000000000000000000000000004000000000000000000084000200000000000000000004000040000000000000004000000009000000000000000800804000400000000040000000800000000000000000000000000000000000000008000000080000000000000000000002020000000000000010000000004000040000000010001000000002000000000000000000000000000000000003000000800000001104000000000020000000000000008000000000001000080000100404000040000000800080800000000400400000000440000002000000800000001100040001000000008000800002000020100008000000000000000088000000000000000000000400002000000000000c1000800000001000000000000008000000020400000040000000000000002000000400000000000000000000000000000008040000100000000000000000000080000000000000000000080008000000000000000000001000000000202000000000000040000000000000000000000000001000000020800001000000000100080000000000000000400000000000000100000020000020000000000000000000000048000000002000000000000400000000000000002100008000200800000000000000000000820000040000001040000000000000000080200000000000010000000000081000000004000000000000000100000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000400000020120180000000000400020000000000000000000020008001000000000000000000000100000000000100000000000040020010000000000000000000000000200000202020004001000000000010000000000000000000800000002000000000000400000000080000000400000000002000000000000000000000000080000080000100048800000000400008000000000000000014000040000000000004000040000000000000000000008000000000088100000000000020001000000004000000000000000000400200000000000008000000000000000002000010000000080000000000006100040000000000000000002000200000000042000010100000800000800000000000000800000000000000200000004000000000000000008000000000040000000000040000000000000000400080000000000000000000000000000000400000000000104000000000000000040000000002000000000000000000000000000000000000000040000800100000040000000000000000000000000000080000000000080100000001000000004000000000020010000000000001004000000000000110000000000000000900000000040000000000400000000000040008000000040000000000008000000000000000000000000000400000000000000001010200000000000000000000000000000000000040000000000010000008000000000800000000001000000000010000000000001000200000000000000000000200000000030000000000000000000002200000000000000800000100100000000800000000002000080000000000008000000000000000000000004080000000000000000040000000000000000000000000000000000100000000000000000000000000000000000000800004080000000000020000004000000000000000000040400000000000000000000000000000000001800000000000000000000002000000000000400040004048000000000000020000000000000010000000000008000000010000000001000000000000000020040000000000004001210200000000000000000000000002000808010000000000000900000000004200000000000000800000800000000000000000000080000000000000000000000000000000004000000008004010400000000000000000008440000000000000000000000000000000008000200000000000000081002000000000800000000080000010000000000000000000000000000000000100000000000000004801000400000000400002000000400000000000000000008000100000020000000000000040000000000008000000000000400000000400000800000000000000000000000040000000000000000401000000002800080000000000000000000000000000000080000200000000000000000000000000000200100000000000140000800020000000000004800000200000000000000080000000008000000000000000004000000000480000000000000002000300100000000000000000000000000000000000003000000080000000000000000000040000000000000000400080000000000020120000002022000a00000000000000000000001000401000000401000800020000000000000900000200010000000000000000000000000000000000000000000000000020000000120000000000000000000800000100000000010010000000000000801400000200000800000000900000004001000000000000000800000000000000000000002000021101000000000040000000000008000000000001004000000000040000001009040010000000000000940000000880000000000400800020000002004000000000000010000000002002000000000000008000000400000000000000004030000000000000a00100400200800000000400000200800000000001000002000040000000000000100000000000000080000000000080000100000000000000001000000000000100000000000000000000000000000002000400000000002001008000000000000800080000080002000000000000000000000000000000000400000004000000000000000400000000000000000000000010002000000000040000400000000000800001000000000200100000000000108000200000000000040000000000000000000000000000024000000000000020000000000000000880000000000000000000004010000000000000040002000000008008000000008001000200000800000000000004000000000000020000000000004000000000000000000000010800004000000000000000000000000000000000000001000000000014000000000000000001000000001000000400001000000000000004100800002000001000000000000000000420000000000000000000000200020000000000040008040000000000000400000040200000008000000000000000000000000000000200000000000002400000000000000000000080000000100000000002000000000010000001000001040080800200000000000000800000000000210000000000000005044000000000000020000000000000000001801000000020000000000000000000000000000000804400020000000000000000002000004000000000001000000000400000000000000020000000008020000000000000000000000000008000100000010100000000000000001000000000040000080000400000000800000000000000001000000002800000000000000001040000000000000000000000000000800c0000000000080000a0004000000210000000000000000000000000000000000000000000000000802000000000900040000100040804020002000000000000620000000100000a00000000000000000000040000100010008000000000000000000000000000000000000000800000000400000000000001000000000000000a0000000000000202000c000000000000000000014000000140000000800000000000000040000001800000000000000000000000060000000000000080110000000810000000000000000000000000000000000000100008400000000000000000000000000000000000000000000001400000090000000000000000000000000000000000000005000100000800000000000802000000010000410000010800005008000000c00000000000002100880000000001800080000000000000000000000400000000000000000000000041000000000000000000000000000008104000000000000000000000020000000000000000000000000800020000010002040001004020080000000200000000000020000000008000000000200000000002000200000400808001820000001000000000000020000100000004400a0040000000000008000020000000000000000100000002100000000000010000000002000000000004000000000000010000000102000000000000000000000000000000000000000000000000000000000000000000000020002000000000000000000000000000000004000000000000000000000000000000000000044002040800000000001000000000000004000000000000000000004000003080040000100048018000000008000400000000000000000000010000000480000000000000000000000100000010001000000000000000001000000000000200000810000000000020008000000100000000000000000000000008000800000000101000000000800000200000100001000202000020400000000020000000800008000000002000000000000400200000000000004000000000000a00000000000080000000020000000004000000000000000000000000000028000000800001000000000020000000000000000000000000000000022000000000000000000000000100000000000000000000000040001000080000000800000001000200000010000000000000000000000000000000000000000002000000000010020000000000000000400000000000004000000000000010000000000000000000000100000000000c0000000010000000003000000004000000100000000000000000004004000000000008000001000000000010000000000000001000000000000000080800104000000000000c0000100000000000000200000002080200000080000000000000000000000001000000000620002000020000000200800004088000000000008000000000000000000000000040104000000000400100000000000000000000000000000000000000020000040000000080001000050010000004000000000000000000000000000080002000020000000000000000000000048000000000001000000000000000000000000040000000004000400000000000000000014000020000004000000020000000000000000000000002008000000840000000100040000000000420000000000000000000000000000000001000000000000000000000000000000000000000000000000000040000000000000010000000000040000110000000000000000800000000000000020000000000104000000000000010000000000000000000002000000000001000020004000008010800002000000080000000000000040000000040000000000004008000001200000000000000060000000000001000400000000000040000000001000000008000000000000020c00300000020000000002000000000008000001004002000d000000100000000002020010080000000000008000000000000000008800000040000000000000040400000000000000080000000200000000000000000000000000040000020002000000000040000000000000000000000060100801000000000000004800000000000000000000000804000088020000000000000440000000000000800000000000000000042008000000000008000000000401000000000000000010000808000000000000000000000000000000000000000200010000000000000000000000000000000000000000000500004000040004000000000000000000010004000000000000020000000000000000000000020000000000000002400000000000000000000000004000000008000100000000000000000000000000008000000000004002000000008400000000000000804000001000000000000000400000000000000001000040004200800000000020800000000000002000200000010400000010000000000400000000000000000000200000000002000000400000000000010000000008000000204080000000000040000082000000000100000001000000040000020010000000000010000020000000080000000000100210000008010000000000000000008800000000000020080000000004010000000000000000000420000000010000010090100000001000000000040000101000000000000000000001000000110000004000000020000000000000000001000000000000000000004000000010000010000200000000000000000000000000000300000000800040000000000000040000008000000000000180100002000000040000000000000000000000000000800040000000000000001000000000000040000000050000004000000000008005000001000000000000000000000000081054000000440000200400200000100040100000000000000000000040000000040000002010000908000000000000400021000000080001000000010020000000000000080020000000010000001000000000000000000000000080000002000000040001000000000000000020000000008000000000002000100000010040000000000000002000008000000008000000000000000000000000000000002100000080000050000000008000000000000000001000000000200000000000000000000000000000001000000080000800010000020000000000000000008000008000000001002004800000000000004000000000000000000100000000000000008008000000200000100000000800000000000000000000000000000000004000000200000000001000000000000000088004000000000000010000000000000000000000000000000001000040000080000400000060010008000000300000000100000100800000000001000000000008000040110000000000000000000000000100000008002000000010000000000000001020000000000000080000000800000000001000000100a00008000820000042080000000010000000000000000800000000000000080010004000400000000000202000000000040000000000120000000000000000000000800041002080000000081000000010006000000000000000010000000000002040000000001000000000000000000000000000000020000000000000000000000000000200000000008000600000100000000080000000000008000000020000000000008000000001020000000080000000000000000020002000000000000000400000000000000000008000c000000000000000008020000000001000000000000000800010000000000000000000000080010000a000000020000004000000100010400000000000000060040000080000000000050000000004010000000000000000000400000000000204000001010000001008080000000000000000000000000000000200000000000000000000000000081000000040000000080010010200000000000000000000000010000000000000000000000000000000000000000000120460200000080000000200000400000000000000040001220002000000000102000000400000000000400020000024000000000010808000040000040000000000008000800000000000000000000800000020400000000000000200000004000000000000024000000000000001000000000000000000000200000008000001000004800000400000000001010000010000000001000000000000200400000000000000000201000000000000000002000800000000000002010000000000402000001000000820100000000400411000000000c40000000000021000000000000000000000000000000000000000000000001000000000000000000000000000000000050000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000200002000000000000400004000200000000000000000000000000000000000002000000001000100000000000000000000000240000240008000000000000000004400000000000104000000080000000400000000000000000000000210400001000000000000000000000000001900000000000000000000400000000000000000100000042100000000000000000000000000000200000000220000000100000000004040000040000000000000000000000000000000000000000000000304000000000000100000100000000400000000000000000000008000201000001000000000000000008000200800000000000004000008000000000000000000000000000000000000000000000800010000000000000000000200008000300000000400002080000000000000000000100200000000080000020000000000010000200000008000000020024000000000000000000000000000000000000000000000000004008c0800000000900000200000000000000000000000020000000000000400000000000000000000000000100000080000000000000000000000000000000200000000000010020000080000800000000000000000000000000000001000000000000000000000000000000002000000200000000004000400000000000001000000040000000000000000000000000400000010404200000000100000000000480000000010000000a000000002000000000000000000000000000000040000000000000008000000000080000000000000000000000000000400000000000000000000000000000000010060000480000000000220010040000000004001000000000000000000000000100000002808000000000000200000000000000000000000000000000000000001000000000000004008000000000800002000000000000008000000000000008000004100000000000000200000001040000000200000000000000000000001000000000000000000001000000000000000000000000000020020001000000008400000000000020001020000000090000000000000000100441000000000000000000000000400800000000400000000080004020000010000001000000040020000000000000020004004000240001000000002100002400200021a000000000000000000000000008004000000000004000000000000840200000020400000000000001000000800080008100008000000000000000000004000008000000000020000000000080040000000400000000000000040000000002000000400004000000008000004020800040000000004000400000400000000000000000000000040000800000000000000000000001000000000000000000000000020000800080000002000000000000000000000008000004000000400000000000000000400000000000000000000200000020000001000008000004004000000002000c0000002000020000080000000000000000000000008200000000000000000008000000000004000000000000000000100000000000011000000000100000001000000001000480000040000000000000000000000000400000000100000800100080000000000000008080000010000800000208000400000000000000000000000001000000000080000001000000008000000800000000000000030004000800001000000000400800002100080002008000000000c00002000001000200000000000000000000080000000000000200000000000040000000000800000000000000000000000000000000000012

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
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755367936+i))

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
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755367936+i))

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
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755367936+i))
  have l := left lo hi lowFixed highFixed i inside
  have r := right lo hi lowFixed highFixed i inside
  rw [←intervalCanonical 0 97860926 755499007 3 lo hi (755367936+i)] at l
  rw [←intervalCanonical 97860926 146791294 755499007 3 lo hi (755367936+i)] at r
  rw [cover,Nat.testBit_lor,l,r,←R87SeedPartition.intervalBranchJoin 0 97860926 146791294
      755499007 3 lo hi (755367936+i) (by omega) (by omega) (by omega),
      R87SeedPartition.lowerInterval _ _ _ _ _, branchCanonical]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
