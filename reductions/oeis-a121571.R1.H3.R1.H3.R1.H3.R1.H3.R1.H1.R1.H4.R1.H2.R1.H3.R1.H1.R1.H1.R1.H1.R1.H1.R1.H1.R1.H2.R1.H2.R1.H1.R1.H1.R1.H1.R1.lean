import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
private def oldMask : ℕ := 0x275827ad17bf8b0635d42d209be14ce3e70121b70daf9cf436750f4867faabc6798bd8a6a52093143c3e399b3f3046b5e6d10646adbec0c40e45f3b0da4ca35e313b8d418db2243983e4d2ff75c13d2bc667d67c2014d7d5d0e7d2695f16f32e749cb2516c7858aeb858829537acf32caa464a62c6a83aad4886fe9921f98891aba0ab4b170b14e6fd23923800e2c79aa2d64f7301b1d4f805bf49705886f66df7d8cc418e8280665bf52d804e22fafa2f8f20d39953fa3f1698334e0ba64c860cdad730c8dc7b4b100bb9c649b6473388eb297001f40a403826c63d88b4c214b6a4635919505a233b91377694f14ab78744fe34eb1aafe191c5cc34e858434619cac10138db96700d293adcd8ac3a3209582100fe9e83e0564101e363b1d849c06d9daf93837a1281fca298c0ae603ee853152508107e0c1a4d7c5227c1da04d6af3027d1964db186e33a44c59df4c16a86e58a84fb02bcd90dd22900f5ba325e98e22b6a86448a4c796e8bc4794f8db134d001d842e1b689bd4f0df25214a104824b6be68b833d422f5c269967c304db5c378c11e6d826288b104cda005dcbf1010fe039ba4280432fc08e154eb9508a21fdb0c29a42983372e84ba62d4178f19174158a219d3ad60b30230b57480915e1683e6e6db878f330b9921ac226189736d5b21cdda0e36d10243f3214bbd2eddb8c75d67db83cf3a151916a8f64136ebfd228d5c22f85b187cad2a658c32aa017493c21e20ef066b2b48d2974bc31bc9bfad70a5e22858b195906ca340eb6450473f61c0e8df27e2092359092194fb1924a018e6f5764129db4842ed6dd1fa5d8376d36867def95cc2a52e9aca128d3e019787587fc089508fe183fca733bbde842c8a784b92c4cf7166b95212db064edab4c15b16670531dd6286ced134dba63d98d658243c491423ea721d8de52499b2b16615dd5db43b88e31e6be55e669eea58ed9275c19004d7d813402917deb920b02f997966e153648c21dc9e494e19b28cc1ce87b8bf978f628b7b6bc81ecbd09b80738bbc6a25759d189aff0117678c88940cd03a31a81edbca10c4bd2ecd37470ddaa25c85c904025403d468513188d545e27f10858314d888f307a7cdfa26461b848c03cd2246783b0e792769a2c17708326d69202f836e4daae2699a21c92e622e14ec41e2682941718798775a2883bc8b99371798258e58c6e0be9a9c2d6acb386d5043eeb076981b818e529191567aded3766b714c2212046886509140e6ae74061a66c6ba68134296849b60d7ece7b1a40698c5927f9cf17750311e5abab00c1d3c1015768d81444ae5ef83223af504c75566e1d205b03ae09f174c3116313f248e1b2cdd063e0363c78dae837a0ed9c668505224883dadcb004118cfacbcae4a89375381a80f2672cb26c7aac52a3905e049386277722c3d530076e6b19f8c70047c9970cf823142009a86296494c70377bc8a38a6f89414e5ecca2a4302b951342310dcfb925df670d89abdd9ba4731900ccba76281baf99db8ce5b6b9e73c47f962e6bb888c17e558163e8d87749b22d223706013308960cfe9bb59f1755c53ee5bd348f0c0854d155da8467a6b93299154dc0664db20fde5938649a6c1771f712aa1cd9f24d0d463cc22c6500f6eb7a094ba590719368dbc5b64685e06936daf0c39eb8ad5ad312f3a74980cc9afd22c2a8cfb03be009b5c9554265078668a85854c165059188116ab527b5a13a7d739301cc8dc2439243d936a175d2623a00d9a2f0095aa7856ba733b29ed08fd6ce68ed9226b966667d48cfdba50637175507fee012299c992c9524d7358588bbe701b73cb99374609060de54c00c057e1994b8c1e10d781e283d8130fb6f24000f6e3378ab2461e549379b5458bf9cb2a70ab18a32c80605212556af271c9e00d823f133c131c804fcdba08b896868b346489258c8a23ceebc41294376ce67dc93d76c63c8a2c3d80852f6fb38d9121c9c312639b444ef3647109f4a3600c9bac4c8a65e75e3ccd984dc2f35d1dda94e20ec8ab2cc112d2463b64cc536e9681a9b1e65af0751173d356db1c8fd30e0b13a1510cad03107e108094201f7cc7146d9258082449d3be61bf64cda84bea0d4ef936c7bbcea54911c09530b8a8380b2a9e69be26c3827103d277ae0de49a628112d1fc53ec5b827916a986ad54d07ea551bdee25351fe08484d924533d47b28520dc9ba711050637869cdb94dac2f6559c83af556c1b148e3e17a5e70440504fdc1523e782e6862648b96b88413e188a0601b402d0ecaf193281e937c5f71cbb9e3e9eb1638f01fd6ed73e636178e7b26b561ba85e6e8b374b1112149dc2416309e14f21f910b78d143c336128c0ee06e146d30679474c037e151499ae7a6dc7226b08569b00f326a0bc1a46e8bb9ddc6ef8c302c3cf65f13816b132cbfd4704f8c4e9a6031ade33cfb9ef88235fc4b01a3fc479b5acd27e9a299fb2c878c2e86e7dddf05963105502b48a177f3771c78ac0d1512fdb8b1cb80e9ddd9f620677040da1982a6718db4c6716728377e3b93b051b3693f81115cb3a61bc64c86432cd0e593e657c530c95c95e6502978c0927d890a43d22c86d8669839a41cc24f87140bf4a35af439c1ef25fc82522c1bb06130559f55caa88b4798a2ecb08c03e41988b5658ef8613671647876cb32f334c76282734eb12ef9d074550331ccdeec93738a9c8a870a3e6d2484cdeac3b57e045d226fc7851c54b7451031bbc2b6b663063cdc8cc1546da78cb86f80f5a308ac340e8f811d53c4eb1096822c34e49ea21ada8d8978dbc90f23cb58e6a13463139bdf9a6a589195dcefe1f975868507115d17ce3d7e9d5a40395e9dd927f198641c11cf4f7d634be0bf316740b6a1c19d26ce24e3a4c83cdcb6303ba41f87b466d7f0e011f083b3bd6dd15450ee183d3fe32f359035e41b23d3bf9b0b5ff2e5031631cf5c799424adaace02f20d591460f8cce932319fbb4146176719af745c6455dad48c0a6343b1dfc8cbc554242fe8d8e0b7a363b813058c682070c44cc2ee2dc111849aacc36219bc3754be6653830d0b44e03e01e3c894ec107fa192405ef70d434ecb86ba2585514c3e4151b3003c575c02fe8147087996f5831c689a13e692610c0ade0c517459122ecfd2b5cd220c5da849371c08ccbccc972d9321e98e806b0875cf51aa543b1b94d802f05712c45f2ca506153b2bdeba126ef334d62e7bd7382e6a542a4b961be08ee4ec32d130b0de174c28d20481ec79e9f3598ccbef10b11a31a83c546699f700c1a50a59328e7a042fbf2418dadecf246f4999dce560d08eb229177e8b724fe3c6417d14a99ec5a047d74c1d4c98c04cd22a2b8bd4e15a01ba80cfd2bbc5d91018dbb7edb584519028f10942abf0a253366b8afe33926a5d4f50bcd8659c1c4f819f5bca377db11dc282a95ebd264a2c4ed0276ac5802c767e03ded1ac0eb6b79e807026a06e11015b00543f7b5830b2c2711ea1d09ecd1e375916268d46c417ae9cc3966022652a2014c6146b3902adc3b635557711b1ac801260402ca5fe2e0a9f04c47ac7bd8b9c8380fe1926794cda42bb162589d4c2e01877b5a9d5b6933e32bd5ad03dbbc131b6dad0c164faf2c98424b134244ca06f0bfa18d88fa5863a7928185d8ee3ec45a03ac2da10c15f95d6719d36b9e05d866c075f9e8459be00d92f700820cbf0a46f0140285d2dc320c54149935b28574c61db6aa9a1c2aada9ba0f3a1614b5af32af6dcca57dba78fe43029c372c39b48135662cd96ef196e9ebf17a95b67f106419f3eff0e33e628b694a16a1f62dcd4820ce9047691fbbe5063359fa3093c42d2d778ab25ce0751de89010d1da523f71ec3670268336bc86fa134b39cc0ce247a374f84f8a5890c01316ebbb802c18709432ee83040c93d5a40e7df9dc165d4c713bbb4f5963b61b91482e124111b00618c40db4df09b51973479433f3adc027802a7240f66c5231077322b839142299166e34e7752bac10f71dfae21f21c8d1de34f89860dd32cbbfb7a49d261c92a5318ddecceee779534c4c724b5d7945f9e7cb365ac612207a33720ae17487563a3b38c3b06aeb1dd104e2d64bb2a591ad39b3b3793905c4162d77b3bb5fa26dd0fe0dc94c1bb6309858eac0c76f51152ce3844c2313faba5cf49277bd3962a8e7469396072c6db35858d9f166450b7a998fc0d203632aeeefcb736b82621de54c11b1a0a0f588810349c62cf0244f8f338bdbee32826ba89c8cb18a60d864cdce713ac9de08f1d23bd26ec45d641e4005995949d836697154888edc6b7e6aee8467a46b9188990fd9e453f01660a72f913634da003771437ed08267de312aa9d12796fe0d1f7b60750ce5ae0d5aecdbd79398da036038a5398429877e009222643070abf26f0812e922b27fd09f9cd712709f120b86349351d50af6e63306f7c1acfe04fdc23876e9f005480eefdf2e2cf6412a4ff62a12a40c588c9d7a7e13a119dad7eb287c871fce857960dc04c0a547bcd998d2518365ddb5481a7272109204a54c6f05d52755caf8a67b83e48c4745fc76ee7b5721156f5d387a14276699ae5d1ae75da6c60fd333d63085696e4e1c57007e0ddcc6bdd3d872a982a3d079046c680521bf1bf667a1cd2390fba49270c638ca5530814d8354aa8a8d1ddb609c110488254cf89274ce666f7a2146dd2351291950478171e45b7d134bc1e7b6756952da6679611fbcdc32738e714830fc7271fe23fe85b5aa93a623a644a1e6fccab88396ac4f4f438411fcbbd10900e834c950648e58b431310f011a1f9c06b364fa095cff9513459ae6c66910f19a46faa243fc53c8c5c9ec18a335978b2f89a457fea8e0b0b778386f18c695da03004f00e593048a8531f7d66254ba2f22ed134314d7dae1c605c1daa8b61063e0b60cd84c70fd9991c58a65bb81489a5c0463fd49103c599029e13d6deca6e637262c85c66d2909c881c405c97020128e85f204617370c088712e34403a0256b3a91c0e0853d3219c2045c610b661afad76ce65aa10c14b42429a319101c50fa80250ebc0cfad35269ddb10d372a0f5b845c1890e09b2a99716d71f7140dd086b1560d823614966170b1a1922d452e8b2e5554e68053bf0fc14ae5261a3bc8a54a5a4bad59f63ca1f6283e556f4835e41c2b8e3aa9ee4fc8053a75061bf168310cc12553b61650f6ac2d8aba89996075fc907d4a325a9227a3bc221f74433fc3997e87e436806758773a33d58268e8b342ca3a6f74f02881c22c121dc1c8359d906b8a2e69b8d5dc53074d102a9c17820b9d348c027145eaaeb189efc3ba692f0a808cf2e9b5e5386adb7fad3cce22dc13a5db2c819c7ae697138f816202b10d40cebf3e036ed19bec1f268005a2e13f13689de009efc33df9af158a68633aed1e5847ceb6df00058e77c3aded0871b7f467d70f9b51e3321d51908a90611ae19a162a465d5b218bfd7ccf516429e8ec5218a239d6998c5d182525491055f30229b1cf018e6d7d9a19cf0acbdd126599c2bc7863458a0c370f6881fe60871c0539a678937e406698791530cb1164b124da1dea2c291e82b683d7881808b823d1531215796694a7b892348899800b5d471c04d68a421e59c36ee524e34e1a536f23109fef86a2c7f235317da4ecc660946905d6188853a59f52e77db13505d9641c30c3b99aa158718cdb9469ff03541b3ac868639340133d140ea3275bc84ae9040baacb5eea22437857bc9bb36cf325df15afce1811888bc42ab2377500766a2e41b847cde716163f899d40cc9b0672dbe19d1078413d1acdb87d60132da1ce54f6d0697d045c2ecb5119c853aa99e733183cf406db3541660b9c7aef89d00d5a6c33e50af547cde596e9ca101443a250991281a928e7ae710ec82579934a981fb1db563ec34c691ee4e71f2cc91efed8761d90a068e30f49106ef2b2264713089005e350c0e1d5466a12409db1cf4c2a761b3a0cf6abb3f391e0a94ef514f74c938478bbcc41972ca8066b01b255b8ee0f69e714d40d0b1438b9ecf9c921413262ca44932e922c1501af056c70813146b107d8aa9c896a664d03b8d31f437a38816a354db7485bd7b96a487c0b57dda67bf73673cc18bfdd66ebe2480dafd660baa4d998c30934f598d2617819eb1b3e664a66f9594f08c8440dfe8c630e26797f7192be542e4389c8e47863dc137c35f385825ebcc510e380220733b74d4303c9bfeacc5e409a91700c1bd598e38a33c42aea7f388f48447d6353314cfc67c5681002ca1ae8b74089995230e276354129d2d658978a490ac7863a64c57bc6f9737816ec588b35779d568c22629fe56707b4adc582e1fb0bc24c308153ba027ce1888020a3d4393a70f41e748c823e3c35c5930b70e3dc6fdba7d079eda12566d84f43990f956286355b7a69c570800094b89c6e506fd4c70405506e0693749896e62f819a5b6454996439933a2bc7a1511aeaafefc2712840b4564b664df4397cbbb621be115347e36d6adc14e2c64e8712858822d13e33a9d68cd137723e71e9e828e29285d2529d5bd1fd04d666abf4011c5c612603997d06ca0b57638846840b48ed60e18d962e1aacc29b09d264d8e08ce0e06c42b6355515dac9960f79ae5709a773fb36cd3ced49f3d311834dd3c7c99605418237a19982d849b1b8da9997827cb397791c36c60e3e1a12cdb236ffd557ccf40c31433bd5eea2f8256f5b43c8e6c328492008d63089150e583eae226b28908f5865174a7a5ec43cf8d5b7aecb6e161b6739ec3a258223de3055e2cb4ac0e38f4a4e802239ee273cdc32d02d1a4e6f97ed5986c1264a2b8868cbc0540e73c1910de205a31bd92cc128a1c212715c617b1c468a25886f4b2590ec9a0b76c734514d40ba90f09605d39cc39e61c350e86ca05d59304a45a22870c541ea40d95add480c07fb47069131d41f08e1ab7eaa002f8b98b3a992c6b282311404e4d77cb6bd3894f0ec17e938cb4fe02352b081da97d8660a30281372f212b0281a8721938be84e55685b4d1f42c5a594269b9cc092c047d9a6c9ba6a48761dfb0631b951c1de269becb33c91a6fca3c732b952167e200705bd22edcc032608cb36de065b4019e05fec882a641c04488531384312cd42a29804384e4afdc32f93848448e2c65edb0044035d3129279832500be35d15c0096306c93073e23567681f28bc4b067d267587aa57b42a20304a46c5e61f578ce3e6a6df3b84e061d73290eecc8495970439b8551c2765151056b0f615b87b48db5867573b107c67ea76f7ba04d9a8e6b51147f3eeeb9762a2dca05c7af658b4d63a34e0d117379212863f192d81784be7f19d6648c1c165b337aa0e702660a7c5548508900df4d640ce16acdf2ed8fc73b633f89781e41e2496e3114320479618c6956d2721e50447da504209e90aa82f76163b5576fc9e24091a6c0eec7f09fec93b425475467db904bb560df91259d6b6cf9d4d081acd12760f98466a8e27c3b074f75565a0366668ee05d117329f066716e2021a8185d839c9a62ca8f42020bd2ade05067cd17c434e5c405c7f06d9839b7da9649bbcec453110a577a28f5798919f41257fea80e59a7aa6f5ba0447826b9f94872302cb932d9b7e4fa96c0cd1704d1e4e6390b95ba854da4160288c78effe0c53f0419aa3c01916c4d5ee483b19d15f04a8360c304bda86cf0ffb2d6d0f0ffa9299059571c031fbb06ec450aea9aa0c9966cba392d7266c6b376098529c0c05ec05a79dc58c23d293eece401df30698203e55027d17a6583a9229983d9bb7c08207abc2bb438b3299c073ee3a7791390f9c1e0a111f30f13724bc22ff4c7906eb738dc21e72b116690d2c4b2f966446a52bfed93705d38934b615ee1218cd36fc7b73b28c896d891e4719cc5bd31df7354109c6e182b72c018369a0e4b70e31c811640a3ceea0174855897dc51453aaa2a23807687202bc51466b6978299c9d9469093a6d0cca67ebb74118c0b84bee6d9271ec27ce117fb488a3ff5b2d1180d56d2b30c95108046df05ca004c207f11a94b93d2d6eb565b839a621d01ec1c0e94e287543d82d5d2b87136930f4b17c17fe9308271ac07ba8c4d582ea4c351c21f413e2140d881ee075b6b11227ecfa58df346dc0a232bb15338cfe1263c613323dbf8cb403341c98384836f69feca35c2a8839a0aca722c07b925f462c77f22111a764d11efea684005db7b4b7adeca3ea11ab2ec3a4749f27a997f8d5843780bac59f1ecec9a77d833085c418a99c459fe323be23c47985a2cbc2c93a695bf10a999247c527138e163c7033413a01e98847387d2c12e5763bf68b882e0887abd796881ce02aeb3319b4264826c8fc8d43ab93e9914c145d435c35b44812145037b747926d09723bf54c264d0721da7e4914c7e023c19ea346a7b238319ea67bcc1b5c0c8b2c143d11449aef7263b61c6107ec26249577c564335e413bca5aef4053366d946a554cf5a5f984b0b35cd9a2514de66d452a1f09ea0731fe09d656e076d6ae6e4486d3a4986e51699db877a5b9e6d127275b5a3e15a62f13bd2544bd81d70e0edc24431a8de999a0de9b669eb29cb1861389b3b90f6ea912b74d3967631d08fc8d08706669575bd58e1a5e1fe61ce9c41743ef69b46a93bbe1304b80baee23944d01bdefbf19abcc2d257ae19ca2ad3757ac90e46cd3685351e70d1d7cf87ecdf5d66c2dd6e8bf2d630a26653de308824c38b16ed8c204855a31b979e51e37573d4e58ad1b7064028980c88528d10a81586266aeb41ad4042361924c8e60cd19db985f3339b3afa22440c3016c932c9c182e5f302abc41b6413448879ce1d418db3c00c4cbd159bbbf6d31f6106c7a9d6d0f700fda73c53042929177e1900057127cd31aca8400f81822f4bf8824d9bdde86682fd9568d98ee1a7506199f30d877209339dc9abbb11584d8f12db32cac9fbefc1055aab2e79de320b5c30cdb66304504f8d8aec6c7228766d3e2328e51abf590e0fc69da89cc2c993a93d29dedea7f5df7644815f00890cc8c88e7b47b19855ba6d36700c15c923d7fec1eadc46f8b9999f44092470f0195286adc3a0d2bf19f6ce502e8c6c3ee0e50489ac9f9ee20b00c3ff428418f7b732589017ccbcc1f08ef66aabee9d71c2ae706c1728080532370a214e15649dbd84061b244fa3d8e1807aea151711e55c466a612b295ac4a4b2df8ff73c80002510073c8a2010a58e44e52848d6805a01706711ac21b59f77e7f2914b04550cd718674c5c74b42f00a77edc5c19a18374c523f79c77b488da66e9250b83b0c154705d93e256427214317d4dacb08a2a0c59f90f0c7095d21a5c631df1140799ac733f02a05c42c463242b86082d1400c15e456202afa8244a702eca7388208fb1ca967736659a86bb63fdc26256620763306e9791f2b578582f457975027695e13e61816438d0724592e198395dc9b10f31145c8f20ebd7364192fccf214d8c7a46560e309ceda8dbe3cf9336ec37e63eb0b4d9bf44c753a9afdf45a1e31d3a4e98bf5a11a755838aaf03d0a94d8196675dfba4cd0f6f7d8f12257342c7b02a51e7626027b2e9008346eabd86588cf8455f7199b47e7f913a91db36234ef845bb28deeacc08031c39c254052493093641b36a587088ec247029d25dc1464e9383a239047c1320e5a9467eadf8965adaccd6066a71895800e95f16947c0d8a367312aaef2a667dd02fe985dc1dae0c9238419b27cf11019689625d95d82c8ed1333bd9346284c3ee766d4218335c0395cc460266a57fc7b86c57327d3c5ab87b323933c57135f3f705241546acb371c8bcedffb32f238951c2a700681c0c99c7a8353f8923d04983465b8f536c65eed1f68c801e2c74b4179ca1535238e85b4444a6872b2d4148f4718f6469925d3470fd59c52391de51cbb405786544bd0bcf8609214702d2a8ca9320f0dcabe7969c46f82582ec7c30976d992c037542e589101c3fef09ffc0c1e175296c29460402e869083c04911b8c188616e8344a9fd8ddcc470805f40efb8049ad58e3e642c42a80944d42181604110cdf2611ec002196300304dbd808cc18cbaf91900c834e62567b91784441f62899ecf47820415a84d866e2e7076f0c1b420ff188c48c7cec26ef92e6c63d42895cd418a2cc5018f04b64d212601eb9520c25179b827e63ec258a3f97d156e13686558642dcf27db084d0428292c434dd12471e280d6d700e43868c820ed4cf8f61bae89a91da6ac6dbebe21c6b206c0855cdbdb157c08473e84f7c3feccb22c291155d3b0e208320ad3b89eab66d1bbe45962a4a38224531ef11d61247660def14b76b2d0462f26fd1c0598aec3f8e0811fe47933a5a30f7d8793bd9d25fd62b2aa29cd0a936f51b71bc392c59f17411004d10a6af6bb129094455b60bd9f99e6025539381ee24db6339e7eed24c3000d6b2f4416b28199e77ca4a3f1b729e916606f51f21eb2673363cc5dd400f27801b7c90cb48fd69180f9a65ca3790b8c3e6cfa287539c941ae53505b1fbf24a0778830d4c25c7272a20673cb957f0dfe6ddf674ac95be5d0cfa57a4c127364f7aef1c08e616075eb006a8996465d65aa6df251f3b0159169f4ae75fcfb4cb922a0d39948dd84489e09010ad636f0131b26763446b7eb1ee88227ce5a23dc592c0f35189aa448675a624100caac50bd254943e444427a59d51cc49a22615e381802d06d62a19b046c29386f90096bb2d38ad0ff0f22e6fe321fb20a1c5292aca2cb4f12551320d632c5719754cc644a017a77d89ba662384c915fb56456e12840d8ae603452e93c063e0144b589362dd0158d7e603edb41130dc35aae42b5aea3844be4c6219b878c3e92ce61a5cce0b6c8f673c49136d47f3d99dad8f98b88fb54d1d78620750706afc495339b49c6fca57a65d77297e9770d99a0d1c78c1b1700d9c74c2e33cb5ef0d064e788323d45e2bd6ab08f7453e33074d829cf20e74dbb4c05a61b750bb8ce847ebf6090af5d64e3aa4da5ee405e3445fe4c8c92e35561ca83076cfba4f1ece68e9365c0f9550dcaf419b6a9d286682fa066bb37591640bc85db60fc240aaa3d87ba8fb8469c1823c9121e99bc116e0f439f30ce2eeb1523b29cb62e89cf190e98c3ab788b9815d1f10a43b3e8a0de54467cf1805dfe41303d018d07c31c41e631c663ae0032ad7162cf26c297f70cb806492a6268c7c091112808d9e495233e541c24c73a7ba076c63826b4b5a05d40470119b0fdf2ea622a46ad7dfc9a07f9bb0e81e7e113aec1d22cc2746180e8cc4ed21f0884109b9bfa117045046614f1a4332304d20657d614ff1e23e878c80c496bf917c45c4651fbf5d93ea6869f360d230954b846590381d12c03fdc2c098045435b2bf8cdd0185385b79ebb7b84b686a0418048c6758f3ca37c4f6511a03eac965eab2402e564977066a0b7d5f353e77b249cc3c1089b3983ba4fb8701af8970e91504997aa2c0c56399c218aa13f23131b89c6299908420147ef2f2e92929c81c6d0b1e688d20a0a17028d919deeb05b3d16486722709913dd9676dd4235a972e541420b9a4d64d50ca983f6437fe32011878dc2fc2bf18bc490493f3543146e2c1f267456acbcb626e03310100bf3b6691b34bc12725e070f9c8a74a17134a8f0e8c871e79deb1957132dcb10d75eaa098bf758f240c4469291d60de37ca39241f8b9ece30920bae4a0512e31cb066d17dc8b0ad04840bef2370e042f27a98c61112c037913091b7cd683a3fa206c8a34f20861af7f429f696049c6c5c73559dc7edc0960829f88985c0711375e5f92fd57a8cec459c79c711a1acc31040759120c0e56fe1745589d72be3a651976bc06637e8b85f8e5c587d0654432c52c3a4e811f5ae772a88501f54de31ab96629a2e666ca7903be45ecfa2b5263cc39bf25537c98e52c269c643e92c833e581d0024e906cb14404467634bd1829e1a7c47749a9e764b80708234bd40460ad18ea8d308057616894f626b51dab9879ccb16d07fe6f8843003bd351558ce4eb6d54084454218e39aa7100b0b9697dc27043a5062175838c59de64588c3da622b71cf08f837c8c2d0298e2af70e616d0af020206f1b9058c7d631a47752a007f032a3b99784cecac78808dc1a30da2b798a6400feeb8f15544f86160aaa2a481a1634dd04487edfc1c384899cff1a2972c7e4be813c1b435dd3c60d79120b9306d3757209c508fc0a1573a4a8e3c765a3b1aa28e047b31704b94a2b7f39a995c5417306b861d0b4c465dd26f3c4d8302059dc31e493d31dd694b83fac30d240a7068a4b30b13f8d490be510d0452a4b3cbf325a062e93bd31196a8f6d354d758ce50c3564db0dce1e4727093cd0823f83e0c8c5f0e5b166ca11440bf0266c614cf8773ee39a5cdb66d436dccb51ee203b6411bf58110ab5e7beda30c4427b42b8c3c4690361ef0df05636e199698845c6c6b1be6104ebeb2d68404bdd0836b47da8f88b52b62718ded06e80f09378723ec56730453c726669640cb15984823f059ff976e983e91367786a8071891405ac761bc1db08ea27822791da18129c13403c6082d3cb25e1122b9e0ef3a8f0cf1a06d93e9b0857cec047a92b1ce66532031e84fca4ac5b962be5e4a526548a8499aa24d202177f70f253705c6427cc6522f19a48e992ad75aa695886c5b92c58439c6d4237fb6f4409223d147a49c8accbf731eb6fe0d932644818ede8498c00aa5d5fa62004014d9e31427b108c6c744a2b6cabb49c43b5c5b3d7bd7ae81d786110846de32969aa6c0463713858e0c97f10f22adf597623a7319902d34f231e4932d8d1e335f311cd3649410d479c32c612af5ed329eae7d7b356b5cda06597f99a06998e932c4fa64fd14a75c199c49e1267190254cb47c69eb3c339aad69b867b028d88567363169fc836e76530c995d6540bc438d4a200c70085d4cc851461caa39896ab56773f1fdf90b7865807c4fd32c7fe9eee988cfdade16907aa4cbb20d1bc2d8bef464787219a0680d9b5815a5574322498eac454984509ab7eef220a7f75655861d961ffb74fece83d29f3a1d20f216d2fe05bf462a163de1a2607cfbe4d93d6c220550c2168d6e6b44949240be0e39d69dedd53df97249b7a6841a9b1641ea3ba28d6fe0f90e1c94a718c3bc8adc942f48f215d886212408f146c3ec00a20d02d06da5a3bbb48da72d6f5728bafdafcab18f88db62be27a8cbe4c10f2555109b0f53ae1ad245e1b76cf3e709e958ac18b59914868c92a2e6b1b1c1e444ff25c360832dc0dcbb5204e026aa703e51986657fe2f1c0445dc6277b3e4ccd84a769779ce004a52d5bd98f92e581581110e0d1a576288685c9084d0a9a1894a01111137893986436653c0e647e720d10bd1c0a4cb9792c195425f6142f8fbb8b98a699a1bbdb7af38b6a7c5f0ceb97075dac74c1b2541b123c12cc5252fb25d96540180f180b37b28a6a96083cc632bbd0a6db1ac504f3e028b0a563e669e01c303169ecba231066471e41cc1e86db03636d92fffc42419ba36c986c10f5f0886cfca96f21e35c661a24bf91ccace1074cb322329ab458fd65a8f946537714d8a14cc0ae3f5d95f50e42de88a359049832ffc18b98b7ba3bba94004f7f4c09d30dc35d21d38401a93d623121f951ce1545e61f3d4d6c008378fdc59d6087b38fa8e585882281ba2024246615157a5c2de411b19379874d5e2408b5b78ba25b89b9419976d450a0a4cbc0c50a30bc18a08dc9641154be99ef43e3306acc0a4d1a42949802796748f8ccada9067b4f328921f753788fc9f22f236659685460827857be7c296069aebfcb22b37c630ee899315ec32e8ae29f956394d33fc0ca722527494910228e5dfc5114fedba21d0aa85bcac48798aba8347c3a66081dd7acf4ae798b66cd8a009d82c0dca6dc3f5e398345c5838367383cd97bbcc8f7d929d708fb9a50975ac51d528d091545cf0efc0a73c5e68390788fb8e046e1277cc0526856a47284e945432e0871cde2264bd2ff9bd4a8311bb93846dc7f60e4ba8cd9a40edaa9fda9c0ccf5bb8b3a7b8dbd4df166e433fd77711020995c9e167918d7215d220e0b1f9864e05f81bae5bac940719dfbf414ea2e10a618c38a422eb2e1fe508d19da14ccf63403d29304d3928d678d31049268a5789f4cc72f51b307ea98a678b3629844824f226cdfb2c1d63eae849f8e31aa7b509db9cfe0598deb3b46f195151945c18823b6c784d8d1d4c43e66f0176aa427090167cc9136e083dbdc9b3458966ca3b4d4aeda6d2bdd3c8ba167a430e843201e74063b4c85280a40b705de8f55f837fe0d82d55bf017b646b22b08975088f52c67ec1d039e160842c86e4993533bc0a7d893c68221bdb20fb1b635df24258e445b7e0d82da42e41239930774808cffcf238f900e0ef7fd41320665f3599a7d4148476038e0a9ac0b1d54a0b364d777ccdd05ac8e75728d378db1762f5e82d895262087e9d979040e33a7917706e536b563b8e1f2515142bd3fb2604d620f1a86067aabe0c348c8c492723315ea89dccf20ea93d05fd73d83e201c5725d7a91fcd9aa48e708fa8c02cc121311e2c7a3a32c933291ffad2219a2cd8a64847b5ab858a812471197a1c82ea2247bb4e572771151061dcc0cea32bbe8469cf3171e9a0f8af08d0b06773823c78bf085cff188f1421e38fc824231f2f441b1cfe21b6f807b8158c64d3a060e67c611ea35d314a7967005443d74c33617b06987de38e599c880e8ceab37accc22341300e0e05e271703ab3c4fa4db6a65f67acf0e6256519f9283c71fe8dec6da912541137984e4251406378a41724a633855ec125f55505b750357e94be3c09d012c2b64ae072f8de770d69c69eca100d9e34cdba61e52ff6abd24ca1bc03d46978b00084b06d980bf3b0496091a2e8de2f2318f8530a2e50a1bd37d44c5590e8ab248b9212f3056bf03b437dd6259be89ce135f9cc8c8218a160f76622fa9bc85f78384d7f068a0d8de2bc926ed887cd5ec21ddb32e74162fd3fd09630ae8b2a2fe922b88309c808a16d94405b81cf26f20592c45e27fd530c3dd88f65d96e8b09a02bbfe311d120c63238c97d343d8378b196935d84e58b176b093bccf8aead2e44ac372a70b044021c5c8341c019c42e2b02b3586e414a30419fc4b216e21acb516a6f58d9aef14f4c073024b53e0e91471eed0c03d6ae480412087c9380639073ec1c2f531b9b840f48cdb3215e4b3d8468b55a744c814234810b8993a6d242bc9992f14642e6135da0084578c3b8cd506e8771f0cdbb2f50a60d91066c731302b275f918666c0a815d222cd591208f78418b6e601a8494d3039d95e859a581ea8ee0e904c32a76dca29b2d0b7e3c971f60f4877803e1bc26193341d94eae8a0f8c873ed30b25e1a3a09c35e630450121c4110b3c59e2738d3d874d25e6413ce57804ad8f44864d28598ab7e733259b81cfdb64195930c1886398264897336e7db7d895ccd0e3001b8aaa1f1e6dab7a240cbf86f397418a1eb2bd62d94a80cd22c915e862782c24fb3ddbc2ca2896473d12402992ec51dfd9813c271b79300823ddb63ab6c2d466d034133045872ec374473da17ca970d8a416144736ed9308c84cd3a40259559e742363589a9a830b3d8d1264e030e349b646b00febf7338e2e20cc3edb0c9b0a35f0a401d441954b3600b994f1040634c668b5a46dcf051349cd91a07531b819724c16a202f18c86231461a80c457a2765b28bbc277a7984ecaf349d9ba5bf10f345ab6ec9a72f570043cab5088976d6394096d482dce750b429d7cc08adcbc8472ef24af01718003e6db670a842a57c3fc8ba6789c625b76154090f5a39309b1576cdc9a61d749ad8c2607502709ce66aa311e82c3e40a22492ffea42f871484c28c6f84b06b2750e1f23635997ea10fc0265b3504e3463c6578d9203cc3f20459dd2d588688b922fe65757c343cd5a32e0a601f8dfeac09344de15820f036fc3c48d8ef315d921ee4c67cb101888fbb47afe8bd718fcc7e69a01a2c02366797894828f6ce3b417a0fac23e66c7b9acb56162217f987f0059a7370989ed3f346e98f24cab0e3b53b25c8be8e1b21bbe23c74fb71df383a0e461af193d44366e11ebd330265c9b2f29fbb0cb1a5ae22a4ac454610e2194fa02bc45c37859b8442b6a18a6490dcd07781200da0ce4f51bdd9cf2e8f761e5542b5f5e6d018909fa288f9a570ddb20d3f29bfb48f45d15653b304e3c28c711648c628fc9e498919cd65a706f10df9a56b339b870f3ae8fff3868482efd9a509f01589c586ed78608f705f192116f5240cf145710a76198a2cdd13dc98ff15437a69ffec04326fecdd63e0f1739d036c95200d130cc88a6ce79110adf8e70b76a5fc4564726fb791aacc36c81a633d2a92b175755ddc10af1aabc11aee04cf52b1af2c7b7cf8661ef891a0e717b5ddb84da9ea0cddb479837226e0795df76e0298063cad04619665b9c8185280b71bb189492e1f73a341f828c236111827c55b695ba1dd0a57407f1f19bad3e9b37b43b45758330119be9c95a22002da01eaa66d4d25e1b0be6d3e4bb9035e645209a98441d063c5315348a17cc026668651f15e28c8fb6fc42268fcd81c9deca227147f217e6a95a5d930bd209a9cd9324d4942d8b230d91734c6324029dad5be97285aee4894be1a8e5009b9e5997310f1fdbec326d3d872c5ad9b1c02ea11b122ff615e926434a94c21b848fcd80539b2019b401c9bb06908528d91f20a134318a2294b9a8d861477aa5c58d22eddb466c06fff45ab19dcc6510264c43d808c944c2a1b98aecbcb51b89b0b5004c001b9c185cb620025934ea3d6e6a7260245728f357b48f2c922a94967d96db2748313c05ca64c24772abb8d7623a075fd24cecb60aa31ce54f16ef9063df63c65b711951bd85c766839132a5fc6450b58c4d0fe27893b9fa9968388b22d2029b32671874d2ef320a5cc05142dd0a920f59031518871da1074cc106567b51f1d00caf91761d929f64ca53e117c0bc686a0a7349f2268ae3206c820ac7ccf05978ce987d638037d9ecd44ab39e11dcc216076fbe01f862dd330714cf94e14f16b58d2c8d1a789afa4d32ad9fbb02a5a26ce1e300b8fa46c534c5316cc411985d97b8ccc07085e89b2dba265d1300768db5b98655a5743d5e31d09b6cf8c668216abbd97acfca7f91b05dc52017f9d524430eb2d53c26006e5fa723d5a994ff025d089a68baa48e18380c8b469d3b2030874dd8325d836d45e057729b7004245e24249f05a441c25e1bb22ec6382755310b58b68ca887499164c23f5177de6c097f40d952fe80845341b80ddc272e884f2899cc803738908d1823576c8c81859c5e5c9ace60df57822603890945be019139214b37963981484b5875a246e89fe20a3b27191a4dc8d28e53b21c88163b1627c9abe54230c6b9c67d02940781aaccc21411d48304fce47b327992019ec03175d869d812d12d93b0bdaa6a2382d8c7148e823248bde684fbc403b3c68a21c26b8dd84cf87bb39011216810037c50054de82d63c09c99f133203a8cdf592efc423d92a4e53da93894c40c8e642b713c181c0df262d1b1fc0058277aba00e407f4f1c519f1c4ed921903ac40e4b0228dbfba83fc14b24b4b7a2ec3a231d0b28e0bb71cd9267c168f0295560c32e7cf5f9200a008f366799004e12173e939308d22471e57c87ea7468224f1aaadbc5067110b9cf26d54e4a9811de6a331504c9843c0f0a628071f17a250c3f00f9ef18239637068e55367cab1caf9ee3371821d70125033a2a51bd77c01aeb9a23c69c07289568ca45c6d11a2150ba7a5b72a81ddf4ccb664b9228e4ff00c8dbbd8810f1744b88efe4cc93783fcf714ca85ee13c5584eecf7820225219436c12893c3d4f36fc00128f531b6ba3ba4d22cffc337258a52996b051339ac4e9dcb0c709a869b8d3932c9ea2aeb31d385c556fdb6c8712eaad43c351e3cc0f1795bd22fd0a3ecc3e541a8c5e91139e9bc3d8607c97b920b92c77c03401b0c232ff97058324f826f3368384cba16889621c8f882bc35ef69329c604e45cbb0888c69e6985e88353240321a7a2a86c064c11aa14c5a525a14f4146ece1a567db91a74023b02aac48198f09b3e40e0bcc1947c40d000f511f0f600decae7567d3ccdc200217757655a0808da92109d5453226b31f0cb8073423750bda2e50de770495648222740497a4c150edc3943f921944ec4646384e357321c9eff0d81e71b44bb8c447df136e191b2c2ede300598dae658733b6d542528019684f9c6cdca25a10e356d9a3493fb8424806bdfb568fa74430a3d09f9ce86134e71534fdfb350828c115fd2731b845a6cee150d1a60440be334c7f89cc1f03dcd908c88ce0173aa48e3084222704f8d849bb0121b205211f9e3a99580e807d91e71b32aa6e5b048e390daec862fb801d9a0943e798f1eb40ca63c18a32fc81803a3a66484f3203116bf98b60a8f0e8d8170468564c8bd6d35162478b9cc7d7642baabd9810724aa62d7a2b4e290682df2cf062b211b8d0430ef5a96199115085ac2e19ca94016ed33433619464ca2184fd38807aa0182384dfb350b889b2f62e6c8663054232146aa792f81a8a645069cba05933cc3718526194dda320fe1b0267726550f00e31a66ed1d013d19421d06141f8b4ad237a9204fc40a4998b68ee451c428424bbcb2e120348b09781e219e31925d830455e7b420aceec230e1bc9745dad7cdf8206abeafe5d9f0cc1ef09e35ca05f626615e08d06ff1da92591b10fe0488185e03094db343b3d4162a442b2011715937e03a97ccc5e62e6ab829911bd6e8202df7051c5466849f20e3ce64dd54348808e70281293b34f349c6ebbdbcca12534e87e9a887bc63841f8228fc01742cea088269f23a8f888b8538b209eb0b206ceaeb037b82096b26b17c5ca01ff42c79882c64087546b8a6081e02b7b7acfcba2c9b006ccdf5ea53863c81a421237c48e8380fdc33ed318cdce48045517c553845d39edd09aafa21ae4b966d84063ae782d31f01812e96a0ea67c927696bd24825c503398e41d2c8934207ede004dbe22b6518e79507e63ab5cd530491e7a8d197ed80dc798efe2b70e089911887a38740ba605eb0c066f322b406d72c6b18524aee403a2f00ded56cef5415de3f6440a6d498569df1930bf5f7e89f840439d59d8d9c7ba569168cc714389198e5a4ba2329a29ddbd657f01040d54782a0613214ce1082bcd1a4082af80147314e5862487448193872a636680885fb3cc14602d68866a2f1eb2ac148201a04c5f76ec0bb43089b007ae471b3961245c281b3fbe93851cbb8250db604220e28461a31005acc528908db61682d1023cefdf931619379fa985e421eb6c5f21ae06e213b66c2de97c159c3ca11d4fa8784db02c4916ee70878ccf126d1940efae29432962d2350112236a99c3e684640b92155d924718bd6b081e64714320691ffd33e10110640c922ca942eecc1c18c79809feaeb21ed3983c4cda87e8f1537085f1ed029143206899330d8bd1766136a3b4337c6023a332d54b0b723a2248ddc44f6260b18e5e4581631891a89bf0792b160cc95e078f01801203d8b76196407e18f7fc2b1c5e8df4071543d9384433a3464f507ffa3201bbf4c0ba05a98b291e844f53272849a1579834c816df42e87351259d30560d360861fd36d74647982bcca6e31308cd01c15c78bbb0c00a61c91216c8b24690c220991c0a1254d918075d08c83bd2284ba644a2c643d814ac1f64c43aad1022c5b102b9c926c66e352cac301ae14e5cb2d817dedaf031909c7eb93c289a92461d6630de034883e2335260ef165804694dba98ec70b660996f224fab9a6b65b2e283a80d290b8628d5048326b8ee40e00d7a6d54fbde01e45b2082c18210eabd0c095371f923473a740db3d60a2b61cd919f8abe4690fb8b3b0d4db1a6e9b249882642881414450630c3755070246db5709df8cec6b9a899822cd144537ea8448a10ed57398a54ec1f83521995a6508431f5d00eb262907f1be9d942e873e7571cecb421ff06315c00c6312816e38a61ad7789eba98e7cf7e9b359d1226a251af08624691c01d118209e167538360fdad470bb9e48a66cc73625f034061516a1db8d6ec59646986ddd09cc136487d9c35ef1ee8bb5b47d9d36390df69e076d0c9f10a3016cc3e1d02c82468f278ab0f820e68500b381c83d20b39199298659537b15d74a7faf318e9d58ea7aec958f2252449a6b1971c504879d06932ac9eb2676ab4299803c9d61902280469225c200789e938481360d5aafbe54ff0a8824cf03a5b90385e0224a68b076d6fca01869143ae1403b439e2744a0e6ec7294a5c74814037c1cf92f8a453d932fa842a669935c8a506741ba8c4a0eaa13a21895a6f7a464d80022105f149c1404124e06f99dce825eb35016a2b3ca09952af31e14075e6f02b8c3a1e14f239439f616532751e00cc98d22001c6544a0fa0f2f6aa0ba2c1a23a098550732161d334493d2463a071df9366d45858bd4063d34cac904bc03a614e9ac6dca5455b8180ccb2cb8b7407e8fc03316650344a2ea752d18aa5f95a6f2c7d9cef4cc557af9a8063f7816fbc584d952a92ea5051c47ce07a51fd8ee77eee119850adaca41bdf0891f7ed47f1d7178a4cfecac97019b990201a62126ef5fb11547aecf727804a9f0fd9d8c22c53fcf5d26366591fa5fe27d1051bfaad549f7667ca300ca861ae23665043273da63a201e604e7c717019b5db09c13b98d86609e522b8b4b7213ab5113fad7f25028c8dc1827203ef122cd44ec1461fd820c1460ba9b91dca14c84a7564ff10c6106dacd95a7010fc405b9fd215e042ab18c66fd8238538d3d3cd5549578a0203ebae11874d2be27470967dbc342f9f037077e6df071c17b94ba10e6f9d3279628a1b525d3dfa0cc3868b2bde805ab8e2f33c9dc608d8539c5786507294e993fb1000550f7a9b95672ef1bb3e54bff13d37e71bb2063a601bad4406a6b617b0ece37dd611e011cd263936109a9667b62265ee04cc8ad330598031785a83044a8bdd0df060a10149cc01a27da1c8e3847a862fe18c60edb70131b1c56e8769d92433821e6ada1da29a81181cc61104ebcb0f208d245d9e205fb169e0f74d7ab10a28bd786510bed2640bf54388b10539979360f09645604b5677dcb817099f0317901d00a291b2b8c3986029e84548b4ae0e322499ad59af13e209f8cdb6605572d88de14c8932c18bb6655a73e8314d168f8aec1dde831de55b23d89a62ce6a77f97487a0d0f12712f80014a32a8ab4ad7c5e33c8f282aea520153fc0e186b0b22d485eb4c2397d09c90cf4ab7b24bfd2403965bc124aec9e3131d84cf35e23c25b819dcd567c847a6f6ec106baff3009df62f63b681515bd14f2f5801c75bdfcc589feadd8445e0f68b95f46592929ab64c17ed2ee85ff9ba2437b570e0960c1c7a42b8e4205e3daa9e0a4c82c5ae4473488485b14115b4c6100f777437cdc6a34b2d3158cde70646330d890cbb9ab60e98e32e338c4db74009a5f1632a651f28c3907dabb34cbeb33d1be02ef3fc0b21ab4b486089ea6d198b5072def7ad4d89670bc3b9cf0ce46134a2bc02c76c3b76e1f0bc07d0423408bd194341533b7cc9806c2226592c41dd4e8fff17d9d5d99d975c0e9a62c7724f8181802b2740a3b411e61a12d285d51ca5045107dd84d6f22208b180a2c0363c3a524dbbc3c303de3e8c58c0c6891cca8cb0435a39991533f41b9bd1e3d4c11f0c3208780c79e0f2fedfa7b72bc17c4184eb57001afc1f8ec9baa4b28dd8c3a2418771ed876fce086eecc604b6600982ba45a8e4359a5e420423366076b186c5ae9244d170a933527210a9330626a2e473899830b23b29fe2b84d3050d7a1264764cb1acfe03bfc99a251c312e755a9f5314f5765b233039626e37096c240683dea3090c47ce69daedd743ef0a8ef7017480ba89f12753700878d5b431988f00850b3e07b536579a601976c961ee0229b6d9e37ad17f0c9f574fae619a3ee6cc6f6f03be02ab1e6dafa5fdde32c085a0989ae75c56904153805025ca7610d1b9ae697fcc0ec34cff24f543b68944d44550e1d39b07305319b3894af236eb9270d1b30c3e39c059175811017f7fa80db93e6f39f5cf24965293007e057574d7f91861cd3dbb9918d248474e74beebd2764152b2415aec54fd3c98316e94df31c24ffb2259d76b6c9ff74c71145f4c2f2dc166f3a5688038768c9f4d28e718248640ddc2d49221734aeedcea6d49252c02a83b9313e3a87853d85af868057a320e1b4a9fa783f0b5608ca4625f306d517aa6f91e0deaac40b524ed3ae554833d3e303ede80c4175bba0fa34d22f21df8e9436643019bb8ed2ccb3663d519b1803b2601054609a46c99cc41a625df202bc6e0ccefb03cc28f13c7bee1e3f0ccb6e784526c1d9aadb26d958b92e2ca77c68230c37008318a8cdd462545e9a0c96547569423288c6b8345a3994153cb24937802d4ee49723581e2c8e922edd09ac8fa344b95bc4c3654f1d5c4b58f084b3663e802082f7225124e89c683e3b33c6e2669be20af20e0644c6e1a33dda2a80511fe46d93fd90f008e0ca67c11e33706f985334e88b14219605939acfaca488b97daf488e03de06fd263dc79253dcbccfa0c2df772419b10af29f402f1ab04f016991209c8dc77453c4922d49ce1e57b3884bb2669197fdd02cc2a56c866e0669f1e6d1ae435c71bf52ba4d31400324aa6df4425d6a439f7141bc0b9cb20eeb3780281b6b9f62623593729c680493d009e29d82527268b136b4ad4cf980aa350ec85e146433f5559a329732042679b4c7b821e2903ed770ee23203c136b56f10c921a3d791cd4b0d00633787de8e1887a08d61618c8226d194a6df6c14831588b367ed214baaa024e19721d300d8745f012dfcccfca8b633ef4d6ddd610468f5b06fb624770b400a52c1240f470abcec8b96641c144c20f488d23caf03ae192640917a35bbb088ed02f6
private def leftMask : ℕ := 0x265827ad07bf89063594202099a14c21e50120860dab8cb416710f4861f08ac0398bd88680200304143e398b3e304485e6010646adbe00c40e4533b01a0ca20a312b8d400d9224210264d2ca34c014298423d60c20040795106552615504f22a649c92514c6818ac2850029515ac232caa464262c6a82a8948867e91016988912b20830b170b1462fd23123800a2c59202864f6101b0d4f805bb49505884966cf798cc408e8280625b7509804622fafa0f8720d31013da2b1688230a0ba4408604da5510c89c694b000bb90649a64230882b097000e408403022c63d8884c214b6a4635819505a223b81365680f14ab78744f624ea1aaae190c5c034e058434611c20101288b96700d013ac090a42030011821007e948360424101c260911849c06c9d8f91837a12815ca288c0ae603ee852002108105e0c1a4d585206c1da00d0af3027d194459186e13a44c59d64c12886648884fb021cd90dd20900e09a324888a22b6a86448a4c396c8ac4794c89a03450019842e1b609bd4f09f05004a104824b22028b033d400f5c0481478300db1c26881140d8262801104c1200488b50010be039aa4200432fc08e114eb8500821ed90c28a42103342c84b06094178e10074148a219d32c00b30230b47000915a0603a6e69a878f120388210c22608873655b210c580e36c10043f3204abd0e0988845d45c901cf2a110916a8f44136eaf9208d0c22f803086ca922650c328a006492821e206706632b48d29749421bc93dad50a5822848a195906c8340eb6450033b6140e8de25e2012351012184cb19248008a041064109534842e965d1ea198326836843de795c42a52c8aca028d3e011306587cc009408d8082fca32119da84088a784b02c4ce5166b95202d8064cdab4c11b066301315d42868ad134dba634989618243c091423ea620d8de12491a2314215dd4d843b08e31e6a245e661eaa58e19245c19004d4d813402917cab9203023896944e003640421d41e084e19928c014487b0bf9703628b1a61c806c1901a8021821c4a21558d188aff0016678c88940c903a10881ecbca10c4bd2ccd33420ddaa25c05c9040014039468513188c545e277100402145888f307078d9a26421b8480028d2044783b0679272920c164081265492022816e49aae2690821882e600c14ec41e268294171069867520803908b98331798250e18c6603e029c2c6acb206d504386b0769813810a520091566acc93766a714c2212044806501040e4aa64060866c0ba68134286809b60d664e791a40698c4907f9cf15650301e5aba100c1d3c1001748d814442e46f810228d104071526e1c205b038e08f17401114313b208e192c45061a0363478dae823a0e198668505224003525c9004118ccac38ae4a08375380880f22628326c7aa450a1804a04918621712283d1300322691998c7004689950cf823102009a82214094c60374bc8828a6a8140465c0ca200302a1503422005ca98259b670d09abdd9b24510900c4ba762809a999538ce4b639073c077862e2b9808807e55016248987109b2050235060132089604de8ba51f1755c53ae1ad008e040054904552846686b91299150dc0620db20fde483804926c0760f702a81cd9f24d09462c42284500f2ab70090a2190719260db84b44605e04934dae0c39eb8ac58d112f3a641808c9a5d22c0080fb03b6009a5c95542650786688858444161059188106a242325a12a0d709301848cc2411241d1360170d2623a00d9a2b0095aa7856ba733a09cd087d24e68ed1222b866223940cfdba50627165403f4a0102998990c9524573505883ba601b73c989374609060de54800c053e1994b880e00d781e283c8130f96c04000d6631782b2401e549371a54489f9ca2a50ab18a32c804052125562e26049a00c823f131c1318804fc9a200b896860b146088208c8a23cc29841214316ca679c92536c43c8a2c2d80852f27b38d9021c8c112631b4448f3642008d483600c8b8c040220675e28cd880cc0d25d198a14c206c88b244112d04229648c112e8481a1b0c41a70751173d250db188f530c0811a11104a003101e100094201a3486044c9258080449d23a219f64c5a80bea094cf934c7b9cc814911c09130a888380b2a9660b606c382710352778a0ca40a428112c1f451cc19027916a882a514503ca541ad6c25340be084045924413d42b285005c1a2210010224869cc394da0276159c83ab550c0b14821e07a1e704405043d815226782c2862000b96b08013a18880601a402c0c4af1932816123c5d704ab96329ab1628f01dd4ed73c412158e6b229561ba04e488b154b1110149d82406309e14f0089003780103c236020c04e06e146d206584348027e1114998a586d47202900569b00722220b01a46e89b851066e8c202c38b65303014a132cbdd4704b8c469a2010ad420cfb96f80031f84b01213c079a58cd03e8a2997b2c828c2e84e79ddf04963105502a482132d3560478ac001512fcb0b1c880e1cdd8e420676040da1800a44185b446516728317c3b919041b3691f81104433a61bc20c06420c10e191e647c430c95001a6500868c08058810a03120c8290649031a01c424d050409d4a35af439c00424bc8002081bb0613050934108888b430822ec308c00e01988a5450e68213060605874ca327334c66282634e912ef9c064550311cc9ce803738a8c08860a3c4d0400cda2c23446045d226f07841c54a545103188c296b620063c5c8cc1546c278cb82f00f5030884340a8f010553c48b1094022830e49ea218c20d897813c10b03c858e6a13462119b969a6a18919594cbc1f961868507115d17ce2d7a99584011568dd1276110441c11cf491c614ba03f310740b221c19d26c024e384c038d8b6303ba41f87342207f06000c081b09d2d81544044080c1f8327358031e40b23d33f9b090db2c5021431c154399404acaaca02720d19146098cce832119fb8414606671987745c6050d2d00c0a2002b1df404bc550002e88d080a28363a8130184682060c44c826c2dc011849aac836219b83754ba2652830d0b44602601c2c894e8107e8112400ef40d434e8b82aa2585514c3e4141b10038575c027e8042084896358314289813e69261040ade0c512441122ec3d285c9220c518049370408ccac8c97001121498a806b00250b51aa54291a800800f01602c41f2ca106152b2bde9a006a7134d62e79d618046854224a16094082e4e032d130b0d8054c08d204818c79e132598c4bef10b00a30081c506699f300c1250a5130864a042dbd2418509289202f0901146460d0869221177c8b504fe2c6415d04a19ec5a0439744114c18c04cc02a2a83d4e1580198804fd2b3c5591018cb96e99504519028f10142abf0a253366b80ea32824a154d003c88658c1c45819e438a377db115c282a900b924422c0cd02762c5800c4656039ec1880eb2b396807024806e1101520054376b50303242311ea1509cc81e375916228542c4170e1cc394602261222014c600293900ad838634557511b18c8012600024259c2e0a9d00c43ac7ad8a8c8100fc1126794cd240bb16258954c0e01857a589d534812e32bd0ac03d13c131b6528081604af24984248124244ca06d0b2a08c08fa5843a6928085d8e63e845a03a805a00011d95d6511c32b8a05d820c075f9e8059ac00d92b700020cb70a46f0040284d298320450149935a28574c61496aa9a182aa5a9b20b3a1210b5ad028d2dcc252d9a78fc03029c332c39b08014662c196ef196a1e3b17a95b66f106419f2e7f0213e208a684a16a04020cd4820ce8007491532e50233597a2012442c09630a021ce0551c6810109152101d60cc26500683169486fa134b39c40ca247a070f847805890c01316e10b800c087094326603040c93c5240e78f19c125d0c6139334f1941b21b91402e124000b00418c40db0df09b50971478413d3ad8026002a7240d66c10310633229011142099160e34c5652ba410e60dfa621f2148c1da34689860dc328baf378094261892a431859eccaee769534c48600b453945f1e5c8365a8612207a11720a41708756303b18c1b062e91dd004e2c64ab2a491a539b2b3782801c4162977b39b0f026d90fe0dc90411a6309858eac0c76d41152c63844c2313fa985cf40252bc1962a8e446919606044db15858c97126440a729987c0c203222aece94a534982621de44c0120a0a0c508810349c62cf0040e8b3383dbee328241889c8cb18a20d02485ce511281de08f1d032d22a805d440a4005995149d836293154888e54493e6a2e8463a46b9188890f90e442f01660a72b90340498003321427ed00267ce112aa9912782ec0d175b60710ce12a094ae4419792984a036008a5390401855e0092226430208b520f0812a102b232909f9c8712709e100b84200351150a74e43104f641acce00fcc238146080054802e59e06249601284ff62812a004580c9d626013a01958d7e3287c060fc4853060c800c08547b84998d0510325d5b5481a6272109204a54c6e0511271188e884738264804745fc304e735321154b55187a14232609a65d12e654a6020fd333c03085492a461457007e0dccc6add3d872a902a3d0590464680521bf18d605a1c92390fba49250c420c85420814c8340aa82851dda608c110488044cf81074cc666b3a21469d2311211940438131e44971114bc0a4b4344812da6679611f144c02538e304830fc42707a02d285a5aa03a203804481a6f44a988394a44f440384018c9bd10900e820c910648e58b031210f0112171c063164ba0958f89513458ae6c66100319040302201ec53c845492c18a21485890f892457fe28e0309660386f08c615c802004d00e19304888131c6d46250ba2e22ec124314d5d2e1c201c0caa8341063e0360cc84860ed9191848a61110008825c040265481034188021a02c6d8ca0c633262c85c66d29080881c404487020128e81e2046153708000712e34403a0252b389140a0053930194204184103261a9ac40c6642a10014b42409a111101c50b2802104a40cfad34069d9b10d160a0f4b844c1890609b2289704561f71409900291160d821614144170b121902d45268b2c50546680023f0d810ae1241a3bc0a50a500bad59f03481f6282c552f4825a40c028e3aa86e4d8805387506137168310cc02552b21650f6ac2c8a28891920748c007d4a004a9223832c020d544339439976022416800618733222d5826028a3428a326774f00880420c0204c188349d904a882c20b094d443074d10289c11820b89048c02314562aeb009cf8192690d02808cf2c8b1a5300adb3bad3cce02c813a5992c819472e292128b816202b10c408eaf3e016ed191cc06260004a0601f0348996009aec22df826150a6060126d181046cc365d00058e7781a9650871b7f466450d9250e1321511908a90601ae192162a44455b200bfd6ccf516429a8e05218a231c6098c4d182425410055f3022931cf018e2c6d9209c7080b9d122598c2bc7863448a0c330d6881fe2087040519225893484066087811300b102491245a15ea242916822681c7881800b823d143121579669487b890348898800941410c04548a421808c06ee124e34e1a436702109fee02a2c192353159a4ecc260942905c6108813259550e77db03404d9240c3043b08aa158718cda9009dc0344131ac068631300123d100ca30519c84ae1040b0a031ec822435847b493926ce305df15878c10118082c02aa216750076022641b842c9e6141633889940cc990272cbe1941078413d12cc386d001329814e54c2506025041824c35109c853aa98c5221018f006533541620b9c7aef81c008526c32250af145cda596e9ca101043a040190081a9284526310e880430134a9807b1d1543e834c280ee4a71f24480edec8761d80a068630f49104ee0b2264513081005e250c061d1466812409db14e4c2a761b320cb6ab93d39160a84ed514d70c810478a0cc41822ca8026100b055a08e0e69e604c40d0b1438b9acf9c921011220c204132e922c1101af056c70813104b105c88a94816a66090338d31b4162388028354d87485a93b962486c0a52dda67ad736724408bf5c666b62480827d6403aa09800030124f59892617811a11132660a66e8590308c8440d7e88610e26797731122c542e418940e46863dc014411b301021cbcc510e180200731b74d030388bf6ac45e409a91500c1ad118e088234028e87f308f48401d6342214ccc0581481002ca18e8274088995210c022304029d2d61093824808c7062a60c53b44f971781668080325531d560c222290416603a4adc180e1bb0ac04c300003ba007c61088020a354092270741e548482242411c1910350a18c67dba7c069e9800166180e41910e856086345b5a61847080009438904e406f14c70400506c0691549884862b819a5b6414896018931a2b05a1501a6aa76ac2312840b0524b6645f0297cb93621be115345e34d68dc04e2c64e0110858020d03c3228d28cd017721e70e9a808e0928152109d53d0fc04c246abe401045c602602811506c80b17630802040a48ed60a10d86041aac029a085264c8e08840c0684236341514d8c9960f59ae5609231351324d08e949139201820dd2c6c99405400233a19902d84981b8da9196823ca297790c32c40e3e1212c4b236fbc156ccf00c31421394eca248246f5303c8e6c328492008d22089050c482eae226b08900f586516407256c43c785517aec36e06126229e03a248223dc3055e2ca4ac0e38f4a4e800239ee24288832c02c1a4c4e96ac5186c126480b8068c9c0140e71c1910d6205831bd92cc128a1c210714861381c468224806d4b2110ac920b30c720510940ba908094054398c29661c350e868a0054930480522087085418a40195add480c03b847069131d41508418b34aa002f0210338912443082211404e4d164963d0894c0ec032938c34de02342a000d29748660830281270f212a0281087211283e80e54685b4d0342c5a51426999c4090c004d9a6c8ba6a48361dfb0630b951c1d62689e8b3341022bca3c702a850067c200705a52065c803060043049e06594019e0576c882a441c04488431380112cd02a09804384c4adcc12f93848408e2c25e430040035931292390305009c3591540092302c91072c03446401f28b84b065c263107aa57a40a20304a42c5661f170ca266a2d13b84c041942290e2888495970029b855042361151054a0f605b87108d958675739107867ea74a5ba049828e6b51144f3c6ab9360a2dc00507a7618b0443a34e0d1163782128613112d81784385709d464080c1659337aa0a600660a6c5548408100df494408616a8032ed8f473b632a8858124160414c3100320471218c295642501e50446da400201690aa02960143b1572f81e20091a6c0ee42f097ec93b4254754659b9002b5609991049d602cf1041081acd12760e98446a8623813024575441802664682e009017129b064302e2021a8181d811c1a60ca8f42000b52ada04065c905c424e5c005c7f04590198558964938cec452010a557a08f5398919a41257f8280e0927020f5320447022b9704872302cb932d9b7a4a886c0cd1504d060262902159a8141a4160088c686d9e0453f0019aa3c019168085ac482b19c14d04a8360c104b9806860f392c050f0f7a8288010171c031fba06cc4500a09820819664ba312d526686b23609850880c01e801a69dc50c215293ee8e4014f30698202e55023c16864832122888189bb7c08003abc2b1410a3299c073a4327390180b9c1e08111620b12724bc22cf4c69064a738dc21e72b11469042c4a279660422421fa891500d309303601ec0218cd16dc5b63b28c814d881e4719c4534119f6250108866002b72c018169a060b60c318811640a3c4ca01648158975c51013a2a2a23807683202bc11446b4968219c9d8469011a45088a47e8934118c008436e6c92716823ce117b1408a1ef5b050100856d2b10485108042ce05ca0048205611a943918286eb5653800a621801ec1c0e14e203541d825512387132830f4917c15fe9300271ac07b80c0d1822a04111421b413c0000d881e8064b6b11207ccf0589f344dc0a23032152388761242c613321db78cb403340c98384836249fcca35c2a8819a0282620c06b925d462853b02101a744d11a64a680004db314b50c6ca3ea112b0ec3a4749e260895b8d5842780b8c59b1ecac1265d82308144088994449ee201b823c4598582ca40883a2159b10a99924581240386143c4033403201a1884618752c12e5663b740b882a0886abd716881cc02ae30319b4264826c8bc8d038913e990081459431c159408101050073743026d097031b54c22480721ca7e4110c7e0238116a106a7b038019ea653841a540c8b2c143c01449a6d7263b61441074c222491358560335e4030c85a6f4051360d946a550c95a5e984b09348d9a2514da66441220f09e80731de084256c07696ae46440652a4986a412889b874a538a6d007275b581e15262413bd2504bd81d50e0edc24431285e009a05893269c1284a086138992990d6aa902b74d3103431d087c8d08706629531bd40e1a1c1fe21ce8c41741ed29840a13b361304a8022ee23804d018def9f19abcc05217ae19ca20d1756ac90a42c43485351270d1d34b87ec8e0d62c2d86e8ab2d2202246535e308804c18016e58c204845a21b179a10e3757394e58ad1b7040000900c88520d00a804002668eb41a8404034192488e20cd11da985e110112aaa2044002012881249c182c1a302ab440a2413440871ce0d4109b3400844bd111bb392d31c6106c7a156d06300fc863853042021175e1900015107cd10ac88400e81822441f8800d98cce86602d99568898e80a1406199e30d067209331149a1bb10584c8c10db328ac8d38e41045aa30c30da300b4830cc966304500f8d8ac86c72285669322308651a3f490e0bc69d889c82c992211d2956dea7b0df3644815300810888c80e7b46b19814b86536600c158023c4fcc1eadc067819899d44090470e00152022dc2a0d2bf11d6ca502e0c642ee0650489a89f9ec2030081f2420018f3b6105090174cbcc1608ef40883ea1971c2ae706c13200804220308214e014499ad00061b244da3d8818078c2151311c55c466a612b095ac4a4b09f8fd73c80002410072c8a2000810e44e12848d6804a01706611a821b18f77e772100b04550cc31805085c74b42f00a43e101c11808334c123559c363488ca66e9040a03b08110604983e256427214317c44a8b088220c59b10f0c7095d2021c630db1140598ac723b02a05c42c463242b8608250400c1564462008ba82448102e826308200fb18a163526459a8432227dc26042220523202c9781e2b548582d017175027694e1166181643040624592a1983859c9100d3110488f20e2d6164192fcc620418c6a465606308cc9a8d9e3c69136e8356632b030c997448711a9abcf4420e11d3a0c90b75810a715838aaf03d0a94d8192665ceba4cd0e67788512243342c7300a51e662602192a80081464ab984488c78455c7189347e7f913a919a36030658441b285ceac808031c18c050012483013641b26a405080cc247029d254c1460c9381a218007c1320a509443e24f8125adacc96066a30895800e15f16947c098a227302aa6f2a6625d02fa9854c188e049238019b27cd11019409604d95502c8e813212d8140284c2e2666d4208335c0395c4040266a173c7a86c57307c384ab87b121913c53135e2f7042411468cb3718888eddfb32f228941c22500681c0098c7a8351f0900904002461b8f522c656e91668c801c2c74b4078821535238c84b04402283212c4048b4318f6069925d3430f948c42391de518b84057064442c0b8f8601214502d288081320d09caba6169442d80502ac0c20976d912c033542658810141b8b01d34041e151296c014604026861002c04911b88188606e024428fd0ddcc450805a40c7b00418540e3e602442a80944d421814001108db0611e4002092300200cbd8084c18c92f90900c034402527b81580040b6289928e45820400204d840e2a703650813400ff088848c7cec22af12e4c02d00884cd41822cc50187009245210200eb0100c25078b807c03ec25883f958056e1328451020048f27db08410428292c4344d12461e200d0d600c43868c8202d4cf8d40ba489a81da6ac4c3ebe21863206c08514dad9157c00463e0437c27ecca228290055d3b0e2083202d3b81eab62c1bb645960a4218224531ef01d41247240deb14b5692d0062f24f91c0598ae41b8e0811fe4793325830f7987933d9d05fd22a2a821cd02936e41b71bc302c59f17411004d1026af4b2129014455a60319391e00245311816600cb0331868cd24c3000d2b2d4414a08099e578a423713528e916606f11e20e32471361c45dd400f27801b7c90c808dd49180b9a65ca2700b0c324cf8007531c940ae51501b1dab24a067082010c25c6272820673cb857d08fa4589614a095ba150cb817a4c003140f7aed1800c616035ab00620996465c64aa69d201f2b0050128e4aa75ec7348a02200919908dd84489a01010a5632f0121b26563446358b1ee88227ce1a23d0190c0b35189aa4006648404100caa840bc254942c444421a59851c409a20605e281002d06d42211b004c28086f800162b2d28850f00e02e6ee321bb20a141082a4a2cb4b12151320d630c5701714cc2442017a76d88b2262304c915f316452e12840d82e603440a114023e00449409342550158d2e203cdb401305435aac42b1aaa3804b44c2219b878c3e92ce6124cce096c84471848016d43f3c9942d8c98a80cb54d05606207507068ec411339b4102ec247a2595729669170189a09147801b1100d9c6442e23890490d060a700021d45a2bd4ab08e7451e13030d8298f20a749bb4c0506017509b806007eba6090845d64632a49a5a6005c3044fe4c8892621520c883076cfaa4f188e60e826440f855054ad41996a99282682fa060b3164816402084d960fc24088a2d84b08db8469c1821c9121e91bc106e0f431f30862aeb0402b284b42a01c7190e88c3a3500b9811d1e00a40a3a8205e540268f1801dfe01003d018803c2004126314663ae00228d70408f26c217b60cb806492a6208c78011112808d8e481223a140824c73a6ba032862826b435a05d00460101907d52ca602a468d797c9207d1390c81e7a1138a805208c0702080e0084ec2060804101a98fa0170450466146184032304520655d214ff1e21e81088080163e905c45c4651f9b5993ea684973609230940b846510380d12801b5824090045035b2bf8c4d01843841218ba2384b686a0418048c6758d1ca37c4b6411a03eac861aab2402e540937046801655f343e56b249c82c008823983ba4e38501ab0920e901040962a0c0406289c210aa1370312100846211900400107cb2f0a10928c8146c0b12488920a0a150089119cce90593d120862227019039d84769d4235a872e50002039a4c24d00ca983e4417d602011878d80fc2b8183c4904137354104662c1b047416203cb624a02310100863b6690b348c12700e03071c8a64813134a0f0e0c871a59d29195703254b00d74eaa0903e118d240c4069280d60d826ca31201f899e4a10900aae0a0512c30cb066d13dc0b0a504040bef2330e042727a98c610128016101091b78c683a3fa206c0820f00860835b42966900414685c21549c478dc0960809f88185c0111370e5790bd57888e40598394700a184c31040758020c0e54441344509572be0a451836bc02417e0b84d8e0c58750244010412c3a4e810f18e722888401950de308b16609a26666c278020a456cda2152434821ba25537898c5082694601e128833e10150024a906ca14404063434290800c186c03549a86744b80608234ad40460a918ea0d308053616800f224b408ab987948916d07fa6e88430033c3515480a4e94d54084450018e39885100a039612dc0004105062135838049de64508c39a2222318708b827c8c2d0298e20f70c614d0af000206f1b9058865421a45312a007702283981700ca88808808d41a308a2b71086000fee38515544f861600aa2a481a16341d04487e5f41c104811c7e18287047e4be81380b035dc1c60d79020b9306d37572090508dc0a1572a488a3c625a1b0a8204041a31704b848297d398185c5015306b061d0b40065cd26614458202051cc11e092c31dc614a82d2830d240a606884b20b1268d41096510d045284b1cbf320a0422819d1119208f4d35457184e50c31609b05cc140726093850823f83e008c1f0e5b166ca11440ba0266c610cb8773e638a5c8a665016dc4b416a200b64119f58100ab5e5beca3044007b42a8c3c4680340ed0df01636e199698845c6c631be6104ebeb2d48404b590836b07da0f88b529627189e506680b09338503e416530413c122668640c915984803f019ff176e80329132270688071890405a84600c1d308aa268226900200020c124034008213c301c0122a9a0ea3a8708f1a06d93e1b0857ca4043a82914666432030a80bca4ac5b902b65e4a522100a8489aa24c202146d706253305c6427882422f19a48e192ad75a2495806c4390c4843942d4237b96e4409221d14724908ac4be321cb6be01932640800ed48400400aa5156a6000001499e300060000c4c244a226cab949c4295c5b2d29c5a4815582100844de32969a244046221380860c93f10c228db417603a7219102d34e211a4112c89163155201cd3609410d479c0246102f4053284aa3978356b54da06597f99a04918e93284f864e510a704099c4961247110054cb45c49ab3c331aad69a0662028c88562041169fc836e52410c1951254094428d4a200c70085d4c4851461c2231886a956723f0fdc9037845805c4fd32c5fe16ea988cdda5e149072208332080bc2d8bcf46070621920200d1b001505474322498e2c404904409297cea22085d7540586119617b360fece81929f3a0c20f216c2f6059f462a1630e1a0402cabe4d9382c220550c2068d6e6b44948240a60a38569d8dd52d997208b582841a9b04412a2a828967e0e90e1c84a418c0b8825c942740f215d882212008f046c3e800a20d02d044a4231bb40da7206d5528b8f9adcab18f8819209e26a08a60c10b0455109b0153aa0a9004e1366cf2e301a958ac18958114068492a0e4b12181c4442e25c060820cc094b15004202422703e50804451f609180441d0625711c4c0d84232976906004a42553d90d82e481481110a0d1a576280605c80849081a1894a01110036093986436653c0e047e620510bd180248a9792c194420f2142f87ab8b9806898198d96af18162344e04ea970455a474c192141b123c108c42503325c92500180e180934b28a6292083484229b50a4cb12c104f1a008208063e648c01c303168ac30231066471a410c16825b03434d82fbfc42419ba06c986c10e550886cfc806f21e354461024bd91c4acc10744b3223292b450e521a8394651671498214c80ac3f5984d50e42de08a149009022f4c18b98b6b83b3294004f704009d20dc25c20d28400293c223120f9118e1545621f2d4d2c008378fdc18d60843287a08585880200b2002424240115725c25e411b09379854d1a2008a1848b001b09b8419976d4502020c9c04502303c18a009416411143299ef43e3306ac80a4d1a02149802782148d040058906794f108921f513188e09b22b2366596854608248503e7c282069aeafcb229374430aa899105cc02e8aa21d910384933fc0ca522527490110228e5df85014dad8001d0a2049c2c48198aba8147c3a66081dd78cf42e590a66c88a00918080cca2d03c16018344c4838343383cc93b9cc036d928d708fb9850934ac50c528d091541cf0edc0863c5668310108fb0c042e1066cc0426856807280e941032e0061cda22649d2fb90d428111b112846dc3f60e09a8cd9a40cdaa979a9c0c4d5bb8a1a7b09bd4df142e4235d61600020991c9e065108d30155220e0b1f9064e05d01b2e128494050151b7414ca0a10a41083884206b2a0be408c19ca1488d43003d293009192096684310490688470870c872f51b203ea982678b1629844824d226cdeb241d62ea600968e312a195099b9c7e05980c32a44f091141145c08023b6c784508014c41e62d0176280270801678c9116808253dc1a3458966ca2a4d00eda6c2b5d3c8aa047a430e84320187004334c85280a40a4055e8b040833fe0d80d5519017b446122b08925088742c65ac05030a120842c06e4992532a40835893c682213db20f30b6349b24258440533e0d829a00c41220910474808cbfce2387900e0ee7fd412206613359987d4148426038c0082c03115400b3049537ccdd05ac86747089178d9034034e82d891262003e99939000e3326917602c116b503b8e1f0105142ad3fa2604c62021a060638a3a0c348c88412701311aa895ccf20ca13d013562183c001c5725d3a11fcd0aa48e4085a0c024c100311a2c580832c933291cfa4221982c90a24843350b018a810451197a14826a22473a444125601510415c80cea32bb080098f3150a180f0ad08d0306330823c581e085c6f088e1421620fc82022192e44110ce200365806b815846493a040e66c411ca31d314a7967005043d74c306179069875e38e599c880e846ab31ac4c02141300c0c01a251303ab344920db6a64e2428d0e2252518d9083071be89ac6d8802140037980e4251406378a41624a633855ac101f45505b540113e94be3c09d002c2b648e072585a570d49c61e4800059634c92240e527968bd24ca1bc03d40958b00084b02198096390496090a248da2d2110f8530a2e50a13d36d44c5510e82b248b9212b3016bd02b433dd62591e89cc135c0cc888218a160b766227a08805e78084d3d020a0d8d00bc104ed001cd5ec215da32c64162fd1fc09630a60b282fe922b802098008804c90001b818e24300582445626c543083dd08f65996e0909a02806a211d120c63228c16d201883388116835d04e48b176b010a8cf8aaa42a44ac3522701044021c5c01418019442e2802b3580a410a30418f44b204e21acb51606558d9aa714f4c023024b53c0a81451ced0403d62a48041208709380608063401c2d531910840b088c330158432c8468b552744c814224810b8193245202b49882d04202a4111d80084578c338cd50668521f0cc910f50a2091106487313023234e908466c0a815c2228d491200b7841016a4002841443039d94c859a401ca8ce0e90042227694a2990d0a4e2c971b20e4073803e1bc22113340810aaa0a0f80833e810905e122200c35a63005010084110a1c59e2718d35074d25e6410ce57004ac0f44060d28598ab7c232019181c3db64185910c1886398024096336e7ca74895ccc062000b8a8a121c6d2b7a200cbe82f387410a1a928c62514a004d22c815a862700c24f92ddbc0ca2882461112400992e45157c98134271b41100821d1a63a86c214268014033045872ec374033c80742160c8a016144732ac9008c04cd3a402195598742362489a92830925851264c030e041b246b00ee9a0210e2e00cc369b0c9b0800f08401d44194433600398051040614c66091246d4b011349cc80806431b818624c16a202f18c86020461a80c44782565328bbc067a7184e8af341513a59f104304826cc9272f5700420a95088962c0380096d4805ce640942896cc082dcbc0472a224af01718003e4c9450a04224743b803a63894225b761140902482930930556cd89a61d709ad802607502109ca6682301882c0640a22492f6ea42f07148480886380a00b2710c1b23634117e810d8026582004c304384538992030c3a20418d5255882809102f2657554243c95a22c020018817e8409144de11800a036ec344858a7204c921ee4c06ca101888b9b4685e8b8500fcc5e69a0102c02360797884008e6ce33417a0ea423e44c3b9a4b56062217e187d0049a7370989ed1b242e18d24c8b0e2b51b2448ae8e1921b9e23074fb615928320e4602b183c40346a11a2d320225c1b2e29fa90400a5ac20a02c454610a0190d2029441c350593844290a1822480dcd05780200da04c4751bd594d268f361e144291f5825008109e2280e1a530cda20d1d09afa48f05d15653b30463c08c71044842087c9e488919c5650304f10df9816a339b830f3ac85ba38604826fd98401b01181c586ed30608f7057192116b5240cf145710076198a2cd9139c98ff15437269bfe8043027ec1d6340f13319036495000d1300c08a6ce39010add0e50b36a4ac4564626f97902acc36881a632d2292b155454dc810af1aa98112ee04c952b1032c7b74e8461cf88120e017959d304d2980089d3439835226e0615d976e0290042cad04019665a948185200b703b089492e0f708340b828c036111824c153695181d40857407f1719b840e1836b42a44758330010929c95a220024a01eaa6694920e1909e6d1a4ab9035e6452098984409061c5215348a07cc026668651f11e28c8796f842268d4881899aca226143f20546a95a0d9309d209a9cd9324d0142d8b220c80434463200295a55b695285ae64894ba188810093985896200e1fcb2c326d30870c5ac990c02ea119100bf415e922434a14c21b848e4d80539a2009b400493306900528991f208104310a0290a9a058404772a5c10822eddb466c0665d002a19dcc2100240843d008c944c2a1a90ae4bc250b818035004c0009801854a420021924ca3c2c6a7260244728a353b48d2c902a84967d949b2240313c05c2604047700a98436238071fd20cecb60aa314650f14e990411a61864b711910bd05c266839132a4f46440350c4905a2688339520968308b22d0009b32631074d2a7320a5c405102dc0a920f58031410850981074cc102563350f1d00c2711440c8297408a416107c0bc28620a7309b2248a812068820ac34cb01978ca183d43803789ccd04a239211d0c2060508ba016822dc330114c294810f16b58c240d1a789aea0d32ad97bb0285a26ce1230018b846c524850028c411901184b8cc803080e08b2d3a245d1200368da4b98255a1600c5e30909b68d8c6482160bbd92acd4a3f91b05d450017d9d504420e92d13426004e4da623d5a184be0250089a68ba048e18100c83469d3a20308741d8225c830141c055028a3004245e24200f058401021e0ba22e84300715310b58268c2887499164c22a4031824c097b40c9527680845101380ddc272e88060889cc00072010801001156c8c8105185e549a4e40df5682260389094194018139210b22923800484b4824a2462897200a2a27191a4dc8d28453b21c08163b120748a8a10230c6b9c67d02140701a2cc821401d48304fce4593279920196c001758829d012800913b0b5a82a230298c7148e822240bde280bbc401b2868021c22a0d4848705bb38011016810031c40054de82c63809c107132001a8057592efc023092a0e53c890890000c8e242960301814051062d1b1bc0058257aba00c403d4d1c11951c4e5921901a440e030228cbeb883dc14b24b4a722ac32011d0308e0b271cd02634040b0281460830e3cb5e920020081106591004e10003c939108d22471c57487c8744822450a8843c406301009cf26d546029800d668331504c9802c0f02028031317a210c3b00f96d18221616068855367ca91cab98c0371020870024030a0a51bd774012eb9820c49407209528c244c0c11a2140b27a1b60881ddf0ccb444b822824f400c0d1bd0810e1744b886ee0cc833836c36148a84ee03c458462cf7820221219402c1289381c41342c00128f531b2980b84c02c79c021058a528949051339884c1dcb0c5098809b8d3930c8c028eb30d385c5506db488312e224438351a3c40b15959d2069083ec41a04180c5c90139e93c218407893b920b92c77403401b080127f13058224f826e3368384c1a1608962188a802b031eb69021c604a054bb0880869e6905e0801124030183a2a82c064c118210c4a005810d4046ec60a5659b11864023b02aa408198f09a3c00e09c81807c405000f001f0b6005c4ac350393ccdc200013357645208081a80008d4453206301504b807342355095a0c40d4270495648222740096a4c1406c81941f921144ec4244380e357301c9efb0900651b44bb84447d5116a190b002e54300598d2e258330b49540520019684f886ccc800a10c346c123493bb8424804b5b91287a74430a3d09f9ca86130c105306dbb340028c105dc2730384524c2e150912604403c33405b09c40f03c8d808c88ce01732848e1084022700f0c049b900219001001f1e0a99480c003491e70b32282e59048a3909ae8862c9801d1209432318e1eb40ca63418a22ec81803a3a64484a1203116b918b60a8f0e8d0170468164c8bd6d25102458b1cc3d56023a29c9810420aa629700b4e290482cf2cd042b21190d0430ef5a961991140858c2e018a10016e420433609464c02184ec188068a0182384d7b2509889b2f02e2c8661004032144aa79278108a640069c3a00910cc37185260049d8320fe1a0265626410e00c31a62a915013c09421900101f894a5215a9204fc40a4898260ee050c42842491c826100340b09701e219a119058030451a7b40080684230419893450ac7c9f02000068be449f0441e5016348805f226414e00d06fb1da82180b10fe0488105a02094cb30391d40022442b2011711837a03a17c4c5e62a6ab829911bd668202df305101066848b0083ce605d54348808270281283b30f14986e1bc8cca12130e87e9a884bc42801b8220fc01702c6a008269e0388e888b8528b209eb08206ccae3016900096326b15c1ca01fd00879002c640821441824081e022793acfc0a0c83002ccd65ca52062c818021236c0028380e8c306d310498840045503c553845921e8d09aa1201ae4b9641000418e302d31701010e80a0ea67c1266963c20824c501290e4152c8034207a9e00412e22a41186781052418a58d430480e520d193c980cc798afa08504089911087810740ba605690406273221004c6202a185200ee003a2f005ec164e74415ce3d6440a6d018169de00303f5e6e89c840439c58d8d883ba169128cc71438108865a0b22308221ddbd656f01000d5458200610214861082bcd184002a280107210a5862484448183872a626680885fb3cc14600d6804622b1692a0148201a04c5d668c0bb42009b007ac450a3961241408133fbe91811c2a8040d3604200c00461231005ac41289085b21402c1021cebde8304192391a985e4016a681d01ac06a213866c2cc164000c3ca01d0fa84048b02c4916e670860c4d02451900efae28420962d2310002216899c1e484240b820555100308bd6a080e643141206903f833a1010064049028a8406acc1c18071009f2ae920ed3881c44ca83e831524085704d020143206819130d8bc1306134239423746021a312954b01623a2048d9c40c620031821a4581630811289bd079231208805e058f01801201c8b74092407e10f57c2908568cf40615419138443283060f507dc03201b9f0c08204a081291c844f5127280181031804c810dd42e87311241c304605060821fc26954647102bc406630300cd01c11c48ba30c00a20c81206c8b24410c220991c0a1244d918075d00483b5228438404a24603d804a01f40440aad002045b102900906c66a3424a8001a200e5c1298025edaf030809868092c281212461d4630de014083e0335060ed12580468453090ec60b620116f2205a91a2b6432e201a80c090b860855048326b8e440c0047a6954fbde01e4492082c18210881d00005370d122471a040ca3d60a2a6185919f8a3c04902109300d49918281b24988264280041445063003555070246db1708dd88ac23028998008c0045366a8048800cc17288a14c81b8300191526400431b5d00ab24290761a61d840e833a74718e4b421a606205c00c2200802a18a40a94781ab298664d689b351d1204a2518a08624481c01d108209e1215383603d2d430b99608a2248732017034041506a1db8d6ec58644982d9d08cc12448719c35ec02e8bb5b4798d34390dd69e076d089f10a3006c82e0d02c82468f268ab0f800e68500b381c83520239181290459527a15564a7baf31868d50ca70ec910f225044986a0871c500879c069320c8eb2676aa420180389461802280469225c200388813840124051a8b1e44ec0a8824c401a5b90381a0200a68907652f4a018480408c10028439e0344a0c6e87014a4c70804035c189928004515132fa802062993548a102741b88c020eaa1322189526e7a404c80022105f00981004024c04d99d48824ea15016a093ca099028131e10075e6f022803a1e1472394385416032611a00c418502001c6444a0580d0548a0ba2c1a23a010510722061c330493d2463a061dc9346d41848bc4061d30ca4904a803a614e98c694a145490180ccb24b8b3407487c03106650344a2aa742510a04f15a6f247d9cef484513ac9a800086816fbc504d112892e25051c07ca05a51fd8c8626ce1098508caca41adf0881f76d07d1d7178a48faca4130199190201a621266f5fb11546ae4e727800a9b0d59c8420053f8f0d06166101fa0da0551051a722c540d7663823004a841ae20665003013da23a001a600e7c716009b5da09c12a18d82601252298b4a7212a150135ac6f05020c8dc1827201ec002c5446c1421f9820c1000b21b10dc810884a7424f910c6106da8d14060107c005381d200e0422b18826f582380285343c5554815080203e88e11870d0be22470066da834291f035075e486061c17a14ba10c4595325920821b521934920c8386832986804ab8a0f3341c4208d8501847865072842993ea0000550f7a1b90672670b33e14bff13920a70b32063a6013a14004063607b0ece37d9610e011c926392210920663362221e6048c828100598011700a83004a8bd501f060210149c001a274a1c8e28458022fa18c606c330111b1454c8769412433801e6aca0da29280180c4611008acb0f008124588e001fb149809709483108081d784510bad26409304100b10539839160d0164560425667dc3011099b0317901d00a291b238c3886029c84540b0ae0e322489ad19af10e009f08d92405572c88cc1488912c18ba6655a7268114d108b88ec155c031cc14b23581a620e6857d97487a0d0402510e00014a12a8a20ad7c5a33c03280aea520151fc0e186a0a224485a30c2297909c90c74a31b24b7d0403944bc124aa89e3121d84c725e23825b819d45527c8438276ac10490c91009ce62d6134015143d10b2e5801074b83cc589f68898405c0548995b46592920a164413ec22e84ff9ba2421b41060140c0c0802b0e4204e3caa9e084c82c12e4471480401114015b086000c657037c9c683492c31584c650644330c880cbb98b00e88e12a328c48974009a4d1230a651e28c310492bb344ba313910600eb3440a012b4b486089c22d180b5072daf5ad0d09670a43b14108446134a22c02c3642b70e1f0bc0790003400bc194340513b58c8804c02064928415d0e8f1f135995911c93540a9a42c3724e0181002b0740839011660212d204901ca4045103dd84d6d22208a10082c0343c324209aa83c302d63e805880c689148a8890035a29991133201a9391e3d4c11b0c3008680c6920f07e5fa6a72bc1540184eb57001290198ec9baa09089588322418631e98747ce084eacc60006200982ba44a8c4349a56420422164076b18681a20004d1602932127000a1310626a08073808000302b29da2984c3050c581264664cb0a8f401bfc818051c212a751a9e5114717611213019626e350964040683dea3010c03ce29caed8701ee0a8ac60140001289f12610700878d03001188d00850a3206a534559a60097689606e02291698616a915f0c9b154f8e619a2ec648252f029e02ab0e25a720f9de308085809018c75c56904152804025ca741090988e697ac80ec10cf7247503b68144d4455061d21a0710131813894aa234eb9230c1b10c1e29c05906581101252ca805b9206a29f54624165002006605352417b808608d3d9399008248474c74bce142764152b2004a6c447d3c88314c94cd30820f2b0259966b6c8fe74c7114110c2b0d4066f1a560803876849f4528a31824864009429492217308ee9cea4d49242c02883b921243a06053904af820054a120c0b4a97838350b4608c84605b302d516084e91e0daa8c408524e13ae554830c3c303ece80c404429a0f834d22221cf8e10266430193b86c2ccb1661d51991803b2200010608244c19c8010625d5200b86e0ccad302c400e02c71a802370c0a2e20452641d1a2d124c948a92c2ca76428030c0700830828c59462505e980c1254756942328844a8244821941134b20831000d4ee49322581e2888922e4909ac8f2340a959c4c3654f144c4b18f004b3661e802082e7205124a89c281c2b1206e0229b620ab20a02444661a235d82a005115e46d93dd90f008e0ca65411c33604f985334c80a142196049188cf24a488b87daf488e0396066d261dc79053d4b4cea0c2dd762419a10af29e000712b004006991209c8dc6745344100d498c1656a3884b30668115e1502cc2a56c866c026970e6d1a6435c60be12ba4d31000320aa2df042594a401f7141bc0b8c920eeb378028136b9f62621593609c680493d008c01d82423268a13690ac4cd880220508c85c142432b54498129730042478a0c7b001e2901ed770ea22003c136b166104820235791cc4b0500023785ce081800a08d61618c8226918486df6c1002058033404d204ba22004619621d300c8305a0125d04c4c08b4236f496dcd610048f5b06fa204770b400852c1040f470ab8ec0b96601c144000f488d2382e00ac1906409162259ba008ec00f6
private def rightMask : ℕ := 0x14805001116020000440d00124000c2070101b50484144022040200068a210648004024a5009010282400101110063422d000048006c0000200c000c04421540010004184a00018818040bd45012d02426506780010d044c0a282080a1241041018204028504002b05880142200d00008004800002010244000880821980001a1a02848110304c42800820800c00288a05200120081c008000400304082600d115008010002002400802c0008000008240800528941a0140410124401020c0008008220c0405202100108c04010450300c820200190024018040008003002000000000100104021021011241400020000400a340100054001008c10081000020808c000105880600928001c48081a0208400000800a00801440002103a1c000000508220381020001e00018000000002011150400002200000c2c4021001804860820000102482002020000448094406a808102001000bc10001020001520001610c0082004008800600209400007041100900040028022800005046242100000004049e409800c02201022182041040840358400a64000008b0040ca005540a1010ca001b000804000000404000940822010a00010008800302808a2240000109100010020041816020000081248000041080e044c9000021099120a800018142080000cd8200101102000201010020d4304704261282001805180280024104012502085800a05810100408008400200130014000008802682000401002c3000183002000e000101080100020008200004604008000010300082248080010f21000201846b4704029c8000284098018440070520025009000800106100210000000948510038088100ae1034c0412ba0400248a600090848120202050100300020000004910040400802200448130008009004040000041000100121000040008328026000810300080220001c100028860002c1030400000038001400001160000900d10192201500088008c804102082200c18a000808068c0282616b48188a4089005309b06004201000900001010008080000502021a0085a0010c0010e000705001000008040000240005028002000904000180081810490084106a14060240408000c0144020600030800006082801300300820000d0262040000609200c104022600000000082000108100140a28802c0001040000008040048080980001000918200000680030001a008400910004321240240901002000042084008100c2041000120286100000001204880001cc01a00000800182190410214001080000a00018000014020501400861800222326500c04040001201000a0018100c2006000604081a0098022c0241820180014000c040004040008819884a00400003008c200081020101200006124800c100802031054000202060600401500046c02086000000340120c000214000020408240047000314021000708414c06c020a40001901000310c85310055060088010000842218000c0800001306009a04210481e0004481000412088c140008121a04036400028201200001108020c3410108101008004041034090c0804c1508800012000208000410024403008085100601800101140120200080008040030c004200004603a004184003191288841020284402002801040800001120200200109804400ac0042a0c00008800810000002400500082000148044001000010a9505b02012700300004c09000292428800a015400200001120400000040122020092021089048000e18004090044740880980100110101050e60020084982080008000810080450023203900400010000040c000014008000041010130180001001002072000020802308b046004400281001822001202000000108006002000008921181c00100000038100400400d1a08201002802044810508000102c24000800604c004011c44020080001400010a6a8200912001020001920046300051016020200013a44c886585401c819041426105145080200c80230c800002041200484264120008012240802100000106400401800203020050080d010064108080200548c110210000002000c18e40a840080840000c021002048202244100400420102820000018090820400000029020a601c0982000001028022442800000010428408042a01010820121140080808024120005100020c081850104041300001a0400c08440048006006811040c201004000040000c04140180002404064800608040060882000110005028210110008814002218300c0c0600610000e4240122226020810042400008106600260200020000400101000001217010a00d041013610840a0000000010021040c036005000824320180224308040100a104800c080400a018dc0c10010040c400c108021002003103005004880402100a138900a18820404000082c0421b020924c1a001a0008700208280400001800001000100806530211840200d00001188000380e89001120000100000098222310900803006000602010220100200200001189000014440800320c0a40204100100000c94c0102110809225090840c02004584208090410c00e821403a00000500041eb016002522402000130450e14c220000490804c80000344000010208090400611243002092080100100001300a000001010000021404204901200108a010002602084044841813800082029c201100012400000bb0022824300008000004009820080408040a008a8000404801810006200068004140400000218800000d80906200300800000011200c900004080104864a080340000040008000830048402002808101800f1882008008006710200408001600084804008204e00002048040c0000000404048044d12080113002032048d00410aa1031206009009014801802108101025362200116000f184000208100cc00a00458000068442102200093000011400128040004050804840063439000888880042401600860152000901004080000104008428201810100002042621004000014600102000000a01a00a1800424100120800050830c02004004100080000c000011020024401402820105003100c00008408202c002000800000411545900000d00310400040c2801001c08c01040002d8320e00400020871c4000040120114d802404310844004240004100010201244820080200301202a020028418013a08c000c0000000016120028800000606008c10000806010311011a02004220086000081000802087000020300008a4c4e044c4198c881000008a008102281220841800020108802000004c00c0c408000041200010984000a002200c200284480000012210420841080004008000120000002020a3c01902248025080506010000a008919400100000c4000005e0422080042000008408024302801d410240804041a002022200001004b00002910080080c0410000c00205020058000408448002a09000064000040800000014421002004330050002010020800000400881622200020440488230011003800218042000984293000000800240006030a0808212361098501020ab00000488504104b20080000430100000000600d018580820820010081000088224008000c28010c14a8010608504014010046000081004001a00100440082000800009010000110440208040000059000140609a000080c202c0808051004040002302a48808050a00042410280040c002401250200c108210448084002001274002000310e00c308420101080001b60d080000801042200b8900041210901081c0012d3480b044002001a08000c098422231203420200024288460000028080040040304900a0a48000002042ab80028102000108880000400508002150940060044100288015122a6090008080001111002000401040e00201022001021228040038000200060005200056000a8280002000060002210220c10d11400a0000088110c10b010200100c810b2241900040001008840404400381000041240186004094603140240000000220200a04400002a0a30820008021001000014092001000801810001110440040400012058a000400004084c0a901000002280824a100000c084402200802200009025b13042000300038001282003101090c042010148000c00100041004a86812022002009410010910000308001000040008020450c0008880600002a2000000002608840c804702a49080800020900464404241400010008011004404000008488224000cc0025000200801002498411000640802d8122344200045003000082201020020040001416000870000400058c0412289b4011009800003024208028022600002240005020f06000004820105d400c10d2026001020002149300c50082021202718108380401000062897000000caa432e086441020302020024080084015a1e00010182000b001c81100e8059001404802001949800420080408d200800100010800084002100c400444218220881800c44001046a048042000640d200200066090084408450900c40000001620002044080805001c0890001100800080800000300028000001820330620044200000000020421882011000050314208808000140181000002100008240024404480004cc234009001005006000120c0240c1c3024121409000002010a890306100414010c0320194212e01100891062026002042188230028208080b410410f03000000040148040000800040010040108098400a3004001040f8011409800000810f10a06ca8243141100c480c4000321128221808000128000a0235810001040805201000a000502000284003312000400090201010000031a008404011800861040008004180430111800410864aa8140181000619c010008411008611120e006220400008000000801c000400181400000828410000020004088210c0000180206102008040800c02008004442008400060d364c218010c100000212208100000c800250e1804700012000410002122001084100000a0880810012810100004408420400880240082200080808200010801020500a0005180024040240210000820400a40840006182110081214400014601829020001c003c00102400018f00030040104512400002024050a928080401170900802321000062094201630001e80000885c020006140640811410068c0914040080d300020018028101d00403100002302024908414810004110028006000914308802600088800180604228002208000040a124441860104680000420d400205a0480080a04050105010000800500c816000300000a6419008001028122102004a00061411021a9008008433a8006480302929200000400422c880011800001d30209016200084090820021100098140002190001800c1001014000480c02002019129000100021040810010002088082000441708810080ac0480040018000100001000c0403200000600418003184200036004290410420c00140300080084008000a80b0021080100880028012020011000026b002048001000a1c061c00c202001e51034604200100001209210080298420066000202c2060040000410054180050800a0243080101010840100080191000400000010468230010082888000081400109040e2122420000480000a0c85c2200002012888921601224880128ce0800880904021221100020680e002005840102000e0105000082040010408d000000100809881460010420c2007490095800540a480010004200012611082484048a2001040000100208100d080001c1002406044010208000044002508012000000a3884000c8214990401819000a0210c008411600400808c11064100008100008800000002c12000002000080000100408114024a020000108148000010280842a2a02000a081002000214c1280003b0800952800044a01024118e0010001101008000000a0c00000004030420a40802000000400220000000001420007182008084006450080110402180001420448330009c42808001c03051886312004318c10208122c08000058d106080044198c008100008420000084a0a2c04402411104c000800088004420000100a4080b600004280882010400c133c24c085804230841002800200320200400041008a0804000000200809058083021084022210080008047840111000706244200000800248910009004030a254150100000658040a0102048018248060c288420000845088303681108002401fa401043004448200510142000081508002008080000000c0311a708000600c003a182404020820435009400610100c212400c041429901944206010938284160000004a80c261000c00200050006001220001260050100080450110421002001c2000100800ac70260004014060002082410002282200a00100302200200100004008602040802011201818400113100300140682002800580420008012100142001300018002100011869044a02500280448401002000c080102a0020c081098200500004a02004008001500502488008200001008470aa0480344408e04310814001454812054180042000808000303010080100401304301414c2082018000900140c5405802404000339410202f801400840c8204000000008041000100210100000202810881000010a1818c000c080a3848800101945300c0001000242000080010200410040008022004007345400500900462181410980c020422008000200440002010000800022000000000000000200140043000608010807030480c0080146401410440002007006009004010c010300800c005810000a4180202040016000d008050008044300001000800e00e0286a0000048988802080828282101000a00618a0883080300014e000080ac000101081080590000210000172300290080a0000810a2040014811091c00402080020a8080028043082641000200600002000100000118001304011891a6688004321102100a0004011c02a80400200889364a00020011001c8000022000000001201042008440020000180a0021020010000040004410990004030c2101040822000320040080004004002013622161681008040000250244820001102020100004018003408c4182244e0800a0605310808c4400000004110040182644101002102010002a4002084000031004024012538004c18084000047d0284804420010a00c20c04014d60010000003009200002e180100200862810160084100002111080610200001010001008001804600480024de04980c400401501280c41a2082a001420002861044010902218000011210420880000806161209404404800400000404685309c080180200000025000498400c60021004b4888d0c0000801010010002288804428050b0012520100248e0054100208c0064140000088004003809002c2050002018209c0104204178010400401402028182032820008830000031000032020306000005000010680005084a860088000480620b9001000000002001540d212000002048184c4100990a0040c0000020041082700800004008000008044450660010015112008002002000ca844b04c20169040080101104940080000290020000a4a02804800680229202000440140080129400040404010040882380000040400932040800124402450322101890011835012400020528008a0281000100006e080411210d181002000d30c01424040030087000e1100040002000020109080109000406810aa4512605008004a014a2100080203020312000882c01040000081a92040311400944e18003000002610084250630c010200800e20011004009288004402820000002085000084046202078091005100008202904c0208b34000000b04880218040c405420004a08002100828118055000120c11108004110100000c006b0101080250568a00098398001500ac000084028444210081c0a04104900002000122000080208004028040400c048240800c000a214000008e01102011022200a10421020000202890011049800214000002889000001141000004004d2102000080080300084852280130002440464e20011202001049e0404005804a012a98080200080200084200101a1026004803000324004000608812801000480102108050103228e01002100200182c102480240021900074403100802003023010800c80041200800000014218280800c0801000190800060220832080006000000640040a28140014c0414004420244002040037a104900400220ac4042405012118000804010001408c0240a10218300000294801080808280009110480aa004080082104e42620056340040000010b420084000210699000044860241800002314000200044029050811084200202201d400e0004000280080d1009804106114300380894041250300023a00a00b01002140200002000000200008080990009e0a441aa01811000080212802060010a0081864200000808c00204040064041800052098410010000022341b060802881000300980200140c00380020000880282408010802a820010400404092200310c004004840200515104000d000160061080201082100024420b008888200814a300840441420110440000000202402898000000851000118600020000850002020100c0a6040088100092238a105802000c1006412080008225700000c01140000080088010418400800c0c14048018e4010700020009868095008125044000290801200800042020002104a0400500800f0ae802480311000080240100500861065061001001810008008c808a0101000503120a00400938618101128822494c020114104120420000410c002c40020020040e00208408811000040001a00842400188300888c80055004040000c0008044088804001111041020812100000c90013620020404480a110020008200070180084a84100000208220e000488081400c0008024001a200800431d008410240122081004800400d0000262aa448c40800a10200408000512340200001420041084000000020000e18002280004002110004200022000c0801250012008800005000110002010258000050008000010002041000401041001048081400040001400624c10000020002344cc5c082103400400e20851800010000121098000404410141020404002000005090420820800084800002001101840401040040201000104000008004000000804000814004108410202a42000027020483380008c00c0844210200002894190800214400340304600101010300002440801000001c02e60000008d0120002c000015408a1020004140c008b812400100c09014c001004400a2014240082804902000c06821c0084902804424200869001818200024a1818020100508000000000a90000060101100001050c250a0001400205902200010000263041000204a004021004904403011080040400100051002048f001b80082080c0000002102040500100800002100182008e80000011009000042120200210448000040a00642891084080000c00200418810002852000000040016001080c00200588000c0059005200c0008400000821000828002180088000050212901306000010c102100100000009008420000a51e00100000220904100060223020844000110001040402200000403c4022000003001000a30000000c0100001122802350098100420001440086c0920400020020141414800300002818400486042a0101085040002408000024400c110100805c01c0300408054491024800080003005020c2922020c40841800806302480c0701086248900005000810910083664082d80c100240908294000028828081004900004000010081008100890800600005002808008281802004080000000000000020410040422004c0001040003045a00008c000284010000820e60040010204401400018c430200001588480266041042a041802000100c404448004488006061042011000008000400880424490126010094200001611022260042082001251100006821484429400001000d00000004020d00001002801613006008400800c8000036110a08010806042980200040b00040004c8902000008010280d401a208300400110080004000220800008403249001844002008302200000011160000620044000302000400422841000800282580080024000018020080400009081200042300208440800051106000290040202001000c0084a02090010840001008c0e080600100830088245160086162000400000400204021201000244008090822120004000409014902021020810c0008000000041083403020100400200211900880e601a2800094001280240400b142000158010c40004102020000208100a050428564600c002448004242048124224218a20c08600404042002a8080040161020c20508380109041100c0090880c1922a0520040818040040901008204000300002000028660080000024040000c402006101002004863122200008804100100000120400078115408840022011c1008000000228080046c01300310080900010a800f012000720004a2001c42100800000d02400000043200018140c8440a000007881086002800000a84401621200008a8000012c828060001403181020880000074400a58010008805002000404010402e40600008180120206008100402240b20244912480400180d800780908380001818000000000254484000009c47085006142008380600c11a040808c1016000085480211435a70000444883020046011201003440302204400204200420c080000a01a000230ca8464050000ab0000828004216a4002040598040c00c354410a0100049900106480801101c009040880a000200050044002002688211100009c0182000420022034070a020000041002000200080811020000900048044211238098020c888c00021840082880000480110a0391488080004414d08040e4403010018505031c01c20080412c003024116244220081c10020000000006001408000000801a014030640142480001b8054401002049500044001001820cca0200202002004c0880038820e010460022c41802c4204418008c40c1019008000830308100041040004f020310000800002040410100200684804480810120010060002c0402400060a20040208140806080201110402d8c08008041400801000d40001001a786095a00060000400008c400023002040425000004001044000000006404106020a5800010621800004101001b01002003802000680500014009818820085011000088200b20010b818008800802004024002482029000805011c200d0080006020c900120200a081640070000811040125044000009020441400800014005002002120322a3000004014204087008000009092003100e00042200548c8006026010100003901400180030000258040884001020401008000800004680ca080110088010401200008816402000004010114204611000904040a808420020900480000a014800000400820080080002000400000a20210820100403781200100c52820082004082140200212e2440190060098044053010182e48000002020080400600015059825815a04084004408611002c00000040110080006ba0401180800083020015008042202808128050001804104228400000400115220702001016144001a180020008022080101b40580300a00208c190701000c00202402184426804003258080000400481000004042209c1829202344520001822020030001094000000408028c000006010894e4020115039010842020002401000000381000010cc002200000000420801022200010810950027002a4000140008c1080240800258600950c800d81240001000040a400a21280000200000000018c18210002540a00090102021838444424700000808205202298a040008080a00000000100a002800000200c0000000888002800880890201028000080004114000120405201000000080100000c00020000011802041014022110a28a0061000001102023a0029100040200008210000c400100092808010000818200401900094849032840000008300020010003d04090284000000220028010050020c922030084a06200008140804000404530c060a400100049082228220c0441040002008004400500200014c400004a01040512284340080108400300010a000010000020810008442400038410001022122085040102000200040000080060100000220200000850006840888800240240100c4804a80c080406230840200040060602100002140000200051229440181c000450822000000140104301b0019084001000501d81810900100186000c08824a10001060053208044020400008900440cc004210208800100001484500004010601800021044482801000005200031a009000400804044461020002000810000008200082818124180218400020430144000024000800c024887510200480c01000401820a0098800000c0b00200400050021421b1088205000090809208801200001c5a120e00820401000254008010a280441701050800840103002151800220210090002010304082018418020e11101004000010180308002801e8001a0c5413000008080240511020288000004002007804025810004080020080200010202040000080242018419000500005322020400000241204800c40003801080200000000004480004000880801002024501120b008002080200882002188c46108825080060008a4c88205128200060004581008a04804805800a5134200018288050080108820a8f200a2230651820c0208481400048340891019208200902e00300000000d4002205451400825440000008010800020000012001804118008e0801060004106248000821200c839a00c080010000010030003040884000c08020010042024008102004400000800002901a0b90088000d270200024c0200800088c3422021284b840004254510000e4004104241408120210408c0002000341810800882028210b0412000d1008300812940588a0200c0268800000198624638260400040c2064a3240c4008460030c80002108480186106100100000400001000080810100040a92001020110110188200002220040860081008000004084491400000100544002108300000a01120234210a20a084851080103070c081000204000000012401002ca0099414008010002030002088400084210309002500a0404a24020902500a229200820000164aa000000000441c0080480002024100400000101034c00000010a00020002920010018260a00060008086004080100108a0048186488c1464352004080084026080411240202028822180498320b0000003102018a1000000f0c004100410d2141000188014020210040440400c40010004800000030041000838109286000082081182000004214013a000800000110008300440400143308a24080314008020010a0844300c008108018a08d886000408c0886000010000402000042800800014700288ca82100720432800012426001c0402e004010280000003007942001404002100802200820046000214ec300804086056210400100882000250048100208010401002443a200008812c84006800008240420600000802880806083440500001c02c090240c1348390001050000250000506a2008c300090000830a5004180419000c00040500003002314086008068010860042021100010000024020400044002081000400002009c8b00a02110a8104010600044300440040200218401004820008320108c010410260010a45611100000400212381804200c00000b0808400012810a449280003189e080046024000608c00a0028004140108500120044221400108104420284018d00000228a5089a40c200001104c200800002200804804200600500800034088409002080624004a10a00400d6913024104010800810802044000c851c004200420000a2404010000400024600198008100000020811044a08005018c080b012200200000000614020800000800001300840451f014000802001a60060200a000001500008120024418029c060000880008010011c02490000200008522088100014404048e0409600000484220023982070000046203000980000a304800300404e1000248000007002060a1800a0c00a0006042400080040c08110204200021422c1000000400008608c04004041281801304252001600000824100001000100001000f108000420860830040448202201440008802002080004c833c0122000400404281008900400300a08c008c0212114042232128011000340d000020458844004a1a1840000202000080800802003814a560211000061c4400000000e846040006149a048020840800643020820a90010941805042081800004011601000b141c2180b001800408005000600034211a204810402040000403444003010a040009000000000000088000600c42034010020a04406040208384e8408000194384204401610920200c407004c000a11040112108440000000000800300002000144024010000221025400400180080100010020010a08430002002848210080a00849821010860208000002400006820000004b06d1802912001000100e0040203081001000800808403800000800880208102104005202010004090000a0004a00079840400008100f20600b09348090038004204800000e28082224886800000080100610000002010020008800200a00000810048002121044050004102c2041280182338500420080020484082002003bb41001000440210081014350140308210008001080009083140080409040008060800a00000004083004011800003001200640040100012800016400880000a0a0000248148480520040002041042022008000086000000000c0080031010ac1c0201038b000d404192204608190400004810000142100000081086c040280110a10440421240a0000010009000000c027150012a240004049000242000009041f0106400020001020c0100008500408a24201800809000008120080180a00200000481082058000a2001321010044034806002000024081001d8440480020c05045202200081809c11601040012140010120010202000c8200000000382038040181008040004000802521241a800c40001110204080008024480500020516909100508100110a220d0240800004000104819000800c20310098008080020100c00008202002141002020094012c000020800841881000082000792000020c32083240c0625020101000012400104521210888101004000004164903008848008000400406600001100008000a18081200202003080404800102771280042048085008020a350020008001050800008094b00400204408a48020c604010041112011002009100c020000410404211001880001222640800200270008800404008888202800b041294288a109000003c0200000541611408000028007102001410000800208442cd20000130000082122700802810805489804808400010050000f1a30009810200440a010140800c200200060806042801060003800000400290000280000042040c0490620040204022019802200640001335042146046040c8002cc1700041080850040829200c040028141044010a0860070ce02800200100402050009018008068115910000006181000800720412b00052180002220201a000004651001082010042a001805280102605110800012000019013001000300000c52430408060042200100300188b800030102000c0001108e10180400184011904220400490010040481050851208b120222284a401040042104a802280400680088000a60008601040002001000c00c60a000080820a0140144100a4816480108091800839004090100832201010054000000012048042000112008620c0140108100800a606000800a4412010040a0020a6500080808418210840050800000068000000490800005104043000210a10000220840148802004401808520400024cc0c840a0004094020c002000010c080044060100883802004601f0004012002001888400c000001108000031305014000c0002c00800000e0010ad04400c102002001080871130408800806a04419041802024003810f16000080618010061000031800012802018b100000610032001400002200010030408200b2049024400140c012a9308303003105140020109ac88010000009000800424040520b020012441100008000001210001400204310100010400040080100048004082424002082850140cc000010041013e08002508002400020008000048000000109913208000400080808c1220000c40802402064000806410111010850c002400d0020129031000221020224020008040208800010040388804301001800018088020080004000002030008820841008c821003820058d004982000800da2458300000441022440018008804400010808804b0108830800040001a1c0808122000501028014600200000110051041403000202108001125307080008000844820002a120940022004480440084000108c04102871022cd0240180000410080454000001085086050a080040e40181188a890001800200202080204080000ca000000c00040c10010020102010802142000404004004a010040008c8032111008244013801200886008020240400200620044000004c040401006807020003058e00440900c004c0010026704009042090006008f0460401400812880101008d244002008000020002480c000a0424000304031640400084c93100040400508100080064801004000350004002514310c01400204280068210a924158028258009044c42007610020410020042800002212212100089463001d00002000a000102808080404210000000c001209826d042002721b4000004200249c002440c040121004420820402000009000a00008810000151146dc2008040090108800004240a0048000000049201080803038900d0823424008018084480800886000010000010108042a009000004015862181004050510240c009c200112008120880000e4082008000201620818b44400040380000008001800840400010000000004022300000000e80300058600800512c800009024801804080040402300800a60450000281440a20004984d00ca8200210002100000168100400800100400889c00120300c88000020400d00040001283004c408004002113c081808e200010040000802100200240720600400a0006c0000020800448000010302007400a00149082401a22080820008900009004c1284009512040246040902008008e3622190000021706008200800441201800e20428000a18a29801004110b08000010c48901188020000000104100008600040c0102400040008820003802102061006200a002406230108015401010030280005008008020a03020801089060080546d000001008004012200810404122009000c04b00081a008800100002008d04001048090d3044001001081100ac0808000040000340028024214e02f800000401004223020120096c31620000011230000002402810000200a060000010201aa022001038004069086c0610888d00400041080c02112002fc02208824500a800a0101080881c0200404012000002080000010c220b8860001204000100000804a0068002204850821c240400309420044482000084200008048034200002024a00068020000280481a5242142010024812003408021000000002c480100011124040344014004080002510205000d280a406540004000020440025080000c01210101410020830a08100004002502982a101a520000208002640405000110814200280008008004020040000220010240c8183020080080001a020408122c008a100010088640503024002008001080014009422580020101880000400020006a9c2448802001000809100c02024261104b04121080001142100018000820c401040840000aa014c64800c1200148900408000020820002004200004089800030100a2042115803001580e80490021110082680204040004044002330000880000e4803000400040810810100000181002000d20000000680020001040080100084000080241006202008004024408082100007042020d4a200c010200180820220000a80000000000000000108020001840840000d13000010040ca00001138005a00000000080300200000460240040205020010202400900a000050000a00582300100000019041202000010066106540100610004440800011000150604100200803600000240080100928ac40100200002a032c0202080010804010430020d8000456004202ca68000a1248404d0140408006ab8242199208800a08a0142000400211008400060021041110042000818040100050042220416080400000110410060108008000024420800000806c0000005010c44400094206004248040200800c000000120040200400b013000004040018000030863041400080001240080080040120201000804181000200300042028023a82004800002c500000a42c10880800005402a882000400902420e0b0201b00600490e0018030002400003048c000015013c01088546080000158041040d190500000f8202808042c8402324482420800812016800006880520281040010003108c008080900002440000c900012410801402c22211c0100011038810062400180004a42330e001000800228040080008208004a000a402150c4b00004a004018000080142c081401180244000404984000d19008801540030000001010001c4024010400000420811080841802218080880643c00040140202a00030004c00000490200808d00140104c00000070401118000012000001081000000200082082408208c00020020404a10600000308000000242111021044820083110020500b102108840002022800180000000840010080412821002204401121200140e80002020c124462002004000300001a91815900881004288780580244104080081888a102800400800290120400005011203220002020040091010088244188049001000400200481c05024000104008020c010286000400c098008c00a01011903808108600d001300081e000914000209030008091460016802012080003802040000a120002004d00430060810e56008040109080002000280604c9000209008000025021211400100882a00214080520070002c80804232040401012ba02008204003805098a0116800412000048205480300016420000004101810014083200400910460240880a08a0c11008040000587001a000004101001008000280020008000800100000000808c800800008224000824108100c1224843280100280200029c82040440108043008c14400a04017c208000110845eb11400889002002220480208000200020006060000010d8a88601022609800204a0280484182428200012008022880000300080a0020096004004308000052000200021062a00c090001a8010020700511100001004c001000824600db8a2b0044a024683001082000081004000400c22100400020042011a044049980080224d144035880400a106150110044e40c0252008082508400c0400480600039018801020040421004088020d9001114008411201442002105758940808a1821e92008102228240250800061000181102080046418100c880040820a40044c412424c004020010000108080010021860c40100012080c0010431c00180140498220100600004090c1000000148c30100040004802100000020820000028008180090101808820001491081004c8200081c58a20a000487200200920111008004028102810a4902000001409800040d401000000200200000401e8200801208402caa10130888008b02001802044002404020508408801029143a20401b0118240000260422800100401001341c60278a002882000840a049800880406540220448048a0080000484d00460100020000614040400100a06380cc60210120006022000000522e008040052410290c0000008211039e200510150400c880c200000010400f2022a220080000800008804001010011040000000000100b0224044810950042014008004b4000200012844c04045280008010c8004001a8800031600000080484508080a10808082800100804c04403000063f5800228080094020228000104484028010802615c68019000292000010008118289422054000844060288400129000000020008048000001008100100400f038010c02c022c150222024908052426810003e8810496044448000808200403401043270006102004004a28011010808100011980904408c0002800100012a0110a895021028004008042030f1200800cc00601400080460288a9104204404001400e004010008c081a30008840191e401560008800c402900005188090080001468a000223a000004822005070941c9404079602200242d9030005380801022a09002042080102440d6808420008025c001810c201089984080003841000100010c01059100010083091050008c10a0c40880005174010a0001000090c0402a0861000c00028401100008d020014001890048000448804c00a5330010030085200040001c80c40208100414c002029000001042284084004008184002000c062022899002002080098108208010010800004610000208c000d182044902160644432800220a008200084802002c502881005001402002080410009005010a80600040015000000020002b0001800006001080400000000910040800302004848242000001881600c81200000106140618020001606020408c28201641a01808002c202206800008040b10202180000830808948100041208f0020820000120000000101009004484001004010900a00a7000a902401021000000c4800131c004810001400080008c06000462680601022a3730001300a02a28140590044210000c2185c0400908254044020b20b004045000090b00804a52c08150000041605608082041c72400880005005200002008044a20002008084a001001440100b120422440020020101488d820002220981040102060090a204110c05200000052040280001084090358110080c82040b802040b8012080400040006841018100220402004c88020182088e04e040040090000608102681002003d0420408010000010203248180682020100400c0400ae01480c058819418061222051003800180202100202400861800928145040100000481040420000090802000062408104413c240010e200c0040000008400420400010001401d40908c00004c10e040200100430c06284d085942000384000005200086c060400a004228c80c1800001418c002a000020480404b0400082000100a00108480000012020240102450c9244801080114072102802002402e4000918308210012c02005001012200401000010c0a0201c182200c1006044009020484004a030020000422080c240003002008044400401040d142810004b1013480a80010035340002005843088020000010c01100202002010004001c00201b2c18210c020000456002001801820c44b40013200081848098514802240002008922040400001130010018842004129a00007040802402800804100880010004080019100204001a200025002010040d0220838100018110000005a57000c801e6d10c08920961291001c004050c169102149002980185000040200862a90060000004110c810800010012a0012314040d02200c1002091104000004e4807208104c30108000862081008084400000200d4804402005042004000200001000220010101e388180048100048003020061008182400e00100042022070041001a2210080040a80031000c00440400311220041000801319280c214100d01d1048410000001a008120002002040020001204010540018020810441a2040a0021c40008428010828313c0b461c0800c9465801008048888a0610101002240118402000340000188808404044421200861400200000088210101218001428a041068021406406215000040e10209c000404a20410020002204909100040008023242000000010020100c80040221121c002460080006006040080c10108020080000a8428002c1000002080628116011021004000208110000001121a008c8000011500000c0048009800200012100c880100000201000890086005402908004f01400100088005000080822000c20a01108000822410821d8020000100000e0460a1400188400411014000000040000400400402142003821040040110b00008108020096100002024003288480000000122848012500010002401002100883006000200400140550230010200020114003820020022850004012000126044900810180800005400c0061000218860887008000018800244010209040048110088227e50101088020800320000010440700082c84b0a09211a00440182104280010201420040a0002000020050100046c82000408100c2000809004830302002000001a10209080010284

def H1 : Prop := ∀ (lo hi : List ℕ), lo = [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] → hi = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] →
  ∀ i<131072, leftMask.testBit i =
  ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := (((x >>> 0) &&& (2^(48930558-0)-1)) <<< 0)
    let seed := (List.range 7).map (fun j => if j = 3 then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (754974720+i))

def H2 : Prop := ∀ (lo hi : List ℕ), lo = [69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] → hi = [757602647,730139562,712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028] →
  ∀ i<131072, rightMask.testBit i =
  ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := (((x >>> 48930558) &&& (2^(97860926-48930558)-1)) <<< 48930558)
    let seed := (List.range 7).map (fun j => if j = 3 then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (754974720+i))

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
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro left right lo hi lowFixed highFixed i inside
  change oldMask.testBit i =
      ((let step := fun (w : ℕ) (rows : List ℕ) => (List.range 7).map fun r =>
      @Nat.casesOn (fun _ => ℕ) r (rows[0]?.getD 0) (fun j =>
        let x := rows[j]?.getD 0
        let y := rows[j+1]?.getD 0
        if w ≤ 755499007 then y ||| ((if x.log2 ≤ 755499007-w then x else x % (1 <<< (755499007-w+1))) <<< w) else y)
    let x := ((lo : List ℕ).foldr step [1])[3]?.getD 0
    let part := (((x >>> 0) &&& (2^(97860926-0)-1)) <<< 0)
    let seed := (List.range 7).map (fun j => if j = 3 then part else 0)
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (754974720+i))
  have l := left lo hi lowFixed highFixed i inside
  have r := right lo hi lowFixed highFixed i inside
  rw [←intervalCanonical 0 48930558 755499007 3 lo hi (754974720+i)] at l
  rw [←intervalCanonical 48930558 97860926 755499007 3 lo hi (754974720+i)] at r
  rw [cover,Nat.testBit_lor,l,r,←R87SeedPartition.intervalBranchJoin 0 48930558 97860926
      755499007 3 lo hi (754974720+i) (by omega) (by omega) (by omega),
      intervalCanonical]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
