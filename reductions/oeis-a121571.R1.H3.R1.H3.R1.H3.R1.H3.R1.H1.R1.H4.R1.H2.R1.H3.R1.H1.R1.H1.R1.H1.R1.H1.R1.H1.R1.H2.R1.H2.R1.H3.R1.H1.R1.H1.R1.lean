import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
private def oldMask : ℕ := 0x2803e8dc28e04d18229a4af91e0bbb83ce64e765e90101be2832e0288074279f6c1e414b32ed916303d882ac672f78a5b507fb3048ba2388410a43369341bee893303b8e5a07e0630b70847ddb3453d1619002231c39d1cba6ef1ee41ad6d04ebb7a0d4dc6d2eca130034836d4a03118fb8fe9ff316d5629684e46a8192b08af5d934f6a49c4441ab61372ddcc9b627da327d13f2eb1aab89ca84d12704fc0de80d5720094f8c764e93d2a4bc416d13c00d56594949e38a405c14e72460aa28b7d25b04a5c29283307241800e4cc7467a88344efc388b10129858479db2b09b80086af6e39a33cd5a80b40303189d1c039cb00b589c51520d217444ad42e1930fc3fcf00202bdde146832f3f9a0c630c32e3e9119502e63ad2078ce0641380a9de631b724659d90cd0628739ba184baec1624964fe648c97a8be8d98f09546f310ced7740381b64c8c4331334cf1866c76a644b7e290d7491e006e1100e4209ad9852c4ad82a3c93669a8727549bac612f02fa9c288913501e2fd461e88ca764395cab847e67200d84b964f751e49ed8ad731888930c130a4a1791e08bd2e239e73ca4c2f4e40cf2b0b8ee05891cb24e583657d49f0c578eeda305491e3023113e003ae716e6d7c1af4565146b716bc487b4592639139ae4cef5e21c50df5c6cb3619659bdc43c1e604b14682e24cd1842d823c871e2464c166d81b0420fd26fb17aa51cac805000f83e70e33a6bba00c009a0de744818942e60843da7c9ee9c810055b88193e5223697d54748e50b619f904d9c43ff17565a825c036a2882b051897741d248ccfb9770b2dcdbe7c0e7b9dcdc405244719c33e2f54216b8857440645296794813ec88755a9013d5262319dbc5cd32254e2240a8b31685f49969f065db7c61bb44a669660a3d4418d4b4f00718ed80e0471c9f085a4287e518e353d3c9200d2d950a72c03609aad79c89409fe34caecf2166b7f416892c27302745a367e7c608cb10c99a2775594ee83ec29d47016b0ec6e9b98880307898219880493bec92a8904ce1a4413a6e918546c4b4491ce46467c07c8314bb08267c30f1bcf0a630231948fcb0631ad1b5ccaf3f7cdabc9b8e850c1b960820d4ef8970f3c3ca84e2d1abe7895924c1f000d1796119127f99599458b75c1b0e48af60d1040da6b0e6deb25e10d55cc906958188a62eb65619641ca24d1d6667088728336819a0bd808129073101982603d1946adaac43d11b81026026e26400b6dcd7e0548138b89ab1ddb8a3419af62b0b8743298e4c887599b7a722c41810cbb46ae99900689bcd4004326018a79e224a3a7b4d07228402163198287330651bb9ea00652d4931e9b0cc335a21e2ffd7b2398f58b83d23a23519a6d9843815040594ebef887608f9526354da411684dc7bc7159184f7025a732c28719265063ba9fa0226625e33032ed9a401a6136b9172ce38e2ad93904c98077322685efc3f581858bb2bb163572ce55bf12f18d7acff056fae21f3d8574f15f398e3141fd379838ec58416205b92ea906305e30135560059322d9e359e86b2cd09b64e2342f3235ec49c3cd6033482532c0ec710c186544f8daf98708f882592618475412dc607bb800515517c049860c87e79c6630c88865c8719a50b3c48ce6d3bb06d986b6cdb14c87196029a24e90924b531f018a6585870d40d354e148513b8544c6a5c87f209e80d2d6e2e60ab0dcd149bde6306581458e3e59f8ea042e87c1b2009cad3a7a1f625c2fa38860ec00519f22f71b2b92c75f3600132ffa06c6755cac0c365c7bbcb74802e1b073fad804a0e7e18587cce750c32f01455be448bbc32d49657512481a3ad361262570b99a6b63b472f012894dfb1f24484c9b22b01a90e20fd2252c44f434f2e89efded3d01ee3bb039f385fe4528b1131d594acdf164d6330ed6e33ce1983ec46c7ba51aadf25e7032e290ac047b37899fa8d87dd0e73ed2db06f613a3ef194a741186b12c5a8f9bdbe5318c060320b98cf587b45096318b5d713c47351df25e80d639dd9c257705c7327b989bcbd825529cc54a96cc3759e90d09b7057d8a89c52a694209919ececf81f082608ae3e1aeb35055163ca5394002bdcf2b748ef1cc39a714cb72281b28c92854f1b60a473169938ad4e3cd484bb00f0c660591b30fec45f997b1914c42e513299214d4c37a340a46c8f4ac64bcf8d85c551e30b19f48982c5fb129a4c984dce92763c4206e0120b8c0c4bea97433a0bfc36e675e313e1cf438b0bd3d5f84f0126cefd8809e6e3c2069c4fc00b921abd1f88fc13288a56d80f07d5dbe0cdac6661e92579610b3a7649794f3b6ea1a11a5549086218230a1126ec742e3827bc02c45d4fbcfdc0e7040a38bcd3a7055943b3ce00e856e295b1f018c224d194184d4ad33375259d421e710e988584c103678f068a86d287516cc51487f8673ef4b228b3756b1dfda5442448b82cd2a6dffd6b5aeb0e3c5d60b50c67af917ea986c58ac63dc352e4a865cfbd16b11dde4eb31173a53262ce2d4b64948f492bb07f41bfb1e3174b9984f35028f83a64c86c0b7fa25cf8d6613658e3aa086e1a74029b24b8f3478dc3648abc4272a139b992e441cd18a64902e76a43a08992316030c88caef5493584ba56c319b380cf64e83e415abd45fab66c319ab8060867169a4e80e8fc52a5c0f7ac577608bb190fd41af69e31fd802883f88c9304d980f8a0cefbe87c62839bc5e0460e6a94f09c31dda364a61be47cd2ec38728e9de48ac89cadb723550bf40061c40a0cd2d358c8a582f712e2b00cb03c2ff6b1fe586c020555b42581a6c1ab53dc7edefda10d5b8768b1a0f0ccb04589235c70222d180cf3a445133ccecb9fe333e5c0a7b011808a5d24ecbf70179c958ff13414384c3862f8e19c0aa50639f14ad72486cc252a04707c1d4e2b1bb44c13ccb7121308585cc5e55a0543846001c18d795f94d72923ef79514ef17c19c386aea52dd92c7590d8c7283f70f3e4d14f95f11cfed137050744d22b867025ba898664e96e6650fb78cc252caf4ca4a22a084945c30e49c4ec5688214c85730b418028b19ef9bf0c473c4745112ac9674f33fad84b74438b3f092c928ed947cfa41ff94e3a897ec396544cb1129daf24ecd1a411d537a111343aaeb632e75e17fc50a2b2c12f54bb64325291651e68c73f00b90305c300f3c2302920f44c7927083a0c9063a2909348d31021b835c25b8f0f230c3da0360a727a899c38c0e62379809eba6288730f795f55ce12e19948e83ce0c81ea819f47852aa81a7140a5a329dbdfd9bd13e10137cd9067073fbaccd5efd124b1843a42c5a3443c015c6f231859d098037f2039a5c7c32cb362993984b2c38f2a9a27e30be42aa2b09d4c0a37767067b5111c68a31a4c32645710059850ce102561b2c58bdb3c611b78a907c0193386a8b84c7bf0090f0cd1cdb62930c76bd14a76a524b30b5107ea28dd9269006319074435582ae79e49db89b93830e1b7204710e2b0976e29c5258904fd8b211539278a08bf0de81e41e602495217d03e43f2a3ff9a0e99bf74375659d2265fbb292d28ee3067329df98bd04c533a1bb0c6a5eb7a83769a40bb90083347ada513ed0b04ad806d3cf37e44364d9b66a5910425d6748036d557517eec5b30da8e7251f8619602e2a86781b7e6fef44d39f320d12d82a945f458e2562e4988c6982ce25253bf5ad93c07988840780c21273dc3512d4d3061daec5e0b60ce078218867c8568e9f1b3421775fb392e8135647ad74ac9af4573383aafe3d2946b1793cc68171b5bcdf9854e77363b85d8425e368d50b680dd3f49430658c5fb591838cd01f281769c8dd4440c356a19a994716189f4877afeb2e1024aeda755122dd69070b461c309b244c6cd76213c2d337563b6631ac1e4c45500d18130ddb465fa7afaabf321900fecd06c618479703f491f26de19a6ccb7d973d91270d4bc8f95c78e845f73eeca3507697737eb9abce1d6e50335ad3f1659a229a9d7c430c0618d78f9ccd743f1a24e836fb1ae5f028f006226512d35485b4f1d13f458a688d7a64ce684e9a3a5bb11f80ecb9ff2a32ccb07082ee67499436f10499d11eed0677f1a199de6ef5933b58f9855e19806a8f9c4e31af9f3d838628f35936cd9c3e89a43cb09b86db38e4f951c26a6f64f9bc9eee444d15b496d746557709918a8bb23b3d1803d367d937197540e25a6b5c091ddbe6e07c91300e9e7da7089188c98f17b106178ec6c381762f00cf18a620bc6b1fe946411bbfb0802640c0f9f9425463e2718b24d18c3cae12fa8c14c63fcc081106809b1ccbc8358aa926c818c1d06b6d26b9df6fd42214559cf9ba0f5b0d91345eaca350f0b850bb37c55220a8aef39e77203b04cd721635c351cb9459a674e5a8a2b95933495b49a35a32c01084082067af05ec811fc9119acec45e4eeaf1dff8ce01ab54929644faca63b782ebd9769c136c9829bc489e6811386caf298195632d10ca9c6e81b3447dcc1a613e0dd1b0f0abaf5c25e60c173c00d2947312770bbbf30e721b73971cc7577cf80d108b32e5b3e914fb8548f87e0182fa615df0191a6dbe6dcb277b1467208664001988d9ae7016fb7cb943b203680edb0721e50535fc32c4d834a999a8b6452efbfd14e394f998e4b9486bb2a8fe938e8533c20bc730c45fa562fbae9dda4e1c6e366212cdc6ce4c91fe3ea77fdc288556c2cc5d66219f868ce2b849bd697020f0797b7caf2e223f950d6cc9821d561130a422c105a11d6df96e1289efcd1d0f6a8bcc13648df3e6af13e050826117a2888e2e4f76f9a1d2032cd4945d5da8fc3d2b069fd22e32f6833759cbc44a63740fb50d8a2875499264cae739f4871a9a77c756609c284c4cec562385595666655926c1fc44e152195a3a06929254ba14b7c6461750575dbc5f90b12b21cc185e3e774184ea284f5adbcf88e66a774940d72c734349f70da21ea1250939fb8a2c24f9d852da73217af9cd8c0e653740e93f84c4a04c42a355922059514407d02e8176253674e14612f22f15fd73a0e607baf2924186ab175de00fc5678b998ee1a4067a03187fa4c3a3cbd49c6e5c6220b0c24aeb272c197ac455603590ab88230d553c03080334ca12a9a124e0eee68544349bd3d7b3630d09322291363b24d79cb61ec191c4d7ec997d3dd432147935809eb484807213798458d233e781380e93450ebf2a9da0f65db7715d04c84dc37f06aaffa0600af818854fa40382899cc6942807e9a106dd47006419bc9b84f213529809bc7c32e45df81d617e28393acdc124c735217e5946736f34bf06cc43ff6799389f467b2522607a914e06d8bdc52f0d04074e5c4449a9c22f731dcdd668732bed2d682f80f9c83cc8847a007106b5b564865e24d49447a9bb0fb8c4fc3ed827e51c8f1e24e383468aa265106f0c9197850b61418355cea14666832abca23465f63182d3104b54c37af59c7f6318a20095ece378123193577eb5169db6c883174e9a9f5da326839720c9b0260ea959bbef8651062c9725f527f9670181dc70e4f581bcffb4456fe95984afcc7ccf101089c4165e7905306f382c13704ba61718f2242dee4cf460a85b9810980e5936a3864dd409aa0978a40b87044b5b7045807492a318acd30f932243ac5062d73cd438c68063c85d38ce5592c40730bc1634e6706caa33878a6fa961686cce8ee3126a97b01641b32c9b63c8e208718358e3a4324501f8c812a22980d9d112564028151b54adf4e23e83049cc2e6d20c3b69fcae83cd68d84e8e300e327386594751e43201137ce21c74949de6134f26a94ec987cf677228e5993c8bb85a505afcef476b884de904205a1862990b2cd4e62c8195958336db98629ab083d0360618828062ae588ba2751bfdae797545b20ee1a55039ec2e2b9b00d06a5333259d3d4c6ea2e1b08c84143869f482d5e46e91b14dcff69cf577093e1df06e0f65bfc71a46d25d1097550677ee3008a78b4601f2993ed7c0b069931758ca0a442e2bc81603d831615124c493a622238c33e8358e934ba1cd6f36764b136dc379b3891672ce2a603213b30cd7448d05398b674ffc7209940f00d66d53038b106e633f30e98a942fb3330cc195c4ab34dbebca26e8217c7653de8cc81783bbaadc7b56b8d995388ce8eff109d9c1d97be2fdc5ce50e36fed9048449407dfbbec9ff7d49b2fa5ded8e9d2161b9b6b0497f551a7bcb2dd756cb401ff38eb3883db15c74caeefc309e8ccd4a85ab9ddbd6e4a367929a85e49cf619c4d46e23a7319270c13441e01c30ae62a1745335e7dcdec7d086b579eeb34718f31fbbd90af10a1761eaac6d6791e1f719649c938d4b3a46ff69e019dcb75b28e918654ae3c619a38e60ee59abb5d6f899e50c7bb3194f5e237cf9784cc1c08d1d3ec898601f3be709862d822645b07bf3aa3bd9110bbca7873297b2a7f284d110289dbde62ab3091dcbd87ae17d52088a1181ba704d13daba124d159c725ef50c8556041866b9ebe64d33c604af3ed11c03e4e781bea11c51800cb8480c661c82fd988f704bca346fbe60b8cae60ca7badd7e94e41ec9c910bc3b79a949c841d14efbac788c2e21124b4219964c4005be454cefef3191b9434fcaa712209af2963798dfc8ac0f1356f9af084b7bca210804de27f777336b972649973ef8ffc2aa22bb1900076346246b396bf54f43a1508c343c5be46a19b165c3a2801841cdd8602f497f85af4c65e640bb55659a32e0b90cf867e23da266293d12b736a9a81cd0356459340e53240b859105f205d9c288deb8849576dc1722406cce7012bcaf43ecbd18f6496f87dc420da7f6c45d27108601edb8e139bd575c27c6bbe66d15d0cdc062a3b90d0ab23e59fd33680eaeb78ff9ec8e6017280fdab2e2b07d15b6068268f3b0608f9c641f632a4e6886fb2efdbd1cd20b60ee9906cc066c3a33cb41cc7d8331a10a45c48c71deb80acd6fbd2534e6ffbc689301d4649f4f87c250524f6faf5548bbd5ba66c61ad32872c71c29d90b9fe93390e0d774dd07fd8e307ead4cc3cb15899397b2ae3341b2e6de0f2d19e3027e5bc1af70e48e971796e13c12ecb858b4833b6497fec135efe0286019136c19b6893b9527a7f6ac86d007b6dbd3dace24b607764c6ac324fbab0cc4a6459403889c867473ac5843f405fa7149dcef20e9b651f1dcfa3714c6a02c0b22ec6a31800b0456a217ab230ce32dc3c62dcd6e24daf4d9103538980bec3584a0974157f0d89f5142fb619c60da6cc12463bcde4b70a53cfa8f01ac04230832e58fc1cd78a099d09eb7665d100be58281c4f1a1da26783ec1bd50e479374c3b00dc5416d23a130a13c82c261d8df2257b0609b8de4a839271b9ecd6646fd91c864b6675d305358d5c4af03469724a04a60c370f4bcedccb106fe39ae66eb06518635c6462ec0be0c8f65667891385ff4f513e4ab1bc307b015085f9e01fce9398565de566f2102dce90a7ed62cb8e6acc7b2513808ced9742132df0a5b4d7352b9fc10b6cf6871b380660acc59543c8c82987c5aed01a0ced2af5bb1adc2a03637e30dc8366a5f71b809a64c066379ebfc3e466093b152b66d99d18078404c1177d3188d6bee3e3906e98e2663ad84580cfef5b26b9cc3f46b9675199abcad69291b5b0594a6645e1891dfcac0276b1c79df60823481968dd0ab66f62e4c8e2211ae0c6855a4c9652b121cde6b94e181401caa60b1e88ad2857b64364b0025dbfa5749d006800678a1e97988a24a3328d22d5095a124da5c2a1f10a8872d29de6862042790f885310270343c8ed226099cb85d18601960b328e22e70a430f9ce800f4bfdbe03486c803da92a6796011201aab65146b225df26c909d6931192d20a7e9406659a86671a21ec9e80925b062c7b86d69a605d1ad8005ae4e1eb0cb91003a156b01524c4a6ca3e052c504208ff82bdc878c54460b9b12610110770179cbe0602b43244dd72e202d58df887ec6746bb8aa1e3ee17bff3c8a06ec4ba8c38ddb8eb06659b04fc44f6051980fc26ddde1324df9cf9021424faccc701534e8e0efbe24e998fb14aaac19fc09ba86108b25992b40c736558951129d315e136b448b9825ce378982cec1f8cf3441add33f6e212691df8d7631009a9a2c226734a3a15db74a4014584deb6a043907bac4af738350ae6858ab82b31531d4ffbe83632c6ae8050f3c092a0820cc75a40a8dd1272767a9488a226e97b8f193246d08d42bb58c630230aa1ab3adc26d2c5dcf3bbe4d62ecb8ddf9e6846d11988f5c451c738f4805dfba9e13444430765cdbfa4dc967983db76b62e14c52b68706ea6e5c675942cd05779044be3cdf52768c046c18a31b012d3be49ae24724f3a1ad0c6282c9cd1ab58648f299b588613737058f698eb637f491c909c46ccb2058027e3fd038e194dc8076233b370cfcde537118abd8b16c16d3586be43f231718957d8e2de4845acd40771a32223d65e6f557b4aa06d3aa11012f198c90c4b7f63b43d0dca64ef32341a20fb604bc06dae7003bb3099b2cef37200fb0d88c02afb1b66c8a061527388aa76049d70fc17b314c422ca255491fdc761960ccd2c649f5fa8dde4e81243fbf1c025d864c9000a6320e79f43499246ef680fb496c668362063787f8904ad1117c6378fdb214703d8792f6df8d3e086f73d2dc9480830cc7e1115e2c8651b298c84c8410646d2f3ddd0a417833ae12879ebd027895ccebd3f2cbb0a4fce41e12830ca8af646f09f88b62ca3b305c314262066ad9946047b0e10053c68474df760abe63d76556b54ab05982d15521704d752409a326c01c548234fd8434a66cee98b96c994299860a108100f9cf747b77f60ffde41b022d896975a33801ff71743d8f8c1924fc400c1f2d25c78cc09b24d50b9ead0316c87500a3a311e0aeea9062eeb00c06d40cf8074669e43a8212edcebc86b072f9709e300f782905015cfa6f5c33faba07e4b7a1d492146106c5a3527c8a68233beba39722073fc996d717e93c43d31ad233c37e29ad68e40f2dde114ad20ca189943ad82cb2c4aa99fc86265cd9e529bec8e832054c17861e0392190e498f772705b909006641a55fd8777effb76d91068c12bb46990c9fc6f6334bf449dc168a7689ea728709af013185dc634109216950e2bc40219ec8661e6f250b981d83c3305bbd25cc2ed74609995786699346c5a989e7a4d13387d83bd51172cb2cc6ef7e434583ecc5e666d4bda20ca9437a0358d736249338d16c0191342fded01c49e76da11f09c075e3a9fbb74b225a36887a168cb4936c5b11dd9f39a3fa46dddbcb19e218ca4a2233c4e51b3c5504d4b661f042c2ce11436a4b706d1021555e7cd0eaae37a6808ac4a5dc08e4958af01e369e405916b30478828c43f4a953735d98be813004badf04711c350308d888e6b190b2dc001e136b0a91162c911447e21402a4157933895df7a05130bc8db68e0163431cb63bab0e1c20b9d927d0c43099db246d1f81d0de46fcba91f03192e33c6514c87c00605203fdd0be34a030b8b4f924ae3347b5255e1f4ab10309a1e46c27320e8e2cf606f2013a4020225ea17271672079a61942d9a08f00014157daf54804813cc284564ec962961a8a99210647cd2568bb497e70eac4634a5a7c9da6ef22d09e7e9fd43a735820a1d677685e0d0df9ae2e8f18e0846ac7d4c2fb54867cbc3411767dc72cbce8adff3a446fbc5359b21aa9179b121891924be912d272b16852b2f04f8b8de37e49bd79c43c22d1f7a559e64c710b781b386f9261c13241ccd12c3bc65dc1bcb746af41f1e10aba0e7ef86c1c5500d59cacc7d6680926a636fb3470cb8dca7ea71549ad5d4fb047202561fa28d1b15a5cd99abc071a56aa72530a1f80c88edca911115141d260433c98d08227927ba2afe44dc1e358d078d9d0245b3b82d426aed83212b30c00a21ef1365bb90aaa98021c1df4460356a4c22a2794a3629c658a5aee76785cc166232a11da8522882269b823c6a0276880c251d400a3a23303f26384b5003cab2ebd1408cac5acde34f09110b936f2b9e2580943460266d5a41b090505cfb1a78ae99c3901fcc03ea1023409c2f214126c18b16c4f9ad8f11204854707301f8438ac019a0aa0875cd714f2527c1114e29b389808c144d96d4035d5e0e882cf0d0d882380724b425ddc40f768f184b0eec92319668791e891e39801886c3a3a10c49c639f0548f6be4a574c392b84c78f22a62c6800834e23204cb2c9a0ccc6261f0797ab4076232f8ad66094294f280a447614a75632d2d7863c1104c39e9cab19338e354973efdcb0e4adfa6ddd14fc5a2f6712b80ddcf3a952c83988ac6578e8e51c48f7691039cd9c2c6c5bf6ebadc774a3a22189596f3c73dde91a7de7107de83dbb276b9368e5e17c1e3239992008a66795567489a864e2725c409da1227e1cb0ae1c4ca2c9a2dc95dbee0755d809cc646a6ae9662ee4c924fd32e79d2a26cca3384ce571f7782aa70a4ae97c47918c22adbeba9be5d834c787da98d7fdab27285185106b0cb0866e4fe6476179af8a5a66c23498bb58374577f3b105c44ab92e9364554d56c6638e9b80f564068da2e6c3151239194d1a20d60c8b7a8a2862316011cdccda53b403a55a221dd16233c084494c73e7926706e83a00ce26bba650e7e774ef3687f5d30291e67a42b44d14692e5522583a8c988784609550a94c7916409f32cc4e203409d45de9752b43840d8e54451aa3bf00d111d763d9a2cde292319736c486a6b147de54f324755763f048bf5f309c9100dc26d0a905142986aa0619bfe646ca12768902cfa1a09cc187ea524641c53f9dca42d953a4d14f9817aa24df02e92e7f62fa95cc2c0e8b252d0f963df77e139f78d9a8e7f788b839c3b821002957904c06a0ca00bf83a1869292b0baf6f99e1ec28e225293211845c81c823f9b705dc72227d5659d5044ccf18fbde59474709cf189ea551d1e51380d97c617b4c215da4ddb68e484cda393f3221124ac89c4130926b4244cad62b239ffece17215c34de226c6c33411833d531e9f9d36440e9709eda63d866074bd09cca4c21738822b9be93b5afdf35f362d73038ef9a96f45781fbf810acc830c8495409c305289faac16e334a1a828905cc1aa138f98ee7a204f89c4f61e2a898909d68f573fa4628dbd2fe122a881cf85396b71ba498a24e66a9d52d88525537459129264ba61069040c9eb2a39df18ce2ce1c2b12380184e4fb0cfd3d82ca45601dcad409cbffe37cd744608f20cd9e158a16a583f5deabfd0b314985e664caa27a8954827a276b86beac02e3af802895c22652b8a304a30409926c958d28dbb201930158c33342346f5b04e8b1a70c911ca716be8218dfa64253bb9d4ce97261165894021e5e0b229fb78858117d294324466ad734fdc49867053c4e948680f0c6809796bb2041fc02931ecc147babf5d1c4a4a0be52d77f446a27a09964885f40f3a0023d34e82b70150aec1c00f3fb86b4b12323531a745f32d874393040cef9833da12399aa3476a8b4ce8e66bfffe51c42871d6721d90ef1c626203a01cc4b14b991aeadb3aa233c63f26cc40973b9125ee5e22d933d699270609d61e0cea40470be50c358e3b0dc3f1165b6ecc724fd883e4c58410c00fe0cf87ad49221daa3f0715a313977fd33447a4d5f45907039fa9e565463092a4fc85498e310d0f4a04e19f0ab1188db8bec116a89c914947a71099864c0375441d982f983d5bb502088256c1922dd30cb1d51a8c3c459d12594be33c43a66632c0a9f6501f1cf6f90b9f217090aa4b4da932e1066059a88bbc87e139a2a481e43f953ac122546b0f31dc6d5e70b906f16e4a375ea4df834cb2c31ceb5441e39512261da75eb18762cf5c46ae3925ddc86cf4441c93a660f2127610234e39485c66baf0c962d762999549268967ed7c25aacf4550a9f8eb146a93f59326b29c122505a4dca2553897100f3827c12133a11b5ccae3093999cd6fe47181bc264c23e7a2990ae30e392828a70e65e43fc6947cbed6ce2f274aed56799fb5a982a7ce3469083440030e6043b3038aa0dd63237e3d747631fc1b23ae05143aa3202bcf2c055b50c2f8a73b7d2cb8ba17f724b39ec56635e4766ba0984749d48fff9b1c27cc36283d614cbea228b3a8da1f48811dab8b07c13b1d3119623471be31213c867c81cc630850468222d358d64c4fd221bec05526414a2b25ddb0ccd4a1c9b1edac827e09fc0c8a0d64799e454f23f032aa258b964726e8a7b1e36f330b91158c4fe771a18a05d837147a149c51e4a9575eb39d78615471aa19c5ca4ddee20a69a241a7b612510ac1bf35a6166b6a69b21f771a9c84fd37a8818d11462262221a0f43b06ae90f47de2e61ca208c93fadce2b418640457823329e48946120f29c69b405fbc325bc4b7fd374ba0b81876aa677c1ea57d8009712abeba1b686e3707f483d4f38e38a51de82485fc7e6b1525ec17298862381492290d467d971c094d0056928cca168943e40ab43e409720e02635e71a089d8bdcb5a26891c04a4294cfae0c04bca6f831249c2ee5511639fa02ef3a31cb00c8c9133119d2187b425695c2c59a258c4ae93c15c6be03d35acd3cd7f3a32b62984c20d1438c02a66e61d461031dae5470f6b8268d2680beb11a798c6c227de50af06e3352d3a0cbaae5b6410ca0921cf2c055b29910e263d2b147d434b739513442df700312af4e01cf11ab3b7284e8d770637ea472db451780d469009cb76549e3664692b05938db303007519a09b26e25e032b1de02d0b6684d75ed67e34cdba9984ae0f90a31098cd48872832cc32764a628ecb4d71461769ca8f851cf94c43f099ef6e736bda255062537753984882710b1b908a1644b44ab2992eeef73243524d5440b3bdeb3846376911406198012d827407196c29698c08abaccb9663770bdfbd85e46242d1a1ce4a0a31f90e1c476d7331b4c19a468b62473c1b9c766421c314c70e327330588f7acc12449841d664cf2f1d7c4660a3ed8ff36fcc6385b310a9ed4ae01a682df4fb40323c7aa57401942147880db83e41104195b95d882f6869022cc752f2b6b0ccaaf9ddf0c916944d697ee9b9dfa4d117c19535c923406bf00c8457759d197b281b36b6239b72c583a63653a55163aee0de149e8ce24f004f17dc169781e6a7b0d7ee6383787f9d1d4491c285b64801c276d18340eb79a3bf3d9c9893ec9be5b99105c4b234d35c289cd57b18a7c1f87e667e19e1f960577660aec9d4919b0690b91d1f236ec1285ae027e3f639196b2ef19e70b706a12a344410e5cd92ccbe96a447d86884725d1c288c9a3488a82d9cf74115a5019fa4fc96d4af19a1ecd5a354b2486ca3f900b9e5c82f62ba132c4301c7070c92a160e0180583611a8e4764f1be251608c2aa2ae40ae31620d53a4ffc624061f786dd76582118e4aa3e84fb20dde08c28a7e6b806404f4a541347b5b417c9c77619558d2b19715308c8a3e8ca6863c844620f6230f3ecc1f324719f6ced14821433ed1cbc9a65847c9f90660e16cf8b20eca24a5be34cfb6f22b3a22f0d7e4a52222dc354c1812a01e15ce9760f4a3b0d189733214900cc3f5f38219d0ccb1a407e1de088426af26a0aa0c65dc33d9b94ca835e336eb9c6482fa4768219e8c4462578f7adfc1cb34d0c124e601cf2d06ad5897fc977859c60c4a7a68c62859c6b526f81290e8f7171f39bdd5640e33629721760c333d09341dc58ff025de4f2a64e07f032d51454d36d7b92c59aac266436694648f1ac7fd49c825c1170999e98492b270a729888f52bab4d989167495215b937094212e48a84c8225bcb150909766e3b20198bcaf78652d91464d2b40514a7ac4ffec87c71a4f9ae468364ba5c64aea5741fbab982fde781b94b386617d320acc90a6106f5ab30d1af614759a8d826e4aeb59d40f68ef17ff77f10a5068760f83dcc65c4353031df89a723386b28a42bc6f6515818ee4f71f2a427f8ccc552b99df3859a36549aa018119dcb0f3ccbbde65785694ae16893376ba13d04de306938449839fc39ab87aee4653760ab8db44e946b5ef74b1ddf0f6d1a45890660afffdcb820c9136379e83864cb908c714df3c07678b8f81a075b06b37b8bb4e37434d3658cfabb96a35129455492262ad0b956c56f095fbf014a16dbebcbc42e5d56d8699ca2c07142bf81cd0a832c1f345c847568df4208b4e5d23b8a8a83a63817610bccd71ec2e8371298804e40f05b58f068dc4a4d2893a9606243510ef886cc7b0e748d8a3d1968e31ac0ddc90608b6dde3ba7b2302799906463100e0393458d0bcb85ff90686331739eccfe95e13cb1a9954d64a5910956d0ff0aa070bca356f7477cec3ee44126935c8ca2ad66e1be80649e605731f04bd4ee3b251d78a74cd02e0e16684c92abcd9b8ea906e28109a84f84514fb2698cca4fea7379720cebac267596c5a42844121f54910801ab7aff71792a8ce85521c44ee63512021d93ee868609848ce799200098a18e28e11f947851c6f304ca5c907c74fbef5db2f490c2dbe40c044ab965b2b2235496b9352488ce4d67253e9738288c3c148e37d93a4db1808cf9846841b0d0d91ce114c37a05ba30028da31f6d8df465c3a60119cb01e326d9071daa2335a73cc25d60ee37249d94997d872681f8b0630c630033ede045612198b4826a247337ab00c4124136b63009a3e600034999c48cf33399f296c1e2631e398df18542a58a32d324ec1eb2cc1c5d5f48e61085a082e670d01a1958772a1e15939f2eedb309f42e69deb0677a81f5bd7127a0aa185f8b47231182fce76a733d20175d655add4d684f8f162b3a758441eb152bea308fdce33cf7972c892ca89a3154fa403f336c1a6f161f557407309492b28f38b580d80f43562d484d97c3de689b49d48e4f143bae5a6666a34094d5324f3f769cf187ec5a0dc853669900ca3f5ab4372612176a9c8fae81642403c441cf28cbf6fa68386d9bac8dbda57047bb42930d912e00759a64ef9eed8d09198196c793751858528176c528300ebcc7cae2457fc3daeb39549b00fd6256e21971dca25877c070b5d46241ab2f3c1ec7afa65697804d16de7d9b345f585e4d222d9c3084e17331098da59324781026cc7764792f9ced9a4dbf23edfe0b66952511f34d94fa2c01271fc9d6b30670063dc45805a08ad5da259177a640d3bf6aa7a26d841a6f0b66043856e46ab2cc212014226218221c8c8cf451165851d64cdb208510458671e5418b10c1e458c61268f9084330259cd1240e423cf1b607462fa30abe0888601b4b8b9135440f57658b8a704012081264deb2ed55ab7b57360c7e54e1f61a4d7cdb9cae0c990db67f88a09f8aa32a70a135dd6c802995d450e01867a198cdb87f4c19eb08edcce52355f986da8aa0779b32c7ab230c9145781432d902db818c6aea2eefd205fb2afe91eb9090c4662170261e222ea0e91ad34d5d6617e1d23d9a0281bf919f9d05ffe36239470c79f564981efd17744859b6b13e4e4d969900fe4480e3591b66840d236f7bb6c08f251500baa3cb2424205acca6c0d0861d1318b36f997334b9da55e987ec8871449c4ac1bdbe2f83cc115fa94d2266da6a9ba050481f3369b4b6c3367442a87029a36224e15d43b9698217ca124d59890f17fcec08e7800babb8af30e69e6c877dfbcf67361b2a35622923d39a41be52912b0bec9fcf141322790309ee5e0bfa006c91418de89f917e6ec03a3e7a4c350a36d95e3fc823520a130109a256a3219b4a7286f0219b108f92f4a1d155119646803e1c910ce69c23ec6b358c6e4760cb548797680039828e52c7a27319db52b0625047fd80ddfc274eba295c3a6c67929a0af2648321c9180a78514697b7c45faee463e4c90d2647eba179a9c238e708db0a44c0171739f677d14ee4337d164f8ae49fa0af1eb102464f9b348682605a7b627db36e731602ae5c59b8058b74f2084767410f11c92ce39fa1cb9ddd4ca1a4ab52fcc18631b2de6ddd676127c2ee03666cff6c9a0463f54864f03e848b64ff143e40f358b38201749dd9d01943f842cf756f0904ed57a46482b479be485ea43a8c065c626d20a9c6c19672c539b00b5e8d0c31879a349cf14ee9c130cf6319a5102249a3ae98375c7d9caccd8a0bbff3eb4323d798a88fe8286b472a5d2dfe2156611889bee3f6a8d718952c39fd99999800dc1bef2c300ca66936d3665d9f3429612bcebca44971523bbba5b1a6088fdc69ac9251905fc9206568601d699b7da518748028e756f91d3b869a34c0e7361299e42607c1632162e6c7035b001dccc4031312089a6a494504a4973638137cf51e3dd6f975d6eb5deae14528c100a26ba2d65eb3b8cd9762819835f759cc9db38a39dbfd9109eb8d090e1b470db2cf6be27f3193d9da0e6a9c07b8bc5798732fd94d7c754e209f286ddeaa42f932c3aa47896229712579c5d243b869e944f09ed344dca64dabc1f0e29c6514d05e9a52e2632da8d307991eeee731a68db544bb655b53a50b4324c1f76df018696a234db90460beac94242d5d0a11d9a400421b0a910ecce28d2a684149e7faa5a8838d6e4c3e33fab296c89e46c11bfc6da47d1261d90cf00e293dccbc0dc97f30313e5f9e08c796317571eac4f2c5d3906c2776dae7e06c9b6e1f720cd1924ccaf731c264ed5e2249918cca90a738804a693e5c830a158ad4e2a1330c10ee1852b5e19cc7c3bcd8de1ba0da89fe1b74b87a12610e5fb610178427a766aaa9f9242c35955078f0c0b6d419e4ca1c84d491e4a996ee13292064746635ee0da23b8ef07788b54498974131fd215f68516e618d382241267c49a7bccadc572752fdfcf70eb6b124ad4fefa251c2c8e367639c97e2b4a46c59d3c481820c92ae909ec2af983708fbac78375a302f20c72768bdb0ebe8ecef49e721d588e3b503e5b2449e63ab306b1d06a61a167ab5e429db44630b7003906d32be458ee78d736361a86cc1c57193b6fa0d74944d913eca86e41384332c765df6d8c8af6874ded8e3960df0ee655668a65f60f13d8973fef6f55320213cee869460ad5b8b302d11b409e9669e9b6267e140cc82b78cfbf51db31491861de0107085662998d5c1c72d61984cf39cc8810f2828646f48c1bc0c0859d11751213d86210c1a252fbd6541321a1dcd4a61e4751288196ee88f989c0f925411b17c8fae960a0a65304bec4a33ca916c1045aa0bc474c01064ff64871dc7deb91953a40bc7e3a9587409b86d601cd19cdb6b181236d389d40a2371586158e8e6386f99d083764b1619201af94fa349b80fb78508a03bded802fb036658ac32ef48479ac4b8c86f5ff5b512efc9217613db311c4ca6065829ae7fadfb1a929dceac893697d9ad760c008cf007afe1a6f8928a976bf14c21a4d3820ed035b92a364b1bb1dd18c4092f847eb62d98a658c71eb8cae18a4f2386f10a2adb44021c5044183880329edd667a70c6909aa8490db5338092266513aa454cc68b917546192c49f320ea73fc9f04522536b875c3627d1f314c346f7332e7238bce517f5905dcf30e7375b513942487721fa49e40be8690f95e964b1161931e4f0c6e1bf083b856b663b602f82e895811c7196c8216463983ace5b2f00b844cda26a480f7cc31624e885fd185069825511d61cd77e7d8336e4dc558e32324c1b8893286cb2b4289898c30380c98395ab1f7833e69ac78e7bd954e0bd25eb376addcd0441666e38013b9d3a7a6b7b5d1d3012a048a9e246121c3b3b18328f76e9ba039d28ce5e3818ca446023ec9fcd71cd30e4c9119d80a20ad21341f22ed9b3c3845177e113e9587ff076124e9794e80469cf9b0246196c21f76c954fb08bb2a1bb070808650c53ab9b8befbd5e1bc4326e823a1c9be9b0528279304ef12355d31270d6315a9e439a210e0c600e15e65ae84a07ca21cdfc0608254abe12cc4914d194e09bd542559bc65e01fc408a438544478137a7f72cee15665297158804492b92aca1d048f9cc819a069d116c99f39cb7ad4f90dc56d86ce336d3af00140f6b2110df7d891784dd27cd0a657d2083ddf55442a758e0dee6e24a75db85c260f1321bd7c106f2a20ce147ab5c9e36cc1944d0e712b91a8bd818c95a471f8876c673051b59de2bc90c99d3d932820606d8c6c2820a6a5cd0d061ad31e73645ba3545283382d26439e33e4507996894f2c17a0bce560c991205d3d3c3b70d79c9914422695ab1c6aa835e3a6cdc6e6eaadbab488ea2197050a98f64303649b6b6e44641c714286de24461ba28074870c3128c912588df7240a3c398e68c3d0ab8e4b445f444e7884e1613652c3b0df04a51ed90c90e52e81379abe0a65184807a84bd4f92289c27ed186e7db22edd925c6b2c28d537bf9e53431006d076f4677f8e8da4c9c3a11fe52d3e73ef09b06dc0236361a844642ee3e611f03f0c4d113d36a54449c884dd0e4d672f06d8520cf1c75730b8714e614032559da5fc798318e198bcc44a7b1779c6da467fb04f19924557dfc8432d033f699002aded327b2c61a7b481bca73d733c8d62df57005e4e93f0c93291a8f92f2906fa868db38d535d9308bf8a2601c73813a05ea01b7bda58aa945ed8723bd9649df3cc80efa5c33330af186c7e832cd83415b3707e50b62b1524af1eeeb959cef85610bb2d5c65827d9e81d387bf18372d2e8f4dd6ee21991cd6d58da1fcc398b7a5366371fdb66cb6a34cf5860c2b2299ffd008c410e3da088a36546201e101e2d6b3141950996bda486860d98674c3ac2eade74e192a1980d2f1da7325b210dd96a798b7ba94f03c31937fbb79400b24cb466602518e953108da9c14732f30d4c1e6361772446063e74e51320ac6eee2989b86236bc9a3d9d0bc887b6e0406ee9a0794cf1e264a32eddfa4c76cb1bca134d3ebf8586296053324ce27c66b8714eeceb4bc501d95684452221d1a8d82cdf3653ac1f8606f386cdc3da0fa63659e8cfc48c82a8974c585225969bf01f52aa83719353cedb403e70f20fd523b3d3316cb4eed17eb20985002a41b327257becd07b6f308fc4ce1b46990a2e18c365395e75a7587e79624f3d3ff8032838e28e4af6021dd8f24e51621b841a0ae480d826033523751d159059e54b3bf7914aa532c68808a25cfaaa18a81e1db346890e39000cc24821ca94879aef7739679cad666135147fdc0c67be22bd25a408c75c71bac1817ab1c313ea1926b9b12c98c8a5737af4d71a199c4db569a94d7e13db7f18b29aa265130f3866863679084387f2004e2241798a7927157901b32f00e7c31ca368c89cac6158581b34ee36bc1dc0c9954eb703984c61c97d80709122881935881eaf4e590a4581b0f927b63236249d227522f20e73ce03d3bb87020887d82f59f1458bd0730396adf854485353ad10f46e926f48487f827e20881c40df207d5fd695df2da8faf5b384194e51b12d4297a02e16e2c72040f4e12e2b1221c7025ee856e59432e033f5703126254272cc89a5c9b15ec154ce2004ef93e215e1e5c1a6a560f4d09e5e2091e1180470c20d1d9fd96cdf39b39ca8a13a2350f159418712c91a22e9da70b8b30c9882ccfae47cd77d4ed87461725cd3c12094b30f926e46d341e1112609d241a99fe868072a0988f8ca2c27838968b50468684f95947ed43209fc8cf0061b5593104476e83a8bac1100751357751444afa32085ddedd88747e5b348cb0fcf1664c81be256812c11238c117f1f6101059e28d9108d0091da2f22adebade0fd080599242e4efe20293d0b560c915a8931044257a265f97104057e35a119d4840996a0b78d20c1d12ea81a48568c209a1bfceb2ee3a0511545466e771a912c4f8ea22f43918ca6787d20b389984fddbadd90ca6041365111aed1806378832fb92e0c9dc7a9c62e46e37709a2cece0960b4d66c90ee21d30e0089caec337401caed1693969b347cce2ce397661c9e72d033a77c1206297e2d9a4ea08f4127443878a2c6b4e21fa4c661ca3c53b9cdc15cef9e2e7defcf166ef1f3f502611c659fdb487e04ad1db3e9517f24bd7aa9b934e31662dda9060ca7ad0024d8aab0b19268498886ada0ca0322001dd63b30e0c4c33b4018d549ab842db30b5d462c1b052e10164e76775b32166c350a53bab9c62bae0a60b9d14a4d3302f0ba73a09774d124d080c8e35061581c0f412700ec8f61b71a13297ce7a020165543d8573aa56d5b19888382f08a38cd8c603323b34e61cc55bf91fc58994603293903c25f61343906dcb2ac40831609ae099f3441b4e4b6b832d07a00928e934d50c53840e972c0bd6006249b2ccfab0ae699a8589f249bd7761799f207a866902b2e0c430f933639f64614adb3cf72c7c616d1a2a291d9af8f96aab14270c2c1760c21dd92f4107088973e1ead067c9355d886b449804aef6f67d78f1c4a9058af30f9cb709db3271c184c9fc317f011cdc9f87f436326d9660d271ca7c15c5e294c5120ca444123372898400ea9e339cb8b106633f5b536e62646f3187e19b1e45562a88896568314533df4a46827033a2d41e859c742e194744760c9d8bbd1487ef8bb825b4272a5755905906b446415686d325ba124032a9ae053d7b35adf332e7123987adc2ce316d9b35ca9ec01e4ba411c6f4c21177947c2f4f3309e9ad48689bc98014ce10230c71e2c46d8d070538c7542c0163198985145461a9639489a6707238789144a67a93588244e8e22c99d52c962c726b14ec70f71ebeea902fa454464197246bc3b2c31bfe85eaed4491087a90209230f0897fd8ed02b8b2bfaa7764c1403a81eebf1874df9a235207722abadcc2d8325790e5880cc8fa0d6ce5c2281b507f816db8286f73306730e8841b8a48dd4cf3663d9b0af9f4276318c79c5ec5ef6904f99eed8923362ab8e6b3efc43941183e4a799965c50f11b74b54da4488258f93239c952e7027b7d882454fa7320df4e05c1b8071a1fc52f2e19d3ed676803e453e09029c43840d092901ef2501607ac8e2cd21b24dbe7594322c94cfc0c80379fa981a4ac23e01281cca3b1bc0b44cb0a6c20955a721a03b92632b40c90d20c739a45e61df34321c2798ecb3004b94edeb28e5c93d07492dc02aab3282b4eef76def0d3865413e1152acb04a1c9c74990a49523a17987988258bcf1721a94001678b5acc62780e80a899122421eab17b4ee7dc214539900e1b9bb0d5196cae4ed3341d80738dc3c0cfb2df811b4f485cb88f6f700b319d7a70c8227c5a3259998e1e54acfb9d219b50c54c8e4603e63dcb9b60e96ee7a326fec260f81084098a4e3b5a8815e61ec82fdb980655a1bbe65484592693a15f029116e217608c9108d3e19ed27ee56100d25c19850e65ca760b10485978bfa6db34eadf625e1eb8d4125f0973502fa0476370c14bf506d87c8298976f866642a1b8af62e8b20c1915e27ef3ae89e25c45bf6a121aad566c75120194fec4858300314c438006e6886ad003640fb02808a4e5cf221eb21cc29a2ec1cde49492f3315317d381a4c606bd95124cebe40c60d604ba64c9542ed5ee4fbdd8681884592241aa6f00f7b5610fe4c5d0a1421be809390c38027d65ae40faa4e6f44d459a7022d3148c262cee05a81cdaefc000ddb66e96f027382254d0563523be04094cd836b0d9007737a27d8aa0728e9d14845b0e78acc67d0bc1a774613675834ad25ea3bd19609c451e45f70868ff79de1e25f610e75c208734e60827031b5384ad00c7937af8535ecc9230302c0a3bdc28c38e09f444e43711883cd473f03d129adc060cd09c04cc8be438a14351a533d6660e144a9108efc1132c19e2847091264b0f1257c23fa8db0a1328c0914c15a63690418dee9c675f938f7e88b7b2721cc67d6de0b80fe91dac675ef18a1f9c2e4b344c18c644c22519be86d9083382a3adf8e60c31e6aa0905c1d13a8b9086ae74bf11953856266102090c823748f765fc5a447d463f515c48c26c6ef3774279478791c9ad7e8c6e2201d2f60968582584b8a93f21172389b9dc867322b50139c7a8415ce3915246fdf51629049ce50f25cbbe613f5323723c2ca84f6543f61dae7f12ba048a828bd80e68cd0999d430628f02b119ef5441ecf89b4f015379564856cda38a1bd088a6547c75988fa62abf10bb8a27cde87b1d78b78b62126202b886a6d112234809677f25ced96dae2f241fcf03deee6b13b897fff4ec2ca736fbdfdad072419570fa08ea0c726c43a6eae12cd9cd561f39f6ebba03cee49bf8b38cc8e8530c1625b503c2bee53d1d8d5e095118b04cc0217b7d9e2f2f668ce21cf4290a5a5631a3111c2c12171153c1906363182892e948ff3f029e4b449e42d03309ef597a13b9cc9627ce86e052727346e3e3402f3e5667e7513a8a3878aa16ee4007e8a023741ba551e919fb8058ce3460db375e8ac36ed1f2979e07e3c3ff9433c590a7bf421f58791574cd60f49e7cc5666ed1a14dbae791b39c10fb57400b5dcd2aaa4cd0a47df06c81de60870b60b37541d877c8b207c9f03ab41b147d376783a46825a27d065ca9a4661f7b2eddacee62716b978a8eb7fb68f7a35022778e9efd89a4cf39667ff3cc1c62565981ad060433b5b565f9f70888c6a9878d486521a01ed90ec9651195ccf24e3370bea12a429e7e0580684f596b690aacc86646c9ad1f1a76cdb931a19b61c4030241a58915677a93bc47ec4489b0518594153ce330e30fb1bf32f0a394cb1c41ba6b2d09b3ed212ed1d19df43a30f19c8dd4007611a16aef9661b16c589f58e613b299b92cc8e732711a44e8e2fba49da0cd4b0ebab6113bc4ffc757a995d117fd003d9ac85666c17403814fe6e9a2070155cd1db20f73c0b7c6af7b3368cf1c4bae7ace999781544769f705496153b600cb0c402e6000596944c2703c119309cf8dd38e122ed92f3a9b1bd93906e816d1a78aec8e224011d089f307d0d4efb21920aa363f1971091813591b709dc29d72b2accfa2041ce8ee388c7b01bd11976323a6634e8ae8606eeb92d5c911836163e72d560c
private def leftMask : ℕ := 0x2800e8c400804d10209a02b9020bb101ce64e165e90101be0022e0080064268f4c164049006d1163031882ac672d18a1a504b930483a0088400a43169341bae891303b865207e0220b70841dda345251419000230c39d1c9a2ce16a412d4904ebb6a0d4506d2e8a130034036c4a01118f98de08b2165162928464628182300ae55934b6a49c4441ab61132ddcc1a6275a227c1372e91aab81ca04c12700dc0de00d5620090c8c464e9210841c016513c00d565940492388405414e62440a020b4d05b0425c09280307041800e48c6027a88304abc108b00129858059432b01b80080a22e19203cd1a8034030318981c011cb008589451120d213004ad4240930b436cf00202359410683273c1a0c630c32e3690091024632d2068ce0640080a9da631a724259d10480628721b218432cc1224960fe448887a8a40998b09546a310cec5600381364c8043312348e1866c76a444a7a01043491c004a010064209ac8852048500a3491661a87275499ac612702f89c200913501e2fd421e88ca760391cab847027200984b960b611c01e5889731888930c010a4816106009528039e41ca4c2d4e408f0b018ec058118b24c180651d09f08578ecc0105491e2023113e003a6606a457c1af41651469714b448794592639129a24cab4e20450df1c2cb36112519dc43c0c404b14682a04c51842d0034861c2044c066d8130400f822f307a211c2c805000f01e00830a6b1a00c009a0ca744810102e60803da748e49c810054a80193e5223696514300e50a619f904d1c02ff031658005001482082a0508955415048ccdb9750a294dbc5c0e7a8d8dc40004460841242e5420698847040645296790013ac88355a1013d4220309cbc14c22044c204028331084549961d045db3c60ab40a669260a39441080b0e00308ed80e0071c8d085a4287e508e34213c9200d25150a60c036008ad59c884097e348ac872062b5b404892825302505a264858600c11040922751194ce826c21947016b0ec6e9b08880305098219880492b4c82089048e1a441322e81854684944914e0442380788114b108262430d0bcf0a430031940ecb0631a9130cc8f3474da988b8e850c13900820d4e5892052c34a84224108a781192440f000d1796019103f19498410a35c1a0e48ac40d10005a6b0c692b01610d454c906148188a62ea65611640c224d1d6667080528216819a039808129073001982203819442c2ac40911981026026606400b6dcd3e0500138b89ab1ddb023419ac2220a8743280e4c807599b58722440800c3b462e98000489a4c4000326018a496224a3a534d07228402023190287330641bb8ea00650d4901c9a044131a21e2ffc7a2300d50983d22822509a6d8842014040514e8cf003608d85263541a4102845c72c5149184e3025a730428319045063ba9fa0206421603032691a001a6016b91724e38e0a183900c98067320681edc2d5808489b29b163072c655a912700d4a465016fa421b390474b11b10863141f1179838ec58414005b90ea906105e30135560019122c9c359a86b24c09964e0040f2234ac09c20d6033480100c0a8710c08414438daf88308d882590618071410d4404a9000505516c049800c07479c6620c88845c8318a50a3c48c22139b04c88294c9800887196028224a909243531d00886585800500d354610851338104c6a4c03a209680d2d660860a30cc5009b9a030450101821658f8ea040e87c192008cad38720a625c2da38860a400508c22b51b0b9043163600132fd206c6351cac0c325c539c870802e0b06338c004a027408586ccc740c32d00455ac400bbc32d0965711200123a436126245099902b23b472f012884ce9130448449922b00810620f52252804e434f2c89ead693d016e3b90396305f44520b1011d504acdc16016320a86c21c609826c4447ba41aac70564032c29088043b37899ba8d85550c73c525906f613a3ed1902641186b1285a889bd3e5218c060320390ce505945016318a0d3130471515d21e0014395d9c21770587327b989bc8d80040944548944c1749a80908a7015c0a89c40a214209919e46cf80f0826082a3a122b25055163c24394002394f2b440eb1c829a714c970281920c92844f1b20a4721209382d4e3c5484b300c04660590b30f6445d09781914c40c511218010d40228340846c0d0ac24a4f85850551230b19948900c55b109a44984d029274104206e012098c0c4ba293412809f836c675e30321ce030b0b50d5f84601248ad58809e66340069c4b8001921a3d1f08bc12088242d80f06d5dbe00d8c6261e92579610a2a66497906396e21a11a4549086218220a102688742e38268c02c0514dbce8c0e6040a38bc530705484193ca00c046e295b0f018c224919018494ad33175210d4212700a188480c103270b000a04d2855168c4148638663eb4b228b1546b1dcda5442048380cd2a613796a50cb0e381540b10c638f817ea106c508c43d8352a4a865cf8510b115ca4c331132a53262ce2d4364948f4023b04f413f31a2174b9904a20028f81a04886c0b3f225cb0d6001658238a08661074020020b8d1400dc3208abc4032a0393992e4414918864802e06843a08990112030c88cae35483584b2560219b2004f4488100150ad45fab66c311ab006086716900e0060ec5221c011ac535608bb110fd41af496001d800883d0840100d18058a08efbe83c22829b85e0440c6814b09431dca2608619843c12cc38608e89e48ac09888a7235402540041c40a04929018c8a1826512e2b00ca03c2b76b1b65860020514340581a6818353dc7eded5210d53866831a050cc904489224c202224180cf3a4451038cac99ce323e4c0a72001808a1d2464b8701798150fb13404184c3040f8e08c0a210629f14ad724864c052804707c1c462b1bb048124cb71213081854c5a45a0543846001c10d395990d32803cb39514ec1781943042c252dd90c419050472837602124d04994e11cec9136050640922a046021b2888664e92e6650fb48c82520a204208028084845c20e4984ec5608214c847203418028a11ee9bf08471c4300112ac8674b23fa984b74028b3b0908928ed0474fa41fd8461a8930c094144c311085ad04e841a011d427a01034288e3220651e132410a0b2812244ab64305091601c08c31f00b90301c300c3c2102900f44c5927083a0c902322900348d21001a825c25b0e0f23003920360a5278890c1080e62179801e9a42887307691f51ce00608100e03cc08802a008142850aa81871408523211b98d9b501610134cd00650717aac8954dd104b1803202c083443401446c2110198098035f2020a5c3c300b3609909043243062a8a27a202e42a82b08c0c0a37327027b5011c6823180c32641700049850c610246192c5805b3c001b38a006c018138288380c1bb0080f0cd185a62110c46a1148622524a30b11066208189060006119064415582a479c495989b93830c1b7204310e090166e28c1048900fd8b211539258808bc0de81c41c602090217d01e43f2a2579a0c99ab7437065192265db9202d00ce20620215f982d04c533a1bb0c6a5e84281329a00bb90003307ad8510ed0b04a980653cf37e40164d9b6625910425567080325047417eec4b3088867200d8619602c0a06701b566eeb44139d220c12d82a941f418a052264988c6980ce212513f1ad93402988040780420272cc1410d4d3061cae45c0b60ce060218846c8568e9a1a1421265f1392e81354432d14a48a7055338182fc0c0942917034868121b53c469814e66363b8150425c128d508680913f41430258c17b5918388501d001669c055044002442198984716109e48578feb0610242e92541122dd69060946082093244c2cd76213c24116561b26118c1c4c45500d1813051b465fa7a7a2b7221900fe4d00c608038703b080f268e1986c4b7d933580260d4bc8f91420e801c73aeca1505696715ab18986156e10324253f0219a2292106c43040618d78a9ccc543d1a24e0067812e4f028f002226512534481b0d0c1270088600972644e484e0a220b310f808cb9df2232c8807082e647011036e10419d104a5065221a099d86af5913a4879055818006a869c4e300e9f1d838228511816cc8c06898424b09b068b3864b151c260266479bc9c6a444d159486d744157709118a8ab22b3c1803d125d917184500e01a634c081d5ae6e06c91300e8e7d87089188c98717a006178cc60381720d008718a600346b16e94241138fb0802240c0e9f942146302718a24d0083cae12a28c14c01d88081006809a1ccac8218aa926c818c150632524b05f6b542004559ce9ba0f1b0591345aa8a250f03850ba35c14220a8aae31e77203904cd521631c341431448a674c5a000381923495b49a35a30c010840820462f056c810bc9018acac45e06a2b0dbf0ce01ab54929640e24062b782a0c0560c116c9020b4488e6811386c8f2981952305000a980e80b2446dcc18611e0dd0a0f0a3875025e40c172c0052142112770a1bb106701b738314c6557cf80d008932c4b3e914eb8440f07e01809a405cb0111a2dbe65cb27030467200664000088d9ae7006ea7c9801a203000cdb0521810431f422c4d834a91928b2452ee9dd14c114e108e439482992a08e938e0023c2038630c45fa562db8e81da421826366210cd46844c91e42ea64e84288554c0cc1d602196048c82b809a9613020e069532ca724223f940d2889821d5211302022c104210d01f94e008967cd1c0b0a0acc13240df2c6a301e010822017a0888a0e4f66b101d2010cd4844d1da8dc350a0493d22e32e683335943c44263740fb509882875418264cae73970871a8877c356401c2844446c462385584644455926c1fc44c142084a0a06901250ba10b3c2441710565d3c1f90b12b21cc08463e774184ea084f5adacf88e442354900572c730249d70c021e20250938bb882c04d998505870217279898c06453300c90a8480a00c42a145822019514406d0268176243634e14202f22f15544180e2078aa0924186ab175dc00f45678b998ee1a4043203186a24c3a3cbc09c4c4c222090c208e10724197ac441601590a3082304513c03080234c20220212460ece08444349b92d783610909202211322b00569c3602c191c497cc993139d412107931001eb084800201490058d221e781380a12440e962a9d80105c27715d00c84d436e06aabe206000f018854b0403828198c61428076921069946006419bc8184d0135298093c6832e41df815412e283928c0c1244535217e1946636324bb06cc437f6399189e467b05224018814e06c039c52a0500074c5c444989c22f731985d2083329cd2d602f0039c83cc8047a005104359164864624d4940489bb05b804a83ed823a518851c2443024688a22010690c9113850b0140835086a14466032abca22425023182d31008048320718c364118800095a4c160121113555e24169da6c883150e009e59a324839720c99026002959b2cf8251062c9325a107f16501001c70a0e580bcd7a4456fe95184afcc7ccf001001c0165a3904204d3824133003a61718f2002dec4ce060084b9810980a1906a38005d409220978840b87044a5b3045807492221828c30e130242ac5062d73cd008c68022c85d38ca51928003209c1414e6706caa13878a67a161686cca8cc1026a92b00601a3249a6288e208618358e3a432450138c812022980419112564028051350a8b4e22882041cc2e242042b48fca483c168584e8e3008326106584641e43201036ca20c54949de6130b26a94ec9070f67602865893c8b381a5000f8ee476b8849e0040058102299032480e2248194958032d090628a908390360618828022ae4803a27511958e797540220ce1255039ec0e099b00506a430325853c4c6ca261b08c041038697002516046813149c5b49cf033091e1df06e0640bfc50802c25d1097540677c43000a6834600f2193e87c030690214584a0a440e018812015031611104c4918602210c32e0310e134ba1cd63163649136cc33931891262c628203203b20cc7448d0439832347fc7209100f00d4455103810022633720c982942fb3310c418444ab349b63c22688215c06531a84c813829b2a9c6316b04995180ca066b10999c1d879e23d400c50c36fe59008000407dfb9609ee7d4032da4cc48e8d2061b8b2104833151279cb2dd602c2401ff38eb1003db15c744aeefc109c0ccd4a85a98cd9d6e42127929a85c09cf419c4c46623a7319070013441e01c20ae22a1745335e3dc9e87508685696eb14710f31fabd902310a16612a2c6d6581e1d419649c918d4b3a42f729a018dc271a20e9182540e28619a30e606e19abb5d4f899e50473b3194d5a237c69684c41400d1c164098601f2b8309842d822645202353aa23d9110188a583209632a1f284d1100091bce62ab2081d89c862612c12080800813a704913daba1244159c724ef50c8556040826b96bc64c30c204af3e9114036467818ea11c41800cb8400c661c82dd888f704182144fb200b8c26608233a587e84e41689c910bc2b78a109c841d14efa8878842a21024b4009964c0005ae4448ade73191b8430bc287122012b20631989fc0ac0b0214b92f084b32ca210804dc077703336b030649833a70ffc28a22ba19000663442449396bf50a43a0108c243c13e40a09b164c2228010418dd8602e097785af4c656640ba55619220c0b108d827c239a266091d12b434a1801cd02564093406522403009105b204d9c088deb88491129817224068c43012148a4264ad18f6496e8598420da2d6445506108601a9b8e1199d135423063b666911d0cdc042a1a80d0ab230599532680684360df88c8e6017280e52b242a0691536048260f230608e94240f632a4c6882e32e7dbd1cd20860e69906cc044c3833cb41cc4c8331210a45c40c60da380ac16c8d2034e4f6b468930194249f4f87c250124d2cad5448b1d59a66c408132852c71420810b8fe93390c0d564dd056d8a307e8d0cc3ca15099311b202334192c68a0d2d194202344bc0af70e40c970686a13c10acb058b401334484bac110e6e0082019036c19b6813b9126a7f6ac86d005365bd3da4e248605664c488320712b0cc006458401889c863471ac00427005fa7009dcad20e12651f104ea1504c6a02c09226c4a30000b045602160b2104e329c3c601cc4e24d274d9001520880aa83580a0974117b0d81e4140f3609c60d068c02463bcdc4b702538c28a01a000230012e10f418d70a089d01c37204d100be50281c47180da26583c80bc00e059274c3b00dc5016d232110811c80c221d0df2256a0608389e4a819271992c96640d591c844b6231d305218d540af02469204804a608160e43ce58cb106fe39ac66eb06510625c4462e003e0c8c45627000381ff0f513c40b0b83053015085f9e0154e93885658c566f2102d0290852d62c28c62c0732513808ced8542132d9085b4c3312b9a81036ce6851b180460acc5954300802901c5aed01a0cad2875bb12dc2a03237e10dc8164a5c51b809a60c0643592bbc3e0640833112b64899d1805840040137d1108c4ba23e3906a88e2661a984100cbaf582609481742a9675191ab429612809510084a6641e1091cf8ac023411c3950408024819609c02826f62c4c8c22012e0c601484c9050912185e6a90e180401c8020b1e88ad2856b6436430005d9781549d004800450a1487988824a332852255091a104da1c0a1e10288529089e6062042290d884110270143c8cd2220994b00908401960b320622460a43099ce800f4afd3403486c803da10a239601020120965146b2259b22c10196931012d208769006259a864712018c9e80905b062c7b86849a60411a98005ae4e1cb0ca81002a156201520c4a6ca36012c5042083f82bd4838c5406091b10400110770179cb40200a422445c22e20281857886cc6344bb8aa1e32e1637a3c8a06e449a8c30d998e9066593049c04b4051980b426d9cc03204f8ce1001420f84cc701134e8e0af9e24c9887b14aa8c1174019a02108b05192b40c536158911009d1156136b448b9825c6248882ccc1b8cf00412dd33d6e212691d4845601009a0824224504a1a00db0024014584de12a0439059a048d418150ae20502a82a3153150afbe83630c6a88050f3801220820cc35800a8551272667a9408a026e96b8c190242d081029318c6302202a1ab181826c2815c72bbe45426ca8c579c6846c11980f1c451c738f40059ba216130044006644d3a24dc927883da62b62414c52b68704ea2e0c6758428904638044ae349e025488006c18021b0121326498424724f3a0a9006282c94510b58440f2119400611423018f298ab626f090c909c46ccb2058027c1fd038e1945c806603291608d8865270182bc8b04c06d0580be40d211710155c8c25c480524540771a22223445e66507b4aa04d32a01012b188c80c425f61b41d050a44aa32301a20d1600380258c7002333099b2cea362007b0d88c02a7b0b60c8a061525388aa50049470c817b214c402ca215491fd4561960ccd2c600b5f209de4c8124399f1c025d8244900082320e68e43499046ed680ba494c20812206338690804ad10168234869b210703c8690f65f8d24084b73d2d81480820cc7e1115e0c8650b200c80c8410646d2f1dd90a017833ae12021ebd0270958c8bc2f248b0a0dce40c10830ca82d646f09a889220a3b3014314062062ad0902047a0e100534684749e360aae61466516250a905982d05521704d3404092322c01c1482342d8020a66cee18892c08428986081081007983747b277607bce41b022d884871a33801fa11703d858c1920fc400c1f2c25c18cc01924d10996ac0316c87500a38310e0a82a906266b00c00c40c18074669e43a0212c54ebc869072f90094200e702904011cea4d5c33f03a07e4b3215492106106c1a1127c8a68213ac2a197220727c1949314693c43431a9033c21629ad68e40529dc014a420c20099438402c9084aa99dc86260c49e429bc48e03205081386160292190a418d77270598090064012157886774ffb72c91060c103906800487c6d6334bb049d816825409ea72070983013184dc40410921495020bc40019280660e6f2509880981c3305abd25cc0e430408995682689340c5a1816580d102871828d51032c32cc6af7a4340834cc1c46654b9a20c29417a0358d616049128c16c0191342cc6801c49832d210f098031c2a9eb9242025a16807a1288b493041b11dc9f39a2e24659cac31962084a48223344e51a3c5504949261d042c2ce1043684b506d1021451644c02a2e37a6808ac4a4cc08609508f01a3686405916310438828c40748903725d98be813004badc046114050300d88866a0809294001602630a911608811402a21002a0151031895df7201130bc8db40c01634304923bab0c0c00b99927c0843091d1246d0d81d0d644ec8a90b03112e23c4114487c0020520371c0b834a02088b4a904aa3247b5045e174a81030101c0642330060e2cf406d2012a4020021e81727160204922004298008e00014157da514804801cc280560e896216180a812002474d2568ba493c60eac422485a3c1ca2ae22d08e2c1fd01a735820a1d476685a0c08e9ae068710e08462c3d0c2fb54867cbc2411367cc70c9ce0ad9f1a4465b85119b218a1139b1200909243c112d060114052b0604f8a8de33649bd71043c22d1b32511a64c710a381b386f92604110418cd12c3a4449c1bca7462f4151a008b20e7ee82c1c550094982cc1d6280926a236db3470c385087ea61549ad1d4bb044202560b828d0914a5cc99abc071a468a7013081380c88edca911115141d020030c98d08202125ba0aba40dc16318d07859d0245b3902d004aed82202330c00201e61264b390a8298021c15f44203468482220394a3629845885a6e76781cc126032a018a800208226130038620276880c011d40023822301e26384a4001cab2ab500084ac5a49c34f090003814c299e2580943440266152413090501c7b1a38ae98c3801bcc016a102340942f014104418a06c469ad881120085420730038438ac010a0aa084589704b2503c1114828b389008414459684035d560e080c70d058820805243425d9440f7483084b0ea492319668791a890639000884c3a1a10c498421f0508d4bc48470c212984c78d22a62c6000810e22204c32c8a0cc822015039523402623278ad66094290e2808445614a51632d2c784241104c39e8cab19118c350933ef5cb0640dea69d910cc5a2e6712b80d90e38810c83988a86178e0451848a76810388c942c4c53f6e9adc754a2a2208859631801dde11a79e31059e82cb1266b926885817c1e3239992008a44411567489a864c03244001481221a04b0aa1c0ca2c022d095c3ae0754c009cc406a68e1422ee44904fd3247852a068c03384c4561f26822a60a0ae96047018c228d3e9a1ba5d034c7865898d674ab272851051062083082660fa6456179af805a66423080bb18274565a3b105c048900e8364554116c6638e1b80f564060d2266c2151219090c1a00c40c8a7a8a2842106011ccccca12a403a41a201d514010c08009047367822506c838008e06aba450a4e3706d3685d1c30281e46242344d1469061502181200980704608400210c6914408f328c4e202409945de961084184098e14450a21bf005101d762c98249a212011310c484041147de507324554740f048bf5e301c9100c824502904142986280211b76246c2027689004fa0a09cc1876a124641453f91c840591184904e98178a205f02c0286d62fa95cc240e0b252d0b863dd756039f38d8a8c3f708b038c33820000157904c04a0ca00b782a1869090b0b8b4f99416c20c225293211041c804823c9b601147200711619c000480b186bde59434309cc181a8550d1e51380597c607b44211da4ddb60e484c1a293f12001202c81c4030926b0040cad62b239dbc8e17215c14de22644823411832d531c839d16440a8701eda61d846074ac01cca4c2153882211be9335aed6157360c61010ae8a96d45381fa58102cc830c8404409c105089e28c124224a1a028805cc10a138198ce7a204f8984f4162a8889094487553d0020881905e10288000f85396971ba488824e64a9d40d08525537419129264b261061000c9ab2019c518ce2ce182b1228018424eb04f835824a0160188a9409c32dc37cd740408e20cd8c058a16858235de2ba40b314181a664caa26a0910807a236b06beac02a38e802815422650b8a200a30409906c958508d3b201930158433242342f5a00e030a70c90148614b882109f864243bb950cc97241165884020a5e0b228bb788581164294024446ad72431c48867053442008680e0c68097829a2041e40013188c14732ba491c484a08a10177f444227201964885e40f320003c30c82b60050aec1c00f37986943123235312744732d0543930008c798331a10398aa34768034ce0e44bf7be41c4286092321d90ef18426003a00cc4b049091aea9b38a233c63f20cc4017399025ea5e22d1135299270608d61a0cca40400be40831063b088361160b6e84424e5883c4c58410c003e08d858d40001daa3d011423039776d13447a4d1d44007039fa1a565462092a4bc84408a300d0e4804418f0ab1108d90acc116a88c014847a71098864802754405902d90345a3102088256c1922d930ca1d1180c2c459d10184ba32c4326661240a9f2501914f0f10b9c0130908a434da93041046008a88b1c078039a2a481c03f953ac122104b0d31d86d5e709906e16e48175ca48f804ca2c31c205401e395122619a45ea08362cc5444863924dcc84424440c93a66090126410034a39480c663aa0c842d662199441060943e57c21aac34550a970eb106a91b19326b29c022405a49ca2543883100f3823c12033a1034ccae3090899c925e43181b8224823c7829102200e392020a40e65a03f469454bcd4ce2f0402cd12781bb5a982a78c3060083440020e6043b2038a80d94303563d347630d81223ae04143a83202bce2c011b5042f8a7397d249098177324b396446635e07660a0084740d08adf0b1c244c3220344144bea228b3085a1f488009a18b07c13a0d30116234603a21003c866c8044430850468222d140d64c409200b6405522414a2b05ddb0c090a141a18dac007e0890080a0d04590e454b23f032aa050986472668a731636f230b91158c4fe631a18a0458171002149c11e4295644b29d786154702a19c14a49d6e20a69820127b4025102c1ab35a4166b6a49a21f670a18847c12a8808d11442262221a0f43b062e90f439c2e618a200c91b2dce2b418440455802321448902120f09061b405f1c32438096fc164ba0b80872a2637c1ea5698009612abcba03486c2701f402d4c28630a51dc00405ec6e2b0425ec1629886230149228094271171c014400569280ca048143a40a903e008700c02434e71800988bdcb5a26890c04242944faa0000bca26811248c2ee15112392a02ef3a31cb004849133019d2186942129582459a258c4ae92c15469c03d31ac114c3f3232362984420c1438c02246e61d0000314ac5430f6a8268106809eb11a79886c2255e50a702e1152d2a0cb0a85b4410c00921cc04045929110e22252b147c430a739503442d67003128e4e01cf11ab1b728448d770637ca4724305078094690008376541e3644692305838cb303007011a09122e24e012b1d400d0b6604d74ed47c20ccba80808e06900300880500862822cc32764a428ccb0d51061569ca8b8518e90c434099ef2633295a245060517742984882610b19808a1404b44232892aeef71241420c5440b28d8a28043349114021880109827403106421698c0823accb8403370b5a9884c4624291a1864a0a31d80e1844207130b4c092028160423c1b9c060421c314c30e321330580f7a8812449841d664c70f1c7c4460a36d8ef36fcc6305b310a8cd42e012682cf4fb40303c3aa57401800146880db83640100195b95d880b4868022cc752e23630c4aaf9ddf04106904d217ea198d7a0d0174111158923406b30048455749d093b28132484239132c583263253a551618a608e148c8ce24d004f17dc129701e2a790d74e2283787d99154491c201b64801c274518340613983bf2d1c9813ec93a0b99105c09214d31c289cd53b1827c1d83e643e09a1d96055524028c9c4109a0210b91d1e2326c1205ae027e2f619096b28f09a70b702a12a340410e50510cc92968447986884301d1c208c822488a02598e74014a5001b847c86942f1920ecc5a344a2486ca3a90099c1c80e20aa132c4201c7060812a160e0100482611a8a0364f19e25060882aa2ac40ae31600d5304cd040406133868d76582018e4881a803120dc608c28a7e63802404b42541307b1a414c9c7661954852b08714308c883e84a6863c80462052230f3a4c1f30450830cc014820412ed10bc9a6584281f90460e02438320cc82485be34cfb6e22a3a02b097e48022025c35081012a00611cc9560f423b09001533214900c83f5f38019d0ccb12406e15e088426ab2680820c25d03359b908a8256336a318648278466821960c4462530e7a9fc0c934c04100a601cd2506a51886fc935849c60c406268862859c6a524f80280e8f3131b39bdd1440e03608701460c311d093419c58ef025584e2a64c03f010c5145483686b90c08a84020012614048f0a87ed09c82141070999e080923270a729888f52baa4d9090264952158926094212e08800c8225aca150908662e1b20088b42d5861290142492b4051027a44f2a407c5184f9a64682642a4c64ae2534099a3902b5e7813943202207d32028880a410465ab30d12700474928d80644aeb59940f68ee16eb37b10a4068460e82d4865c4353030df898423302b28242346d6111018ae4f51f28403f8c48510b985d3851a365498a0181099cb07344abd665081694ae068833669a1390486306938449831e819ab07ac60013740ab89b44e946156f50b1ddf0f2d1845880260afff8c982049126079a83844cb008c314cf3c03658b0f812055a04905b8bb4e3541453618cfa8b94a35129414412242ad03044c50f090faf010a169aa3cac0280d4658211c22c031429b818902810819344c843460cf420090a5523b8a8a83a638174109ccd71cc2e8270210004e40f051007028dc0a49280329204241500cf086c87806748d823d1128e31ac0dd890608b6ddc1982b2002799906462100e0292458502cb848e90684321739888fc15e03431a99509648591085690fb0aa060bca306f7456c243ee4412693188c82ad66c09e806496605711f00ad4ae2b251d70a60cd02e0e06604880a3cc9b8ea806e08101284d805147b2698cc2468a73795204ea88261516c5242804121714910801a33aff3179220c685520c40ec60502021d93e6048609848ce689200098a18c20601f947851c4b300ca48905c70fac75992d410c2dbe40c044ab965322023509439052480ce456205169738208c3c140e37903a4da0808cb18468419040d114e110c37204ba100209a21f6d05d064c3a60019ca01e222d90705aa2235232cc21c60ee33249d84987d872681e0b06108630033a9e00561210894822a2423338b0044104136b6200923e400034999808ce12199f2964022411e3908d10542a50022d324e80ea28c1c5d0f48e210812082467090181950772a1c05929e2acdb108f42e690eb0636a01f51d7126a0aa185e8107221002bc856a4235201449240a194d604f85062b2a750041cb152aea308dd8e324f79728092ca09811547a4037322c106d161f510405209492928b283500d00f430609484995c1ce409a41d48e4c143b8e526646a34094d5300d0d629cf187e85a0dc052669900423f1a30372612176a9c0b2a816404034401c728c8d47a6838659ba80d35a5700791428205112e00659244ef9ead8c010881848783501858520172c528200e3445cae2417fc3daab39448b00dc62562219719c825027c07085d46241a92f340e87ada05697800d16da3d1b3455505e4d222c9c3084617231098ca59224500006cc7444792f9ca59a4db523ec280942952101b24d94f82c012507c1969306700635405800a08ac5da259136a640d13f4aa7a241041a6f0b26043852e42a90cc20000420621820188c8c345116585154449b208510458611e5418310416458000068e9084210209c51240e4218b12603462fa308ac0888601b43819025440d5564838a7040020810605ea08d55ab7957340c7e4461f60a042c939caa0c990cb47f08209f82a32820a101dd60802991d050e01867a198c8b05d4c11e90869c0c500159986da8aa0731b32c72b230c1105700432d8025b800c6ae82aecd205fb28e811ab8090c46620500608222e20e812520555641640c23d9a00810d911f99053bc34239400878f564901e7d1674085916b1164e49961800e6448063591b66840d234f7b228086250100ba828a0420205acca6c010861d1318b12f197134b1ca55e807cc8851449c4ac1bd362703cc111ca9442266da6a9ba050081f3141b4a6c3026442887020236020a05d43a069820648120109890717f8ec0867000ba3a8ad30e6866c067dd3cf62241b2a21602923929240be52912b0b4c8f8f100322780309ee5a0bda004891418d609f916c64c01a30524c210a36c91a3fc82152021300092242a3219b4a5086a00099108f80f481d115119446803818900cc28c23ec09248c2646608b540797680039028a10c7a273199b5290225043d9805dbc2606ba215c326861901a08e2408321c8180a7851469736c45caec463e4c0082603aaa1390982306508db0240c0171739d436d146a0336d004782e492a0af1ea102420f1b300682604a6b425cb26e731600aa5c5198008b7470004763400f11492ca397a14b8ddd4ca1842b50f4410420b2da6515656127c2e801446cff0c120462d54864a03c848b64bb141600e358938201341581d019037042cf752f0900ed13a44482b459b6485ea41a84064c226d2089c6c19672c418a00b5c8d0c218788141cf14ea94130c7621925102240a3ae98375c3d9c248d800aaef3e90223c710a08fa8286b47224d25c62156610889bce3f4a897189424397d99989000dc1bcd0c300c26682693625c9f1409602acebca00971521bbb85b1a60807dc68ac8050905b49202528601d618a502518748028e756f91d3a829a34c0e7361099e42604c1632162e6430159000dc0c4001312089862014504a4073638013cf51e3dd4a84146e359e8414528c100a26b82925eb338458742819821f509c494338a19dbf991092b85090e1b470db2ca6ba267019399ca0e48900538b453187327984d4c554a209d206d9ca802f930c3aa478062216021788552439009c844e094d30498a44d2bc170e2986404c01a9a02a0632580d306980e6e6731a485b4403b65415025094324c1554de008006a2308880460b4a890202d550a1159a40042130a910eccc28d2a604149c5daa5a8838d640c3e33bab296c88e46c102fc69a47d1261d9043006291dc4b80d491f30211e5f1c00c394115541eac4b2c5d380680774d2e7a06c9b4e197008d1924cc2b711c264855e2249918cca90a630004a493c5c830a1488d4e281330800ee185295818cc683bcd8de18808289fe1b70380812200c1fb610078425a642a8a0b1240c35955078f080b65408e4881804c09144a9966c13202064246215ee0d82238ef02780b40408874121e1204f00416c618c300001267c49a414ca5c550552fd8c130cb6b124a44bef825002c86367638c11e0b4a46c59d3c481820c9226809cc2af182508da2c78175a102f200705688510e8e86ca7098321d588c1b5036520041a62ab106b1506a40a1278b5e0290044210b7000904d32b644866308734361886c80c57190a66a0d64944c913aca06c0030013242659f698c8a76814d6c8e3920dd0ce255668a4536071398832fe74e55120013cee061460a1430b302c113408e9069a9b0263a1400c80b38463f509b214100019e01070854629104581c72921984cf38cc8800f2828246e40c01c000851d11611003d82210c18250fbd4441321a0dc54841e4751280192ea80b181c0f824411b17c8f88140a0a65104ae84a23ca106c0001aa0bc454c01044ef248705c7ccb91953a40bc6e029406409b86d601cd19c594a0002325389d40a20705061588066386f11d08374491619201af10b2241b80f378508a03a4e5802fb006618ac32ee4847984098c0665ae5b112abc02136129b311c4c82065801ac7ea5bb18929dca24893697d8ad36080000f005a36082d8828a9268b14421a453820ad030a920364a18b1dd00c0090e805a940d988658c414b8ca41884a2106f10a2ada44021c50401838803296dd627a5046909aa8490925238092262112aa414c0409907502192c49f200e2727c8f044225300865c362591d210c246f7312e3038bce51775901c8f20e7375b113940487721ea49e40be0200f94a96431160930c4d0c6a19d083a856b663b602702201581146114c0212463082aca0b2d00b840cda06a080f7c811604e8856c105068825511c20c13767d8326648c540c2032481b8893286c92b4289890c30380c98395a81b7013a618c78e1ad954609925eb354acdc90441466e3801338d3a7a03795d0c1002a04029c20212183b3818200f7669ba019d28ce5c3818ca446003e48f8c30c930e4c9118980a202d21341b22ed9b2c30450766012e8584fe04400469714e804688e9b0206090c21666c954fb08bb2a0b9030808650853a29983cf991c1b04326282320c1b69b04282590042a10315d31070d0304a9e420a200a0c600c14e65ae84a07c821ccfc0608244aaa128c4104d094e0911502559bc65e017c408a43854407813523d528ee15660297148804492b122481c040d84c8102061d116c98f398b7294b905c50d864c316532b00140b6321101f7d811784dc27cc02653d20825dd554428358c09ee0e00865db05c260d13211464106f2a20ca1432b549e26cc1044d0a51209128b98188912451d88548673051359da03c90c89d1d9320206045006c2820a225c5090212d31c72601a81545082382d06419e32c4503894090f2c13208cc060c9912015353c3b50d78c9014422685a90868a835a206cd42e6eaa4baa488a82187050a98964303409b6b0644240c710204de20420ba28034070c3108c910488df3200a34218e2843d0ab8e0b0457444a3004e1012252c330db00051ed90c90e50e013698be0a65100803a841d0f12289c22ed184a7c9026dc904c422408d437bd9853431004d076d46179828d00c9c3a10fe4293e73ef08b06dc0226361a844602e63e611f01d084c100d36a54449c884cd0e4d442f0658520c71065730b83146014032159ca5fc318318c190bcc44a6a0379c282425f900f119005571740432d023f619000a5ad32690060a11481bca42d733c0562cf5700564e92f041309188d92f2806e8820db38d535d93083f8a2200c72813a056a01b339218aa9458d87239d8648db20880e825c20230af08687e832c981415b3706640960b11248f1eec2959ce90561098295c25805d9e81d387bf1823252e0f4d56a621191cd6518ca1b4c318b205266371e91668b6a34c64860c0a22197fd000c410e3d2088a32440201a101e256b3141940996b8a486860d18674c3ac2ea9e74e192a1980d0f1c87325b210d5148798b73a94b03c20133f1271400a20cb4240025106152108da9c14432e30c480e4120330446063274e41320844cea0980382234b49a39940ac006b6e00066e9807944b18260a3245d1a4c66cb19ca0305189f8506206053220ce25c6298714acce20ac501991684442221c1a890249f364308078206f3864dc39a0ea43258a8ce00848228154c4852259699e00f528083209151cada402e4072099520a392216cb4e28128b20985002241b3272179ecd05b6b300f40c21b4689082210c325091a6127583e39624d393bf8032838e28e4826021dd8f24e116013840a0a64005824033503551d149019414933f7914aa432468000824ce82a00081c1db342010e390004c048214294059ae83339469ca4662135145fdc0c67b602bc25a408874470bac1817ab1c213ca1924a8b10498c8a5736af4d71a19944cb548a94d7e11936708329aa260130d3866823659084383f0004e0041718a3925157901b30f0006811ca328c80ca86118081b34ec36b41cc0c9154ab703984821c15d00700120881915081eab0e510a4481b0f924b43206249d227522520c73ce01d3bb82020887d80d59e1458bd0700316ada844485353a510f466906f48483e825c20881040df006d5f8690972d28fa75b380190e51902c4294a02c16e0472040f4e12e2b1221c6021c8812858432c033f51031222500720c89a0499146c150ce0004ce13c21561c50126842054d08e562091e118046042050995596cdc19b318a8a13a2300b158418612c81a22405a70b8b30c988248f0e430d67d46d874615258d3c12014b30f920e449340c1012009d241899ec868072a0888d8c82c02838848950468604f91847c941209bc84f0060b5591100472e83a8aac1100311247201044aea2008040e5988542a53100410ece16448018e256800401238c105f1b6101059e20d0108d0091c02d222d6bade0a9080419042e4eec2029300b4004114a0931044257a041f97004047635a11194840196a0b78900c1512ca81a48468c001a1bec6b06e320111145446e771a912c4f0ca20e03918ca6787d20a288984fdcb09d904a6041264111aed1806138822f292a0c9dc7a0c60e42e13709a04e0e0900a4d62c80e421d10c00898ae8107401caa90692969b3474ce2cc397641c9e529033a3741206293a2d9a4ca08b4126443078a2c6a4e203a4c641ca2453b9cdc15ce79e2e556807042ea1f3f50261106417db487e000d0d1369513f248c62a9b830e31662dda9060ca7ad0024d8aa30b192284988068da0c20302001d421b00e0c4c30b4010d549a9042da20b5d462c1a010810124c70520b3214683402533ab8c60b8c0a6099d14a4d3302909a73a097709000d080c8e3506158140d402700a80e20b71a11295ce5a020065543d8512aa54c5a18880180608838c188602221b30e618c01b7914018994401083801c21d61342106d4b22c408314082a088e144190c4869832d07a00828e924d40452840e872c0bd2002249b0ccf230ac499a85811209b9572159932018066102a2e08020f921611d64614a9338772c7c60410822091d9af8994a2914210c241760c215992f4107008953a0ead04749254588630088048ef666797871c429058af30f9c9608d932318184097c317d0014dc8a076416302d9460d271c22c05c4a290c5120c84040213528804006a1e339cb8a106630d51536e62444f3083c1091645560888816468314031da484682703222d416859c700e11414462041d8bbd1407ee828025b0072247559059068406411686d220aa004012a0a6053c3b30a1d212271239862dc08a316d8b15c81ec01e4ba41086b4c20137907c2e0d3308a9a548689b898014c61023045180840d0807053801142c004111890114546120239488a6707238789044a67093508044a0e22889d404942c526b04e830f31eb6ea902fa45046019724694292c119fe05a0e54481087090209220f0897f10ed02b8a21d8a73244000208106a908705f9a0302074222aa8c40d8325790e5880440fa096cc5c22818503f806da8286d73306310a0841b8848494c4366399b0ac9f0276010c39c48c5af2904b996c88920362a38e61367402941083a4a591965c50e11b64254d84488258d932318952c7027b1d802454da7320c74a05013005181fc12d2e11d2ed676803c403e09020c43840c012101eb2501201ac8e04d21b24dbe6490122c94cdc0c80249c8901a4a8032010814c8120b80344cb0a4400954a721202b92602b00480d00c739245e419e34301c2588e493004b14a9cb28c509280749294022a83280a0eef761cb093864402e11122c904a1c9874990a41520a16985980258b471700a94001268b4a4c62780e802898122421eab17a4ec79c214418900a1b9bb0d50960864ec3340d807284c3c04fb24f81124f404c388a63700b319d5a7088027c5a3259918e1410247a99219b50c50c8c4603663dc99b60e96ee281245ec060d0100408884e3b5a8801e61a800d5b980411a0bba25084592693a149029116e217608c8108d3a196d07ae541005048190506654a620b10405968bf26d83468cf625e1cb894005f09435027a0436370c14b7506587c8288966f866242a098a760c0b20c1905425af2ae88a25c459e68121aa5502c75120194f6c4848300314c018006e4806ad001640e100808a4c5cf221ab21480182cc0cde49492532113154380a486069d94024409e40c60d600ba6480542c95ee4f24d8481884592240a86b00f3b4600fa0c5d0a0421b8800280c180275258c40aaa4e4d44d05827022d014802424e605a01cd86bc000d5a06e967027382254805614233e04094c983480d9007625a2790aa07286951484580e78ac467d0bc18754013670834ad20ca09d116098451e45f60868fe79d60e05f600475c208334e60826031213848d00c68342f0515e449200002802231c28818e0994448425110834d473f034129898060cd09c048883e428a103510130d6640c144a9108ed40130c19a2847010224b061053c23708da08122880114c11a61680018cee94674c93875c0037b07214c66d2ce0b80fa91ca86418f18814940c41140c1846444221191e04d8083382a32da8e20c31e4aa0900c1d11a881084ac709d00003856226002080c800748d705fc0a442d4617415c48806c4271734278438611c98968806a2001d0a40848582184b8893e01170309b89c827302940119c2a8415ca1111042f1f51609040ce40f218a3a213b4223703c28a8436443e41dac6f123a048a828bc806604d0899c410208b0291094e5441ecd0934701533956485688a38a1bd088a6447c75988d862aa7102b8a274de87b1d38a783620262029884a6d012234009062e24ced96d862d240bcb01dea64b103897bbf4ec0c0722d91fdad072419470fa086204626c4326aa612cd104441519b66bb2020e248bf8b38cc888430c1625b503403c653c15885c095018804c40016b750e2b292488e218f4080a5a56310111002c1215104000802362182012e948ce17021e4a449c42c03309ef083a11198496254e06c05232610643c3400d2e4267e750328a30782a12e60007c8a023701ba151e918e98048cc30601b314e8ac36ed192149407e343db8433859023af0213186915548960a4967cc5664ad1210d3aa711239800f357400a558d2aaa4cd0a475306c81d640870900936100d867c8a007c9d03a140b144d176783a46025006d0618a9a4240f6304c9a4ee60702994888ab3da48f7a34022770a16dc89a4c439647570040c6016598188040403353525b9b508084689038d486501a01ad90cc0611191cce20e1170962102429e1605806848516a690a28c86644492d171a7644b831a11b41c4000241a50804646283b847ec4489b01101941514e330c30fb1b722e0a394c30c019a6b050991ed012ed19109440230a11c0dd0007610a168ef9661b16c588d50e602b219a12848e312611a44c8e2f3a498a0cd430c8a96113b0095c551a895d1177d003d8a485626c12401804fe6a8a0070154cd15b20e63c086822c7b1168c314438638c4999601104329e7040961423600c30c4028200051690482303c119109ce8dc186120e590d3a131bd92804e81291a602cc002240115009c307d0d4ee301920aa363c1971091813491b709dc2156230a8c7a2041c68ce388c73013d118761232263468ae8402ee992d58910036103e70d560c
private def rightMask : ℕ := 0x3089828604008020048d01e000a8200404600000001902812002880300512200841433280804000c00000010660841003c300009023000100003080012420021010885800004100600060831001902000020018180002062f08400802400081100008c00044002002083090002000020209743008400040080080010a08210c0206080000000200034080049140498120d01800a0222080080110004a000c8040100004380744201c220a0402800000010100900e102001c102520200a088302020080c2020300120000000c01446000240cc42802100008004709808080800060d4020a300048008000020085000294100300080040000044400102a1820480940000008cca040002c1382000108008080110402a20800018800401300200440011206000808504200199a0049860040000400248411001a84084010005200401214020080000c020130049080004022009142809401020024110080000011000c02982008822098000600030c000c0002040880024000200040000c8004104000805e4000040000444140248080a441080081001208020181c08a8062018330008220a00c4280b04200080c1002403606140404400421a204000c30020104000085104680412004641003002ac401240820011108c04441e218004040402060860930000812200000000420c8000008208011204200120000a0020050448160841080000000482870e03002a20000080014004808840000042000c10a0881000110808080021003840448400320820044844192144002821c022a08001001003340820048300220904808260006111488005200111823a01100142001440020121000480040086052800211062010500481122106020080900605b0100820204070211044002140080c041854147004100000c04000120000000200100151c080200808800812000009a2820001000c020c824a0144034012000403002240014363c0080a00890820245006281800940400010004010900001068002008004118a410a08004000001284811000040a00018442044400402008a00005800210800060022000818204002409504211b68083c1000000c1a060800800a0150a100c000c0d0a34008400481500000090100124088119448150001000087600104090400624e324800050c08009100002206101408001ca004100040008620120011a084800020000100000400508428180043c01a80000000822400000045a01481081082010018a20000b429010000018004080008222100c010108800480899002001810004000010030a0002002800000200001400082862006501010a002520003060908c23400000901010298208202801a0101000410018010000800b22884200a1000340c0001400882942010100150048002828400260002000880022204a3003084804000412088100c410020c1080409005002208522813081010b82a002250008501602e1803289a040b0e0062481004044290820000c240010001001220001200000200a000000400402201820004008081092200230203031444001c0000208253200442008182440c800490600b00000201840440208203138004104010000060884a100001000082480401000110400c4c120065106220d314400006001800c0000480002010220048708400040814000280440800108470008008050826000801881400466202080440c3811c06800200400300018882218152000022200004800011f00421021028649300010002800804054000404087a20304800410012d2980400c2a1000140241000220100192048004000400004004808209000000130b00a4040004080000105520e2400080200201a90c008800004401000802082508c00008220200090806a00080012100902043004c021045021248110180028000100818208300222002c044102001400002890200280820044000006004810000001045007000a00110004030080845082b00080200150400c00200ca04c80c210810004300040120000800300251208800282802159410c013004618a084128490001900c88410160000008c2c08c010001041481000000848200308070041000000202001208010010100400441049100884404c40028003086000910001c801690230100802251208920444c15230020088b4a4409c08800c450c2000060088200a002080c0000ce80022c00008010028004404804021202841024000012c1054180028310800d0002c428000004c282000406400a12009001804401200854000201040000c02844008021080103101400104d1322a0800810080002000100012264400830013002040c028035408100020004c0a0001102204c002810201001c00002004184100408c002300490001c21048081048002608506808292060004810005f00100c0802002210000300004040880201020cc94010aa200044820040845aa1122088004820200c1124080400038069008940280004104000002040840000c09080036009080411040018053500000286440000040a0006814613400c228082c0a00009b04003207808264021402422101800204008500200100070202000082204000800000e00100001844c10101808820682e400a1000008004018288040004000a40808830408500e7040624000118008000420831e8002002280892044880a000481008406001004180020a0a80408820c10104200be04cc220201206148400889c2512000509b4002040000c404348800400920040900c100004a00068504c02054180200000c128008450063880001801408000a0842001082110700009000c010400030484420b4010410004901180084c00880700000480804024102804182200e110008404310000810002c02002042040010a00091444038010000200400c0041000000000000408540060404212024480006302418808682a008002074008886080910f2c001078191103a410100010450018210051a09804400440040883084200c2f4c84220200010081004140c000802008010308008000108010880442384445100001000c1350480204418204082c00800900800011710820806e830644008002188a240c91040001100101001224a432c25804d8400200412f1018040202106512600430002001044200300020002000443000081000004082909200010020381500588302020c14800008220a009028402002000090202200000c3140040012a11948480020401c0819e05002000020040208008c0474888128000038090030528308c40e6c0202084084005210008001c032208415000036000190005002c002209308080c18d201004c109000020001944080144004500100040800248102044100100000a00010020010b8004610b40890100013104288040724001020800483409304361d002348100100040058820cd02090042010100200000e30200830811280021000046100220816809042100040808200000260200070020020122004052014020010001a8880e10144006520840000b23092028a810053098000900080000100040a083780344004080800800402424130003000480080000100420440000801000008404001495501000001010da080051604084002228408112a458c40d10230051200000040040e244080080000020025002a040082805108800100c0102110210204000411228020200480380000210010080f0920005112a0800002020581608818c40201022a4231210420691c4080508088990040c1100000498400234000030004d024802041004904000284800a28030008884000c312801201000008910860a0212e000080582540220008010b0014101a00004000020000922510204420200240041004001208c0000880080a2a10000000c006821044100044114025801208802885081101000040104c5800443114202300200102340822cc0c0c4001188101448020089d380208000004050001200600000830c31a01002880060040108010840421101b458208840a048e20429838588010806838200802c4b060002821488406100080101a4c0025f00100160444022110c0800e01800089000401a10430000400b3412005143a002438808980d00084c810400a690081000a8c04400020100102441200900a01003001100102428022013040024009100108810400100000001a40200010080008011100050202c000442200480026208800098004001bb0a0800400005081004400e000010001840c00107800000632c4000104008300018014000000081000902848260980448022101010102004400c0100040c010010980089230410000024108001000a00082002250010cb801100002008a2a9401000100800000200008000002784008080140011108c00404848411448000000000002041a8a0100004b1920900200982908001000000008a0200110402810c00c6481110410000201380001106028294c000604101000c08452121509a0520a32006014088106401008100a20610000001001082804018262214550081044002880227810610080200019000188001451002942300068060002006501044c120048000080a00600025a21002284d89060800042a008f4100285100209450004462542b0201c400c044c20000208824a08003a100171d800000282085106000982006020409c08400070102850080a000111004c408008440000a400000180106c09241280a9840104608140004084e3a00d12004000610102800c200410e8a00003200010504180742823061c00000010000441890008001000200402000408100080460094000012220412208400080ca816200011102620100041840020121110300082900480140404020050015080400000000000101808000080002046400106008228620040d4000043086001a0008101080142020820384002820300188144000c202640203500c4204002021110204050400110080000011040400610002200f9722004063052004002201000a00f84208800008104024801101580028003140022544020b000420a21080020005540200029800209142000000120881089800080064681002403410030620400122080041824c108801c4110844124004c0400200420048088040000701230840000328000000c810108290000a0e611900008040044805102804180000a08100044a00100890404840000a180004403000000001a80320210000080140000412018205000093a0d8100832000004000104f1006040c02c005802011000220002062914a005884400d0804020610040020c000000449846041236008080680c0002000804200200690a400021c0040004320310a00c454040004c0048a0200a083060a2245100600808404006041830548004200800018001060f4000002004350415a8490496310220001482238002090062291041814800102489a83050002000000c020000e81001960064000000404742028070181d80044508110a81400020058000400180010008804000c40013062000801404900000820240102001400a0100000000440300006480000880810200a040009087004001400a10084120180204180500040008430408061000510441400440730280220000020002002080828000000048a22100005101241100819014000081001000020200000d00000a000009850100000201009048550801601008002c490081921000a020c0080048000060012804143104010001130401024000082024d0001004080c000120080100c01a048005a44410209880429002002086010082854860800010003244b88209020004030040800804206508a80000a782408000590020080100040222a000080001030001819400202c000888004102094808484281180050ac60405540020041004092510021244100400100100302a2008850a440110991254008040910340800000202ac00602c80000402080022020028c01083480800001800e34400202010041a20004104c0a4000102100100000013909644f000008840200822802010a104c010c1020080004112200811180002041c80800e000287003d40c0005832080cc3a4208d100208448a940094880010a80c585ce1020400800484490051002ac09b240980201929001101000104a0014c410802800001540b00180088028820010844800020200e8000020582151280008241000200649022000010280004010200c00000000010804000200100e5004046c000301080134008100c300008c0000740c28000031000e7002000120049020418404009009151280000410a23c0090280608c4000000240108008491011024c000099300080c085012a8800000010e6008208000000b058e0083800000b3486841203800600001000280c21000821011043101a8051400082118080000400081010491000401600000500001042008060492306008000400800808001300004118004200800400000a01805400b4824210c600008860484808d4014400a40001020120108418000000401a4100804011000021080004000900104420e21000100440a20102088d0900600d00800061146c082004049020100049220817430009620001404888100200001010001000204220008104d0001400410084824601000050182000800490020094018002004408000110505883220080c6864a01c2000202400230208281000106050200c012008858000c0050002000480040566c4002200040a4000b82501889000100021074402092524801825000601c400e02820460807c082800c141001802203190002200e016821000c2a818231e800600120078882a0101400800202080180200318401020000a00041902a001040003204800020006600a0000000031010180000400805104a8000c2730050042093840000140400004020000420e438211000a0030004212c100200608095801100002002042104002910c0048284000010080008600ac1201206054030100a1005a10012200608a00111040041264084000830820934c002509002060101244000008080405000200000003b0800092c000320610002a40048a820004a240100300080050228058018400800141184320089000e0dc3022108400000a0080220180000040a001a02208030402002cc1200408a0581030181003440404800000404040811002080104405a24412040000200408404388d008c04200820048a81450880100082a04618000020820000802110002002418150046112001000480400002a0202020020040081000011000180440002100038c04000628000024204441300158408420014005202000004210108008400000100102040000008210060000c0800883250618912042042010a0a1104003800100000000a80031000452000300000cc9022c020090a0a0c280100800400120200246020005424008741080030021230020004000100c8480886000000000440028090084000004000208082020077108000040002020c15020402011904000658040806800481140820889206c080100c100024204004808c401300b084380610470009008840809130a05100020401801184080042b0040cf20821001108c108340000200060010a0082841a00064220004800104400140042a40108000020012400008002082e24200100200022800a1200820000000800840140024084020010080020d21504800000500200120000020188250040108885c102010002008800e1000007048000301009a0000200038082264000010008a20010000004c06880840100180000a0a04004080006408206000008243002801005200201c00400010040122081100012100901004000000180428000000c2000180400044002880221000020010000a040230300481520000d48cc08124070200000080c001a850000000c02008088520420201880460404200088048204c12120494141802002442c00400420084049b20021109a10822018880820840002208102000610500041120021080300040180000a130180020140003400848022000000004b0920300090922c2222300301540748000000018a4000200220c0263202000268088100120120c470000021204068000a04090800004440240888c0020100000880200201003103004000c4038400000230801002ac424104490810080c2080981881a00021008080440400210a08004e188c004400301018485a4480411014114040a040420000020048504001004401341000900841502204042800a300002c09c402e002048101040c000000890a2082080088a588003314048048062411049100000420002000004220801001008c005020123504a4581121008018012012030068403222160884710a082084088c002108100239240090502080020180100007018410009200300310cc82445000408002a204a404822000389000880005010008000000008b010260800400020000826040920340781040022000444000083008200c804249410885004680203ea20c004004081000a420061190100020282000430028460260041581e810080010144238940004000901028080001a08664000048080010407c100482004113298804004002001202004024008302410858830004810446151228300042000120200008082040200500240c81200480002400048099440021000001280802041440210029540429440200802014000000845240082048000400000d004140000028030409902100202008100804c000050c008416000000c016125000000956004100a001004a000000121040600008200040a0c050004881000002001c086c000428e0004061000f001044120208000298a0004a00089700e10051800010044102318100ab20640268190801400000482400000600201a9021202001808824403800000900042008178280008000b040a1000900481818012d800a24020002400005090610006808810004c14020c039001044806000204b100000240840850101e48004500008402b24219081804603100640084000a2281204085002f00108180230000012000c20000208cc80014022002101402400011310400249446010041040100060008888224003181c03b0001420800024004030580e4042200c08c00088002100100012424021010000001040b1ad00000654980100040656100103509220020084814840002684100dd0000011a008c110800821082020010800103204000402400b00080041140220020000000104c3810e08a11200000c421d800841482400c001c00001082004000000384295001000800810000104304310c310108000080911020c8000811290080042411004540140204006902014082805020980106820021001826000102102010400010c020090a0040130000080218300140008041002400800c006000018c10060000103000502026014200250e0840300108a1a408040208840002002200120000204020020107203086194059a0010001000010f500008120000440404022800282182104008000400b0042304000414250409186410240105288042000080000c21100440105180028080880040844040088000404801001400146282428016120404a040249000a090402001881000828008252a0684012904981000048000028c400000154844844404001400000238001803241485020018215000035048000a041023800005840080000c1048046044800040402200010080cc2040101000041040003200001c200c13050009180a0011050a80251020c00000000000000000002404030088000258030020c40400080401008800000022a80842200001010a00000820091101080002800020009200600142440082410000004240200c20220444040202210500520880008a82044802008000240800080a010021002003100208804281400880008ca000011108922303000400003020000c4800800000508100408801021006000282100000882020402281011004b0800701004000700201d8000000092088003044010401240001060120008088000d925000010c0480249000c000380300900004c000120c1800004800001200400400180880100201020008014218801403602025140180300400220202808000240012008b081000444060a0402880050000800004000204300020030100242000010061811000000100000220a30406101900080a850244504304001010010004c702142480080a4040008a00440d26100014108002408000280402001000101080c24728008000406002420110a0560010061600004000011000002679540008000642260184099200074180084084080c9824c0098600041d800002400022966008081200410a018002240a10008a050255808050840001c01900402a48ab08844881440019200118901220051800029048004084040420100020a10248004180040114032508000040a29221240440c400003029080c120008980c0010002211145102012088100020022214010010810411001a1480204802223000440481282106200200200c02413020043040486220634120010065a008409002028442048288c08828420115088405002001102c040003000c00000542b0200050c400010829000c010020110a0c460823085260006a2a04008048004201023000080411080000014228080010000028204080884004a123000028401800000008040000180040c0202c042a041010001a0248002290612200000080800800000051430632a101240010825808008194080010029410004020080001c010100029200a252000a18808a2040110018040018002700104c840222c4040150404c40892000804040003008420118025128080000110080140800c02880004d0100020210048008001200041420480020000126242160008204c00082411001001102061e003000041208c0822002001011080400000720000b8000080011924810213202847100060478001a8008c0000c00914004300201982404a1140108089008c0a0120e9020000003004006080009010092081206a44205a42e00202881c2840842410001822002200452480400030058008004080004904000c00a201e08400000c2000180000c01008050d808044001540400088d22204010420030009121002002001c0808059000008046000000018805482200400820000004021000080820052000104200001820080082048920100000080010200400b0448a10008010821020680184026001000084020322106001000140002009c220808011d00030002400110cc04100100180c940000704000921421000038028006400028a051400020803442c02600280080800000450020800201242002101400000400008304248000210108401d00083421004042b8022c002089aa0000288000806600a54100020514442100004046002010018802142901000c0020231001406c0408602010444000048228480000401001c0020400700250405881805c090005820483001800120010000000c00460620092200002206018010040982000420042459040001294004441000204801490411000b0204e11800010809289200140010904100000081000c010000180806880941a400080042001001c008315412801041880241014334028200308000040007080618000b215000a04a008022a10600510000a080611080000064180100802244600600040c4020b104f0020a300200580348108004cb0041011400200483401104224b1802281001898028d40410032200e2003200200400005026905081600320908108248024080404080c0450008820140093440122a014100101204000411095000008060001338018104000003980044e2060010404040020200808c304280808030800640280106892860000234821442186048000004614090820000100000013008020052020280040001134192000010030210020c124044200800003222008282a008504008a81422004000b80984009040531920023800408092008000020a1a88000000114aa000040211101084000118c11210402100188200010020200421840004fc021088040040140002000000c4400891060808210096c048200606198000c2000000020821000028802a08101120800108c000140800001802014780080400480015a11004000404180008480440a200000a04083021040080014200210024020900010108480e12780010410420000001002000008400004c20000402080024800020008200013021309a40844000620c2814004a00218c4230121002080180488041000803c0000110032801820023407108304310c18010c282080101040152000152880000800820105040c920008090000800c00120800e4022400409520a002014412080d0200000000010008000081040c041006902000102004000400d0002000008200808810110100005200440040840801800000140184220340408c28140081090000082011000000820600046100090244704090028c20802a11001084600028410890402250110008a064024000a08008b280502008000061801100d004140101004009600300210000040120203084a0402000020000994114804009009480240800020000a0010818000000508000a044252022205a020010080001002023401001904240d00a31010cc48010010000022082202004420400200000c050c104800b01140486063800100020201518800803008029088024010088010040a402002104140002334613042042000406010002c000004090c080904088880c016615400c5250520020250004c080200a1000c434d0301004108440a020504000070600080000406306010008002c400000000044008220900020000848100084000800000812008200820290060400200402004001420050800003a01004000880c08262801020801001280800800000c00881004086800492118048100c0842540000008c00800420105104000181232000b52c00080241001100224c0500012000042004e110404018044012004a04101000a0c1800100084a0400000268100008a402220108800810488c50001000420200040000000420080007840024a1840204042242086005081010480000801204840080800000300201020068106008104800000401020cc82042c042000400080524000080418100008080c92010100018424c41440a0008100110010304004025800212488214230000001000001048000000018010120008444248128011008c082082400420020001a036c620000c700d140500108802a3404da2011a000082002a00600040810014084100380001000010820112052000020c08800000840000a4200a048003020719f602d040010230d0c001020005494102002148d8800282002090144002500b1220c0d400250020900044080200180542020040800051883002000008c205008200000881800300820000008f00202800408c00c809440831800048840000820120211c800402048100d4014200108024c000420c020c58918814201840000a182040000040100210129048441404000c042002300210213000032000000c000310008601000020480221014005045180205122824642408064001840184000248012008069840080700021000100101048801450800013831000012640284080001010100093260220011008ae3004049006442340004a00800dcc80030a0082c4601409010000084401720a880c82001b008186410100084c1006102b002001088610311a00020a02c309c00040c1031540e000104032038118400000400014580a30208400880088024405800400630002026180cc0420018b0008834001220180105c00828c388a0178500400108901142000400d80001100000283430018082846404202a04200c102b0802401802046102010104000812502820c001030040282000900040098000402028000a020102a330080060242091448010300282000104508002080099120062085011004004434901040e5016804988800070002c00c408022406001880450891000824408010020080800000200384040e0000101098800000001a58a0400040040090804060020102180004030a7000080009400000000440000000006222500302208004023000801114008090101710040203110064caa8021188009014500a000010240240020502c2050004218cc18000024105408200104212000400a0041208041004010000008214040200010084c120841100c0100420108804a04400a0040000809606101200c8124026090018000400009401000000a48235020088080000180402230100000000c820200000403102000800182088100005001027204401c006004116e143020800000000000000000929200040281300408020c45202c1200088000008001490000118000688000012090880840140108010820028421002088240100000108c10021061000190001208610c0450044050004100128020000180002040300306400400000902080420050042000800200122010098002000100004404321200000081e022001085b08040018a1000004c1a1040000054400400048000a0004002000800001210811124200209800008d40026108000a02003008010010a4101118050624231080013544150cc0028008a10011001840022000308200a04001801040481048812201092000821400a420000147002108080300438a080980402502400040282166811088000431000200804240100008102423b1480000104400008130200008800528410000000400084840100200184400808032280400828832480a80040422a00110c800000340820480444090811001244102500180080144100300cb8820000054080804000501000a10000c00040482018500000318020400304081044860612008040020c6082200a081c00000100200481010008010081202810248003242805044882018b2021d60224002511610004020401021808422000400008c4000520821100008041020003802004222c800048004000380404682200012010024200020c0c00c0010010018208400000004100600400080080c010c612403000432025008024000024c19004422000023208000000080a1114440206010a000000100002048012e00500220002004010810618495058042400090512008080000a2002500034900c00000404002000000010050822000802088c8c21234060024002804488200080000080400810000100818188000a24031000080276804090000004012020160000a02108914c0c0601a11021800281b200848c00d4212000070c11a40008148101444800a000280605148100980000a2000100000000624094400900140088a14120040008000000c006000200024a80221088120401856008200400020090880880080043000900000040028000400402690010003430002000098102046100001900021182004c5000081134a00084800008300600801800831028074712000014420022c118418450802002a81048141200110200001c00200024000004a80010120e80300e2804140a001154208002000a0001008014000010002204502102000012802000401006008016048100249401006a11004841004000840000002980044204a010004000204000443c00816003481228400a0406028a02102482000100004040000081040f0020020009050045c10040a040288200800844800004003241100cc40018160808201d00020890000643900480000010182031110c00000204000820050920820800240102108804610a208011000400a080028c80863120142cc8020004028602220086608800216000605002800000660028401040300000408858400140980284054001042c4400200020208c000280300800104040002880008000012910000a040010001220880000608000080300801000498004082004411ca8440a0197500a410014880808402040000811087c00140010000a824200c0000108008101010800400026282000840112400405012020012100080448210020802001820889c041001201000688006040000009912d801000800881000008018400000061021200800007004100000084020200140c0403000000822a48000000900000134081020046513492280c02a000200100200020441090808810600010154250080982002900040000c0880004010600104700401c3080401000620c028088148802084101302144000a08044202400802000006894009310509408003a8602100100a9244c40200834080820c01101044905242000828900191108082000208014488601a03800a000000e221901069002045b900000a040404040800008000000208021000846200002800006232808001000a4414024030004012000119400d201002004008c0080024080408816810112001820805162120300080404010902420220802c000006007220c00000408402082006808000090040800012880006002400200010a0000a0000c10020040206010454000000003205880420004887a00410244001010000203240209480020010100182040008019004204801401a00000820009004050442020002018028072080140981100101c01106810020089282241002001a3a840c0422210c0f4e4023031000d0c682201c000c00002988682000020001000000004008c109200209812003184282200300000c2264039b0c300a84d4064000000230000c092408c210020000d0006100642000420db0062080003002420080108a485002020206c41042083109a00100041001408802412842108504430400008406048500004086020400000021c408015014100825102002000008280002c1880000d10800140640c0060044000c40227089a201c010081860580000080200088904100244080044010000101000040210841a40c08084001412124060008020021102541000018890220000000080040608590800f901001001800268200000020094400108081041044800300204000201a400018401200000100000183a01810009020400001088a2118102481001000230108001068a20842880000020200000000294683080001800100a00390900000032040800001000182842008491514040044092040034110004024000828a601084002000104a88002000900420c008c90030c8124e010008523500800049000040005b80a004103000118c4002104642628102200030a0000e00a05038020082081400000000418000000980804486082000220000491110010004401800440c28281204609000983200a51941004100016b0100122240610401061002005210004400a00055401003201040080248220090000000084900054800a0001001a0e0004122000100000408000980c8808018118248014040983004500a0098048002004002044204248000b90800018001001610c408000014a05011821220041000010020200400000841010000000003060822428281026b1010c0342140122210840440220008000818001069320c112010000888a2440004180300128412800002000000420000000060210810414104000040001480200a000000500801038080010381010118703032120800800000614110024010680191401000100800218b0400000004010b9b0820244200c0002e020a10908000120021300c702254000220060112004190010404200211800800000402004110040001401c004408144110008ac14001800200008000000000004001068422048204025000010004000082882110083180009a0080006009311401840c00844688086022818d0000040b0010c71008020001040d08204420818120000024002048060242110084402020100ad18000220008400488080810080904004202b10800c008c1584202882240100008410c2880001102810080000288c08002004a408040408020213044123400201280920420001200041028040000680382500408100481c20002000140904000211021c42800041a00084040009201000c2201004000060000024000268004010404082ca04041000004082001020000210040704000818004080000080484008004e68800161345002808404a1044000004024800312040000084004800a84080200025400024012228018218290820811002064000000600006406460c01a44043201101050220200120288001000000000420a0801040220405113010800000000050000d23000090100481c1012000700e61401250010158480110a10818444013160004584420204009024012dc88000001040980020c4020122c4106b00014031010008c00125400180481208822002030000100320480000501400000800024010010000008800049485002100640200201001041c4000780013100801044080000402004006018102020040023080290404a681400230c08410220028041070000160c008401804800810804c4050158028025a01200401ca424000208910004212080d0000840000008000004106000400002800200181008225000000018800000202004220000000000124092030180100982201010a0004004118052b9180001040a442600408a841000000410700100104102361542000000e00a10000a822cc200980420228000c09010881002040088120000c416204000a80e000540102881148263180800940001240002004b000046089410000414004052000108048084a0250a41906040100800040010204414045c40c0088930810000112021012002a017112020c91401030800ed40310513000106c5056000000000a0000000412004023052084840c024018020c080040304614841040514046151c00020000008242f2000400000640020a0010008080d0020020202400010040a4430a00000025028208082010128018a01a1180048800090008c20000889082100f64002510090240000028800805182201000000c118018000800090810120100219002888000020106400020808411029000828034819188200224502021000040020000004020044220008004023001000022000e14310206880980400405812000210080900c090040000000c41082080109002000031800006464800018000d0030202300000020002a206014c02003005020080002b08310008000300800058504040500910040c0200000045002200080c00802010185095c8008002d001041148002101028300060002c0000000c020080000c100466044601000203100600004004200c00005c8211e00040820042381a0018064c0a42140a040100a00104008003080091c0a90000328808420000020504019000110811000e980000010000000842a804c054008080001300480000080800080600243012110060000012801200006220108280208250001202000002802151022402001400c000018000200400420100100000044015055044401012005dd48500305608248ca0f450020480b0006012c11020c013a16400000800889008100911a030088820000d40001802008005600000d005608801080000000070224000100016a010008400008820000042000800200000014002090009888280180400440020022000008008200214080800410000011010000091a4880880040101000040000224801009806041041890028040370080282c40060100448104e0002020001c0c4230001004c10010200041c0400200202008420400124080000004400800680040001000800200410201d8084208018008080000028960068a7ca126050a01000400c018800000404a018b28800600031388089040100024c80040802000000402a80010040080080210048002000019421300000003000180000028008110009000801042e000646162758200624010800a8298020a20000a81002403200e0200000050441248080000100010008020100004481410018022060c20000100140c0061800210301008282b002000c0400110230400040541a00fc50000602211103004a000418068c028000800209840111300124603020020000001086014010801800412000044004000120088800a21000008e040042041201c0062800802102044104012429a000002c91c810858016c1228210d0a0060208210260028000000084800000108086041201021801018000a441800260290240080408000005102102101ca12504000c88000420108181d809420024102000020085010054004000200a040102020018000c090200020110400320a4000002020010460920e45102200080100000502050202020031a0001c008804281906045608850a0000804109b82404250a100000410030400040001105101200200988000150050cf120c00029018002442000182002808000090001404000105004000142220141080040004000100800020c2062406085000018c6500001220808850000408940000104003200008140040a0018020048400410412812002220100c4024001800000e044404400000028122020200804a4c0010080a00000010800120c800000010a620054081401a00e8961004828020500230081058c200201010408008c8000400a00200130041010438200201100520c8840002009404b300258100708400430805841600c04004509aa50003000a8040a2a88410001824002080000003011509400a00080002002094000220000688800003000001f4400c0880202000423000881440100006450000029001000509280004000160680802c0002004001514200000030040013032080040c20c002008022910408008a0028200410000801002030340c109204100840820511002000210082100018044210024c03500000480080b00021404800c660c20010110004084204800042000000802301300290800008801212000006100108020300000800100000000800100e040004531000400000050100cac401200100001094300840090000b00081480052e00000000202040200000000009000a44a8a914000900004c020200a2080302000004a72206a482002810800982043800081400044822801002440100440404000080011600000040000008100011600802044020008214188408048014031008403000a09300c21040000210541240003000080004401040008000d80000100129040600812008026810040015a0242120094008002f220000280648010000000c04810000010042800422080210020003a020000464022004800cc292024184440002a1304002900120420421911008e2c4000040040200491002d006019910200800000001024500c5014100c440002102006809310420024c41a20050048220004018000003040c020c8800880c4284800048160080800408024050102100900000004002308000051282258000000c9800000300000480100000a02460240500004052232008000401000115000005000818210010a058200420000803010b4000200003113888120088823030240a1ac420430801700460120088180003000900024c000c00800044080410804100a403800602000000000a81102000c004209104000902044008a00102110040800c0400261040010008001302082a8880124008405049800001401184434610020b18220a304c008000800400a08249000380208458040011a20a00054010380b80820224231195204004010001000230482060405040500428100048c2042cc25500010581814025160c4402000276092800240000202920002088814004012021003045004100628042040c1000280090010025438c40141120020004200c010012088251008a00820000980c088001001020428d00a010a300000068980c004141100800c5000813808022140810000222001800b00000810020005092080210600220022001000348016151010000412e260014840200c860038000cf80a020a6147ac64000200001004800a80c302c0084c0800c08c9520f2060830a01c4c0180000000860530404000002c282c011080542001100b04080201158900c06628c8004902900104000a3001c0000021113c11042010008808008b53a00804300820010100003515003b0480602c0806000405244a12000221c1447010108000800a014084000a00022041004002101720010023400c206140000004060831e000080241010c4008410420c481104304500500800002064c080488847809294100a01000149c402020c002408c00c008820820260a034410030089200012000a4120034222400000800a270004480004611392a1c082802214203820424212890011000028488a101000f00020a83c81402400000250200308080444042008086208600000020000441020904000408304023002c802802907800006007080109008400004280a01c1060c991010088200003000101811143581004010004000041848004282020210800081010010049104028002808a2002122405194b03a00719080840042110102010620800818130840110098380c800432701004280089000580800b0a30200132c4ea471601100004c00000108004448150020108404102000001000800011000b144875122404c0c0828424a0005804404413201402051820048080006400019004040400001020103045208002088220a88028011064004400388688e0000108088320210000192080000203300000000001012100800983082040c000000a06000040801800092020286010800082040c20000400180006040280000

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
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755236864+i))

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
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
    ((hi : List ℕ).foldr step seed)[6]?.getD 0).testBit (755236864+i))
  have l := left lo hi lowFixed highFixed i inside
  have r := right lo hi lowFixed highFixed i inside
  rw [←intervalCanonical 0 48930558 755499007 3 lo hi (755236864+i)] at l
  rw [←intervalCanonical 48930558 97860926 755499007 3 lo hi (755236864+i)] at r
  rw [cover,Nat.testBit_lor,l,r,←R87SeedPartition.intervalBranchJoin 0 48930558 97860926
      755499007 3 lo hi (755236864+i) (by omega) (by omega) (by omega),
      intervalCanonical]

end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
