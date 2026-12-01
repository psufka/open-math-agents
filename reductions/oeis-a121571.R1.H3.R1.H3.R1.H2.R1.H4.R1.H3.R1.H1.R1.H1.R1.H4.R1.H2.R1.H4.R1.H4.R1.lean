import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib.Tactic
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq


namespace FourthQuotientCount
open Finset

private def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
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

theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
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

theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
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

theorem trim_bit (v cap q : ℕ) (le : q ≤ cap) : (trim v cap).testBit q = v.testBit q := by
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

theorem start_exact (w : ℕ → ℕ) (C H : ℕ) : ExactRows w ∅ C H [1] := by
  intro k q _ _
  cases k with
  | zero => simp [lookup,empty_card,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k =>
    simp only [lookup, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨s,sub,sz,_⟩
    have eq := Finset.subset_empty.mp sub
    simp [eq] at sz

theorem advance_exact {w : ℕ → ℕ} {P : Finset ℕ} {C H p : ℕ} {old : List ℕ}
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

theorem strictRows_eq {α : Type} (values : List ℕ) (done : List ℕ → α) : strictRows values done = done values := by
  induction values generalizing done with
  | nil => rfl
  | cons v tail ih => cases v <;> simp only [strictRows,ih]

private def tables (w : ℕ → ℕ) (C H : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 => strictRows (tables w C H n) (advance C H (w n))

theorem tables_exact (w : ℕ → ℕ) (C H n : ℕ) : ExactRows w (range n) C H (tables w C H n) := by
  induction n with
  | zero => simpa [tables] using start_exact w C H
  | succ n ih =>
    rw [Finset.range_add_one,tables,strictRows_eq]
    exact advance_exact ih (by simp)

private def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

theorem fullMask_sound {v lo hi : ℕ} (check : fullMask v lo hi = true) :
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

theorem recMask_id (n : ℕ) : 4294967295 * recMask n + 1 = 4294967296 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [recMask, pow_succ, ← ih]; omega

theorem fastMask_eq (n : ℕ) : fastMask n = recMask n := by
  have p : (2:ℕ)^(32*n) = 4294967296^n := by rw [pow_mul]; rfl
  rw [fastMask,Nat.shiftLeft_eq,one_mul,p,← recMask_id]
  omega

theorem digitCount_le (n x : ℕ) : digitCount n x ≤ n := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih => have bound := ih (x>>>32); rw [digitCount]; split <;> omega

set_option maxRecDepth 3000 in
theorem column (n x : ℕ) (lim : n < 4294967295) :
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

theorem digitSum (n x : ℕ) :
    ∑ i ∈ Finset.range 32, digitCount n (x >>> i) =
    ∑ j ∈ Finset.range (32*n), (if x.testBit j then 1 else 0 : ℕ) := by
  induction n generalizing x with
  | zero => simp [digitCount]
  | succ n ih =>
    have s (i : ℕ) : (x>>>i)>>>32 = (x>>>32)>>>i := by rw [← Nat.shiftRight_add,← Nat.shiftRight_add,Nat.add_comm i 32]
    simp only [digitCount,s,Finset.sum_add_distrib, Nat.testBit_shiftRight,Nat.add_zero,ih]
    have size : 32*(n+1)=32+32*n := by omega
    rw [size, Finset.sum_range_add, Nat.add_comm]

theorem fastCount_spec (n x : ℕ) (lim : n < 4294967295) :
    fastCount n x = ∑ q ∈ Finset.range (32*n), (if x.testBit q then 1 else 0 : ℕ) := by
  simp only [fastCount,fastMask_eq,column n _ lim]
  exact digitSum n x

end FourthPop


namespace FourthAssembly
open Finset

private def missing (v len : ℕ) : ℕ := (v % (1 <<< len)) ^^^ ((1 <<< len)-1)

theorem bit_missing (v len i : ℕ) : (missing v len).testBit i =
    (decide (i<len) && !(v.testBit i)) := by
  simp only [missing,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases h : i<len <;> cases v.testBit i <;> simp [h]

theorem missing_count (v l n : ℕ) (enough : l ≤ 32*n) (small:n<4294967295) :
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


theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumN
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem bits_eq (n x : ℕ) : countBits n x=FourthPop.fastCount n x := by
  simp [countBits,FourthPop.fastCount,FourthPop.fastMask,sumN_eq]


end FourthNative
namespace FourthPaged

universe u

private def forceNat {β : Type u} (x : Nat) (cont : Nat → β) : β :=
  match x with | 0 => cont 0 | n+1 => cont (n+1)


private def strictSum (f : Nat → Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x::xs, acc => forceNat (acc+f x) (fun value => strictSum f xs value)


@[simp] theorem forceNat_eq {β : Type u} (x : ℕ) (cont : ℕ → β) : forceNat x cont = cont x := by
  cases x <;> rfl



theorem strictSum_eq (f : ℕ → ℕ) (xs : List ℕ) (acc : ℕ) :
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

theorem dense_limited (C H : ℕ) (ws : List ℕ) (k q : ℕ) (hk:k ≤ C) (hq:q ≤ H) :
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

@[simp] theorem expand_empty : expanded empty = 0 := rfl
@[simp] theorem expand_shift (x : Window) (w : ℕ) : expanded (shift x w) = expanded x <<< w := by
  simp [expanded,shift,Nat.shiftLeft_add]

@[simp] theorem expand_union (x y : Window) : expanded (union x y) = expanded x ||| expanded y := by
  by_cases zeroX : x.bits=0
  · simp [union,zeroX,expanded]
  by_cases zeroY : y.bits=0
  · simp [union,zeroX,zeroY,expanded]
  simp only [union,zeroX,zeroY,if_false,expanded,Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add]
  have a : x.offset - min x.offset y.offset + min x.offset y.offset = x.offset := Nat.sub_add_cancel (min_le_left ..)
  have b : y.offset - min x.offset y.offset + min x.offset y.offset = y.offset := Nat.sub_add_cancel (min_le_right ..)
  rw [a,b]

theorem trim_bit (x n q : ℕ) (h : q < n) : (trim x n).testBit q = x.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,h]

theorem crop_bit (x : Window) (n q : ℕ) (h : q < n) : (expanded (crop x n)).testBit q = (expanded x).testBit q := by
  simp only [expanded,crop,Nat.testBit_shiftLeft]
  by_cases b : x.offset ≤ q
  · simp [b, trim_bit x.bits (n-x.offset) (q-x.offset) (by omega)]
  · simp [b]

theorem before_get (c w : ℕ) (after : List ℕ) (k : ℕ) (hk : k ≤ c) :
    limit (before c w after) k = max (limit after k) (limit after (k+1)-w) := by
  have h : k < c+1 := by omega
  simp [limit,before,List.getElem?_range h]

theorem run_correct (c d : ℕ) (ws : List ℕ) (after : List ℕ) (k q : ℕ)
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

theorem forceNats_eq {β : Type} (xs acc : List ℕ) (cont : List ℕ → β) :
    forceNats xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceNats]
  | cons x xs ih => simp [forceNats,ih,List.append_assoc]

theorem forceWindows_eq {β : Type} (xs acc : List Window) (cont : List Window → β) :
    forceWindows xs acc cont = cont (acc.reverse++xs) := by
  induction xs generalizing acc with
  | nil => simp [forceWindows]
  | cons x xs ih => simp [forceWindows,ih,List.append_assoc]

theorem strictRun_eq {β : Type} (C : ℕ) (ws : List ℕ) (after : List ℕ) (cont : List Window → β) :
    strictRun C ws after cont = cont (run C ws after) := by
  induction ws generalizing after cont with
  | nil => rfl
  | cons w ws ih => simp [strictRun,run,forceNats_eq,forceWindows_eq,ih]

theorem strictCount_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) :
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

theorem trim_zero (x : ℕ) : trim x 0 = 0 := by
  by_cases h : x=0 <;> simp [trim,h,Nat.mod_one]

@[simp] theorem crop_eq {β : Type} (a : Window) (n : ℕ) (ret : Window → β) : crop a n ret = ret (FourthWindow.crop a n) := by
  obtain ⟨lo,x⟩ := a
  by_cases h : n ≤ lo
  · simp [crop,FourthWindow.crop,h,Nat.sub_eq_zero_of_le h,trim_zero]
  · by_cases t : x >>> (n-lo) = 0
    · simp [crop,FourthWindow.crop,trim,h,t]
    · simp [crop,FourthWindow.crop,trim,h,t,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]

@[simp] theorem unite_eq {β : Type} (a b : Window) (ret : Window → β) : unite a b ret = ret (union a b) := by
  obtain ⟨s,x⟩ := a; obtain ⟨t,y⟩ := b
  by_cases l : x=0
  · simp [unite,union,l]
  by_cases r : y=0
  · simp [unite,union,l,r]
  by_cases eq : s ≤ t
  · simp [unite,union,l,r,eq,min_eq_left eq]
  · simp [unite,union,l,r,eq,min_eq_right (by omega : t ≤ s)]

@[simp] theorem cell_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (k : ℕ) (ret : Window → β) :
    cell w old after k ret = ret (next w old after k) := by
  cases k <;> simp [cell,next]

theorem build_eq {β : Type} (w : ℕ) (old : List Window) (after : List ℕ) (inds : List ℕ) (acc : List Window) (ret : List Window → β) :
    build w old after inds acc ret = ret (acc.reverse ++ inds.map (next w old after)) := by
  induction inds generalizing acc with
  | nil => simp [build]
  | cons i is ih => simp [build,ih,List.append_assoc]

theorem table_eq {β : Type} (c : ℕ) (ws after : List ℕ) (ret : List Window → β) :
    table c ws after ret = ret (run c ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [table,run,forceNats_eq,ih,build_eq]

theorem pop_eq (l x : ℕ) : pop l x = FourthNative.countBits ((l+31)/32) (FourthNative.missing x l) := by
  simp [pop,FourthNative.countBits,FourthNative.sumN,FourthPaged.strictSum_eq]

theorem count_eq (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) : count n c ws opts = FourthWindow.strictCount n c ws opts := by
  simp [count,FourthWindow.strictCount_eq,FourthWindow.count,forceNats_eq,table_eq,forceWindows_eq,row,pop_eq,missingCount]

end FourthWinFast

namespace FourthWindow
open Finset

private def rawMerge (v : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,z)::xs => (v k <<< z) ||| rawMerge v xs

theorem need_member (n k z : ℕ) (opts : List (ℕ × ℕ)) (mem : (k,z) ∈ opts) : n-z ≤ need n k opts := by
  induction opts with
  | nil => simp at mem
  | cons o os ih =>
    obtain ⟨j,e⟩ := o
    simp only [List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | mem
    · simp [need]
    · by_cases h : j=k <;> simp [need,h,ih mem]

theorem need_get (n c k : ℕ) (opts : List (ℕ × ℕ)) (hc : k ≤ c) : limit (needs n c opts) k = need n k opts := by
  have h : k < c+1 := by omega
  simp [limit,needs,List.getElem?_range h]

theorem merged_bit (pg : List Window) (v : ℕ → ℕ) (opts : List (ℕ × ℕ)) (n q : ℕ) (bound : q < n)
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

theorem run_merged (c d n q : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (bound : q < n) (cd : c ≤ d)
    (ks : ∀ k z, (k,z) ∈ opts → k ≤ c) :
    (expanded (merged (run c ws (needs n c opts)) opts)).testBit q =
      (rawMerge (FourthQuotientCount.lookup (FourthPaged.dense d ws)) opts).testBit q := by
  apply merged_bit _ _ _ n q bound
  intro k z mem t ht
  have hk := ks k z mem
  apply run_correct _ _ _ _ _ _ cd hk
  rw [need_get _ _ _ _ hk]
  exact lt_of_lt_of_le ht (need_member n k z opts mem)


theorem missing_eq (x : Window) (n : ℕ) (small : (n+31)/32 < 4294967295) :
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

theorem minimum_sum (A T : Finset ℕ) (w : ℕ → ℕ) (cap : ℕ)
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


theorem chunk0 : (∑ i ∈ range 16, countVal (0+i))=3 ∧ (∑ i ∈ range 16, powVal (0+i))=45603 := by decide +kernel

theorem front16 : (∑ i ∈ range 16, countVal i)=3 ∧ (∑ i ∈ range 16, powVal i)=45603 := by simpa using chunk0

theorem chunk16 : (∑ i ∈ range 16, countVal (16+i))=5 ∧ (∑ i ∈ range 16, powVal (16+i))=2124485 := by decide +kernel

theorem front32 : (∑ i ∈ range 32, countVal i)=8 ∧ (∑ i ∈ range 32, powVal i)=2170088 := by
  change (∑ i ∈ range (16+16), countVal i)=8 ∧ (∑ i ∈ range (16+16), powVal i)=2170088
  rw [sum_range_add,sum_range_add,front16.1,front16.2,chunk16.1,chunk16.2]
  decide

theorem chunk32 : (∑ i ∈ range 16, countVal (32+i))=4 ∧ (∑ i ∈ range 16, powVal (32+i))=12998404 := by decide +kernel

theorem front48 : (∑ i ∈ range 48, countVal i)=12 ∧ (∑ i ∈ range 48, powVal i)=15168492 := by
  change (∑ i ∈ range (32+16), countVal i)=12 ∧ (∑ i ∈ range (32+16), powVal i)=15168492
  rw [sum_range_add,sum_range_add,front32.1,front32.2,chunk32.1,chunk32.2]
  decide

theorem chunk48 : (∑ i ∈ range 16, countVal (48+i))=3 ∧ (∑ i ∈ range 16, powVal (48+i))=33853683 := by decide +kernel

theorem front64 : (∑ i ∈ range 64, countVal i)=15 ∧ (∑ i ∈ range 64, powVal i)=49022175 := by
  change (∑ i ∈ range (48+16), countVal i)=15 ∧ (∑ i ∈ range (48+16), powVal i)=49022175
  rw [sum_range_add,sum_range_add,front48.1,front48.2,chunk48.1,chunk48.2]
  decide

theorem chunk64 : (∑ i ∈ range 16, countVal (64+i))=4 ∧ (∑ i ∈ range 16, powVal (64+i))=112911124 := by decide +kernel

theorem front80 : (∑ i ∈ range 80, countVal i)=19 ∧ (∑ i ∈ range 80, powVal i)=161933299 := by
  change (∑ i ∈ range (64+16), countVal i)=19 ∧ (∑ i ∈ range (64+16), powVal i)=161933299
  rw [sum_range_add,sum_range_add,front64.1,front64.2,chunk64.1,chunk64.2]
  decide

theorem chunk80 : (∑ i ∈ range 16, countVal (80+i))=2 ∧ (∑ i ∈ range 16, powVal (80+i))=110200562 := by decide +kernel

theorem front96 : (∑ i ∈ range 96, countVal i)=21 ∧ (∑ i ∈ range 96, powVal i)=272133861 := by
  change (∑ i ∈ range (80+16), countVal i)=21 ∧ (∑ i ∈ range (80+16), powVal i)=272133861
  rw [sum_range_add,sum_range_add,front80.1,front80.2,chunk80.1,chunk80.2]
  decide

theorem chunk96 : (∑ i ∈ range 16, countVal (96+i))=5 ∧ (∑ i ∈ range 16, powVal (96+i))=577378325 := by decide +kernel

theorem front112 : (∑ i ∈ range 112, countVal i)=26 ∧ (∑ i ∈ range 112, powVal i)=849512186 := by
  change (∑ i ∈ range (96+16), countVal i)=26 ∧ (∑ i ∈ range (96+16), powVal i)=849512186
  rw [sum_range_add,sum_range_add,front96.1,front96.2,chunk96.1,chunk96.2]
  decide

theorem chunk112 : (∑ i ∈ range 16, countVal (112+i))=2 ∧ (∑ i ∈ range 16, powVal (112+i))=423192002 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
theorem front128 : (∑ i ∈ range 128, countVal i)=28 ∧ (∑ i ∈ range 128, powVal i)=1272704188 := by
  change (∑ i ∈ range (112+16), countVal i)=28 ∧ (∑ i ∈ range (112+16), powVal i)=1272704188
  rw [sum_range_add,sum_range_add,front112.1,front112.2,chunk112.1,chunk112.2]
  decide

theorem chunk128 : (∑ i ∈ range 16, countVal (128+i))=3 ∧ (∑ i ∈ range 16, powVal (128+i))=1020076323 := by decide +kernel

theorem front144 : (∑ i ∈ range 144, countVal i)=31 ∧ (∑ i ∈ range 144, powVal i)=2292780511 := by
  change (∑ i ∈ range (128+16), countVal i)=31 ∧ (∑ i ∈ range (128+16), powVal i)=2292780511
  rw [sum_range_add,sum_range_add,front128.1,front128.2,chunk128.1,chunk128.2]
  decide

theorem chunk144 : (∑ i ∈ range 16, countVal (144+i))=3 ∧ (∑ i ∈ range 16, powVal (144+i))=1620343203 := by decide +kernel

theorem front160 : (∑ i ∈ range 160, countVal i)=34 ∧ (∑ i ∈ range 160, powVal i)=3913123714 := by
  change (∑ i ∈ range (144+16), countVal i)=34 ∧ (∑ i ∈ range (144+16), powVal i)=3913123714
  rw [sum_range_add,sum_range_add,front144.1,front144.2,chunk144.1,chunk144.2]
  decide

theorem chunk160 : (∑ i ∈ range 16, countVal (160+i))=3 ∧ (∑ i ∈ range 16, powVal (160+i))=2379453123 := by decide +kernel

theorem front176 : (∑ i ∈ range 176, countVal i)=37 ∧ (∑ i ∈ range 176, powVal i)=6292576837 := by
  change (∑ i ∈ range (160+16), countVal i)=37 ∧ (∑ i ∈ range (160+16), powVal i)=6292576837
  rw [sum_range_add,sum_range_add,front160.1,front160.2,chunk160.1,chunk160.2]
  decide

theorem chunk176 : (∑ i ∈ range 16, countVal (176+i))=3 ∧ (∑ i ∈ range 16, powVal (176+i))=3430772163 := by decide +kernel

theorem front192 : (∑ i ∈ range 192, countVal i)=40 ∧ (∑ i ∈ range 192, powVal i)=9723349000 := by
  change (∑ i ∈ range (176+16), countVal i)=40 ∧ (∑ i ∈ range (176+16), powVal i)=9723349000
  rw [sum_range_add,sum_range_add,front176.1,front176.2,chunk176.1,chunk176.2]
  decide

theorem chunk192 : (∑ i ∈ range 16, countVal (192+i))=3 ∧ (∑ i ∈ range 16, powVal (192+i))=4461865683 := by decide +kernel

theorem front208 : (∑ i ∈ range 208, countVal i)=43 ∧ (∑ i ∈ range 208, powVal i)=14185214683 := by
  change (∑ i ∈ range (192+16), countVal i)=43 ∧ (∑ i ∈ range (192+16), powVal i)=14185214683
  rw [sum_range_add,sum_range_add,front192.1,front192.2,chunk192.1,chunk192.2]
  decide

theorem chunk208 : (∑ i ∈ range 16, countVal (208+i))=2 ∧ (∑ i ∈ range 16, powVal (208+i))=4455092882 := by decide +kernel

theorem front224 : (∑ i ∈ range 224, countVal i)=45 ∧ (∑ i ∈ range 224, powVal i)=18640307565 := by
  change (∑ i ∈ range (208+16), countVal i)=45 ∧ (∑ i ∈ range (208+16), powVal i)=18640307565
  rw [sum_range_add,sum_range_add,front208.1,front208.2,chunk208.1,chunk208.2]
  decide

theorem chunk224 : (∑ i ∈ range 16, countVal (224+i))=4 ∧ (∑ i ∈ range 16, powVal (224+i))=11615400484 := by decide +kernel

theorem front240 : (∑ i ∈ range 240, countVal i)=49 ∧ (∑ i ∈ range 240, powVal i)=30255708049 := by
  change (∑ i ∈ range (224+16), countVal i)=49 ∧ (∑ i ∈ range (224+16), powVal i)=30255708049
  rw [sum_range_add,sum_range_add,front224.1,front224.2,chunk224.1,chunk224.2]
  decide

theorem chunk240 : (∑ i ∈ range 16, countVal (240+i))=2 ∧ (∑ i ∈ range 16, powVal (240+i))=7342528562 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
theorem front256 : (∑ i ∈ range 256, countVal i)=51 ∧ (∑ i ∈ range 256, powVal i)=37598236611 := by
  change (∑ i ∈ range (240+16), countVal i)=51 ∧ (∑ i ∈ range (240+16), powVal i)=37598236611
  rw [sum_range_add,sum_range_add,front240.1,front240.2,chunk240.1,chunk240.2]
  decide

theorem chunk256 : (∑ i ∈ range 16, countVal (256+i))=4 ∧ (∑ i ∈ range 16, powVal (256+i))=19776515764 := by decide +kernel

theorem front272 : (∑ i ∈ range 272, countVal i)=55 ∧ (∑ i ∈ range 272, powVal i)=57374752375 := by
  change (∑ i ∈ range (256+16), countVal i)=55 ∧ (∑ i ∈ range (256+16), powVal i)=57374752375
  rw [sum_range_add,sum_range_add,front256.1,front256.2,chunk256.1,chunk256.2]
  decide

theorem chunk272 : (∑ i ∈ range 16, countVal (272+i))=3 ∧ (∑ i ∈ range 16, powVal (272+i))=18536426883 := by decide +kernel

theorem front288 : (∑ i ∈ range 288, countVal i)=58 ∧ (∑ i ∈ range 288, powVal i)=75911179258 := by
  change (∑ i ∈ range (272+16), countVal i)=58 ∧ (∑ i ∈ range (272+16), powVal i)=75911179258
  rw [sum_range_add,sum_range_add,front272.1,front272.2,chunk272.1,chunk272.2]
  decide

theorem chunk288 : (∑ i ∈ range 16, countVal (288+i))=1 ∧ (∑ i ∈ range 16, powVal (288+i))=7370050801 := by decide +kernel

theorem front304 : (∑ i ∈ range 304, countVal i)=59 ∧ (∑ i ∈ range 304, powVal i)=83281230059 := by
  change (∑ i ∈ range (288+16), countVal i)=59 ∧ (∑ i ∈ range (288+16), powVal i)=83281230059
  rw [sum_range_add,sum_range_add,front288.1,front288.2,chunk288.1,chunk288.2]
  decide

theorem chunk304 : (∑ i ∈ range 16, countVal (304+i))=4 ∧ (∑ i ∈ range 16, powVal (304+i))=37933789924 := by decide +kernel

theorem front320 : (∑ i ∈ range 320, countVal i)=63 ∧ (∑ i ∈ range 320, powVal i)=121215019983 := by
  change (∑ i ∈ range (304+16), countVal i)=63 ∧ (∑ i ∈ range (304+16), powVal i)=121215019983
  rw [sum_range_add,sum_range_add,front304.1,front304.2,chunk304.1,chunk304.2]
  decide

theorem chunk320 : (∑ i ∈ range 16, countVal (320+i))=1 ∧ (∑ i ∈ range 16, powVal (320+i))=12003612721 := by decide +kernel

theorem front336 : (∑ i ∈ range 336, countVal i)=64 ∧ (∑ i ∈ range 336, powVal i)=133218632704 := by
  change (∑ i ∈ range (320+16), countVal i)=64 ∧ (∑ i ∈ range (320+16), powVal i)=133218632704
  rw [sum_range_add,sum_range_add,front320.1,front320.2,chunk320.1,chunk320.2]
  decide

theorem chunk336 : (∑ i ∈ range 16, countVal (336+i))=3 ∧ (∑ i ∈ range 16, powVal (336+i))=42231728643 := by decide +kernel

theorem front352 : (∑ i ∈ range 352, countVal i)=67 ∧ (∑ i ∈ range 352, powVal i)=175450361347 := by
  change (∑ i ∈ range (336+16), countVal i)=67 ∧ (∑ i ∈ range (336+16), powVal i)=175450361347
  rw [sum_range_add,sum_range_add,front336.1,front336.2,chunk336.1,chunk336.2]
  decide

theorem chunk352 : (∑ i ∈ range 16, countVal (352+i))=3 ∧ (∑ i ∈ range 16, powVal (352+i))=50278841763 := by decide +kernel

theorem front368 : (∑ i ∈ range 368, countVal i)=70 ∧ (∑ i ∈ range 368, powVal i)=225729203110 := by
  change (∑ i ∈ range (352+16), countVal i)=70 ∧ (∑ i ∈ range (352+16), powVal i)=225729203110
  rw [sum_range_add,sum_range_add,front352.1,front352.2,chunk352.1,chunk352.2]
  decide

theorem chunk368 : (∑ i ∈ range 16, countVal (368+i))=3 ∧ (∑ i ∈ range 16, powVal (368+i))=61507278243 := by decide +kernel


end FourthRep

namespace FourthRep
open Finset
theorem front384 : (∑ i ∈ range 384, countVal i)=73 ∧ (∑ i ∈ range 384, powVal i)=287236481353 := by
  change (∑ i ∈ range (368+16), countVal i)=73 ∧ (∑ i ∈ range (368+16), powVal i)=287236481353
  rw [sum_range_add,sum_range_add,front368.1,front368.2,chunk368.1,chunk368.2]
  decide

theorem chunk384 : (∑ i ∈ range 16, countVal (384+i))=2 ∧ (∑ i ∈ range 16, powVal (384+i))=47738641922 := by decide +kernel

theorem front400 : (∑ i ∈ range 400, countVal i)=75 ∧ (∑ i ∈ range 400, powVal i)=334975123275 := by
  change (∑ i ∈ range (384+16), countVal i)=75 ∧ (∑ i ∈ range (384+16), powVal i)=334975123275
  rw [sum_range_add,sum_range_add,front384.1,front384.2,chunk384.1,chunk384.2]
  decide

theorem chunk400 : (∑ i ∈ range 2, countVal (400+i))=1 ∧ (∑ i ∈ range 2, powVal (400+i))=25856961601 := by decide +kernel

theorem front402 : (∑ i ∈ range 402, countVal i)=76 ∧ (∑ i ∈ range 402, powVal i)=360832084876 := by
  change (∑ i ∈ range (400+2), countVal i)=76 ∧ (∑ i ∈ range (400+2), powVal i)=360832084876
  rw [sum_range_add,sum_range_add,front400.1,front400.2,chunk400.1,chunk400.2]
  decide


end FourthRep

namespace FourthRep
open Finset
theorem large_weight {p : ℕ} (hp : p.Prime) (big : 7 ≤ p) : p^4=240*weight p+1 := by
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
theorem count_as_sum (n : ℕ) : (primes n).card = ∑ p ∈ range n, countVal p := by
  simp [countVal,primes]

theorem powers_as_sum (n : ℕ) : (∑ p ∈ primes n, p^4) = ∑ p ∈ range n, powVal p := by
  simp [powVal,primes,sum_filter]

theorem prime_weight_at (n p : ℕ) (h : p ∈ primes n) : p^4=240*weight p+1 := by
  have hp : 7 ≤ p ∧ p.Prime := (mem_filter.mp h).2
  exact large_weight hp.2 hp.1

theorem facts : (primes 402).card=76 ∧ (∑ p ∈ primes 402,p^4)=360832084876 ∧
    (∀ p ∈ primes 764, p^4=240*weight p+1) ∧
    (({2,3,5} : Finset ℕ).powerset.image (fun s => ∑ p ∈ s,p^4))=offsets := by
  exact ⟨(count_as_sum 402).trans front402.1,(powers_as_sum 402).trans front402.2,
    prime_weight_at 764,by decide +kernel⟩

end FourthRep

namespace FourthRep
open Finset
theorem bounded_card {s : Finset ℕ} (hp : s ⊆ primes 764) (bound : (∑ p ∈ s,p^4) ≤ B) :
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
theorem sum_weights {s : Finset ℕ} (hp : s ⊆ primes 764) :
    (∑ p ∈ s,p^4) = 240*(∑ p ∈ s,weight p)+s.card := by
  calc
    _ = ∑ p ∈ s, (240*weight p+1) := sum_congr rfl (fun p h => facts.2.2.1 p (hp h))
    _ = _ := by rw [sum_add_distrib,← mul_sum]; simp


end FourthRep

namespace FourthRep
open Finset
theorem rep_iff {m : ℕ} (leB : m ≤ B) : BRep m ↔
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

@[simp] theorem unpack_pack (xs : List Window) : unpack (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp only [pack,unpack,List.map_cons,List.cons.injEq,true_and] at ih ⊢; exact ih

theorem strictFrom_eq {β : Type} (c : ℕ) (old : List Window) (ws after : List ℕ) (ret : List Window → β) :
    strictFrom c old ws after ret = ret (runFrom c old ws after) := by
  induction ws generalizing after ret with
  | nil => rfl
  | cons w ws ih => simp [strictFrom,runFrom,forceNats_eq,ih,FourthWinFast.build_eq]

theorem append_run (c : ℕ) (more prev after : List ℕ) :
    run c (more ++ prev) after = runFrom c (run c prev (fronts c more after)) more after := by
  induction more generalizing after with
  | nil => rfl
  | cons w more ih => simp only [List.cons_append,run,runFrom,fronts,ih]

theorem join (c : ℕ) (prev more before after : List ℕ) (old : Saved)
    (prior : old = pack (run c prev before)) (bounds : fronts c more after = before) :
    advance c old more after = pack (run c (more ++ prev) after) := by
  rw [advance,strictFrom_eq,prior,unpack_pack,append_run,bounds]

theorem complete (n c : ℕ) (ws : List ℕ) (opts : List (ℕ × ℕ)) (s : Saved)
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
theorem reach_iff_swaps (w : ℕ → ℕ) (v : ℕ) (L H : Finset ℕ) (sep : Disjoint L H)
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

theorem bounded (k c cap q : ℕ) (checked : checkBounds k c cap=true) (bound : q ≤ cap) :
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

theorem initial {down up : ℕ → ℕ} {H : Finset ℕ} {c j q : ℕ} (le : j ≤ c) :
    Mix down up ∅ H c j q ↔ Reach up H (c-j) q := by
  constructor
  · rintro ⟨a,sub,b,bh,_,balance,wt⟩
    have ha : a=∅ := subset_empty.mp sub
    subst a
    simp only [card_empty,add_zero,sum_empty,zero_add] at balance wt
    exact ⟨b,bh,by omega,wt⟩
  · rintro ⟨b,bh,size,wt⟩
    exact ⟨∅,by simp,b,bh,by omega,by simp;omega,by simpa using wt⟩

theorem zero {down up : ℕ → ℕ} {P H : Finset ℕ} {c q : ℕ} :
    Mix down up P H c 0 q ↔ Reach up H c q := by
  constructor
  · rintro ⟨a,_,b,bh,le,balance,wt⟩
    have ha : a=∅ := card_eq_zero.mp (by omega)
    subst a
    simp only [card_empty,add_zero,zero_add,sum_empty] at balance wt
    exact ⟨b,bh,balance.symm,wt⟩
  · rintro ⟨b,bh,size,wt⟩
    exact ⟨∅,empty_subset _,b,bh,by omega,by simpa using size.symm,by simpa using wt⟩

theorem step {down up : ℕ → ℕ} {P H : Finset ℕ} {p c j q : ℕ} (fresh : p ∉ P) :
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

theorem start {down up : ℕ → ℕ} {H : Finset ℕ} {c d : ℕ} {hi : List ℕ}
    (prev : ExactRows up H c d hi) : Exact down up ∅ H c d (reverseRows c hi) := by
  intro j q jBound qBound
  have idx : j < c+1 := by omega
  have get : lookup (reverseRows c hi) j=lookup hi (c-j) := by
    simp [reverseRows,lookup,List.getElem?_range idx]
  rw [get,prev _ q (by omega) qBound,initial jBound]

theorem one_step {down up : ℕ → ℕ} {P H : Finset ℕ} {c d p : ℕ} {old : List ℕ}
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

theorem high_exact (w : ℕ → ℕ) (c d : ℕ) (ps : List ℕ) (nd : ps.Nodup) :
    ExactRows w ps.toFinset c d (runRows w c d [1] ps) := by
  induction ps with
  | nil => simpa [runRows] using start_exact w c d
  | cons p tail ih =>
    rw [runRows,strictRows_eq,List.toFinset_cons]
    apply advance_exact (ih (List.nodup_cons.mp nd).2)
    simpa using (List.nodup_cons.mp nd).1

theorem low_exact (down up : ℕ → ℕ) (H : Finset ℕ) (c d : ℕ) (hi ps : List ℕ)
    (nd : ps.Nodup) (good : ExactRows up H c d hi) :
    Exact down up ps.toFinset H c d (runRows down c d (reverseRows c hi) ps) := by
  induction ps with
  | nil => simpa [runRows] using (start (down:=down) good)
  | cons p tail ih =>
    rw [runRows,strictRows_eq,List.toFinset_cons]
    apply one_step (ih (List.nodup_cons.mp nd).2)
    simpa using (List.nodup_cons.mp nd).1

private def highList (k : ℕ) := (List.range 132).filter (fun j => decide (k ≤ j))

theorem high_set (k : ℕ) : (highList k).toFinset=Limits.high k := by
  ext i
  simp [highList,Limits.high,Limits.low]

private def bitmap (k c cap : ℕ) : ℕ :=
  let d := cap-Limits.initial k
  let highs := runRows (Limits.up k) c d [1] (highList k)
  lookup (runRows (Limits.down k) c d (reverseRows c highs) (List.range k)) c

theorem evaluated (k c cap q : ℕ) (checked : Limits.checkBounds k c cap=true) (bound : q ≤ cap) :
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

theorem step (c d w : ℕ) (tab : List Window) (dense after : List ℕ)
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

theorem propagate (cost : ℕ → ℕ) (c d : ℕ) (start : List Window) (base : List ℕ) (items after : List ℕ)
    (prior : Corr c d start base (fronts c (items.map cost) after)) :
    Corr c d (runFrom c start (items.map cost) after) (Balanced.runRows cost c d base items) after := by
  induction items generalizing after with
  | nil => exact prior
  | cons i rest ih =>
    rw [List.map_cons,runFrom,Balanced.runRows,strictRows_eq]
    exact step c d (cost i) _ _ after (ih _ prior)

private def reverseTable (c : ℕ) (tab : List Window) := (List.range (c+1)).map (fun i => row tab (c-i))
private def reverseLimits (c : ℕ) (bounds : List ℕ) := (List.range (c+1)).map (fun i => limit bounds (c-i))

theorem reverse (c d : ℕ) (tab : List Window) (dense bounds : List ℕ)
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

theorem correlate (k c cap : ℕ) : Corr c (cap-Limits.initial k) (table k c cap)
    (Balanced.runRows (Limits.down k) c (cap-Limits.initial k)
      (Balanced.reverseRows c (Balanced.runRows (Limits.up k) c (cap-Limits.initial k) [1] (Balanced.highList k)))
      (List.range k)) (demand k c cap) := by
  apply propagate
  apply reverse
  apply propagate
  intro j q _ _ _
  cases j <;> simp [row,lookup,expanded,empty]

theorem captures (k c cap q : ℕ) (bound : q ≤ cap-Limits.initial k) :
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

theorem slice_bit (v start len i : ℕ) (hi : i<len) :
    (slice v start len).testBit i = v.testBit (start+i) := by
  simp [slice,Nat.one_shiftLeft,Nat.testBit_shiftRight,hi]

theorem add_slice (v start len : ℕ) :
    missingSum v (start+len) = missingSum v start + missingSum (slice v start len) len := by
  unfold missingSum
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [slice_bit _ _ _ _ (mem_range.mp hj)]

theorem pop_eq_sum (v len : ℕ) (small : (len+31)/32 < 4294967295) :
    FourthWinFast.pop len v = missingSum v len := by
  calc
    _ = missingCount (⟨0,v⟩ : Window) len := by
      rw [FourthWinFast.pop_eq]
      simp [missingCount]
    _ = missingSum (expanded (⟨0,v⟩ : Window)) len := FourthWindow.missing_eq _ _ small
    _ = _ := by simp [expanded]

theorem extend {v start len a b : ℕ} (prev : missingSum v start=a)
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

theorem covers {b len p : ℕ} (options : List ℕ) (checked : valid b len options=true)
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

theorem b0 {p : ℕ} (lo : 0 ≤ p) (hi : p < 32) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=0) (len:=32) [0,1,2,3,4,5,6,7] (by decide +kernel) lo hi large prime

theorem b32 {p : ℕ} (lo : 32 ≤ p) (hi : p < 64) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=32) (len:=32) [8,9,10,11,12,13,14] (by decide +kernel) lo hi large prime

theorem b64 {p : ℕ} (lo : 64 ≤ p) (hi : p < 96) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=64) (len:=32) [15,16,17,18,19,20] (by decide +kernel) lo hi large prime

theorem b96 {p : ℕ} (lo : 96 ≤ p) (hi : p < 128) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=96) (len:=32) [21,22,23,24,25,26,27] (by decide +kernel) lo hi large prime

theorem b128 {p : ℕ} (lo : 128 ≤ p) (hi : p < 160) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=128) (len:=32) [28,29,30,31,32,33] (by decide +kernel) lo hi large prime

theorem b160 {p : ℕ} (lo : 160 ≤ p) (hi : p < 192) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=160) (len:=32) [34,35,36,37,38,39] (by decide +kernel) lo hi large prime

theorem b192 {p : ℕ} (lo : 192 ≤ p) (hi : p < 224) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=192) (len:=32) [40,41,42,43,44] (by decide +kernel) lo hi large prime

theorem b224 {p : ℕ} (lo : 224 ≤ p) (hi : p < 256) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=224) (len:=32) [45,46,47,48,49,50] (by decide +kernel) lo hi large prime

theorem b256 {p : ℕ} (lo : 256 ≤ p) (hi : p < 288) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=256) (len:=32) [51,52,53,54,55,56,57] (by decide +kernel) lo hi large prime

theorem b288 {p : ℕ} (lo : 288 ≤ p) (hi : p < 320) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=288) (len:=32) [58,59,60,61,62] (by decide +kernel) lo hi large prime

theorem b320 {p : ℕ} (lo : 320 ≤ p) (hi : p < 352) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=320) (len:=32) [63,64,65,66] (by decide +kernel) lo hi large prime

theorem b352 {p : ℕ} (lo : 352 ≤ p) (hi : p < 384) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=352) (len:=32) [67,68,69,70,71,72] (by decide +kernel) lo hi large prime

theorem b384 {p : ℕ} (lo : 384 ≤ p) (hi : p < 416) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=384) (len:=32) [73,74,75,76] (by decide +kernel) lo hi large prime

theorem b416 {p : ℕ} (lo : 416 ≤ p) (hi : p < 448) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=416) (len:=32) [77,78,79,80,81,82] (by decide +kernel) lo hi large prime

theorem b448 {p : ℕ} (lo : 448 ≤ p) (hi : p < 480) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=448) (len:=32) [83,84,85,86,87,88] (by decide +kernel) lo hi large prime

theorem b480 {p : ℕ} (lo : 480 ≤ p) (hi : p < 512) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=480) (len:=32) [89,90,91,92,93] (by decide +kernel) lo hi large prime

theorem b512 {p : ℕ} (lo : 512 ≤ p) (hi : p < 544) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=512) (len:=32) [94,95,96] (by decide +kernel) lo hi large prime

theorem b544 {p : ℕ} (lo : 544 ≤ p) (hi : p < 576) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=544) (len:=32) [97,98,99,100,101] (by decide +kernel) lo hi large prime

theorem b576 {p : ℕ} (lo : 576 ≤ p) (hi : p < 608) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=576) (len:=32) [102,103,104,105,106,107] (by decide +kernel) lo hi large prime

theorem b608 {p : ℕ} (lo : 608 ≤ p) (hi : p < 640) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=608) (len:=32) [108,109,110,111] (by decide +kernel) lo hi large prime

theorem b640 {p : ℕ} (lo : 640 ≤ p) (hi : p < 672) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=640) (len:=32) [112,113,114,115,116,117] (by decide +kernel) lo hi large prime

theorem b672 {p : ℕ} (lo : 672 ≤ p) (hi : p < 704) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=672) (len:=32) [118,119,120,121,122] (by decide +kernel) lo hi large prime

theorem b704 {p : ℕ} (lo : 704 ≤ p) (hi : p < 736) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
  covers (b:=704) (len:=32) [123,124,125,126] (by decide +kernel) lo hi large prime

theorem b736 {p : ℕ} (lo : 736 ≤ p) (hi : p < 764) (large : 7 ≤ p) (prime : p.Prime) : ∃ j < 132, FourthQuotientCount.DAG.Audit.Data.atPrime j=p :=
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

theorem extend {c : Nat} {a x y : Saved} {ss : List Segment} {w h : List Nat}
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

theorem append_from (c : ℕ) (base : List Window) (more prev after : List ℕ) :
    runFrom c base (more ++ prev) after=runFrom c (runFrom c base prev (fronts c more after)) more after := by
  induction more generalizing after with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,runFrom,fronts,ih]

theorem checked_from {c : ℕ} {a z : Saved} {ss : List Segment} (chain : Chain c a ss z)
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

theorem reverse_pack (c : ℕ) (xs : List Window) : reverseSaved c (pack xs)=pack (BalancedWindows.reverseTable c xs) := by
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

theorem dense_bit (k c cap q : ℕ) (check : Limits.checkBounds k c cap=true) (bound : q≤cap) :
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

theorem corresponds (k c cap : ℕ) :
    BalancedWindows.Corr c (cap-Limits.initial k) (finalTable k c cap) (denseRows k c cap) (lastNeed k c cap) := by
  apply BalancedWindows.propagate
  apply BalancedWindows.reverse
  apply BalancedWindows.propagate
  intro j q _ _ _
  cases j <;> simp [row,lookup,expanded,empty]

private def upper (k c cap : ℕ) := shift (row (finalTable k c cap) c) (Limits.initial k)

theorem upper_bit (k c cap q : ℕ) (check : Limits.checkBounds k c cap=true) (bound : q≤cap) :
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
theorem heavy_rows (c width j q : ℕ) (ws : List ℕ) (old : List Window) (after : List ℕ)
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

theorem heavy_missing (n c j width base : ℕ) (ws : List ℕ) (old : List Window) (after : List ℕ)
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

theorem table_with_heavy (k c cap : ℕ) (ls hs : List Segment) (heavy lstart hstart : List ℕ)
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


theorem bit_slice (v offset start width j : Nat) (hj : j < width) :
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




namespace Balanced
open FourthQuotientCount
private def reverseRows (c : ℕ) (rows : List ℕ) := (List.range (c+1)).map (fun j => lookup rows (c-j))

private def runRows (w : ℕ → ℕ) (c d : ℕ) (seed : List ℕ) (ids : List ℕ) :=
  (ids.map w).foldr (FourthQuotientCount.advance c d) seed

theorem runRows_cons (w : ℕ → ℕ) (c d : ℕ) (seed : List ℕ) (i : ℕ) (xs : List ℕ) :
    runRows w c d seed (i::xs)=FourthQuotientCount.advance c d (w i) (runRows w c d seed xs) := rfl
end Balanced

namespace R84PivotRank
open FourthQuotientCount

private def mergeRows (x y : List ℕ) : List ℕ :=
  (List.range 8).map (fun k => lookup x k ||| lookup y k)

private def keepRow (xs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range 8).map (fun j => if j = k then lookup xs k else 0)

private def ref (cap : ℕ) (seed : List ℕ) : List ℕ → List ℕ
  | [] => seed
  | w::ws => FourthQuotientCount.advance 7 cap w (ref cap seed ws)

theorem ref_append (cap : ℕ) (seed xs ys : List ℕ) :
    ref cap seed (xs++ys) = ref cap (ref cap seed ys) xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,ref,ih]

theorem advanced (cap w : ℕ) (rows : List ℕ) (k : ℕ) (hk : k≤7) :
    lookup (FourthQuotientCount.advance 7 cap w rows) k =
      FourthQuotientCount.newCell cap w rows k := by
  simp [FourthQuotientCount.advance,lookup,List.getElem?_range (show k<8 by omega)]

theorem merged (x y : List ℕ) (k : ℕ) (hk : k≤7) :
    lookup (mergeRows x y) k = (lookup x k ||| lookup y k) := by
  simp [mergeRows,lookup,List.getElem?_range (show k<8 by omega)]

theorem kept (rows : List ℕ) (k j : ℕ) (hj : j≤7) :
    lookup (keepRow rows k) j = if j=k then lookup rows k else 0 := by
  simp [keepRow,lookup,List.getElem?_range (show j<8 by omega)]

theorem ref_congr (cap : ℕ) (left right ws : List ℕ)
    (same : ∀ k≤7, lookup left k = lookup right k) :
    ∀ k≤7, lookup (ref cap left ws) k = lookup (ref cap right ws) k := by
  induction ws with
  | nil => exact same
  | cons w ws ih =>
    intro k hk
    simp only [ref,advanced _ _ _ _ hk]
    cases k with
    | zero => simpa only [FourthQuotientCount.newCell] using ih 0 (by decide)
    | succ k =>
      simp only [FourthQuotientCount.newCell,ih (k+1) hk,ih k (by omega)]

theorem ref_merge (cap : ℕ) (left right ws : List ℕ) :
    ∀ k≤7, ∀ q≤cap,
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
  mergeRows (keepRow rows 0) (mergeRows (keepRow rows 1) (mergeRows (keepRow rows 2) (mergeRows (keepRow rows 3) (mergeRows (keepRow rows 4) (mergeRows (keepRow rows 5) (mergeRows (keepRow rows 6) (keepRow rows 7)))))))

theorem projected_eq (rows : List ℕ) (k : ℕ) (hk : k≤7) :
    lookup (projected rows) k = lookup rows k := by
  unfold projected
  simp only [merged _ _ _ hk,kept _ _ _ hk]
  interval_cases k <;> simp

theorem seeded_partition (cap : ℕ) (seed upper : List ℕ) (q : ℕ) (bound : q≤cap) :
    (lookup (ref cap seed upper) 7).testBit q =
      ((lookup (ref cap (keepRow seed 0) upper) 7).testBit q ||
       (lookup (ref cap (keepRow seed 1) upper) 7).testBit q ||
       (lookup (ref cap (keepRow seed 2) upper) 7).testBit q ||
       (lookup (ref cap (keepRow seed 3) upper) 7).testBit q ||
       (lookup (ref cap (keepRow seed 4) upper) 7).testBit q ||
       (lookup (ref cap (keepRow seed 5) upper) 7).testBit q ||
       (lookup (ref cap (keepRow seed 6) upper) 7).testBit q ||
       (lookup (ref cap (keepRow seed 7) upper) 7).testBit q) := by
  have agree := ref_congr cap (projected seed) seed upper (projected_eq _) 7 (by decide)
  rw [← agree]
  simp only [projected,ref_merge _ _ _ _ 7 (by decide) q bound] <;> ac_rfl

theorem ref_run (cap : ℕ) (seed ws : List ℕ) :
    ref cap seed ws = _root_.Balanced.runRows id 7 cap seed ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [ref, _root_.Balanced.runRows_cons, ih]; rfl

private def branch (cap k : ℕ) (lo hi : List ℕ) (q : ℕ) : Bool :=
  (lookup (ref cap (keepRow (_root_.Balanced.reverseRows 7 (ref cap [1] lo)) k) hi) 7).testBit q

theorem split (cap : ℕ) (lo hi : List ℕ) (q : ℕ) (bound : q≤cap) :
    (lookup (_root_.Balanced.runRows id 7 cap
      (_root_.Balanced.reverseRows 7 (_root_.Balanced.runRows id 7 cap [1] lo)) hi) 7).testBit q =
      (branch cap 0 lo hi q || branch cap 1 lo hi q || branch cap 2 lo hi q || branch cap 3 lo hi q || branch cap 4 lo hi q || branch cap 5 lo hi q || branch cap 6 lo hi q || branch cap 7 lo hi q) := by
  rw [← ref_run, ← ref_run]
  exact seeded_partition cap _ _ q bound

end R84PivotRank
namespace R84Dense
open FourthQuotientCount FourthWindow FourthExchange
private theorem run_eq (f : ℕ → ℕ) (c cap : ℕ) (s xs : List ℕ) :
    FourthExchange.Balanced.runRows f c cap s xs = _root_.Balanced.runRows f c cap s xs := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [FourthExchange.Balanced.runRows,FourthQuotientCount.strictRows_eq,
        _root_.Balanced.runRows_cons,ih]

private theorem map_run (w : ℕ → ℕ) (c cap : ℕ) (s xs : List ℕ) :
    _root_.Balanced.runRows w c cap s xs = _root_.Balanced.runRows id c cap s (xs.map w) := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp only [List.map_cons,_root_.Balanced.runRows_cons,id_eq,ih]

private theorem modelRows (k c b : ℕ) :
    PureReverse.denseRows k c b =
    _root_.Balanced.runRows id c (b-Limits.initial k)
      (_root_.Balanced.reverseRows c
        (_root_.Balanced.runRows id c (b-Limits.initial k) [1] (PureReverse.lowWs k)))
      (PureReverse.highWs k) := by
  unfold PureReverse.denseRows PureReverse.lowWs PureReverse.highWs
  rw [run_eq,run_eq,map_run (Limits.up k),map_run (Limits.down k)] <;> rfl


end R84Dense
namespace Sparse84
open Finset FourthQuotientCount
open FourthQuotientCount.DAG.Audit.Data
open scoped Classical

private def clipped (w : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, lo, hi => if lo=0 ∧ 0<hi then [0] else []
  | [], _+1, _, _ => []
  | p::ps, k+1, lo, hi =>
    clipped w ps (k+1) lo hi ++
      (if w p < hi then (clipped w ps k (lo-w p) (hi-w p)).map (·+w p) else [])

private theorem clipped_iff (w : ℕ→ℕ) (ps : List ℕ) (distinct : ps.Nodup) (k lo hi q : ℕ) :
    q∈clipped w ps k lo hi ↔ lo≤q ∧ q<hi ∧ Reach w ps.toFinset k q := by
  induction ps generalizing k lo hi q with
  | nil =>
    cases k with
    | zero =>
      rw [empty_card]
      by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,h] <;> omega
    | succ k =>
      have empty : ¬Reach w ([] : List ℕ).toFinset (k+1) q := by
        rintro ⟨s,sub,card,_⟩
        have e : s=∅ := Finset.subset_empty.mp (by simpa using sub)
        simp [e] at card
      have emptySet : ¬Reach w (∅ : Finset ℕ) (k+1) q := by
        simpa only [List.toFinset_nil] using empty
      simp only [clipped,List.not_mem_nil,List.toFinset_nil,emptySet,and_false]
  | cons p ps ih =>
    cases k with
    | zero =>
      rw [empty_card]
      by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,h] <;> omega
    | succ k =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
      have outside : p∉ps.toFinset := by simpa using fresh
      simp only [clipped,List.mem_append,List.toFinset_cons,reach_step outside]
      have skip : q∈clipped w ps (k+1) lo hi ↔
          lo≤q ∧ q<hi ∧ Reach w ps.toFinset (k+1) q := by
        apply ih
        exact tail
      have withHead (v : ℕ) : v∈clipped w ps k (lo-w p) (hi-w p) ↔
          lo-w p≤v ∧ v<hi-w p ∧ Reach w ps.toFinset k v := by
        apply ih
        exact tail
      rw [skip]
      by_cases valid : w p<hi
      · simp only [if_pos valid,List.mem_map,withHead]
        constructor
        · rintro (⟨low,up,miss⟩ | ⟨v,⟨low,up,found⟩,eq⟩)
          · exact ⟨low,up,Or.inl miss⟩
          · refine ⟨by omega,by omega,Or.inr ⟨by omega,?_⟩⟩
            rwa [show q-w p=v by omega]
        · rintro ⟨low,up,miss|⟨large,found⟩⟩
          · exact Or.inl ⟨low,up,miss⟩
          · exact Or.inr ⟨q-w p,⟨by omega,by omega,found⟩,by omega⟩
      · simp only [if_neg valid,List.not_mem_nil,or_false]
        constructor
        · rintro ⟨low,up,found⟩
          exact ⟨low,up,Or.inl found⟩
        · rintro ⟨low,up,found|⟨large,_⟩⟩
          · exact ⟨low,up,found⟩
          · omega

private theorem relative_count (P : ℕ→Prop) (xs : List ℕ) (a width support missing : ℕ)
    (law : ∀ q, q∈xs ↔ a≤q ∧ q<a+width ∧ P q)
    (computed : xs.toFinset.card=support) (tally : support+missing=width) :
    ((range width).filter (fun i => ¬P (a+i))).card=missing := by
  let shift : ℕ ↪ ℕ := ⟨(a+·), by
    intro x y same
    change a+x=a+y at same
    omega⟩
  have same : ((range width).filter (fun i => P (a+i))).map shift = xs.toFinset := by
    ext q
    rw [List.mem_toFinset,law]
    constructor
    · intro h
      obtain ⟨i,hit,rfl⟩ := mem_map.mp h
      obtain ⟨bound,yes⟩ := mem_filter.mp hit
      change a≤a+i ∧ a+i<a+width ∧ P (a+i)
      exact ⟨by omega,by have := mem_range.mp bound; omega,yes⟩
    · rintro ⟨lo,hi,yes⟩
      have eq : a+(q-a)=q := by omega
      refine mem_map.mpr ⟨q-a,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
      · simpa only [eq] using yes
      · exact eq
  have known := congrArg card same
  rw [card_map,computed] at known
  have both := Finset.card_filter_add_card_filter_not (s:=range width) (fun i => P (a+i))
  rw [known,card_range] at both
  omega


open FourthWindow FourthWindowCheckpoint FourthWindowWitness FourthExchange FourthExchange.Numeric
private theorem public_rep (q : ℕ) (bound : q < 1417710524) :
    (FourthRep.Reach 3 q ∨ FourthRep.Reach 68 q) ↔ FourthRep.BRep (240*q+84) := by
  have within : 240*q+84 ≤ FourthRep.B := by
    change 240*q+84≤340250525752
    omega
  have qbound : q≤FourthRep.B/240 := by
    change q≤1417710523
    omega
  constructor
  · rintro (lo|hi)
    · exact (FourthRep.rep_iff within).mpr ⟨81,by decide,3,by decide,q,qbound,by omega,lo⟩
    · exact (FourthRep.rep_iff within).mpr ⟨16,by decide,68,by decide,q,qbound,by omega,hi⟩
  · intro represented
    obtain ⟨e,he,k,hk,t,ht,eq,found⟩ := (FourthRep.rep_iff within).mp represented
    simp only [FourthRep.offsets, mem_insert, mem_singleton] at he
    have choices : (k=3 ∧ t=q) ∨ (k=68 ∧ t=q) := by
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl found
    · exact Or.inr found



private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total


private def smallCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x ∈ xs then smallCount xs else smallCount xs + 1

private theorem smallCount_eq (xs : List ℕ) : smallCount xs = xs.toFinset.card := by
  induction xs with
  | nil => simp [smallCount]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · have mem : x ∈ xs.toFinset := List.mem_toFinset.mpr h
      simp [smallCount, h, ih, Finset.insert_eq_of_mem mem]
    · have absent : x ∉ xs.toFinset := fun m => h (List.mem_toFinset.mp m)
      simp [smallCount, h, ih, Finset.card_insert_of_notMem absent]

private def half (k : ℕ) (b : Bool) (xs : List ℕ) : List ℕ :=
  xs.filter fun x => x.testBit k == b

private theorem half_mem (k : ℕ) (b : Bool) (xs : List ℕ) (x : ℕ) :
    x ∈ (half k b xs).toFinset ↔ x ∈ xs ∧ x.testBit k = b := by
  simp [half]

private def tally : ℕ → List ℕ → ℕ
  | 0, xs => smallCount xs
  | k + 1, xs => tally k (half k false xs) + tally k (half k true xs)

private theorem tally_eq (k : ℕ) (xs : List ℕ) : tally k xs = xs.toFinset.card := by
  induction k generalizing xs with
  | zero => exact smallCount_eq xs
  | succ k ih =>
    have disj : Disjoint (half k false xs).toFinset (half k true xs).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hl hr
      have l := ((half_mem k false xs x).mp hl).2
      have r := ((half_mem k true xs x).mp hr).2
      simp [l] at r
    have cover : (half k false xs).toFinset ∪ (half k true xs).toFinset = xs.toFinset := by
      ext x
      rw [Finset.mem_union, half_mem, half_mem, List.mem_toFinset]
      cases x.testBit k <;> simp
    change tally k (half k false xs) + tally k (half k true xs) = _
    rw [ih, ih, ← Finset.card_union_of_disjoint disj, cover]

private def costs : Array ℕ := #[ 10,61,119,348,543,1166,2947,3848,7809,11774,14245,20332,32877,50489,57691,83963,105882,118326,162292,197743,261426,368872,433585,468962,546165,588159,679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818,3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491,11458577,12280398,13595036,14055844,16538025,18176960,19934794,21817143,22473252,24530581,25978498,26726033,30708545,37011975,38978966,39991354,42075163,50015053,53741324,60409697,61814515,64697512,69209634,75588028,80653661,85969737,89656928,95408521,103502487,107737340,116595554,128423603,130893217,143779788,146467188,154755766,160473625,169345680,181741270,188188231,191475284,198178383,219346552,234371394,242166869,258339575,266723142,279679019,307000902,311742141,356925699,373025107,401060175,418622279,436754938,442928057,461840496,494699149,515237580,536408990,543609010,565644440,588343089,603850478,611718133,660550758,703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613,949950439,1006145595,1052867449,1113536148,1163928766,1202831123,1242700611,1269825410,1325404700,1368271485,1397421386 ]
private def cost (i : ℕ) : ℕ := costs[i]?.getD 0
private def ids := List.range 132

private theorem same_costs : ids.all (fun i => decide (cost i=weight i))=true := by decide +kernel

private theorem reach_costs (k q : ℕ) : Reach cost (range 132) k q ↔ Reach weight (range 132) k q := by
  have eq (s : Finset ℕ) (sub : s⊆range 132) : (∑ i ∈ s,cost i)=(∑ i ∈ s,weight i) := by
    apply sum_congr rfl
    intro i hi
    exact of_decide_eq_true ((List.all_eq_true.mp same_costs) i (List.mem_range.mpr (mem_range.mp (sub hi))))
  constructor
  · rintro ⟨s,sub,card,total⟩
    exact ⟨s,sub,card,(eq s sub).symm.trans total⟩
  · rintro ⟨s,sub,card,total⟩
    exact ⟨s,sub,card,(eq s sub).trans total⟩

private def candidates (a b : ℕ) := clipped cost ids 3 a b
private def represented (q : ℕ) : Prop := OMA.S_oeis_a121571.Rep (240*q+84)



open FourthWindow FourthExchange
private theorem lower_support (q a w : ℕ) :
    q∈candidates a (a+w) ↔ a≤q ∧ q<a+w ∧ FourthRep.Reach 3 q := by
  have memberships := clipped_iff cost ids List.nodup_range 3 a (a+w) q
  have set_ids : ids.toFinset=range 132 := by
    ext i
    simp [ids]
  rw [set_ids,reach_costs,← MixedRowPackage.index_iff] at memberships
  exact memberships

private theorem subtract_filter (P L : ℕ→Prop) (a width support miss bits : ℕ)
    (meaning : ∀ i<width, P (a+i) ↔ L (a+i) ∨ bits.testBit i=true)
    (correction : ((range width).filter (fun i => L (a+i) ∧ bits.testBit i=false)).card=support)
    (high : ((range width).filter (fun i => bits.testBit i=false)).card = miss+support) :
    ((range width).filter (fun i => ¬P (a+i))).card=miss := by
  let actual := (range width).filter (fun i => ¬P (a+i))
  let extra := (range width).filter (fun i => L (a+i) ∧ bits.testBit i=false)
  let highMissing := (range width).filter (fun i => bits.testBit i=false)
  have joined : actual ∪ extra = highMissing := by
    ext i
    simp only [actual,extra,highMissing,mem_union,mem_filter,mem_range]
    by_cases inside : i<width
    · rw [meaning i inside]
      cases flag : bits.testBit i <;> simp [flag,inside] <;> tauto
    · simp [inside]
  have apart : Disjoint actual extra := by
    apply disjoint_left.mpr
    intro i missP low
    obtain ⟨within,absent⟩ := mem_filter.mp missP
    exact absent ((meaning i (mem_range.mp within)).mpr
      (Or.inl (mem_filter.mp low).2.1))
  have sum := (card_union_of_disjoint apart).symm.trans (congrArg Finset.card joined)
  change actual.card+extra.card=highMissing.card at sum
  have cv : extra.card=support := correction
  have hv : highMissing.card=miss+support := high
  rw [cv,hv] at sum
  exact Nat.add_right_cancel sum

private theorem difference_page (a width bits count guess miss : ℕ)
    (meaning : ∀ i<width, represented (a+i) ↔ FourthRep.Reach 3 (a+i) ∨ bits.testBit i=true)
    (safe : (width+31)/32<4294967295)
    (high : FourthWinFast.pop width bits=count)
    (corrected : tally 12 ((candidates a (a+width)).filter (fun q => !(bits.testBit (q-a))))=guess)
    (net : count=miss+guess) :
    ((range width).filter (fun i => ¬represented (a+i))).card=miss := by
  have pure : ((range width).filter (fun i => bits.testBit i=false)).card=count := by
    rw [← high,SevenCount.Tally.pop_eq_sum _ _ safe,Finset.card_filter] <;> rfl
  let L (q : ℕ) := FourthRep.Reach 3 q ∧ bits.testBit (q-a)=false
  let xs := (candidates a (a+width)).filter (fun q => !(bits.testBit (q-a)))
  have exact_support (q : ℕ) : q∈xs ↔ a≤q ∧ q<a+width ∧ L q := by
    change q∈((candidates a (a+width)).filter (fun q => !(bits.testBit (q-a)))) ↔ _
    simp only [L,List.mem_filter,lower_support]
    cases bit : bits.testBit (q-a) <;> simp [bit] <;> tauto
  have card_xs : xs.toFinset.card=guess := (tally_eq 12 xs).symm.trans corrected
  have shifting :
      ((range width).filter (fun i => FourthRep.Reach 3 (a+i) ∧ bits.testBit i=false)).card=guess := by
    let adjust : ℕ ↪ ℕ := ⟨(a+·), by
      intro x y same
      change a+x=a+y at same
      omega⟩
    have sets : ((range width).filter (fun i => FourthRep.Reach 3 (a+i) ∧ bits.testBit i=false)).map adjust =
        xs.toFinset := by
      ext q
      simp only [mem_map,mem_filter,mem_range,List.mem_toFinset,exact_support,L]
      constructor
      · rintro ⟨i,⟨room,reach,missBit⟩,rfl⟩
        change a≤a+i ∧ a+i<a+width ∧ FourthRep.Reach 3 (a+i) ∧ bits.testBit (a+i-a)=false
        exact ⟨by omega,by omega,reach,by simpa only [Nat.add_sub_cancel_left] using missBit⟩
      · rintro ⟨above,below,reach,missBit⟩
        have back : a+(q-a)=q := by omega
        exact ⟨q-a,⟨by omega,by simpa only [back] using reach,missBit⟩,back⟩
    exact (card_map.symm.trans (congrArg Finset.card sets)).trans card_xs
  exact subtract_filter represented (FourthRep.Reach 3) a width guess miss bits meaning shifting (pure.trans net)


end Sparse84

namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
open Finset FourthQuotientCount FourthWindow FourthExchange
open scoped Classical
private def lowWeights : List ℕ := [0,2882997,4287815,10956188,14682459,22622349,24706158,25718546,27685537,33988967,37971479,38719014,40166931,42224260,42880369,44762718,46520552,48159487,50641668,51102476,52417114,53238935,53634021,54393456,56438681,58163182,58421935,58916312,59152248,60225499,60419905,60965241,61456694,61756213,62165957,62531322,62643827,63142091,63229698,63470429,63613576,64018148,64109353,64151347,64228550,64263927,64328640,64436086,64499769,64535220,64579186,64591630,64613549,64639821,64647023,64664635,64677180,64683267,64685738,64689703,64693664,64694565,64696346,64696969,64697164,64697393,64697451,64697502]
private def highWeights : List ℕ := [1332723874,1303573973,1260707188,1205127898,1178003099,1138133611,1099231254,1048838636,988169937,941448083,885252927,842019101,810575289,790071984,730718989,721135767,692905135,665442050,647552803,638732472,595853246,547020621,539152966,523645577,500946928,478911498,471711478,450540068,430001637,397142984,378230545,372057426,353924767,336362663,308327595,292228187,247044629,242303390,214981507,202025630,193642063,177469357,169673882,154649040,133480871,126777772,123490719,117043758,104648168,95776113,90058254,81769676,79082276,66195705,63726091,51898042,43039828,38804975,30711009,24959416,21272225,15956149,10890516,4512122]
private def mask1 : ℕ := 0xcb94508b321ca36c9f11d0e1800a830ec09115410a2a953a14db5702760d3e110be47361c20dd1ef226419e11738308b533c05dc147d7c27a573e69c971274281c021a6c1f338f92de0aa961955044d9904938a1665a7382bd92f920c67ca38309a3483769414925563d218979e300f1631122801116d1c221090d02db23ad97264c33010127580c88f80890f81068e402030db98931d38664ceb07e2b438f59805a920567e40a25aba6dc344b9ba6334b3664d344d782018810615384408a3ede21d21bc03e11a06ab972432c518d91608028a25111718b852bbb04a06d714403551e4c66942652c1c411e9b6b29070d6f02525bf6481670a38b329dfb1e1c7a55580dd5a93e7354bc0a4222c3b148d48286d6e5d2dca2e84aa24ad27187d895f11b27d86b0a7317ca161ee8c2728036ef46104c55eb74d0a4030037435a17cc4540aad098125571c25860cd22693fd2dc83a4cde6ec222224db837d50ea48824ac03b24d9b7a4220398db5cd197252d04b89d12e974a08e61e254e078719a06c2015e9ecd0a600622bb8fe0040e298960ef0a4904371144e9fdc9f68cb21f45c42d4a4e858839a7099b766d401ef38888c8586c9660073086e8a3a4e41349c1af82823082cab2dd016b2325aa3e222cd3b54d2a80d711b0a0863e90f215b317786f10b68634f38b415c903c892364652f0ca21bb852a0c712d5f991c401b25693e8404287a2e532e8d5c80f10e81992664fae44f52c1b4825a83c0458c0e386b30c3086461faed0da0a1c27d0421b6445cd2ac2f010589a61a243d609548d8180b8b30f2819309a84a844421d18888400e395a032f3a540d112423e946b17629e188608c36679aaf4f8a5e711249bbd6504a67d8915c559afbcfb1823cab5528a0469a6b269eb488756a487a3a90111c7946acd503d3c6255496001d86a29de2112f874dc79a31ea5e8ee0a2e032c9d8a304654a6265aa3c7b0d96adc692322351b200e374a5e0e22c903ec58e0009a8265806e0f1036c0000070c128fcaea49f84e277c7453d221025fb2e823089a42aabfc7d103c0210bb4b353bc83742101a74c013d0f23a4d90a84f515c1e821873b826d92663daee57a897d453c9b5a46e90eb1cea9ec916509311980a822509ead80f40a9c019291194c6b90d5858574d13227a1c9815207a0a3ef68652a5107551f325d01a9b0330aa823d481a22984ae10c9170ad946c128da7248344d232ab91ec2e9ea7b3420cb407e70e0e301a4ebe73a128c04ae462648da47b4ac7f73535c532e69d2917638aa05220e3a005c8ab024d2bae15061e333638979e7544da16f0de66f12c39f305305d895f1d315975ce9a67feb4451a430209e318bd641fe7ac4592de0a70de07fe13c202c3d315215b448613b09a997804b7c41900a0d038315b6294a24166b6478874667a0ac951f423533aa7832c08d0440a9e2b0dc61221ff2db173f6d0266fd0c6c9d64440547576f0b0c7b0308411a56952e1e399c59640c58832c65045842503b7a234c61b78a0284736c28529a0cbbe0e1b45d0449480a042b144082beeecde003db6796f85952d23f5809043a3c58229143af1c79cb24ed8760e984355d1f9cb1f2e9a00af5c2228f17bd5438febd1a689d86998194184b1d59c3c7f4683a0c3002fa44d21a2e4c630824ea0b983ec61b06cd5886282e1ab208f84f1067a11582bcc1fe7b6212d19e488ce8ccc8464952705c63ea4c9235c3a34d94acea469c5dae913a73b8c0d90b7908e24a0325260547c0aab89749d76615077a7f843415e2f6c2405a0c330b19b004754ff92158143aff18004d00113eaab1398812cc5277a210564c30268453c645a40cd6ab84d80064a536471a6f0c049401945c6231a70c81830f76e8621595947d741b008d543897f0d109214f28662fa28a01e4ba1710ca93a4c9e865005c929aa640912e096a2268010e08015026d52458d104910450820808087a5135200c1d6e843005e7c662088d788298ec0876c7588e01990170a7028a7188ad216100210cb3840722f4c7621283220c29f26d50a036494f08b62091d02bc331279721e4ac436cc450f6914d3c0310a32e44d41044e2a9daa1c2b5e1df18435077c2ab5f1a4ee254151080c852780be81a410a00942aa2a51554f502109de8d84564ea18bc4348139db14fa209d4711601cc0482386bb43c52d06dc0d6c36db247b0532e6592693b68af2092d97040c6c0b500885601752594464f960b9ad98d31260951a3587170e310a0ad092104335628f0672a241013082e96067cbf078d4715b65b26298240b234bb8c1182c966d8bb2e508c37c0a10cf98120fa1bd96902ca5ca41342fa11c670c335115f6879303a0693acc1b3f4f0020ca20e41458d5112020810040cc96c32e251389850c13088003348701519ab4dd04e3c4317851dd4400a517c51c150550841025de70bed0112418802d5b0e7317f3f790643030e202776b6d804ee02e48b313121aaa1a54043af11a12b10cd3360b524adbb21e80de641c3257898f0d9213c587b2d38c622443ce81824ce5c848358c6a8bb4a181304009e4c870f899e6b0dc0352da11ae0e241a3cce1cc30a8a23c38d646ec3ae81b176a4f082c3b452466c89af52bab009453f8c0f078f08229c89d12cb10cd758101990224e340dbd063ec38e80df8e310b1441adbc3f356ec7318403252c559e21d05ea0eb500c3bc64f900310438587c144a440ae989628f5ff09b280d891204b8482a42520d821cd21140ca38420805c691addaef945f05be5562d15802753255cb0ccadd0812a9b4568336631269e2d0a64410a4962653d8c31dc903249b704b83d0c896a681b19c54db88d7ba12cca0e30614d7c9eefe2722eb2188f032ce9fa4859ee59ea1d622a924c03ac9d01f815c35fc16a5dd2cf5baa5145847e5b7106819f01504c7ddec8c4b273b8b9a70a89408063a006702e63702384889c8d3c303386bc81c5e00bf21022642486cd4a7541918693a61892f4acec3721d056003a12349441523000131d4d4f33e88e103d95d48e50489d80ed404b0d417d44d67ac3d206c83d1005214589b1143f2434887088f8734b131490d93a71409a8b072656a22414665512c8386287abd153bbe079912ce7a87c8948e18072460156103d0651db09c74b807430a24dac79728b8824bc350ee08b91002278de01f17999ac04df14520131cdb208570bb148415f4b603c8f4e206132158c2ece8d9f504f040501626111c9a327ad4aaa2980983c3a550e3000d17617d06c80da7040138c186d84490421cd5d0433622f9a430e3a680d760db1442403302f3a9fc55826ed98c60772423b3940468560979484e66a8ccc5100c46b5bb516558269c0223f9bebc02aa000c2025f9001e5e087ccbf4429fe4ed0c40e2a06c890195c1f648d31ed1cadd024011b83dc3d23bae10137044809409c47f0e479724cd96288f22f684ab2d5522b50240318c02972050880190acb18edb1451491060ba34183c970e20aa14ab8aca44553bae19d25104904c6b25d678142c1bf0486074203340099134592e202a297e45960dd114811282c51c7ad69b00e8eebaa4a1740b4291a068ceeaab0358ac94e48271041b18152951919484428927641ec08ce16d27fa40c5c258a55ad7ca610749c322088cd42e63e5ee63541c6b4e30a8dce62f20d2ac405c88ab6319917750401517548679a4541344facd4dd21b360d2085c866f4ff3212f1a87dd818bda413126a1e99a50aec0b01dad4dc1a93ab01e885f2510fa101c82aaac0ae4088744550058c23620ca0261fa399cec0f0cb7c341929c4304304dba6a0847e1354f3eca205f06a9c09404d130c0b980f068e61eeeda43162c2a9615cf02c41b7807b1fe96234d25a00cf126069409a0e1278764188c86665e6774d942ec5fb4508122fd94626b220e808730ed94039c27c012722d1962d8836d3b2ace9a3565da74591886a0b9a485206549a2b0b3a5f4d71a9fb4670e9aeeac92c4ed80204110c484ae812225b926c160ebb640872d443d5bd112c369e6ef1e447b016f20c36eb9a718ebc4a0c00a872855d8d2ba2864972fa600b2d4c929905c92ce45b1a6d1eb5489c82494156e025586d15cdd549499ce20100126130ce8a6423b548c0ca02a07ba2ce2124d0c3fe01e340f0a87d8b0086807208b1d485c80e613e0c60362c971e24900d0d5b45b32114074b00df6a8dc86e0b0151d7bd269aa28e300721c7eac03f44822401481111e85b2c8b5e7fdd54c2c324c3dc0008d0e78832d9213561d02400a8902f9c56202bd30f475d11102a856616233943f957c47b8598ca8ed223048a111182e2de9a441c13e641c72c6ba320d5065bc800441e220cb94588c8a479376c0da47b5ab4d734b2b6204c083d4f97463bf62401f02a4c706cc73f0ced2a82932f8dada84593336101f00430491c0b25244004b017a9ee0e3113b5c3984a6beb2c398648834123043ca580e519d1e19490082bda2dd18ca1c278929a1717ea791e4c74c1812ee10058c13845d6a30e7846c8062d9b4a4ca026c0d221086f59c212810931b5d2007c6abc38c93e693cf18c79b3c13a9d58230d191dc822d5f8b02352ea104bc3ea51a5388c245608214e83a6c8228030490279246cfb02b0097f1939f58505755c720cb0d36834bcd7e30dd14b458e3dc418eef45a8731dd98fc2a20693ce4ce900a61924622d90830053ac038025427bb186511c2847846104440098201499bec8926f239c08560b401306de8ff0ecc34340ebeff28127b39d2707220339cc18d9c3351a15904bece49a2c596147885b6fd0963bf12531ae3ecffb8b60ba4bb9b1168113720026ed5002cdc0354c626488a04a138404d52dc44774a11d469090e68a1048b5e2216c02500230a712db0e8eb31dc02e00362fcac5e3428fcf140c9cb7663c33065154e85500b40c81ed1b3005932d88c943cb59a4fb71e18d26cc330948a6d17942e90115064d3d48002ce554257418dd09f418a8081f2939d23a1468401626ef8420ab6c146c3821ad49912489268f64fe47f93188b14940414b5c8775f63851048cccccd31a71775119e09588ac60f8a68e338602042b558b04fb5250c4c06c17ea59086519723f62e2b8c38631eaec463ac0285844c624c2f99082c706f1d754e113e8ef826411a48d50620a21aecacc20f4564b0c3d3651db02a20c5e5b852ca72608643e4ee905e9823c657f00809c620f23618e438920d2345766f1444c1208348d00525adb8dc2dc8008045ae524c8df46b69140854dc9a56004e31362730a80fc3c53e39a2016a9896d30701385b082502e589eaccdb740893fb67e422c9b2819c0f3cc5474ea905a86829fc19b5e58d7e5e91781e910ec1425ff124d079054b92d04e34c074e3641ac4df82203984d00536a40fb3671f9622dd4510e6e6a160e1e398136c063456c1125c44a05b286ddef6070146e8c2d4e88608b174a8eb5ec41830c442e77e00121a926ccba67915c0f59a3d4c12ffcb936601b0847086fdf8cc900d1084be210f102328062113931c0dce24dc2215d96849361314cd28118350c5218ace2252a9932c3867c4266190a80c937a45245c5f172e8290682903549d6300828449dab5b204c94e51c608651888c61ea59861dc768a43a47b02ec8502f2fbb31c33e2c72e2645804d15301a4e917c69a471693041869ed53816cc0c57411202bba31d0352b1a884a70b528b3906e0c7fc09c33ba82f93820ac75062f8b2519fa2704546718b2049d9604790760113e6d0ff28680826d21f4fe404cd0de1dd9550538a586020f5099a987b79721cd8c02846283345fdd52710012469ae8502511518470a8fa279a855b36e64977c91a808ae77869ef4e5506b2f6b1e05cf125b4a71ce98e64961223b864cc4449aca1c976771bc19071d06c869e7119904cdb6403f7b09bc38a889a0492fc06aa72e51a896679e2b2039e6083de9c9c1166b023fa77e8445ec6cd04d73579c6e121d6fba2ad623089070c93340d76b6851894896048e8c2068a8e1c358328be680e24151a46c61b78698d82f448842a5a89e25a5398394748d2a668161c9c26e49d2ec1a0ca85d10f85b89ec0f414470ca4c870613a13f038864d479010514ba80c2083403299174f160f2565236193690c87d16e04431c01141e22e55385dd427345977315504cd06300395910cb0960320cd022689b7a943f6374266f0a02880c83046f5419e83d48367b003266f9b80970bab0c0972812a4ad081036c3c438a3ca3352a9c382af923c03f0f4150566cc0666fc5088d451a0583a44057bb909c70c6926898c589ec425aa24108aa2d1f5070ca02c851610830a0a991205b0978930241b000811418981ee93e3374898764632888834a6594cb1ac26061ab6a79a318e813013f10812cea34790a3b516c8725f70b9504b0150511cc47bee7510083b80570290eed9eeae98ba01003500ce546d9001cd44eaef0f0ca10cec7b20eda03a21b0684990e999d9027b32c01306304029c0324d9c0a668b29813f91312d086504b8c7f0b1143000de648399ab798e20219325be58009e9b3468c851e953aca5b31083524c92009ed506185b409a8e529382a1ab30ee06689ac59a2dd8a680321862d8e230174110ec88660298396cd386a91f49450ca8fbb5ac6cc84782845a174625d01c81025462812300320090c18c41c62c2f815ac129c70f334c08fa89133debe506b3baf2497405571328bbc77f178e9b861d6e84698960ab8fb188500e895b1599c6404e9e484d58a564235894446f2b08510541cf81f8462948d827c75a589ce8aeda1259c1144b8810a0b3636813e86182086882bc26005381fde1123e8c7c0c1da25c124e3cf62910d834f99dc66c9ba4d8a29625196f831cb0c342299806c608b329632c40de6f66da20dd109019136289584ee17415f604105107f7950e9806567f0be8360659c820f9104f3248c69b56cd9326a1b13a049618e3067489187bc402c51aab585a66a11b39481afdcb547b55d7bd0f5621a6f111ecfd8910758a94a424889a04d918f3009ba85893a9422c60cd9ce6061014a9ed5490a0086014c8496461cba9a4098e2cfe08788545d00a621758c808e2c770f9ad396e517319389299b88ee1e2837453454c93ef695a05c0127d9264e7fae23be317116f0a409524c34e208bc25d9c019e2ac24d71910a05eeb3ea40962d48c4350006970179819cb490a35334b801c09ab3df98064783ca138288a50c8bc177cf80a6a8b61e9c9106f3eb94222e982fa6615964d9a12383525c3fddc4b81973d44269ec368ff3c8d992a601a120e1be0c2262230799dcf6c2b8914e7768a6d59f228e4265b6030559a28c23b491af403e0166028220c8d2cd701786e036ccb65e90a720fc81e59e4520388065638011815e8225f25b9ceff8560e01391ea40ce0c831c016694209211ff7cd6c943c84c96a125ce3a045035eeda27bf4ba6e8c3262f80a22da5622d701e67c4adc9bf44dc6b4fc567c801676fc4b4a563014996b58974754820cf009b04582868b654f19e11ee93479e22d52ad4e81158d023e8859c614f308d9e7087110f0aad27ee6104c296297e0bb81c92c83ba531020627dd188261078554e3bb7de0706654e6a5cc94d18d06580b294b68ed6d37220c0bc801f45e421816f27a23110c8e18d404974249ed6497e4c63f65c95c45c1a68f787fa64b8a48a280048c94eef21288c382148a30cb8630bb0d654e0ec81b208f74ee00f0130dc31d833b65a04a8b705269bdaa18826a7b2710f442638114c30602ad22df0da21167523cc52501001344f43aab12888ce0554d50408b4231827cec914405746185a264c9a31980925080b7f18e85a950401c351084a28cd30c131db0da006e82b4abccfe43b58621a900510c86c1f9264c8370b89b27cc8276459c6c9e4c8938b8089ae49db2aca8c7e41234a01f93199ae4ba4beeddf974e1313ca1dda851b6c334487c2997685fbc8936885811257b17c64701cb75205dbd225bb1ec2aa6610b5a9446a645160ab43fc150c7482814f4df02ec0b0acc918429409f0d520cdf221993a7c4097d84716758f670a327f82150c1d715084d3284925610b108b4c813e33e3857384c23310022476d5770438a31cb9c21d81813ca6004034a2152e5c0a455120c10ca18ebb824978d6cb25eea69009137113641a57e80251b80365994dc291298903c75ab5ac01871881424e8445c76822608258c8eeb4591b389540604321fd09512929740cff5009cc76a29793ca38cc5d1d22498e9c9730984e122682ed4f1f0c24662532153dee4ccb7b1d934ee14534278274ee58064b72fe09c65c5b1c8ddb88c8c73b0933dd81838463d539146601eab1bcacbb8802633941087089648a1808a6bff428116a800c65f3535085201816624f04da8e92dd02039b781af77f21dbb6267d76c79ab4c6e604d09b001aa67a9899336340cd5434a228c64db83048562c111862822344b16c08f1c5d3d7e158cc607282e10f2065c2b51c16e4d0478c5774284036401134644407d064a6da2cba808d881186e8bf626121042d63ec0803221dc438ab7201d41a644a09bee50204814477375ab69a680b86e728a0ca02aa88220d92e403b80b8aac2ce1b86cd11367b0d78c5115ede73279d700fe886618b20c20e845501561d90648ca16833904485168802b2cb89b6423d875c28a8321688abbcc88392d320aad750e313a4403a5414f11ae54930ceb451011984dc83249b38186fa3bee90cc711cb64792099a34c11e01c8b1e102cf98db926cbaa87b106b05d5264a23c0081586898d601ac00b1477c9d9511900ae1463ee008c21c276700834825d1211390094764eb5443c09057ed730111a4c1813061c320c007016e1db5888a0a2368191eb04ddd762bb823a5972b6abbc699868dde751e1040416f60d611c4d6d44e0384d922a06df15ca94867c87c935afe46b5ae68301a595098e2b0ebc5010e32c2fa15720ec39fda95540590fa48e71298b124198ad97094155d0c3c012194f480103148919631cbbb00bb3c841cd34755b4dba30eb19538a785c004522a816c0234670cfe1a9041bae100003a28809910e220340998f929824d9120ea8d12e8651d4e706d80e402319764591cc55601c59a64c333665a436099e2324f94b09b3db3f2001c932a01f356a0dc8e4f0af04b44cfb7abdf567ad9936cb3131887932c873c558e44e8b51e48f884412244ea993021924990638c191484c21f31e21c0f20380868c0953841176359d036d8c74811256042242214817b374475da5023974cd60693dc780e889bd07282d912ebc03370ed92d0837ba786c369195682620252643dd712651e17074541900302891a853f6438a1fd4368706580444a21972cc134c08609b21c709e9a631801cf0ed01615c41dc2604ba2342192c2087007b18331bc139d950a822507f22ce00e7269724348290f198012a00070b22c619ef7329a67102b44139d55e482f18285402ac15daba2d9b27df57587211846064e010132d5a6c641f3b479053e603461b915648aa6b61445281b24f122f8cb744e2160251b23cc12bb18088e54c330e3b88007a540d8314b0822265fb00bd1048132e1145a8518a2ab1c45ecb5d2d063404d9e34976ac69210969be89f8306345d2af0dc59d40df60c18ac52bc046f84b2bb5ea3847040fa8511c4023e12c9926c07a75724005bfc0afd983280e1a22aaba8928a2dcf5d5c8f705889e64b6b2faca4106d0752fe945312370141b46f9146f342b695c57cc55442d536efde6f089a344d330fb8f98ed0acadbe19ac5e70d464a31dc17606a82427c007cdd3c59d46a95427c4e12d40281a2f1020c3584c0500c9d12238e90e398eb58a1a72221b829827c47867d041a80113a4ea04611c83fd02044a805e965155810c4ac792b8510f50d863499fa688f2c876bc7b7e8a274d686d7bb04517620d2b37c12a8805f266c170c07284ab19a448f54ea304181454f509adc9c8cc2660535de138214510149c2d813e4339874c1d837841a2a11163630808afc0ef80b04fa4e591929b40912db34026f6d8b17c20c5a37e31208c71c46c81024d1449ae8a48ca091fc12a4d7026ad8128f0b732ec203ac422c31d11152b21c841c630a8174c80bb00981711f54e9073dd5ee5edc033dcde214a1fd40c136403add4a290b25cf84af167cd0520a098c33194343b0270882ae752e0855ea017f1e989904eb0b663763fb64a05ebfbd5d8b282514bc2c314fd37aad4c86ca291a71d308e1ac414651206c808a70731a99befb0040306df44c60b464212d394c0d215af0d8226a1d0480604005915147112c4a9116c031cc9121547a823283a879a3446b01218538206a520510ec01461708682c8aa44c48a12518b64c384b54d5881d0c37c58640a7596f89b94e4b4089634a3bfc2e50373deffae8f8aac18e0660a9a4d987564b08f0d829019f66bf76ac239526d9f6150062cb185bc13f2ad83308f0a3a6e08128c92479d000e30b231d33c43bc50a69030c4060e84429a08b80003a42dd9559a945006b1af89902bf1e3808c0fecc00381803a17e13405b028b1c064803471840106613480200a1af513c52e28268460d73ee9123cc6213304096500905dc88d0b087380e42cc88d453f43c8c087f0320829b012c6f1059bb080095aa851932dc95e8d96329d7c4b485c6d58ca8464031c47d270510c0100aa980a7469361a428e8ba216c18a0ad4ecc36880206b2ecc9808792bafc586076d084c88b626c8d60424048d45e609d81505254256100e5c112e21201dd2520d35396ce2500c878510900fc9046e5f3c989282319222d8aa042ea22a40e804e22d413f18d08120e812b1dc0202118d0cca6c2042344485fa0c9c26dc3039079e8623fe7d5034c65a25a13912443064b326cab504f9e390751fb6c8432a18951d0b941c0811bcd6f2e09200d27480199ac69986100c85581b24d5021e59e20510a50015340cd097e2c6512d4d4170e06533304841176c3c1d410378ea2c3348394ee5f0072906716c0cc50d3a959e622c16aa4f51ec085432c5c06a88ac9391b494041b4131ae9c6fb4fc3500d9a8ea1766de11846d7f2b1f845ccb570a9023e588e6a273c19aa3c162570219d738b7d8333d48ec14841e105808fe4aa0a45b00d00e2a5fc9ab02b474e0594361ed89dc2700834ecf4510ef2e8477db8e5d41222e30786a0bfa7179900eb2d22340dc854ca055e009a3f588422f985b1ce0ae42c60e13c9584231420a4d44a60ba041975ddd93200d01c8c25146f3a485102e405a8c8b90421608e193274b726084253c606eac8992ed0234c306d599cb8318261bb175f9115c807e099c1f621c0994584e3d26e18681dc6c833bc9b83006787f043320b10c0330f02149896618e22b5d163c93a29a415ce1f69009b32e08b20d685323c49809224031a6800f034c109a8829233a710b7494c4d2
private def mask2 : ℕ := 0xa000800200c0008040204208004a00440102604144000000002120150000088004002000a00004880040032084092080000040000001600081104002200400118800040113040026088a0000001400b030024020410200912008023800082000a020080250880208000020300110000040080200422000010000080ca3040080010040020020004802012400000000608000010200800000000009100006e00000202000202480001c108000100000014002080008004000414000002c008214420001021040000008104400280000020010004800000002000040008248000042001204012812081060882080000008000017001140020000200100100000400280000000004000041010202000000008490802344300808410000e061000040100019002000200a200205000000420a028020200200000020000000480448004006080000001002000804400c80000004064422015000034800208800048202042d100020000010a0040000802000301020000020400000401000005008100c00000409002080014c042081400601001000048804000000000090000100442000004020280000a102080800048082000028001000010002c00044c014008100401080000000080050001001000801060000c802001004200000400000000000001000000080a0002000000000a8c1124084502048000800000000000000800000002450000001000008018098024800211a0248000010002018040000000084104000240000088000029050804000280228402100420044100008082020010000080000000c010041002200000300900220920080084120024e200a600800109000620025082000040000000088400040000021000000080002414204c00481100800004110000000008026160000000186281000d100202b1200022008002002000040000000000020001600002408000020044080100000000000204800204006080a0020010000800240001120300204800450000041250000400000308400500b240400045c008100010006100400204021008001000803a0910028208240201041a00200100808902048000008004428102019020c0000004190200238010000808804800000000680006020010000000200000150000400101000004180100100400206000402000008048080208000c2040000200000000008200000022000000000200032040000104002000a00000200052020000080000400008000800401820800040000302009000020008803000802000000000e42030d000410040000104080004040810021200a0000308428040224000805a00004000010610f48000192040020018000229900001000141200480200a8008000402000404000a0000002008204020200000a418c000010010800000202200182c0000000080040106000204008808070005004000080000c10060000a000000040420200210104084080202249044000220008006802482000200840040000100204002500000000004200130002404c00100000000002000200400000000040028082000000402d002000220120000428400410046001402000840400040800904005006181000000801003000001180000b4880000022400000000000800481101080005400090000000019020084800000800081040414001000200010404200080c040000020010400401011002000000000018000001005088100080000200088008042400290000200200010840000000101000000000210000829041000000400400a1000008001016a00800041000240000420008100812049008401301000000400200400000000020003020008000008001000000040080104800010000002a0000200100004020000012000000400401010100002400084001000410000000000409400000904800040102010080042002000006080000080040000000010904000200000004100800c600008022893000100040000005018400100010010040014001201c8000012002800008860402000006310108e040000010400508090000040002001045880000200c0040400000680308040004220800080040000100201104080300010080000000300800800080100004000610018848c000000050014006423000000840000300800002000001000090000020291800000100000260000030070020041000011a04000804000140880000000000000020824000002080006a00002000048400041803028801000022000500104000803002080201038200c00080100a0000104000082080800000001900800001e2001080000012000000040001048000000980800000040804000010204000400020000000441004000000000600200200200480080684000008000400000800802001200001c4010040100220084000000100000000a0001002020000800080402400800018000040046000840284010002000020100044002040200000004040000810000068200030024800040064021000426000a20004040200067024000004600211068000000000a0000004090000089020400010004500820021280404d800004040000410a100004408000020002000008100000410000202008000c800480000000024000124210000210b0440080090004830220824806803402106100e080000002c2008002108200000000020210000002200410608007000404008002000000420810c41000001000043008401410000044091204010200100000200018820081049058000000800400082010000008004008000090000004801218040000100050040040000000000104802216020000820a4200208000040002882002280000400200000010010040000004200a01200440800100000480008000008c0020000a0018a0001000000600508020002080010040080011200041243108a00040404402800c000444018223110004000808022001a000000000200660000440200040802208086000000800006000000000000c0000000009300c44011813101000000310020080000000d000000020002000980200000000000001020001040004004000084016000100000108000000008050020000003020004000200004c90008000000004010000005800020440a0030000000000001040000a000004021084080010050008251001006200020008004000c00a004000800006000224000000000804000400004102401018000006400020ad020d2000801000004420048200400041403001888000000002000041014009000000212100500000004864000880040424410000040000000001110000008008001040010100080084000404801000000241a60190000000002009000102201004010040060020448000000020008000200000002009840100000208100100c90040008c22100000000c0800284020000018028202010002000088800008001124000000010200002000400000000418022081100110000004000010c00000244042080000010010000002001004000002400040800100c400820010550014002001c00094808000000080182b824486010000400100002000001180002048016600d0040000084003104006000020009000201000210084210020400008102004210020040080802000080004144011000002082010004800000000000101000000008000a02606002000000000000008000080100800000000622120040080006000210000000020040104000000400170c000808a0002090108402128900000104000004080c1a60004041008100200204b04004440040000800008010000011000040203000480000080010880000800000106210000004002040800228000200008040000000200442940002020002110004000020400240008000000100000813101480000180170000800000402008103000000000000c010000202000110040000000206108000002010089000000000000008000001000041400000200000e00410042000000058100001004080800800040910700000000400040140000040a00c000080401000008202408060040880000040420002210000804184000000144410200080040c0000212002080a040020000020000000080004004010018048000000200004001200101002000000000000480019001510021000140284110080001200850804020202a0480420000040080010080281300c106010c80000890400b01602000089030000040011300000000400c080000000800400004800b0e0002000200000300208080070000102240100080210000030000000010100405006208000000001000000c0000860c4200204048008010000480006a00000180800000048500180100008000008400000134000000400420102200000008032800000004004310000003a204034000002000000000000028040140000400201000000700400d200c002a414004004108800800800000000053003020128024010229400022001002808000002010900000008022001001010801040800000104000180000420010000000000800605280020000002420001000140102080804400001004040db004000004940002020080000000d02000000040048148000210a002101000210000001004142202300010108008040002000032120480408400000062041082040000080160600020104081000200910800122004010040000880000400300248000992004000222200200804814810040022cc200002010c18402800000800400200002408010000200003000002540000000040800b00400040000101082000000180618100860420014000040006180004188000c10041008100000800010210088444004000004200010000e48042081008500010008441000008000401882088000400a0082420000110400800400000042004100008000048084010020000412000020400c0084300008000002000802035120000404a0160090000000940088c000128980408a4004804001105710020000000000002010000010040000840042000118001220040200001001000100000000001202001a0000004003000022060000e00004440010609e00699000005004008000808120018200004002200004104104000000400048a0089200005004a000060000c0410420000000000449000311100408000c0200410104008048020000800840100000300400000044000080c00081000600280000800501020282008000000810000808080042048000000100800902000080140000101840002002000005002200000020004030800000116400020004208003000000000002000004008100430000080200000200000208800040000001904040200000080401001000058080a4030814c06041000000102000640016000088405800000048010424000003801006000000400903020800028002080200508000400000880000c02200000220a080a8012000810018084420004040042841010080700010000c003000010009000802202800404008010c182180ad80088440060000c02e00400610300100010081822e04400101e16100a00000440020040200008000510020000040450044080220020520001280180041806288008240000000824010004041000120400100041020001010001004001002c0900040140a10220200020040004120a2000250000040004100050000c00000881106020002000220200840822010008050008000400808040002c90804402001008040021020001b800c00000002800080000010801080040020010808004040008000010080004000050088018050020080000100040000000222004002000000080000a0a00080000000000000818c0000500000b1201004000000010002900000010000080000020002000000292800000e00400000c4d8000910003028002102000004301280500001200a01900000002000c1000c000400000228004100202000400254200480004888c000100066000208b0000000080d040108408084000001040060000000a451065900881138102080a00000000400148a008002110002008000020202002200880080200020082844200a90401020c010080020c0000101322080262c080404890008000400010002010081000000080801000000004088400000200000000820082008040100011500040001083061200000010c040004000901c50a4000210410c10001004081081000200c046000040008028008000240003430000002008014400a5100000004010c20001040405040200010000041040001008020c0038000842800020008110300400002008820080420080010d0001807200b1000482010001804004200000000861800000040000320010010040a00000b0040c0040411200020800008004810000004000510010800401000012000084640204440010e100308024030000029100008480408000804a002010c2000080000005801200002800810044000600040080102004084000422420a00000040020002001004000218000000000000ed08004003002000100004681000000a1000001000000282014800000100210201029002012004100282c10009c000400440200821020004800005400404303a40080080000610102444200000884801010001100902102600402002080800010128010000411734002444900000e00000000402082005805004000208800c2000088010030012200008c1306020000002030685000001201011010000040840048000008048400404002084000001900201020000000878000000040080108940208000042000043020004004450101400000800000000c80000000401084000001012000b108400020210200c0011008000000100a000068001401400026080481201000000c800241000020400010100090a880011001902528804a820010218021010a8c8090800260000000208500008020020000080008010000084021010000004110208d0423802260080000000000060a6184030207000400900480040000244110000044000000004200800024019c800020000000030804200030000100000200000000410200000088018200810040020410000a0109000020002012150220048a00812002220400080a088000000000821000410000006000000000100050010000000000041048020008400c0000000240300000800020000000800002000810000002020040000000000008800000800040500010108404420000000001001cc00041000010204002010100c018000102002081101000004520000406000000044840230000010200000004100200088000000020a04800800020800010002230448001004401080901008400000a10001028014192009000000c020088000c0000008400c0842000000110800420040800640003088000004400100420208c000001264800001001000000000000a80048802110000040800141040000000200028212000500000409200000045000100020400804081022001026010800304400000100080004000300100020802003045002002140021000010004810005100002000011800400005400800080400a000000008800022400200004000200481000000c0000000004008100300c007000000216a02000200014010008010000000024940280800080000a32860080023084000b100024008000000424050000101402848100200200409020000080084004380002408200326908000000010008800000003000180800024800822c40048005186082080800060c0020060000000022002408040800004002a00c08000004000200000002005020000040000100010004000181004800000000805026000000100000100020000000002888020200020a40000800088000000002000040c0004088100000000c0080000200002200000020022000000014000408100000c80020000408108a01008082100804008100084000200140020041041122000300020210c21804400202402008018140412090800044101100000010404d1002000200618010080201809800008008330100048881881c0560040000001082000000424000000021080800111020000100013460220000000c0800200000020000044000044304000100403e10401000802b0009020440002182021104048800400000804140000000a4804050081c0c220380000000005002202800280210800010508000405a2502800000020000020446108180840011a018018c01002000104000040000000000c00820022000000000201000400002001000049000018001800000000000204008004120820820840403100200000080080000021c00804000040000404228000202400182108010000a16020004010b0060009510080140200289048000018200002a0030110000200400000c0090048000060211000005008200040200800a0008000002200c00802800a0d10000820000021400d000462104818104000020000d2005000000001000c2000004451104810202004024812280a00e4002000200000f122000420000001442000000c004890009080140002120800020000810041a0880000060020082002000c00028c001c0002100185200010010000008000800004203280a21400400200036000000001024810108200440880101088008080020800400000008000400300000120000042010900100008000000300040600260820400400018038250000080009000010c0b0048040000c404100200000a600040d000100a002020010000010008004244204180100400064212091000806000505000010800001001040008000000000000023000044000000000a008800208120000028089004201050081000010000004c0001010400008802016b1010041104014a800821804100108040210004000000800800902080200040809000004044008a02440084001100901002060082410100400c10221808080000028010809201000141043400088200100000000000020004120008001000000409121081002040085000600201029004122000500000080004cb02008800439200000184422840000010040800002280211004000048000050111000006000000a080008001040000000100040400184054000006010002840108000000000001800180000040005000000010000010100882000a081000000280080200104240003001000028400000200d0a0200820080100c001004200401688000000000000c04020020080008281080800008a414000002000000100108000001040001000002000120204180000b200108101020140800008200000040000000000000000000080102200000204000040000404048000810000800100000008301010800100800008841280800220010000118b4210000100000f30008144000000000000802200000400000000020200a0000802000210c00004240000040004810202a0100400000c2104000000200000100100010000a92a0020001000980808002c21208030001100018004800020060004008006082048000404009010803000086404080000060100080400000102000040000800002c000002402800000001004000040050000000084080801020c40000000004000161040220082020880200000000082010004200280c4002000100000a000200200000080430844042044041000808000003201002900200000a000004001c04a31000083000000880000c000802180022d10011081400400215110400c010041000400000184000010208120000c8041000aa810000000200080080181048010000000000104020804004401208000610104012009004000802200002005006040a980002206800820894040010a010822000008000000480201608d008800080040000020c000240108000040100040000000026002000482410080041000012301004248020400070c00824c1044800001c410101000000000402040000002000000080100080600080001900002018008000080002000000200970a0010088004100000440800040202108000800208001004800002000080900200000000002020030080000004018008800802050111080004020020280006011205010000824200000000002080002009210049220011800042240040498000410901828000001501100800011a00040200c000401030840802004000888820201000089000000100003404080400080004012801032101000045201842000000000010008880a0280030580040030208000400016002008202a028080200400400420041a0140822001420c0000460000048001c1020620440440022040002000080801201c22420003200200100c008183000008121098000401084886800800800011000004804020220088088010000a0108020000800800201002040808808400200000000040060102080040218000048800c1000050000808000001040002604004400800860000405002100000001000410000000001283008000000000038010040902082002404034491004080402080000100e0000800880000001c01044000a0b0001100b0000000400014c2400019700040c001020a000021000c4120000400080010800043002000082518206204008021100400486000a0420122088000a040403b016810141000048a00022000000080024001200018e404010c1000200020010502800004400000001000000001010000002040001041004010100108980000000010040200000000000424000000800844200022090440042000000020005200410020020002013001000800101000008000400801200300000002800410020082009100000000a002000000000000400000420024005040181200c004488800000007000102241800c29014c40084001288008008000044890401301200082000104121004211000010801000100080400200080d000000400220000008230480000001041010001002080102808a0141020215600000c0408804088080400010001000843002000004100008210c90808040800200400300200421000080800004204001400000451800c00040010201290004a00000010444090000800040031ce000109842000018c0000000310008001920001026000010200a802308c0060020004801000004400a00000c00110004082044018000c1000480670408020010010401002108040000602980001140220920000100008004c000204010000010004005000004809010021000100206090402008c02041000000204200020000080220210820000009081000c00610004ca80920218020040080082000008000005000000020100000300000d1001002002100000c0034218081010000000401020140
def H1 : Prop := ∀ i<65536, mask1.testBit i = (R84PivotRank.branch 252835315 0 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 1 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 2 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 3 lowWeights highWeights (1048510464+i-795740684))
def H2 : Prop := ∀ i<65536, mask2.testBit i = (R84PivotRank.branch 252835315 4 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 5 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 6 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 7 lowWeights highWeights (1048510464+i-795740684))

section Proof
private def merged : ℕ := 0xcb94588b321ca36c9f13d4e1800ea30ec09137451e6a953a14db5703760d3e990be47361ca0dd1efa26419f31f78b28b533c05dc147d7e27ad73e69cb71274291c821a6c1f33cf92fe8aa961955144db93493ca3665a738bbf92f923c67ca3830ba348b76d49c925d63d238b79f300f16711a2a01536d1c231090d82db33ed9f265c37012127580c88f81ad0f81068e60a030db9a939d38664ceb0ff2b43ef59805a920567e64a25abe7dc344b9ba6335f3664d344d786018c14615386c08a3fde21d21be13e11a06ab976432ed18d91608128a6d111718ba52bbf04a86df14407751f6c6696a772c1c619ebbeb29070d6f02575bf7481670a3ab339dfb1e1c7a57d80dd5a93e7354bc1a5222e3b148d48acfdee7f6dfa2e8ceb24ade7797d895f11b27d86b0a7317ea163ef8c2728436ef6e124e55eb74d0a603003747da57cc4540ead098125571e258e0cd22e93fd2dcc3e4cfe6fd222234db837dd0ea48a26ac2fb24dbb7a4230b98db5cd997252f05ba9d12eb74a08e65e354e07d719b06c2015ededd0a680636fbcfe8140e699961ef0a4984771144e9fdc9f68cb21f47c42d4e4e878839af19bbf6ed405efba888cad86d96601730aee8a7ece55349d1af838a3082cab2dd056b2325ba3ea23cf3b54daaa0d711f2a0863e90f215b317786f10b6863cfb8b435c903c892bec752f0ce71bbcd2a0c712d5f991c401ba5693e8424787a2e532e8d5c81f19e83d92665fae64f52c1b4827a9bc4458c0e38ef30c3086461faed8da0a3d27d8461b66c5efaec2f014789e61a243d68b568d9180b8b30f2819f09a84b846621d18b88d00e39da03af3a552d136e23eb66b97639f188628c376fbaaf4f8a5e7112c9fbd6504a67f9915c559afbcff1c23ceb55a9b04e9a6b679eb488756ac87e3e90111c79c6acd503d3c6257f96001fa6aa9de2132f874dc79a31ea5eaee0b6e032edd8a304654e62e5ba3c7b0d96ade6da322351b608eb74a5e1e22c903ec58e1129b8265c86e4f1036c4125070c528fcafacdf85e2f7c7453d67d02dfb2e9230e9a46aabfc7f103c0210bbcb3f3bd837c2183e76c117daf23a4d90a8cf535c9e8218f3bc66d92663daeed7a897d45bcbb5a7ee90eb1cea9ec916509311f80a862709fad80f40a9c0193d1194c6b90d5858575d13227a1c9835607a4a3ef686d2ed187759f32df05a9b0330aa823d489a22984ae30c9170ad966c13ade7248344d232abb1ec2ebea7f3420cb40fe70e4e301a4ebe73e138e0cae462648fa67bdac7f7353dc532e69d2917638aa0f620f3f005c9ab424d2bae1d061e373e38979e75e4da17f8dee6f12e79f3857a5d895f1d315f75fe9a67ffb4451a431a09e339bd641fe7ad45b2de8a70de87fe13c602c3d715215b448613b09ab97824b7c419a4b8d038315b7294a24166b647987c667a0ac9d1f423573aa7872c88d8470a9f2b4dc61a21ffedb173f6da266fd0c6cdf66442547576f4b8c7b2349455a56b72e1e39fc5b6c2c58a32c65045842503b7e236d61b78a0284736c3b529a4cffe0f1b45d04494a0a062b544082beeecde283db6796f8597fd23f582b053a3c5c2ad147bf1c79cb64ed87e4ed84355d1f9cf1f7e9e18bf5c2228f17bf5438ffbd1a68bd8e9981963c4b1d59c3c7fc687a1d310afa45d21abe4c630825fa2b987ec61b0ecd5896686f5ab308fa4f1167a53582bcc1fe7b6232d19e48ccf8ddc8664952705c63ea4c9235c7abcd94acea46bc5dae91ba73f8c2d90b7b08e24a13a5260547c1abb89749d76615077a7f843415e2f6c2405a1c330b99b1057f4ff92159143aff18046d00913eabb1798896cd7277a210564c30268453c645a60cd7ab84d80064ad36571a6f0c449c0194dc6231a70c83a30f76e8721595967d741b208d543c97f0d119314f2a662fa68a11e4fb1710ca93a4c9fc65005d969aa640912e196a226a012e080170a6d524d8d504910450929848087a5135204d1dee8c7005efc66a9b8d79829cec0876d758ce01990170b7068a7588bf21e900211eb3ac0722fce7623283226f39f2ef54a036494f08f6a091d02bc331279725fcac436ec4d0f6954d3c0790b3ae44d45264e2a9daa5c2b5f1df195350f7f2ab5f1a4ee254171080c852780be81a410a61943aa6ad1554f507109de8fc6764ea18bc4348339db14fa209d4711609cc04823afbb43c52d06dc0f6c36db347f0532e6592693be8ef2092d97054cec0b50088560175279c664f960b9ad98fb1260b51a3587170e390b0ad893104337628f0672e241813082e96267cbf278d471db75ba6298344b234bb8c1982c966d9bb2e508c3fe0a10cf98121fa1bd96942ca5cec1342fa99ce70c33551df6879313a0693acc1b3f4f0020ce30e41458d5112620a10240ec96c32e279789850c130c80033c8781719bb4dd05e7c5317851df6408e517c51d15055084b025de72bed011a418806d7f0ef317fbf790643470e28677ef6d804ee02e68b313561aaa5a74043af15a52b10cd3360b7a6adbb21ec8de641c7657998f4ff213e787b6d78e622673ee81824ce5ca59378c6a8bb4a1a130400dedc870f899e6f0dc1352df11ae0e253a3ccedcc30aca63c38d74efc3aec5b976a4f082e3b452c76c89af52bab20b45bf8ccf07cf08229c89f52cb12cf75810399b264e3c0dbd067ef3ae88ff8e790b5461afbc3f3d6ec731ac232d2c759e21d05ea0eb702d3bc64fb20351478d87f144e440ae98b628f5ff29b38cd991204b8482e725a4d961cd21144cb3a460907c691addaef945f87bed566d158027532d5cf0ccafd1812a9bc56c33e6312f9e2d0a6c412bc962653d8c35dcd03649b704b83d1cc96a697b39c54db8ad7ba32cca0e70616dfe9eefe2722eb2388f032de9fa4c59ee59ea1de23a924c0bac9d01f85dc35fc16a5dd2cf5baaf1458e7e5b710681ff05584e7ddec8c4b277b8b9a71a89449263b08e702e677463ac88dc8d7c703ba6bd91c5e00bf29022643e86cd4a754391e693a65c92f4acec3721d0d6003a12b49447523000131d4dcf33e88e10bf95d4ce51c9bd81ed404b3d417d4cd67ac3df06c83d1205234589b1343f2434887088f8734b135490d93e71409e8b672656a22414e65512c8386787abd153bbe279952ce7a87ccdd8e18072460156113d0651db09c74fc0f433a24dac79728b9864bc3f0ee08f9310a678de11f57999ad14df14720133cdba08570bf14a415f4be03c8f4e226532158c2ece8d9f544f044503627119c9a327ed4aaaad829d3c3ad51e3000d57617d26cc0da7140338d98ed84490423cd5d4533622f9a430e3b690d760db1446c67302fba9fc57c67ed98c60772423b3951468560979c84f66a8dcd5108c4ef5bb516d59269c0227fbfebd02aa000c2225f9001e7e097ccbf4469fe4ef0c48e2a06c8b019dc1f648d31ed3cadd425011b83dc3d23bae9017704cc2b509c47f0ec79726cd96288f23f6acab2d5522b50248b98c02972152c80190acb1aedb16514d1060ba3459bcb70e31aa15ab8aca44553bae19d25344946ceb25d678152c1bf06861746033402d9134592e302e697e65970dd115c11282dd1c7bde9b00e8eebaa5a3fc2f4af1b068ceeabb035aac94e59a71061f9817695d91d484428d27751ec0ece16f27fb40c7c358a75adfca71074dc322898ed46e73e7ee635c1c6b4e30a8dce76f21d2ac407c8aab631d917750401517549679a4541b44facf6df21b360d2085c866f4ff321af1a8fdd818bda633126a5e99a50eec0b11dad4dc1a93eb11e885f2550fb70dc82aaae0ae609874c552178d23620da4261fa799cedaf0cb7c7519a9c4304304fbe6a4c47e5354fbeca285f06a9c19404d532c3b984f068e69eefdac3162c2a9615cf23c41b7847b3fe9e236fa5a02cf12e069409a0e327c76d588ca6665e6774d942ec5fb450a522fd94626b320e808731eddc039c3fc172722d1962dc836dbb2bce9a3565da74d91886a2bba485306549a2b0b3a7f4d71a9fb4770e9aeeac92c4ed80284110c584aec16225b926c160ebb650872d443d5bd912c369e6ef9ec47b016f29d37eb9a718efc4a4c14a872855f8deba28e4d73fa600b2d6c9a9f05c9ace45b1e6d3eb56a9c8249455ee025586d55cdd749499ce2c100127330ee8ae463b748c0ca02a07ba2ce2164d4c3fe19e7c0f0a87f8b00c6817209b1d4a5c80e613e0c64b62d971f75902d0d5b45bb61140f4b01ff6addc86e2b217bd7bd669aa28e308721c7eae83f44c326014c9111e8db6c8b5f7ffd54cad334c3dc4009d3e78832d9613d69d02400a8906f9c56a02bdf0f475d13102a876636a3b947f957d47bc598ca8ef323048b111182e2de9a441d13e649c72c6ba330d5065fc800c61e620cb945c8c8a479376c8da47b5ab4d7b4b2b6204c8d3d5f97463bf62401f42a4c717cc73f0ced2ea2932f8dada84d933b6101f004304b1c0b2527e204b357a9ee2e3113b5c3984a6bef2d79864c836133043ca780e51df1ed94ba496bde2dd18ca1ca78929a1717ea7b1e7c74d3812ee10279c13867d6b30ef8c6c8062d9bda4ca026c0f221186f59ca13850931b5d3047c6bbc38cd3e693cf18c79b3c13e9d78232d191dca62d5f9b02352fa30cbc3ee51a5388c245fb8254e83a6dc228232498279246cfb22b0097f593df5cd05775cf20eb0d36835bcd7e31dd55f678e3dc418fef45a8731df98fc3a326dbce4ce900a61f24632db0c30053ac178625427bb58e511c284f94e1056600d8301499bec8926f639f08768b409b26de8ff2eee34340ebeff68127f39f2fc7220339dcd9ddc3b51a15904fece49a2e59e157885b6fd0b63bf12571ae3ecfff8b60ba4fb9b5168113728226ed501acfd8354c626688b44a13c404f5adc447fca11d569490ee9a1048b5e2316d02d84670a712db0eaeb31dc02e48362fcbc5e7428fcf1c4c9cb766bc334659d6e8d500f40e81ef5b3005932d88c947cb59a4fb71e18d26cc330dc8a6d17962e90517064d3d480c2ce574257c18dd0bf418aa0b5f2939d63eb47e409626ef84b4abecd46c3aa9ad499b648da6cf65fe57f93388b14940414b7c9775f63855048cccccd31a717f511be0958aac60f8a78e338602042b559b06fb5a50c4c06c17ea592a671972ff62e6fcc39671feec6fbac0285844c6a4c2f991a2c786f1d754e333e8ef926515a48d50620a69aecade20f4564fac3d3651dbc2e30c7e5b852ca72649643f5ff905e9823c677f41819c628f6b638e438928d2345766f1444c1208748d00d2dadb8dc2de8028045ae525c9df46b691c0854dc9b5600ceb1b62730e80fc3c53e39a2916a989ed34701395b8c2502e5a9eaccdb762893fb67e426cbba819c0f3ec5476ea947a86839fc19b5e58d7e5e91781e910ef1425ff124d079254b92f0ce34c474e3641bc4df82203984d04536a50fb37f1f9e62fdc55ce6e6b160e1e39a136e463576c11adc45a05b286ddef6474146e8fad5e8e608b174a8fb7ee49830ec42e7fe20171a926ccba67995c0fd9a3d4c12ffcb9b6e81b2847896fdf8ccd20d1484be638f103328072113931ccdcf24dc3215d968c9361394cd2c118350c5a39acefa52a9d72c7867cc26e194a86d937a55245c5f1f2ee2d468391f569d6b00828449dab5f224c94e51c718671888c61ef59c61dc768a63f67b03ec8582f6fbb73cb3eae72e2645886d15301e4e917c7ba471793041869ed53916cd0c5741122ebba31d0352b1aaa4a70b728f3906f2cffc09e73ba82f93861ac75062fcb2519fa370656671ab206bdb60c798760113eed5ff28680c26d29f4fe42cdd8de5df95505b8e586122f509ba98fb79721cf8c0284628334dfddd2750032479ae8506551518470a9faa79ac55b37e6c977c95a828ae77869ef4e5506b2f6b3e05cf325b4a71ce98ee4b612a3b864cc4449aca1cd76775bc190f1f07c869e7119914cdbf403f7b19bc38a889a0692fe06aa72ed3a89667fe2f2039ee4dbde9d9c1176b823fb77e8445ef6df84d73579e6eb21d6fba2ad6230c9070c93340d76b6ad18d5896068e8c206deae1cb58368bee80e34157e46c61bf8698d82fc4d842b5ac9e2de5398394748f2a66816bcdd26fd9daed1b8daa5d1af85b89ec4f414cf0ca4ca71613a13f038864f47903251cba88c2083603ab9576f1e9f657523e193690ca7d16e05433e21943e2eed5785dd427b45977315504ed16381395910cb0961320cd022689b7a943f6374266f0a22882c8b046f5419fd3d4c367b083267f9b80971beb4c097281ba5ed0a5036e3c438e3ca3352e9c38abf923c0ff4f4150566cc06e6fc508ad451b4783a44077bb91dc70e7926898c5c9fcc25aa3450caf2d1f5071ca02cc51610830a8ab9d207b0978d38241b0008114389c1ee93e3bf689876663a8898f4a6594fb1af36065ab6b79a398e817213f10812cebb4790a3f516cb725f70b9544b01505b1cc4fbee7511283ba0d70298eed9feae98be01053501ce546d9001cd64eaef4f4ca14cec7b2efda33a23f0784990e999d90a7b36c8130e34e02bc13e6d9c0a668b29d93fb1312f886d14bcc7f0f1147008df6683d9af798e22639b25be58409e9b3668d855e953bca5b31083524cff089ed507187b409a8e56fb92a1ab3afe06689ac59a2fdaa7c8321863d8e332174390ee896606983beed386a9df49450ce8fbbdad6ec84782845f574625f03ec10a54e28127103224d4e18c41ce6c2f815ac139cf0f336e08faa9133debe507b3baf3497445573728bfc7ff178efb861d6e846b8960af8ff18c500e89db1db9c648ce9e4b4d5aa5642bd9b4646f2b08530747cf81f8472958d927c75a5c9ce8aeda1259c15c4b8c14a0b3e76813e9f182096a82bc26087b81fde1163e8c7c8d5da2dc124e3cf62d30f834f99dc76d9be4d8a29625196f8f9cb0c342699886c608b329632cf1de6f66fa21df10d019136a89584ef17e15f66c105507f7952e9806d77f1be8360ed9ca61f9106f7248d69b56ddbba6a1b13b94b738e34ef689187bc423c51aafd8dae6a37b39481afdcf547bd5f7bf0f5629a6f911ecfd8950758b94a424c99a24dd1cf380bbe85893a9422c60cf9ee7861316afed5490b00ce014c8496461dba9a44d8e2cfe087a85c5d02e639fd8c828e2c770fbad3d6e517319399299ba8ee1e2837553454c93ef69da05c1127d9264f7faea3beb17116f0a609735c36e248bc2ddbc03be2ec24d7b998a05eeb3eac2962d49c4350066970179819cb4d0a35334b801c09eb3df9a064fc3ce138288a74cbbc177cf80a6a8b61e9c9106f3eb94222e9a2fa6615964d9a1238bd25c3fddc4f85973d452edec768ff3c8d993a61de120e1be0c3262630799ddf6c2b8914f7768a6d59f328e4265b603055fa28c23b4d9ef633e0167028220c8d6dd72178ee036ccb67eb0ef20fc81e59e453038a275678011815e832dfb5b9ceff8560e11391eac0de1da31d016694e0b219ff7cd6c943c84c9ea967ce3a04513deeda27ffcba6e8c336af80a22de5632d721e6fc4adc9bf64dc6b4fc577c801676fc4bea567894b97b589747d4834df409b04582868be75f19e51ee93479e22d52ad5e81158d227e885dce14f308d9e7097910f0eed27ee7104c296697e3bb91c92c83ba531470627df1c8261078554e3fb7de0716654e6a5cd9cd1cd065d4b294b68ed6db7220c0bc881f47e421a16f27a23310c8f18d404d74249ed64d7ecd63f65c95f45c1a6af7a7fa64b8a49e290048c94eef2128acbc23c8a30cb8630bb2d654e0eeb1b608ff5ee02f01b0dc31dc37b75a04b8b707a69bdaa18a26e7b2710f44a638514c38602ad2aff0fa691e7523cc53501881344f43bab13888ce075cd5862cf4279827dee996485f461e5e266c9e319809252a0b7f18ec5a950441c3f10c4a28cd34c133db0da006e87b6abccfe43b59621b900510c9ed1fda64c8370b89f27ec8276459c6c9f4c8b38b8089ae69db2aca8c7e4b634a09f93999ae4ba4beeddfd7ce1353ca1dda851b6c33c487c29976a7fbc8936887a11257b17c64741cb75205dbd225bb1ecabaee11b5a9c67a6c5560ab43fc550c7483c14f4df12ed1b2accb18429619f2dd24cdf223d93a7c4197d84736f58f674e327f82150c1d715d94d3284b25618b108b4e81bebbe385f38cf3331006acf7dd7f0578a71cb9c21d83813ca6424034a2152f5c0a455130e10ca18ebbb6697ad6cb25eeae9029137113641a57e80255fb0765994dc2bf39c913c7dabfac09871cc1426f8647d76c26e88258c8eeb4595b389540e4c361fd095d2d2b778cff5009cc76a2b7bbca38ce5d9d2259de9c9770da6f12a682ed4f1f0c2666673295bdee4cdbfb1d93cee14534279274ee5c064b72fe09c65c7b1eaddb88c8c73b1933dd81838473d53d946601eab1bcacbb88026339410870c9648a1828a6bff738136a800ce5fb5350873c1896624f04da8ed2df2a039b7a5af7ff31dbb6267f76c79ab4c7ef04f09b951aae7bd8b933eb44cd5435a228c66fb83059562c311c62822f44b16c88f1c7d3d7e158cd60f282e50f20e5cab51c16e4d2678c57f42840b6d11134e64407d274a6da2cfea18d899186e8bf62612d242d63ec0803321dc638ab7645d51ee54a0bbee52685a3c4f73f5ab69a6a0b86ef3aa0ca42aa88221dd2e403b8cb8ead2ce9b86dd11367b0d78c7115edf7367bdf80fe88661ab28e20e845d01569d907c8ca37833956485168902b2cb89b6c23d877c3aa8b21688ebbec883f2d320aad752eb13b4c23a541cf11af5c930ceb4530919c4dc83249b38586fa3bee92cc711cb65792099a34c11e01cbb1e506cfbedbb26cbea87b907b25d5264a23c9081596c9bd649ac00b1c77c9d9711900ae1467ef008d21e276720834825d1211b904b4764ebd453c49057ef730911a4c1e13071d320c10f016e1db58c8a0a2368191eb04ddf762bbc63a5972b6abbce99868dde751e12c0c96f62d715c4d7d44e1384d926e06df15ce9486fc87c97fbff46f5be6834ba59d298e6b0ebcd050e32c2fa15720ec39fdb975c0790fe48ef1298b524598af974d41d5d0d3c092194f4e0183558919631cbbb21bbbc841cd36f55bcdba31eb19538e7c5c08c722b816c0234670cfe1ad161bae101003a28c09931ea30360d98fd29864db130eb8d53ea651d4e706d80e44eb1b76cd91cfd7601c59a64e3b7665a4360d9e2324fbcb29b3df3f2049c932f01f356a0de8e4f0af0cb44cfb7afdf567ad9936cb71318c7d72c873e558e46ecb51e48f884412245ea99b021924990738c191494c21f31f21c8f203a0878c0953ac11f6359d076d8c7781125606a642214a17f3f4675da50a3974cd61697fc7c0fe89bd07282d912efc43370ed9ad08b7bb786c36919f696620252643dd712651e17074545900302891a853f6438e1fd436b706588545a21972cc134c28609b25c709e9a631801cf0ed01e15c63dc2606be2342592c248704fb18b31bc1b9d950a822587f32de80e72697243c8692f198032a01070b33cf5bff7329a6710fb441b9d55e482f18285482ae15dabe2d9b27df575a72b1846866e01213ed5a6c641f3b479057e70346bb915648aa6f61445281b26f122f9cb744e31602f9ba3ce12bb18098ed4c332e3ba8807a541d8315b086a265fb06bd1448932e1965e8518e2eb1d45ecb7d2d0e7404d9e34976ad69290d69be89fa306345d2af0dc5bd40df62c1aac52bc047f84b2bb5ea7847040fa8519cc033e1ec9926c07a75724165bfc2afd9a3288e1a22aaba8928a2dcf5d7c8ff0dc89e64b7b2faca4106d0752fe94d3533f4545b46f9556f3c2b695c57ec5546bd536efdeef089a744df34fb9f98ed3acadbe99ac5ef0d4e4a39dc37f16a934a7c007cdf3d59d46ad5527c5e12d40281baf1020d378cd2500cdd16338ebae398eb58a3a72a21b839927c47867d041a80117a6ea04615c83fd82046b815e97715d814c4ac7b2b8512f55d86349bfa688f2cef6bc7bffca674d6a6d7bb245176a0d2b37c92a8965ff66c970c872c4ab19a4c8f56ea30c181454f509edc9c8cc2660535de5ba614590149c2d813f4339c74c1f877847aea1936f734c88afc1ef90b05fa4e59192db60d12db34226f6d8b97d20cda77e39208df1c46e81824d1449ae8a68ca091fc1bf4f7036ad812cf0b732ec283ac422c31d9115ab23c841d634a8174e80bb80981711f54e9073fd7ee7edc033dcde21ca1fd40c136503bddca294b25cf86af167cd1725a198c3b3d6343b0270882ae752e08d7fa05ff3e999904ef2b663767fb64a45ebfbd7d8b282554bd2cb14fd3faad4ca6ce291e71d308e1ac61465128ec828a71731a99befb0050306ff44ce0f464a12d795e8d317af0d8226e5f0584604005915147112cca9b16c033cd9125547aa2b283e879b7446b0921af3aa0ea720510ec0566171a696c8aa44d4aad2518f64c384fd4d5c91f0e37c58640a7796f89b94e4b4889635e3bfe2e53373feffaecf8abc38e0668bbb4d987564b08f8dea9099fe6bf77ac2395a6d9f63700eacb985bc13f2bd83308f0a3aee0a138cb2479d880e70b231d33c43bc50e69030c4060e9c429a48b80c13a42dd9559a945006b1ef89b62ff1e7808c0fecc00785803b17e13405b02cb1c064803473870186613480200b9af517cd2e28268660d73ee9123cce25330c0965109e5dc88d0b887380e5ecd8cd453f4bc8c197fb320829b412c7fd259bb197095eac51932de95e8f9632dd7e4b485c6dd8cb8c64073c47d270d35d8306aad80a7679365a468e8baa16e19a2adceccb6c8423fb3ecd9949792befe586276d084c88b626c8d604258ecd45f6c9d81705274256502e5c116e21201dd3520d35397cf2500c878510910fd9046f5f3c989b82319222d9aa442ea22a40e804e26d413f18d08562e812b1dc4602538d0cca6e2047344495fa0cbc26fc3339179e8623ff7d503cc65e25a13b12743064b32ecaf504f9ebb07d1fb6c8432a18b51d0b941c0815bcd6f6e09240d7748199bace99c6988c85581b74d5123e59e20d39a54c553c4cd1bfe2ce51ad4d4578f06533316841976c3d1d53137ceb3c3349394fe5f1072906716c0cc5dd3a959e622e16aa4fd3fc485432c5d06b89ac9391b494143b49b1be9c6fb5fe3500ddacea9766de19846d7f2b1f845ccb572a9023e588e6a273c99aabc56a57221dd738b7d8733d48ec1c841e525c08fe4aa0a45b80dc0e2e5fd9ab12b474ea594361fdcddcb7008b4ecf4531ef2e857fdfae5d41ae2e30786b1bfaf179920eb3d26340dd874ca857f08da3f58a422f985b1ce0ee42e60e13c9595231428a4d44be0bac51975ddff3608d21c9c25146f3a695906e405e8e9b9043160ae193274b72608c257c606eac8992ed0334c706d599cbcb19271bb175f9117ce0fe49bc1fe23c4994584e3d66e18681dc6c833be9b83006787f0c3320f10e1330fca949a96798e22f5d963cb3a29ac15ce1f69009b32e18b20d785323d59819224031a6800f037c319a8929233a710f7596c5d2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem maskMerge : merged=(mask1 ||| mask2) := by decide +kernel

private theorem highComplete (i : ℕ) (inside : i<65536) :
    (R84PivotRank.branch 252835315 0 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 1 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 2 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 3 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 4 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 5 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 6 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 7 lowWeights highWeights (1048510464+i-795740684))=true ↔ FourthRep.Reach 68 (1048510464+i) := by
  have base : Limits.initial 68=795740684 := by decide +kernel
  have cap : Limits.checkBounds 68 7 (1048576000-1)=true := by decide +kernel
  have reached := PureReverse.dense_bit 68 7 (1048576000-1) (1048510464+i) cap (by omega)
  rw [base] at reached
  have floor : 795740684 ≤ 1048510464+i := by omega
  have loAgree : PureReverse.lowWs 68=lowWeights := by decide +kernel
  have hiAgree : PureReverse.highWs 68=highWeights := by decide +kernel
  have capShape : (1048576000-1)-795740684=252835315 := by decide +kernel
  have dense : PureReverse.denseRows 68 7 (1048576000-1) =
    _root_.Balanced.runRows id 7 252835315
      (_root_.Balanced.reverseRows 7 (_root_.Balanced.runRows id 7 252835315 [1] lowWeights)) highWeights := by
    rw [R84Dense.modelRows,base,loAgree,hiAgree,capShape]
  rw [dense, R84PivotRank.split _ _ _ _ (by omega)] at reached
  exact ⟨fun good => reached.mpr ⟨floor,good⟩, fun good => (reached.mp good).2⟩

private theorem highPrefix0 : FourthWindow.missingSum merged 0=0 := by
  simp [FourthWindow.missingSum]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk1 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 0 4096)=2146 := by decide +kernel
private theorem highPrefix1 : FourthWindow.missingSum merged 4096=2146 :=
  SevenCount.Tally.extend highPrefix0 highChunk1 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk2 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 4096 4096)=2133 := by decide +kernel
private theorem highPrefix2 : FourthWindow.missingSum merged 8192=4279 :=
  SevenCount.Tally.extend highPrefix1 highChunk2 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk3 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 8192 4096)=2109 := by decide +kernel
private theorem highPrefix3 : FourthWindow.missingSum merged 12288=6388 :=
  SevenCount.Tally.extend highPrefix2 highChunk3 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk4 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 12288 4096)=2123 := by decide +kernel
private theorem highPrefix4 : FourthWindow.missingSum merged 16384=8511 :=
  SevenCount.Tally.extend highPrefix3 highChunk4 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk5 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 16384 4096)=2063 := by decide +kernel
private theorem highPrefix5 : FourthWindow.missingSum merged 20480=10574 :=
  SevenCount.Tally.extend highPrefix4 highChunk5 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk6 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 20480 4096)=2095 := by decide +kernel
private theorem highPrefix6 : FourthWindow.missingSum merged 24576=12669 :=
  SevenCount.Tally.extend highPrefix5 highChunk6 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk7 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 24576 4096)=2061 := by decide +kernel
private theorem highPrefix7 : FourthWindow.missingSum merged 28672=14730 :=
  SevenCount.Tally.extend highPrefix6 highChunk7 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk8 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 28672 4096)=2100 := by decide +kernel
private theorem highPrefix8 : FourthWindow.missingSum merged 32768=16830 :=
  SevenCount.Tally.extend highPrefix7 highChunk8 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk9 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 32768 4096)=2086 := by decide +kernel
private theorem highPrefix9 : FourthWindow.missingSum merged 36864=18916 :=
  SevenCount.Tally.extend highPrefix8 highChunk9 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk10 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 36864 4096)=2108 := by decide +kernel
private theorem highPrefix10 : FourthWindow.missingSum merged 40960=21024 :=
  SevenCount.Tally.extend highPrefix9 highChunk10 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk11 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 40960 4096)=2100 := by decide +kernel
private theorem highPrefix11 : FourthWindow.missingSum merged 45056=23124 :=
  SevenCount.Tally.extend highPrefix10 highChunk11 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk12 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 45056 4096)=2161 := by decide +kernel
private theorem highPrefix12 : FourthWindow.missingSum merged 49152=25285 :=
  SevenCount.Tally.extend highPrefix11 highChunk12 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk13 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 49152 4096)=2130 := by decide +kernel
private theorem highPrefix13 : FourthWindow.missingSum merged 53248=27415 :=
  SevenCount.Tally.extend highPrefix12 highChunk13 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk14 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 53248 4096)=2138 := by decide +kernel
private theorem highPrefix14 : FourthWindow.missingSum merged 57344=29553 :=
  SevenCount.Tally.extend highPrefix13 highChunk14 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk15 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 57344 4096)=2061 := by decide +kernel
private theorem highPrefix15 : FourthWindow.missingSum merged 61440=31614 :=
  SevenCount.Tally.extend highPrefix14 highChunk15 (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem highChunk16 :
    FourthWinFast.pop 4096 (SevenCount.Tally.slice merged 61440 4096)=2084 := by decide +kernel
private theorem highPrefix16 : FourthWindow.missingSum merged 65536=33698 :=
  SevenCount.Tally.extend highPrefix15 highChunk16 (by decide)

private theorem highMiss : FourthWinFast.pop 65536 merged=33698 := by
  exact (SevenCount.Tally.pop_eq_sum _ _ (by decide)).trans highPrefix16
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem lowExtra :
    Sparse84.tally 12 ((Sparse84.candidates 1048510464 (1048510464+65536)).filter (fun q => !(merged.testBit (q-1048510464))))=4 :=
  by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro one two
  have maskSound (i : ℕ) (inside : i<65536) :
      Sparse84.represented (1048510464+i) ↔ FourthRep.Reach 3 (1048510464+i) ∨ merged.testBit i=true := by
    rw [maskMerge,Nat.testBit_lor,one i inside,two i inside]
    have all : (R84PivotRank.branch 252835315 0 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 1 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 2 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 3 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 4 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 5 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 6 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 7 lowWeights highWeights (1048510464+i-795740684)) = (R84PivotRank.branch 252835315 0 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 1 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 2 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 3 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 4 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 5 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 6 lowWeights highWeights (1048510464+i-795740684) || R84PivotRank.branch 252835315 7 lowWeights highWeights (1048510464+i-795740684)) := by ac_rfl
    rw [all,highComplete i inside]
    exact (Sparse84.public_rep _ (by omega)).symm
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H4
  exact Sparse84.difference_page 1048510464 65536 merged 33698 4 33694
    maskSound (by decide) highMiss lowExtra rfl
end Proof
end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
