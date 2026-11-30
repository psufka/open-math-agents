import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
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

def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0

def trim (v cap : ℕ) : ℕ := if v.log2 ≤ cap then v else v % (1 <<< (cap+1))

theorem trim_bit (v cap q : ℕ) (le : q ≤ cap) : (trim v cap).testBit q = v.testBit q := by
  unfold trim
  split
  · rfl
  · simp [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, show q < cap+1 by omega]

def newCell (cap d : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => lookup old 0
  | k+1 => if d ≤ cap then lookup old (k+1) ||| ((trim (lookup old k) (cap-d)) <<< d)
            else lookup old (k+1)

def advance (C H d : ℕ) (old : List ℕ) : List ℕ :=
  (List.range (C+1)).map (newCell H d old)

def ExactRows (w : ℕ → ℕ) (P : Finset ℕ) (C H : ℕ) (old : List ℕ) : Prop :=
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
def strictRows {α : Type} : List ℕ → (List ℕ → α) → α
  | [], done => done []
  | v::tail, done => match v with
    | 0 => strictRows tail (fun rest => done (0::rest))
    | pred+1 => strictRows tail (fun rest => done ((pred+1)::rest))

theorem strictRows_eq {α : Type} (values : List ℕ) (done : List ℕ → α) : strictRows values done = done values := by
  induction values generalizing done with
  | nil => rfl
  | cons v tail ih => cases v <;> simp only [strictRows,ih]

def tables (w : ℕ → ℕ) (C H : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 => strictRows (tables w C H n) (advance C H (w n))

theorem tables_exact (w : ℕ → ℕ) (C H n : ℕ) : ExactRows w (range n) C H (tables w C H n) := by
  induction n with
  | zero => simpa [tables] using start_exact w C H
  | succ n ih =>
    rw [Finset.range_add_one,tables,strictRows_eq]
    exact advance_exact ih (by simp)

def fullMask (v lo hi : ℕ) : Bool := decide ((v >>> lo) % (1 <<< (hi+1-lo)) = (1 <<< (hi+1-lo))-1)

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

namespace FourthRep
open Finset
open Finset

abbrev B : ℕ := 340250525752

def primes (n : ℕ) : Finset ℕ := (range n).filter (fun p => 7 ≤ p ∧ p.Prime)
def offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
def weight (p : ℕ) : ℕ := p^4/240

def BRep (m : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ m = ∑ p ∈ s, p^4

def Reach (k q : ℕ) : Prop :=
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

def countVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then 1 else 0
def powVal (p : ℕ) := if 7 ≤ p ∧ p.Prime then p^4 else 0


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
def primes : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823]
def atPrime (i : ℕ) := primes[i]?.getD 0
def weight (i : ℕ) := (atPrime i)^4/240
end FourthQuotientCount.DAG.Audit.Data

namespace Index81
open Finset FourthQuotientCount FourthQuotientCount.DAG.Audit.Data
namespace PrimeImageBlocks
def valid (b len : ℕ) (options : List ℕ) := (List.range len).all (fun x =>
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
theorem index_iff (k q : ℕ) :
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

end Index81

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

def low (k : ℕ) := range k
def high (k : ℕ) := range 132 \ low k
def pivot (k : ℕ) := weight (k-1)
def down (k i : ℕ) := pivot k-weight i
def up (k i : ℕ) := weight i-pivot k
def initial (k : ℕ) := ∑ i ∈ low k, weight i

/-- The cheapest `c+1` omissions and additions bound the price of any larger exchange. -/
def cheapLow (k c : ℕ) := low k \ range (k-(c+1))
def cheapHigh (k c : ℕ) := range (k+(c+1)) \ low k

def checkBounds (k c cap : ℕ) : Bool :=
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

theorem row69 : checkBounds 69 10 1400062573=true := by decide +kernel
theorem row70 : checkBounds 70 9 1417710523=true := by decide +kernel
theorem row71 : checkBounds 71 8 1417710523=true := by decide +kernel
theorem row72 : checkBounds 72 7 1417710523=true := by decide +kernel
end FourthExchange.Limits
namespace WitnessLedger
open Finset FourthQuotientCount
open FourthExchange

private structure Row where
  offset : ℕ
  omitted : ℕ
  added : ℕ

private def cut (xs : List ℕ) (mask : ℕ) := xs.filter (fun i => mask.testBit i)

private def lowIds := List.range 65
private def highIds : List ℕ := (List.range 76).filter (fun i => decide (65 ≤ i))

private theorem lowNodup : lowIds.Nodup := List.nodup_range
private theorem highNodup : highIds.Nodup := List.nodup_range.filter _

private theorem low_subset (bits : ℕ) : (cut lowIds bits).toFinset ⊆ Limits.low 65 := by
  intro i hi
  have within := (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
  exact mem_range.mpr (List.mem_range.mp within)

private theorem high_subset (bits : ℕ) : (cut highIds bits).toFinset ⊆ Limits.high 65 := by
  intro i hi
  have within := (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
  have limits := List.mem_filter.mp within
  exact mem_sdiff.mpr ⟨mem_range.mpr ((List.mem_range.mp limits.1).trans_le (by decide)),
      fun h => (Nat.not_lt_of_ge (of_decide_eq_true limits.2)) (mem_range.mp h)⟩

private def valid (r : Row) : Bool :=
  let a := cut lowIds r.omitted
  let b := cut highIds r.added
  decide (904210366+r.offset < 905052207 ∧ a.length=b.length ∧ b.length≤8 ∧
    904210366+r.offset = 608818960+(a.map (Limits.down 65)).sum+(b.map (Limits.up 65)).sum)

private theorem row_sound (r : Row) (check : valid r=true) :
    OMA.S_oeis_a121571.Rep (240*(904210366+r.offset)+81) := by
  let q := 904210366+r.offset
  let a := cut lowIds r.omitted
  let b := cut highIds r.added
  have fields : q < 905052207 ∧ a.length=b.length ∧ b.length≤8 ∧
    q=608818960+(a.map (Limits.down 65)).sum+(b.map (Limits.up 65)).sum :=
    of_decide_eq_true check
  obtain ⟨before,eq,rank,cost⟩ := fields
  have chain : FourthRep.Reach 65 q := by
    apply (Index81.index_iff 65 q).mpr
    have ok : Limits.checkBounds 65 8 905052206 = true := by decide +kernel
    apply (Limits.bounded 65 8 905052206 q ok (by omega)).mpr
    have nA : a.Nodup := lowNodup.filter _
    have nB : b.Nodup := highNodup.filter _
    have origin : Limits.initial 65=608818960 := by decide +kernel
    refine ⟨a.toFinset,low_subset r.omitted,b.toFinset,high_subset r.added,?_,?_,?_⟩
    · simpa only [List.toFinset_card_of_nodup nA,List.toFinset_card_of_nodup nB] using eq
    · simpa only [List.toFinset_card_of_nodup nB] using rank
    · rw [origin,List.sum_toFinset _ nA,List.sum_toFinset _ nB]
      exact cost
  change FourthRep.BRep (240*q+81)
  have within : 240*q+81≤FourthRep.B := by change 240*q+81≤340250525752; omega
  exact (FourthRep.rep_iff within).mpr ⟨16,by decide,65,by decide,q,
    by change q≤1417710523; omega,by omega,chain⟩

private theorem allAppendOK {α : Type} (check : α → Bool) (left right : List α)
    (l : left.all check=true) (r : right.all check=true) :
    (left ++ right).all check=true := by
  simp only [List.all_append,l,r,Bool.and_self]

private def chunk0 : List Row := [⟨841698,9232380339916177408,4574792530279968800768⟩,⟨838128,9263904450680979458,21103075220323727048704⟩,⟨836411,306244775743389696,9998135287950576975872⟩,⟨834568,76631631162507264,10293283193129929801728⟩,⟨832474,31525197395820544,5829171127292218310656⟩,⟨831134,1153009465537396736,6161212520618990239744⟩,⟨825062,306244791857905664,3357307421415138394112⟩,⟨823702,1171006409299460224,19959377087753734848512⟩,⟨823355,9223372041149755396,3209733468825461981184⟩,⟨822420,11261198158790672,2029141848108050677760⟩,⟨817823,578712552117157890,9998135287950576975872⟩,⟨815919,10168283533934593,5275768805080931762176⟩,⟨813376,1155182375659896832,4316538113248035078144⟩,⟨809874,1729382256910796808,6714614842830276788224⟩,⟨806729,2305878227945530368,2250502776992565297152⟩,⟨805937,4611687135185993760,2176715800697727090688⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk0OK : chunk0.all valid=true := by decide +kernel

private def chunk1 : List Row := [⟨803873,18446761665904513024,4021390208068682252288⟩,⟨802262,22588367417901568,9998135287950576975872⟩,⟨797475,149744687610331648,5792277639144799207424⟩,⟨795577,1157426203745853696,4021390208068682252288⟩,⟨790534,2377900607546655232,4242751136953196871680⟩,⟨787679,18446744073714270400,2250502776992565297152⟩,⟨787487,576466254156529728,2176715800697727090688⟩,⟨785814,576465322152820736,2176715800697727090688⟩,⟨784187,19142497473142784,2914585563646109155328⟩,⟨782330,28246577996739117120,11695235742731855724544⟩,⟨780045,2594077783411920904,7784525999105430781952⟩,⟨777734,76631562409476192,3800029279184167632896⟩,⟨776663,4611690453517991936,9998135287950576975872⟩,⟨771046,9225626035695911936,20328311969227925880832⟩,⟨770900,9224497936761946120,10883579003488635453440⟩,⟨769648,4683743887343227008,4353431601395454181376⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk1OK : chunk1.all valid=true := by decide +kernel

private def chunk2 : List Row := [⟨767708,2305878228079738912,9998135287950576975872⟩,⟨763532,864691162816053248,11031152956078311866368⟩,⟨762322,18446744074246685248,9998135287950576975872⟩,⟨759350,2306405959167901712,2250502776992565297152⟩,⟨754080,4612811952693985282,3947603231773844045824⟩,⟨752345,9223372586611130496,2287396265139984400384⟩,⟨751785,18446744074255892480,5570916710260284588032⟩,⟨750777,577024801768472586,3357307421415138394112⟩,⟨747688,4611703885491339300,3357307421415138394112⟩,⟨743591,18446744075857039372,2287396265139984400384⟩,⟨742595,9223416292197793796,7563165070220916162560⟩,⟨742459,2310346608883269632,3467987885857395703808⟩,⟨740096,20266198323167305,1733993942928697851904⟩,⟨739722,4613955410431836160,4316538113248035078144⟩,⟨738253,4611756558970265600,6161212520618990239744⟩,⟨734595,18049585029054529,1143698132569992200192⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk2OK : chunk2.all valid=true := by decide +kernel

private def chunk3 : List Row := [⟨726625,1155175503443820552,19442868253689867403264⟩,⟨724534,180146201834815488,3947603231773844045824⟩,⟨724194,2451084097200586784,6935975771714791407616⟩,⟨722840,288525045804826624,5718490662849961000960⟩,⟨720114,1301540567187984384,20881714291439212429312⟩,⟨719264,9223389629577693192,10293283193129929801728⟩,⟨719230,27022148057956352,2176715800697727090688⟩,⟨718380,9227875911376830466,20328311969227925880832⟩,⟨713807,144194559071485952,2250502776992565297152⟩,⟨711508,292733975797957632,2176715800697727090688⟩,⟨711077,146509924401152008,5792277639144799207424⟩,⟨710845,4629700417474797568,10440857145719606214656⟩,⟨708633,2323857545162178560,10883579003488635453440⟩,⟨706940,54078448620013568,10293283193129929801728⟩,⟨704045,76563392688820224,3209733468825461981184⟩,⟨703738,578154000210199040,38627482090347801083904⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk3OK : chunk3.all valid=true := by decide +kernel

private def chunk4 : List Row := [⟨700934,325385075225004032,7563165070220916162560⟩,⟨700560,2377900637611360576,10514644122014444421120⟩,⟨698184,720575942543540288,10440857145719606214656⟩,⟨697555,2449959846624100352,19996270575901153951744⟩,⟨696229,18447170684221128708,8042780416137364504576⟩,⟨694077,18446744078541422600,3800029279184167632896⟩,⟨692601,9223372174830731280,2287396265139984400384⟩,⟨687215,1161928703863689280,3467987885857395703808⟩,⟨686770,4611972716084330496,12064170624206046756864⟩,⟨681060,2305913377993523202,3209733468825461981184⟩,⟨679711,4755801275222851600,4353431601395454181376⟩,⟨677315,1155173338916585472,10293283193129929801728⟩,⟨672932,18446746273271775240,10293283193129929801728⟩,⟨668581,720578147992600576,4353431601395454181376⟩,⟨659869,216172784270704640,9998135287950576975872⟩,⟨659811,9241386443954192576,20328311969227925880832⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk4OK : chunk4.all valid=true := by decide +kernel

private def chunk5 : List Row := [⟨658173,576478346639048708,5275768805080931762176⟩,⟨653610,2305878331024998404,9998135287950576975872⟩,⟨653549,38289393462542344,3209733468825461981184⟩,⟨646378,9223372055108387104,2250502776992565297152⟩,⟨645586,648518621221355528,38332334185168448258048⟩,⟨636831,2323857957512544288,6382573449503504859136⟩,⟨636600,577586656773670912,3357307421415138394112⟩,⟨636083,9223374510764328960,3467987885857395703808⟩,⟨634753,4611712406706455560,5718490662849961000960⟩,⟨631829,324259173708595201,3357307421415138394112⟩,⟨629096,78883362224209920,4464112065837711491072⟩,⟨627408,3659209057042432,2176715800697727090688⟩,⟨626241,2306423553500643584,10440857145719606214656⟩,⟨622670,4616189635234627620,5829171127292218310656⟩,⟨622196,18446744074817175552,5570916710260284588032⟩,⟨620443,144257029371330560,2029141848108050677760⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk5OK : chunk5.all valid=true := by decide +kernel

private def chunk6 : List Row := [⟨620324,148627583829805056,9998135287950576975872⟩,⟨619905,9223444604622233600,38332334185168448258048⟩,⟨619366,4611757211805286401,5792277639144799207424⟩,⟨618879,9223372311732699216,2250502776992565297152⟩,⟨617492,10704845208027138,5718490662849961000960⟩,⟨612212,1153062242229552128,3209733468825461981184⟩,⟨608777,4611703614908400160,2250502776992565297152⟩,⟨604344,218424581931663616,4316538113248035078144⟩,⟨596622,1153062242363637920,3209733468825461981184⟩,⟨594399,2594073386439163936,12064170624206046756864⟩,⟨591475,306244777093890048,3357307421415138394112⟩,⟨589221,4611723951578546180,4021390208068682252288⟩,⟨589023,360287970257272848,3800029279184167632896⟩,⟨587814,3387612505047040,2176715800697727090688⟩,⟨585984,146366992184545280,2029141848108050677760⟩,⟨584811,6755400649031680,1733993942928697851904⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk6OK : chunk6.all valid=true := by decide +kernel

private def chunk7 : List Row := [⟨582431,18446814446882914816,4242751136953196871680⟩,⟨580102,9223372174294781954,2250502776992565297152⟩,⟨578504,1297036692682719746,6308786473208666652672⟩,⟨578306,37155109242667016,5275768805080931762176⟩,⟨578256,144141851232845824,5275768805080931762176⟩,⟨573966,150870587517173792,5829171127292218310656⟩,⟨572446,18446744073986508800,9998135287950576975872⟩,⟨571983,4612248968380826632,5570916710260284588032⟩,⟨571086,612489551469871172,5792277639144799207424⟩,⟨570820,2305843696408461826,5275768805080931762176⟩,⟨567958,81064827719516168,2176715800697727090688⟩,⟨567909,720576490671964416,10551537610161863524352⟩,⟨566445,4611721271519215632,3357307421415138394112⟩,⟨566107,576465153571168256,2029141848108050677760⟩,⟨561991,578712552184266752,2287396265139984400384⟩,⟨560314,38285097958375424,5570916710260284588032⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk7OK : chunk7.all valid=true := by decide +kernel

private def chunk8 : List Row := [⟨558597,82225877571600416,7600058558368335265792⟩,⟨558121,2594073387512891393,4353431601395454181376⟩,⟨555051,37717646887616513,9998135287950576975872⟩,⟨551457,11329367946821633,3209733468825461981184⟩,⟨548721,648518484048740360,4242751136953196871680⟩,⟨547605,90353476382490624,6308786473208666652672⟩,⟨546295,76574387838386176,6161212520618990239744⟩,⟨542288,4611826756989616136,2287396265139984400384⟩,⟨541281,9511602962770690176,11584555278289598414848⟩,⟨540805,162165870471151616,4058283696216101355520⟩,⟨537762,162199955329548544,5718490662849961000960⟩,⟨537711,18446744090890600452,3357307421415138394112⟩,⟨537592,1548121230278656,2914585563646109155328⟩,⟨534872,72066391204691977,1143698132569992200192⟩,⟨533472,2305843009247641601,1733993942928697851904⟩,⟨530972,9223372054572041216,2250502776992565297152⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk8OK : chunk8.all valid=true := by decide +kernel

private def chunk9 : List Row := [⟨529217,577727389765730305,10440857145719606214656⟩,⟨527402,288232592422993920,1733993942928697851904⟩,⟨527283,4755802306417524736,12211744576795723169792⟩,⟨525566,2308095358783193160,19442868253689867403264⟩,⟨524767,595601051256619012,19959377087753734848512⟩,⟨501409,297237575406469192,3209733468825461981184⟩,⟨499710,576469827636428800,3209733468825461981184⟩,⟨495601,85570591943303168,7563165070220916162560⟩,⟨492820,9223372037139988546,2176715800697727090688⟩,⟨490621,289356277266515968,5275768805080931762176⟩,⟨486075,18446814442462642184,6308786473208666652672⟩,⟨484619,9587810113683520,5275768805080931762176⟩,⟨484164,7318383821324288,2287396265139984400384⟩,⟨482631,1441152988860121092,11326300861257664692224⟩,⟨482046,864691128522506241,4242751136953196871680⟩,⟨479483,38280599517003808,2914585563646109155328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk9OK : chunk9.all valid=true := by decide +kernel

private def chunk10 : List Row := [⟨477548,577586654391369728,5570916710260284588032⟩,⟨475484,18447588498641781760,38848843019232315703296⟩,⟨474379,162130686164075520,9998135287950576975872⟩,⟨472737,9223514973366386700,4242751136953196871680⟩,⟨471887,22658735625208000,2250502776992565297152⟩,⟨470606,9223380867374645280,3947603231773844045824⟩,⟨469058,580964626808700934,3467987885857395703808⟩,⟨466441,18446744082299488896,5570916710260284588032⟩,⟨464768,36873256309882880,9998135287950576975872⟩,⟨464350,18446748471772839970,5718490662849961000960⟩,⟨462751,10448421504252117008,4095177184363520458752⟩,⟨460841,2449958199437033568,6382573449503504859136⟩,⟨457736,6808176015966208,3431094397709976600576⟩,⟨455560,9223935536580788288,19738016158869220229120⟩,⟨451246,146375792572498048,9998135287950576975872⟩,⟨450797,2310364201161588736,4316538113248035078144⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk10OK : chunk10.all valid=true := by decide +kernel

private def chunk11 : List Row := [⟨449311,9241386437511790592,19885590111458896642048⟩,⟨447264,1297038891714347520,12064170624206046756864⟩,⟨446720,9223407393025556496,4242751136953196871680⟩,⟨444704,9232379236114235400,12064170624206046756864⟩,⟨442460,28147635110019080,4021390208068682252288⟩,⟨439059,18446744143527936000,3431094397709976600576⟩,⟨438958,9223372037928722432,2176715800697727090688⟩,⟨437937,36064118964224002,1733993942928697851904⟩,⟨435075,306253570754216464,3467987885857395703808⟩,⟨426479,2305878193592074248,2176715800697727090688⟩,⟨425453,76562310356860928,2250502776992565297152⟩,⟨424195,1224979102939746816,10883579003488635453440⟩,⟨423506,1154047404518408196,2287396265139984400384⟩,⟨420710,576742777036111872,5570916710260284588032⟩,⟨418388,1170938112877002752,6603934378388019478528⟩,⟨417514,216172799293685792,9998135287950576975872⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk11OK : chunk11.all valid=true := by decide +kernel

private def chunk12 : List Row := [⟨417202,2305847957049573888,3209733468825461981184⟩,⟨416858,18446744074787487780,9998135287950576975872⟩,⟨415199,9223372073363308544,9998135287950576975872⟩,⟨412856,4611694815057297920,2176715800697727090688⟩,⟨412295,4611723403970216192,3467987885857395703808⟩,⟨409320,4755801206570355200,10514644122014444421120⟩,⟨406876,9223653511831536128,5792277639144799207424⟩,⟨405400,580964626876071936,3947603231773844045824⟩,⟨404023,9570149208167552,1143698132569992200192⟩,⟨400010,18446746273269678152,3467987885857395703808⟩,⟨398372,585468501320269824,5829171127292218310656⟩,⟨395023,433473663157698560,4574792530279968800768⟩,⟨388921,648518349562585088,10440857145719606214656⟩,⟨388569,148618787736821760,2029141848108050677760⟩,⟨388537,18577623340810372,1733993942928697851904⟩,⟨384650,432346698099458048,10440857145719606214656⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk12OK : chunk12.all valid=true := by decide +kernel

private def chunk13 : List Row := [⟨383834,2310364201027109056,19738016158869220229120⟩,⟨378550,2305983746706243720,3209733468825461981184⟩,⟨377122,9223442405598957712,3467987885857395703808⟩,⟨376408,4620693219838263296,4058283696216101355520⟩,⟨375823,2882303899225030656,20549672898112440500224⟩,⟨373076,306249250017116160,6308786473208666652672⟩,⟨372039,162135084143476768,3467987885857395703808⟩,⟨371988,2308235683988242432,20328311969227925880832⟩,⟨370357,1153238713713557504,10514644122014444421120⟩,⟨369309,9024825817309184,1143698132569992200192⟩,⟨365001,72093880605999104,2914585563646109155328⟩,⟨364481,18446744074254876673,9998135287950576975872⟩,⟨363715,27584548002856960,3431094397709976600576⟩,⟨363005,288274356616822850,5275768805080931762176⟩,⟨359153,9511672781750681601,12765146899007009718272⟩,⟨349028,45598981660606464,4021390208068682252288⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk13OK : chunk13.all valid=true := by decide +kernel

private def chunk14 : List Row := [⟨348392,18446885086210031648,4316538113248035078144⟩,⟨346494,2305860876277651456,2250502776992565297152⟩,⟨343843,9223372590905569280,3800029279184167632896⟩,⟨341201,4611967854181351424,7341804141336401543168⟩,⟨340565,20968759883290640384,20918607779586631532544⟩,⟨337879,9227875637555920900,4316538113248035078144⟩,⟨332425,37172289128632320,2176715800697727090688⟩,⟨322994,9223372037526388752,3209733468825461981184⟩,⟨320689,1189108631300472832,20771033826996955119616⟩,⟨314358,288274356616831008,5275768805080931762176⟩,⟨313677,2305860601567510592,2176715800697727090688⟩,⟨311788,4611757486955823104,5718490662849961000960⟩,⟨310003,180144053848899584,9998135287950576975872⟩,⟨307467,14073748835536904,9998135287950576975872⟩,⟨307065,20336635786821640,9998135287950576975872⟩,⟨306674,37159097123995648,5275768805080931762176⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk14OK : chunk14.all valid=true := by decide +kernel

private def chunk15 : List Row := [⟨299551,1153220984086462464,4316538113248035078144⟩,⟨298939,324294357546958976,10440857145719606214656⟩,⟨293628,1161928704935331848,3947603231773844045824⟩,⟨291205,290486574016102528,9998135287950576975872⟩,⟨290082,9223372054370190336,2250502776992565297152⟩,⟨287274,289356825814368544,3209733468825461981184⟩,⟨287256,1152991874424766594,2176715800697727090688⟩,⟨285532,432345564229673984,3800029279184167632896⟩,⟨284914,9223372036854809121,5275768805080931762176⟩,⟨283673,9223372036854789136,5275768805080931762176⟩,⟨282517,324259311146502144,5718490662849961000960⟩,⟨281453,18446955182089633792,39217777900706506735616⟩,⟨278308,594477419629379584,10551537610161863524352⟩,⟨277764,1161946330409467904,11104939932373150072832⟩,⟨276380,2314850219207950336,10440857145719606214656⟩,⟨275003,9223373136468115456,3357307421415138394112⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk15OK : chunk15.all valid=true := by decide +kernel

private def chunk16 : List Row := [⟨270991,4611686087155515393,2914585563646109155328⟩,⟨266656,4611721205018263552,2287396265139984400384⟩,⟨261614,594475219599523840,19442868253689867403264⟩,⟨261460,1152930575711997952,3209733468825461981184⟩,⟨257561,25364555126083158018,8743756690938327465984⟩,⟨257062,2308094877748953096,10293283193129929801728⟩,⟨254088,18446748472024530948,6161212520618990239744⟩,⟨250945,9223372041166585984,3209733468825461981184⟩,⟨247317,54115765443362816,10440857145719606214656⟩,⟨244046,4611967493404378112,9998135287950576975872⟩,⟨235183,576463363643539968,2176715800697727090688⟩,⟨234798,2305846582626486272,5570916710260284588032⟩,⟨233081,2377900603261061120,4058283696216101355520⟩,⟨232951,1441151880758558761,10514644122014444421120⟩,⟨230504,1154047404515789312,9998135287950576975872⟩,⟨230321,108121575429013536,3467987885857395703808⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk16OK : chunk16.all valid=true := by decide +kernel

private def chunk17 : List Row := [⟨229103,4899916394580164612,4353431601395454181376⟩,⟨227101,90072010264150020,3209733468825461981184⟩,⟨225992,4611703629940785153,3357307421415138394112⟩,⟨225217,1157495472978397248,19738016158869220229120⟩,⟨223432,11329642690510856,9998135287950576975872⟩,⟨222445,216207967559614528,4021390208068682252288⟩,⟨222146,1153062242632142848,3209733468825461981184⟩,⟨218360,9223407221260419137,3467987885857395703808⟩,⟨217040,4611826756989487108,9998135287950576975872⟩,⟨216625,9225628234714976768,11104939932373150072832⟩,⟨215816,594479548859482624,6308786473208666652672⟩,⟨215806,2305913927715784704,3357307421415138394112⟩,⟨212681,2305844177511907329,5275768805080931762176⟩,⟨212087,148629782823698432,6161212520618990239744⟩,⟨209502,1153027066313048072,19442868253689867403264⟩,⟨208234,54060787714523140,3357307421415138394112⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk17OK : chunk17.all valid=true := by decide +kernel

private def chunk18 : List Row := [⟨204820,9225623840963444740,19738016158869220229120⟩,⟨204012,27022697275981888,5275768805080931762176⟩,⟨201060,1297036694834413568,38332334185168448258048⟩,⟨200877,9223372208655572992,3800029279184167632896⟩,⟨200180,2305878468532895744,5570916710260284588032⟩,⟨199880,288283152709845256,2176715800697727090688⟩,⟨198939,76562327536668672,2250502776992565297152⟩,⟨198568,4611967494477987840,3357307421415138394112⟩,⟨197058,9223372037408440328,2176715800697727090688⟩,⟨195081,1153062518046982144,3357307421415138394112⟩,⟨191377,181269885005873152,38332334185168448258048⟩,⟨191103,4611686044197195777,2029141848108050677760⟩,⟨190755,9223372036854874146,5275768805080931762176⟩,⟨190060,146375784284553216,2250502776992565297152⟩,⟨189612,2305984298873782272,5718490662849961000960⟩,⟨187993,40532397216759816,2914585563646109155328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk18OK : chunk18.all valid=true := by decide +kernel

private def chunk19 : List Row := [⟨185539,108104017602674752,19442868253689867403264⟩,⟨181935,288828510477355008,9998135287950576975872⟩,⟨180875,18446744078012908552,2287396265139984400384⟩,⟨177946,18590859330504949824,20586566386259859603456⟩,⟨177385,865817064869199872,8116567392432202711040⟩,⟨176913,216172786408882208,2250502776992565297152⟩,⟨175736,288239176539734024,1733993942928697851904⟩,⟨175700,1154047404515819584,9998135287950576975872⟩,⟨174118,18446748471756066833,3431094397709976600576⟩,⟨173853,3380448499597313,2914585563646109155328⟩,⟨172112,4611967768818941952,3467987885857395703808⟩,⟨171852,9223372038197084168,3209733468825461981184⟩,⟨170850,1153484471740137512,9998135287950576975872⟩,⟨165456,585467951827648516,3431094397709976600576⟩,⟨165048,292733976315953412,2176715800697727090688⟩,⟨159519,11263397249155076,2029141848108050677760⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk19OK : chunk19.all valid=true := by decide +kernel

private def chunk20 : List Row := [⟨159397,4613163762088673280,6935975771714791407616⟩,⟨158271,577023773157359616,3357307421415138394112⟩,⟨157838,2306054115718856704,4021390208068682252288⟩,⟨157183,109775240917221376,11400087837552502898688⟩,⟨156677,18447026648197906436,4353431601395454181376⟩,⟨155210,9232397927807190016,12617572946417333305344⟩,⟨154483,162164771494297664,3467987885857395703808⟩,⟨148564,2305858402443591680,3467987885857395703808⟩,⟨148200,81065136890052616,9998135287950576975872⟩,⟨145786,9223442543306346496,7341804141336401543168⟩,⟨145531,18446744073844035616,2250502776992565297152⟩,⟨142352,148623254603431936,3800029279184167632896⟩,⟨141185,4755801215093444608,7489378093926077956096⟩,⟨140874,1152921796664886272,2914585563646109155328⟩,⟨140195,1153202979585654944,3209733468825461981184⟩,⟨139717,216181853084712964,5829171127292218310656⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk20OK : chunk20.all valid=true := by decide +kernel

private def chunk21 : List Row := [⟨139713,290482210325136512,2176715800697727090688⟩,⟨135048,578712552385740800,5570916710260284588032⟩,⟨133710,9223372071415841792,2250502776992565297152⟩,⟨133540,576610285893189633,3800029279184167632896⟩,⟨133433,288371663933800448,5275768805080931762176⟩,⟨133071,29273466297387008,6308786473208666652672⟩,⟨131819,76563531201249280,3800029279184167632896⟩,⟨129966,55170194955304960,10514644122014444421120⟩,⟨126855,90076392745598976,3357307421415138394112⟩,⟨121850,4899916394579099715,12064170624206046756864⟩,⟨119562,18718086488129537,5275768805080931762176⟩,⟨115534,36320167600324672,2176715800697727090688⟩,⟨113989,9223372038197216256,3209733468825461981184⟩,⟨111871,162130686633837056,2287396265139984400384⟩,⟨111650,4613093393344495632,12064170624206046756864⟩,⟨111073,45040398615183616,2250502776992565297152⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk21OK : chunk21.all valid=true := by decide +kernel

private def chunk22 : List Row := [⟨110058,75435293892673552,3467987885857395703808⟩,⟨104057,648518483948077056,4242751136953196871680⟩,⟨103769,324259173237852160,9998135287950576975872⟩,⟨102358,9223372041149743118,2176715800697727090688⟩,⟨98968,146366992201302016,2029141848108050677760⟩,⟨95540,18446884811231993856,4058283696216101355520⟩,⟨95173,18446744073978020608,2250502776992565297152⟩,⟨93852,144134996467122176,2914585563646109155328⟩,⟨92821,1153484455638212608,2250502776992565297152⟩,⟨92185,18447869974154313856,11031152956078311866368⟩,⟨91704,1153062277528682528,9998135287950576975872⟩,⟨87330,360287970189639705,5570916710260284588032⟩,⟨84916,2306969458877464576,10293283193129929801728⟩,⟨84089,9223934986808229968,19442868253689867403264⟩,⟨83974,360287970189639818,5570916710260284588032⟩,⟨81631,9223935021302153217,38332334185168448258048⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk22OK : chunk22.all valid=true := by decide +kernel

private def chunk23 : List Row := [⟨80915,9224497936762683408,4058283696216101355520⟩,⟨75831,612489557912324100,5792277639144799207424⟩,⟨73254,18446744073978053376,2250502776992565297152⟩,⟨68918,9223380850127667272,5718490662849961000960⟩,⟨66278,40536863414419456,2250502776992565297152⟩,⟨66140,144414530116518016,2250502776992565297152⟩,⟨64798,9223372384747130880,3431094397709976600576⟩,⟨64159,5348024557633664,2029141848108050677760⟩,⟨59165,27030943613059074,3800029279184167632896⟩,⟨56542,18446814442454123008,4021390208068682252288⟩,⟨56254,290763719661617152,6308786473208666652672⟩,⟨55550,2306406509996703744,5718490662849961000960⟩,⟨51759,76565591745363984,3209733468825461981184⟩,⟨51171,18447025686125215876,7489378093926077956096⟩,⟨50314,2305913382789713920,2250502776992565297152⟩,⟨50025,1153202982267912256,9998135287950576975872⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk23OK : chunk23.all valid=true := by decide +kernel

private def chunk24 : List Row := [⟨46088,9223407221294006274,3467987885857395703808⟩,⟨42766,72708504921571360,6161212520618990239744⟩,⟨42645,72268738925166592,2250502776992565297152⟩,⟨42109,144748644212408832,2287396265139984400384⟩,⟨41541,144207547186806784,9998135287950576975872⟩,⟨40630,9223442405599625216,3467987885857395703808⟩,⟨37610,9223389629040951560,3431094397709976600576⟩,⟨34222,18447166288322101376,12322425041237980479488⟩,⟨33926,2305844383603359746,5275768805080931762176⟩,⟨32736,432345632947077248,5718490662849961000960⟩,⟨29773,98956046499872,1143698132569992200192⟩,⟨28826,4611703679332909320,9998135287950576975872⟩,⟨24124,2306968909120537736,2287396265139984400384⟩,⟨23613,361413870096494592,4353431601395454181376⟩,⟨21533,4611721340238692356,3357307421415138394112⟩,⟨20735,4611723401891938304,3431094397709976600576⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk24OK : chunk24.all valid=true := by decide +kernel

private def chunk25 : List Row := [⟨19401,9223372041149755396,2176715800697727090688⟩,⟨18466,576469569871282180,5275768805080931762176⟩,⟨16077,1153625192086372352,6308786473208666652672⟩,⟨14937,27022147536814084,5275768805080931762176⟩,⟨13730,578713101877182464,5718490662849961000960⟩,⟨8705,18518801667747577920,39217777900706506735616⟩,⟨7634,328763322553860104,4574792530279968800768⟩,⟨4477,9223374235879080992,2287396265139984400384⟩,⟨3242,9223407221260945408,3467987885857395703808⟩,⟨2092,9223512778772316192,4021390208068682252288⟩,⟨0,9225659021577420928,4574792530279968800768⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk25OK : chunk25.all valid=true := by decide +kernel

private def suffix25 : List Row := chunk25
private theorem suffix25OK : suffix25.all valid=true := chunk25OK

private def suffix24 : List Row := chunk24 ++ suffix25
private theorem suffix24OK : suffix24.all valid=true :=
  allAppendOK valid chunk24 suffix25 chunk24OK suffix25OK

private def suffix23 : List Row := chunk23 ++ suffix24
private theorem suffix23OK : suffix23.all valid=true :=
  allAppendOK valid chunk23 suffix24 chunk23OK suffix24OK

private def suffix22 : List Row := chunk22 ++ suffix23
private theorem suffix22OK : suffix22.all valid=true :=
  allAppendOK valid chunk22 suffix23 chunk22OK suffix23OK

private def suffix21 : List Row := chunk21 ++ suffix22
private theorem suffix21OK : suffix21.all valid=true :=
  allAppendOK valid chunk21 suffix22 chunk21OK suffix22OK

private def suffix20 : List Row := chunk20 ++ suffix21
private theorem suffix20OK : suffix20.all valid=true :=
  allAppendOK valid chunk20 suffix21 chunk20OK suffix21OK

private def suffix19 : List Row := chunk19 ++ suffix20
private theorem suffix19OK : suffix19.all valid=true :=
  allAppendOK valid chunk19 suffix20 chunk19OK suffix20OK

private def suffix18 : List Row := chunk18 ++ suffix19
private theorem suffix18OK : suffix18.all valid=true :=
  allAppendOK valid chunk18 suffix19 chunk18OK suffix19OK

private def suffix17 : List Row := chunk17 ++ suffix18
private theorem suffix17OK : suffix17.all valid=true :=
  allAppendOK valid chunk17 suffix18 chunk17OK suffix18OK

private def suffix16 : List Row := chunk16 ++ suffix17
private theorem suffix16OK : suffix16.all valid=true :=
  allAppendOK valid chunk16 suffix17 chunk16OK suffix17OK

private def suffix15 : List Row := chunk15 ++ suffix16
private theorem suffix15OK : suffix15.all valid=true :=
  allAppendOK valid chunk15 suffix16 chunk15OK suffix16OK

private def suffix14 : List Row := chunk14 ++ suffix15
private theorem suffix14OK : suffix14.all valid=true :=
  allAppendOK valid chunk14 suffix15 chunk14OK suffix15OK

private def suffix13 : List Row := chunk13 ++ suffix14
private theorem suffix13OK : suffix13.all valid=true :=
  allAppendOK valid chunk13 suffix14 chunk13OK suffix14OK

private def suffix12 : List Row := chunk12 ++ suffix13
private theorem suffix12OK : suffix12.all valid=true :=
  allAppendOK valid chunk12 suffix13 chunk12OK suffix13OK

private def suffix11 : List Row := chunk11 ++ suffix12
private theorem suffix11OK : suffix11.all valid=true :=
  allAppendOK valid chunk11 suffix12 chunk11OK suffix12OK

private def suffix10 : List Row := chunk10 ++ suffix11
private theorem suffix10OK : suffix10.all valid=true :=
  allAppendOK valid chunk10 suffix11 chunk10OK suffix11OK

private def suffix9 : List Row := chunk9 ++ suffix10
private theorem suffix9OK : suffix9.all valid=true :=
  allAppendOK valid chunk9 suffix10 chunk9OK suffix10OK

private def suffix8 : List Row := chunk8 ++ suffix9
private theorem suffix8OK : suffix8.all valid=true :=
  allAppendOK valid chunk8 suffix9 chunk8OK suffix9OK

private def suffix7 : List Row := chunk7 ++ suffix8
private theorem suffix7OK : suffix7.all valid=true :=
  allAppendOK valid chunk7 suffix8 chunk7OK suffix8OK

private def suffix6 : List Row := chunk6 ++ suffix7
private theorem suffix6OK : suffix6.all valid=true :=
  allAppendOK valid chunk6 suffix7 chunk6OK suffix7OK

private def suffix5 : List Row := chunk5 ++ suffix6
private theorem suffix5OK : suffix5.all valid=true :=
  allAppendOK valid chunk5 suffix6 chunk5OK suffix6OK

private def suffix4 : List Row := chunk4 ++ suffix5
private theorem suffix4OK : suffix4.all valid=true :=
  allAppendOK valid chunk4 suffix5 chunk4OK suffix5OK

private def suffix3 : List Row := chunk3 ++ suffix4
private theorem suffix3OK : suffix3.all valid=true :=
  allAppendOK valid chunk3 suffix4 chunk3OK suffix4OK

private def suffix2 : List Row := chunk2 ++ suffix3
private theorem suffix2OK : suffix2.all valid=true :=
  allAppendOK valid chunk2 suffix3 chunk2OK suffix3OK

private def suffix1 : List Row := chunk1 ++ suffix2
private theorem suffix1OK : suffix1.all valid=true :=
  allAppendOK valid chunk1 suffix2 chunk1OK suffix2OK

private def suffix0 : List Row := chunk0 ++ suffix1
private theorem suffix0OK : suffix0.all valid=true :=
  allAppendOK valid chunk0 suffix1 chunk0OK suffix1OK

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem exactKeys : suffix0.map Row.offset = (((List.range 411).foldl (fun (z : ℕ × List ℕ) i => let v := z.1+((0x37c835a8733105c14f0bdc055002b60e9c8fa877013de36b862483181020192c959876a27662c9c06006890cb61d044768907085e57c404904e40f28414025d0b9c292c1b1c11803f0182240041f20088127605d82de8e4a3e4420ac0aa054a154c0d48011035223ba23ec0d780e811481a745a7813315e805d84a402750a5c21a02e2150a037a59382a2895c223e43fd104003a0ccc474c01e9c03063088cc07382050a642db05568698091e37cc0ed06d900ee068c10d81e70ad652806b591513c5422bc5b608ce018c12e439304951298246431f00c6006443082f801cf0702042859700310b70054880a068d0d6a07705ff0e0a1560117028f0fa707de07705f1803300ee2a802bc09c40db61c5c03b86b5063f6cf8351900d15ba225c8e105b0038e17f41248a030f1e2040228866a06a414043060a390d12068831f87761842220086d01c10b9c1ffc11007e01188352403283fd165c865020104ea05622bb0489036a0270056033d892704622e7c4c605c40ac23eb43330d152fac05800100f2f066052902ca02ca04922aec20680330cbe106086a020805fc0b18786278d04f81da852d8a5204f829f8aa724d7120262ec15487610df227a00c9018737a60990a5f897708c62be000906bc04d413642420428189208802b405611f5843bc9d9009a1e7607cc5cf0c471c58331d14f81810d6a02084c780b709841f4822a83070df20f6c0958eca0a50067c194800a186a094850c84f41aac0ca05c400b7057204b01d681730bcc1ee473c011202b80adc0e00653132c38502120b710462076024c80240c5c0424366810407d454480cc159900f411980d8828f03f416ec16b971f02d825b807f8c6b091e04dc15381de000848e429d00aa00d605a8272073d184e4e344780fbc0c12211806e824107ee5dc409005831a7c35900b78529080e09f00f0911612dc0cec039892705984f7050890f014a0022829f027f270428fc09002c01d9e09301ac81211ec233e803c821804700e3c5e60d3c025012985c983b324bc07fc410031e0a6c0e9c4aa8474096e4e842178c5509a611f84160000 >>> (15*i)) &&& 32767); (v,v::z.2)) (0,[])).2) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro j listed
  rw [← exactKeys] at listed
  obtain ⟨row,mem,eq⟩ := List.mem_map.mp listed
  rw [← eq]
  exact row_sound row (List.all_eq_true.mp suffix0OK row mem)

end WitnessLedger

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := WitnessLedger.answer
