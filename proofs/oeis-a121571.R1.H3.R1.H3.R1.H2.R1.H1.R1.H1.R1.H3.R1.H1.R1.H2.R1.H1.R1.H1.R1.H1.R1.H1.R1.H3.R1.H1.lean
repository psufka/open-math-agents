import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def highIds : List ℕ := (List.range 73).filter (fun i => decide (65 ≤ i))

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
  decide (906614544+r.offset < 906630928 ∧ a.length=b.length ∧ b.length≤8 ∧
    906614544+r.offset = 608818960+(a.map (Limits.down 65)).sum+(b.map (Limits.up 65)).sum)

private theorem row_sound (r : Row) (check : valid r=true) :
    OMA.S_oeis_a121571.Rep (240*(906614544+r.offset)+81) := by
  let q := 906614544+r.offset
  let a := cut lowIds r.omitted
  let b := cut highIds r.added
  have fields : q < 906630928 ∧ a.length=b.length ∧ b.length≤8 ∧
    q=608818960+(a.map (Limits.down 65)).sum+(b.map (Limits.up 65)).sum :=
    of_decide_eq_true check
  obtain ⟨before,eq,rank,cost⟩ := fields
  have chain : FourthRep.Reach 65 q := by
    apply (Index81.index_iff 65 q).mpr
    have ok : Limits.checkBounds 65 8 906630927 = true := by decide +kernel
    apply (Limits.bounded 65 8 906630927 q ok (by omega)).mpr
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

private def mark : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| mark xs

private theorem mark_mem (xs : List ℕ) (i : ℕ) :
    (mark xs).testBit i = true ↔ i∈xs := by
  induction xs with
  | nil => simp [mark]
  | cons x xs ih =>
    simp only [mark,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,ih,List.mem_cons]
    exact or_congr (by omega) Iff.rfl

private def holes : List ℕ := (((List.range 553).foldl (fun (z : ℕ × List ℕ) i => let v := z.1 + ((0x117290b431b1c47031a51260482061c3329040c091455040106103f19025c1c1c060f0d01311c180607041702193416290a01020f0c0d1a3915290b280b06112304121d0a0d3c2e18270120060176061607271711050c121540650f240f071e0f020a34020b01350b070b2e29351944161a012f210e0b0b050d3b0106481034010b0b0c012623200d38102b1516010501501a35011901290a223e6f182b32035e09321b4e03234026293a2144111602060422552c0e0304240f180c020d07870d275c33050835410407037411041e0e0d242b014c240c1d0c44481d04190379433437190c0f2806053c48011719091f2c210e0e300715281e64063a09bd102f040b0e561e01180b1745061b20161e108b2c11396a0b0d34011926542269181c1a4e0d422501110703171c1f0809142826220d010911223507024b2210194e1d52230a9112060f1e221620010d06120e0330191a1e7126280f03131e253d411004320c44220b060308331397393a074912080d19191a031537131732010c09031b0c270a05133c1a090d12090d420415280b390a1c182738062d020b641706180e0b0a1e0d050d211f0e6408202e04330615290339020f050611013c1614033c1d0a0c1c0f174e1c0c04180a0f1c050d4707012c280a2321231d0b1b3f1d29153613022e1b64030a0132171d69353806019c2713170a231b091402103a118210560314040a3a512230030f0701040c23382b16460e183c362f39110923072f28180337170b03181203 >>> (8*i)) &&& 255); (v,v::z.2)) (0,[])).2)

private def chunk0 : List Row := [⟨2048,432381435794423808,4574792530279968800768⟩,⟨2049,216172782386413696,5570916710260284588032⟩,⟨2050,18586161736843264,5275768805080931762176⟩,⟨2051,1729382808813568001,8448608785758974640128⟩,⟨2052,4611826755915743792,5570916710260284588032⟩,⟨2053,9223512776491139088,4058283696216101355520⟩,⟨2054,9295430180656906248,6935975771714791407616⟩,⟨2055,18447307023667167361,6419466937650923962368⟩,⟨2056,27092035227877392,3467987885857395703808⟩,⟨2057,289357379865149441,3357307421415138394112⟩,⟨2058,290484374988656641,3357307421415138394112⟩,⟨2059,281509338611712,6788401819125114994688⟩,⟨2060,9223380970420305984,4021390208068682252288⟩,⟨2061,18464760671259066370,8005886927989945401344⟩,⟨2062,2306405959167246342,2287396265139984400384⟩,⟨2063,2306161867585749000,4353431601395454181376⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk0OK : chunk0.all valid=true := by decide +kernel

private def chunk1 : List Row := [⟨2064,18448432923569881092,8042780416137364504576⟩,⟨2065,1729382806674473024,6935975771714791407616⟩,⟨2066,145241089073217540,2029141848108050677760⟩,⟨2067,2323857408260047876,6308786473208666652672⟩,⟨2068,578712552117108897,3357307421415138394112⟩,⟨2069,2305843152021356546,5275768805080931762176⟩,⟨2070,4613939055191655424,6603934378388019478528⟩,⟨2071,18446745173288304641,3947603231773844045824⟩,⟨2072,18647717207081025,5275768805080931762176⟩,⟨2073,576531194062045185,5570916710260284588032⟩,⟨2074,144678140713631746,2914585563646109155328⟩,⟨2075,18446744623465631745,3467987885857395703808⟩,⟨2076,9223372036863688707,3209733468825461981184⟩,⟨2077,9223934986875305996,7341804141336401543168⟩,⟨2078,3458764513820583936,6862188795419953201152⟩,⟨2079,18447869973616398880,6603934378388019478528⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk1OK : chunk1.all valid=true := by decide +kernel

private def chunk2 : List Row := [⟨2080,36063985954455553,1733993942928697851904⟩,⟨2081,18447870111189565448,7784525999105430781952⟩,⟨2082,1155173321600663554,3947603231773844045824⟩,⟨2083,18446748540479799296,4058283696216101355520⟩,⟨2084,9223372036871619136,3209733468825461981184⟩,⟨2085,4647714815446354436,4242751136953196871680⟩,⟨2086,18464759571730661904,6935975771714791407616⟩,⟨2089,63067986969231362,6862188795419953201152⟩,⟨2090,4611967502061142017,5718490662849961000960⟩,⟨2091,4629700416937033729,7341804141336401543168⟩,⟨2092,18446763864918851720,6603934378388019478528⟩,⟨2093,108086393204899848,2250502776992565297152⟩,⟨2094,18482772939447992450,6935975771714791407616⟩,⟨2095,72130299244314632,5275768805080931762176⟩,⟨2096,576601490060476418,3209733468825461981184⟩,⟨2097,585467951558172712,5718490662849961000960⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk2OK : chunk2.all valid=true := by decide +kernel

private def chunk3 : List Row := [⟨2099,2594073660251701256,7784525999105430781952⟩,⟨2100,4611760785494900736,5792277639144799207424⟩,⟨2102,4683778796837404932,6862188795419953201152⟩,⟨2103,1153000944321953808,5829171127292218310656⟩,⟨2104,1152940196371628160,3800029279184167632896⟩,⟨2105,4611723401822734338,6161212520618990239744⟩,⟨2106,18735009634235449408,8928224131675422982144⟩,⟨2107,18446779259163770896,6382573449503504859136⟩,⟨2108,4616189618600017921,6308786473208666652672⟩,⟨2109,1297038891706220608,7563165070220916162560⟩,⟨2110,595601601012432896,8005886927989945401344⟩,⟨2111,1152939680908443904,3431094397709976600576⟩,⟨2112,18464760671259066369,8005886927989945401344⟩,⟨2113,2306405959167246341,2287396265139984400384⟩,⟨2114,18447026648197910528,6677721354682857684992⟩,⟨2115,27021597764223522,2914585563646109155328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk3OK : chunk3.all valid=true := by decide +kernel

private def chunk4 : List Row := [⟨2116,342273571680157954,6825295307272534097920⟩,⟨2117,18446746547611762696,7341804141336401543168⟩,⟨2118,4611686568185298980,5275768805080931762176⟩,⟨2119,342273571713714176,4574792530279968800768⟩,⟨2120,2305843152021356545,5275768805080931762176⟩,⟨2121,578712552133886480,3800029279184167632896⟩,⟨2122,18448432923569881090,8042780416137364504576⟩,⟨2123,18446884811202365440,4242751136953196871680⟩,⟨2124,145241089073217538,2029141848108050677760⟩,⟨2125,144678140713631745,2914585563646109155328⟩,⟨2126,181269885538533384,7489378093926077956096⟩,⟨2127,9223372036888348688,3209733468825461981184⟩,⟨2128,288239172244734728,1733993942928697851904⟩,⟨2129,900719925474232320,8706863202790908362752⟩,⟨2130,18446748746633969730,7341804141336401543168⟩,⟨2131,2310628083951993088,6714614842830276788224⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk4OK : chunk4.all valid=true := by decide +kernel

private def chunk5 : List Row := [⟨2132,1152921504606847246,1733993942928697851904⟩,⟨2133,1155173321600663553,3947603231773844045824⟩,⟨2134,720577039890907184,4316538113248035078144⟩,⟨2135,9223934986875305994,7341804141336401543168⟩,⟨2136,577586652227060224,2287396265139984400384⟩,⟨2137,18446761665903988740,4058283696216101355520⟩,⟨2138,596726950626607112,6825295307272534097920⟩,⟨2139,577305177233588352,7341804141336401543168⟩,⟨2140,63067986969231361,6862188795419953201152⟩,⟨2141,292733975779085440,3209733468825461981184⟩,⟨2142,288240306116100128,5275768805080931762176⟩,⟨2143,4647714815446354434,4242751136953196871680⟩,⟨2144,9799833888837599232,8891330643528003878912⟩,⟨2145,18482772939447992449,6935975771714791407616⟩,⟨2146,2314867800654483464,7563165070220916162560⟩,⟨2147,576601490060476417,3209733468825461981184⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk5OK : chunk5.all valid=true := by decide +kernel

private def chunk6 : List Row := [⟨2148,1152992148239417344,3800029279184167632896⟩,⟨2149,2568459699355650,2914585563646109155328⟩,⟨2150,2310351006889672712,6382573449503504859136⟩,⟨2151,297237576480227344,2287396265139984400384⟩,⟨2152,4399187394560,7452484605778658852864⟩,⟨2153,41667092646199312,7489378093926077956096⟩,⟨2154,5764607531624169568,8448608785758974640128⟩,⟨2155,4611756387176284176,2287396265139984400384⟩,⟨2156,4611723401822734337,6161212520618990239744⟩,⟨2157,9223372071285817348,5570916710260284588032⟩,⟨2158,864691171404824576,7600058558368335265792⟩,⟨2159,2305843146652651560,2914585563646109155328⟩,⟨2160,4683778796837404930,6862188795419953201152⟩,⟨2161,9223372037660090376,2250502776992565297152⟩,⟨2162,18577932578463744,2029141848108050677760⟩,⟨2163,289356276075855874,5275768805080931762176⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk6OK : chunk6.all valid=true := by decide +kernel

private def chunk7 : List Row := [⟨2164,9605350760120321,2176715800697727090688⟩,⟨2165,4611686027034370048,2029141848108050677760⟩,⟨2166,27021597764223521,2914585563646109155328⟩,⟨2167,342273571680157953,6825295307272534097920⟩,⟨2168,18455751281558421520,7858312975400268988416⟩,⟨2169,1157425242746912896,7341804141336401543168⟩,⟨2170,4620693217682135072,6308786473208666652672⟩,⟨2171,2306405959167246339,2287396265139984400384⟩,⟨2172,576460752505275392,1733993942928697851904⟩,⟨2173,18448432923569881089,8042780416137364504576⟩,⟨2174,333266372962287618,7858312975400268988416⟩,⟨2175,145241089073217537,2029141848108050677760⟩,⟨2176,2323857408260047873,6308786473208666652672⟩,⟨2177,18446814511206760464,4316538113248035078144⟩,⟨2178,11529285415114637312,9149585060559937601536⟩,⟨2179,2377970972130017792,7858312975400268988416⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk7OK : chunk7.all valid=true := by decide +kernel

private def chunk8 : List Row := [⟨2180,577621837664485376,4242751136953196871680⟩,⟨2181,18446748746633969729,7341804141336401543168⟩,⟨2182,9225626070051455488,6825295307272534097920⟩,⟨2183,1152921504606847245,1733993942928697851904⟩,⟨2184,19421774466777216,2287396265139984400384⟩,⟨2185,576548713233711120,5718490662849961000960⟩,⟨2186,9223934986875305993,7341804141336401543168⟩,⟨2187,18446884811215732744,6382573449503504859136⟩,⟨2188,9223374261647835152,5792277639144799207424⟩,⟨2189,144150544246652928,2029141848108050677760⟩,⟨2190,1157425104369483784,3947603231773844045824⟩,⟨2191,594476251398275328,6382573449503504859136⟩,⟨2192,1152923978508144640,2176715800697727090688⟩,⟨2193,9223372105607811088,5570916710260284588032⟩,⟨2194,4647714815446354433,4242751136953196871680⟩,⟨2195,18446761665903988738,4058283696216101355520⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk8OK : chunk8.all valid=true := by decide +kernel

private def chunk9 : List Row := [⟨2196,9223416018393632768,4353431601395454181376⟩,⟨2197,9223409424545087504,4316538113248035078144⟩,⟨2198,4620693217682137217,6308786473208666652672⟩,⟨2199,4613937818241073360,3947603231773844045824⟩,⟨2200,2568459699355649,2914585563646109155328⟩,⟨2202,77687093639250432,4021390208068682252288⟩,⟨2203,1152930300705128448,5275768805080931762176⟩,⟨2204,326510972984401920,7600058558368335265792⟩,⟨2205,4611690691486023684,2287396265139984400384⟩,⟨2206,306245049807536132,5718490662849961000960⟩,⟨2207,18446884845557645318,7489378093926077956096⟩,⟨2208,4611827030793658432,5718490662849961000960⟩,⟨2209,90071992816369696,2176715800697727090688⟩,⟨2210,9232379240404487168,4464112065837711491072⟩,⟨2211,4683778796837404929,6862188795419953201152⟩,⟨2212,36029930892427268,1143698132569992200192⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk9OK : chunk9.all valid=true := by decide +kernel

private def chunk10 : List Row := [⟨2213,162129587122209800,3209733468825461981184⟩,⟨2214,289356276075855873,5275768805080931762176⟩,⟨2215,9223372071285817346,5570916710260284588032⟩,⟨2216,23058430092136948864,8928224131675422982144⟩,⟨2217,5764607527331299344,8448608785758974640128⟩,⟨2218,310748374292758536,7600058558368335265792⟩,⟨2219,36451009485079552,3209733468825461981184⟩,⟨2220,18446752869878073344,5829171127292218310656⟩,⟨2221,4683744711977467912,4464112065837711491072⟩,⟨2222,9077568032489473,1143698132569992200192⟩,⟨2223,5188146770798182404,7895206463547688091648⟩,⟨2224,18446744625614159872,5792277639144799207424⟩,⟨2225,333266372962287617,7858312975400268988416⟩,⟨2226,45036013487128592,2176715800697727090688⟩,⟨2227,4611686568185298977,5275768805080931762176⟩,⟨2229,288230928122118152,1733993942928697851904⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk10OK : chunk10.all valid=true := by decide +kernel

private def chunk11 : List Row := [⟨2230,9241386452544127240,4501005553985130594304⟩,⟨2231,126171158310551556,8042780416137364504576⟩,⟨2232,72356661200683013,2176715800697727090688⟩,⟨2233,9232379236109914112,7563165070220916162560⟩,⟨2234,4611721752622530560,3467987885857395703808⟩,⟨2235,576465289936371716,2176715800697727090688⟩,⟨2236,9223372036863262976,3209733468825461981184⟩,⟨2237,9290881844674560,2914585563646109155328⟩,⟨2238,5075347821297668,2914585563646109155328⟩,⟨2239,2308094947003207680,6308786473208666652672⟩,⟨2240,22526794229875728,3209733468825461981184⟩,⟨2241,1152921504606847243,1733993942928697851904⟩,⟨2242,9223512775416906240,6308786473208666652672⟩,⟨2243,4683779071715311632,8448608785758974640128⟩,⟨2244,9223530366562732032,6677721354682857684992⟩,⟨2245,72937203340165120,7341804141336401543168⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk11OK : chunk11.all valid=true := by decide +kernel

private def chunk12 : List Row := [⟨2246,18446761665903988737,4058283696216101355520⟩,⟨2247,4611826755915743784,5570916710260284588032⟩,⟨2248,9223512776491139080,4058283696216101355520⟩,⟨2249,144185556826324996,1733993942928697851904⟩,⟨2250,288520647221968912,2250502776992565297152⟩,⟨2251,27092035227877384,3467987885857395703808⟩,⟨2252,288793345432616960,2176715800697727090688⟩,⟨2253,4611690966229713216,2287396265139984400384⟩,⟨2254,1153484458872012804,3800029279184167632896⟩,⟨2255,144123993295683648,1733993942928697851904⟩,⟨2256,4629700416937394320,7341804141336401543168⟩,⟨2257,18446744073710862348,2287396265139984400384⟩,⟨2258,18446884845557645317,7489378093926077956096⟩,⟨2259,3459890413729480960,8928224131675422982144⟩,⟨2260,577305181528522768,6382573449503504859136⟩,⟨2261,216172782113790016,2250502776992565297152⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk12OK : chunk12.all valid=true := by decide +kernel

private def chunk13 : List Row := [⟨2262,4611686019534716944,2914585563646109155328⟩,⟨2263,4611690691486023682,2287396265139984400384⟩,⟨2264,306245049807536130,5718490662849961000960⟩,⟨2265,1153484455164248576,3357307421415138394112⟩,⟨2266,9223372071285817345,5570916710260284588032⟩,⟨2267,9225623836668464384,6419466937650923962368⟩,⟨2268,18446752869936800000,4021390208068682252288⟩,⟨2269,4613937822569857024,5829171127292218310656⟩,⟨2270,36029930892427266,1143698132569992200192⟩,⟨2271,4611686022722371720,2914585563646109155328⟩,⟨2272,216313657041092612,7489378093926077956096⟩,⟨2273,18446744211148521477,3431094397709976600576⟩,⟨2275,4613955410429214736,4353431601395454181376⟩,⟨2277,13835058089658679552,8928224131675422982144⟩,⟨2278,9223372045444800512,2250502776992565297152⟩,⟨2279,2305852355064627232,2287396265139984400384⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk13OK : chunk13.all valid=true := by decide +kernel

private def chunk14 : List Row := [⟨2280,1153765929536979204,4242751136953196871680⟩,⟨2281,5188146770798182402,7895206463547688091648⟩,⟨2282,6918654927548186656,9002011107970261188608⟩,⟨2283,9295430180656906244,6935975771714791407616⟩,⟨2284,4611826755926229000,3357307421415138394112⟩,⟨2285,2306969188293410848,5829171127292218310656⟩,⟨2286,1297318236378890368,8005886927989945401344⟩,⟨2287,4612249002740613248,3467987885857395703808⟩,⟨2288,1153484596294189120,3467987885857395703808⟩,⟨2289,126171158310551554,8042780416137364504576⟩,⟨2290,72356661200683011,2176715800697727090688⟩,⟨2291,2251799880798272,8301034833169298227200⟩,⟨2292,2306161867585748996,4353431601395454181376⟩,⟨2293,576465289936371714,2176715800697727090688⟩,⟨2294,297255167726718976,6308786473208666652672⟩,⟨2296,5075347821297666,2914585563646109155328⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk14OK : chunk14.all valid=true := by decide +kernel

private def chunk15 : List Row := [⟨2297,4611757486683324448,6161212520618990239744⟩,⟨2298,1153000944321953800,5829171127292218310656⟩,⟨2299,18446744095184390656,5718490662849961000960⟩,⟨2300,5764607531624169604,8448608785758974640128⟩,⟨2301,2305843077949952016,2914585563646109155328⟩,⟨2302,18446779259163770888,6382573449503504859136⟩,⟨2303,2305844113020297248,5275768805080931762176⟩,⟨2304,576469548396478784,2029141848108050677760⟩,⟨2305,298363475313819680,7489378093926077956096⟩,⟨2306,2322305996816656,1143698132569992200192⟩,⟨2307,144185556826324994,1733993942928697851904⟩,⟨2308,1729382265500205096,7858312975400268988416⟩,⟨2309,648799829907996928,6862188795419953201152⟩,⟨2310,18447870111189565444,7784525999105430781952⟩,⟨2311,9078117754994816,1733993942928697851904⟩,⟨2312,1153484458872012802,3800029279184167632896⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk15OK : chunk15.all valid=true := by decide +kernel

private def chunk16 : List Row := [⟨2313,6917529303592730880,8596182738348651053056⟩,⟨2314,4611690691486023681,2287396265139984400384⟩,⟨2315,306245049807536129,5718490662849961000960⟩,⟨2316,18446884845557645315,7489378093926077956096⟩,⟨2317,721156482518745216,8596182738348651053056⟩,⟨2318,2819147813896192,1733993942928697851904⟩,⟨2319,1441152432666050560,6825295307272534097920⟩,⟨2320,27021632125534208,5275768805080931762176⟩,⟨2321,36029930892427265,1143698132569992200192⟩,⟨2322,108086393204899844,2250502776992565297152⟩,⟨2323,72761283627188232,5570916710260284588032⟩,⟨2324,2306124484207185921,2287396265139984400384⟩,⟨2325,2305913378029699072,2250502776992565297152⟩,⟨2326,585467951558172708,5718490662849961000960⟩,⟨2327,577595465483157512,7341804141336401543168⟩,⟨2328,2594073660251701252,7784525999105430781952⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk16OK : chunk16.all valid=true := by decide +kernel

private def chunk17 : List Row := [⟨2329,720577039890907176,4316538113248035078144⟩,⟨2330,216313657041092610,7489378093926077956096⟩,⟨2331,18446744211148521475,3431094397709976600576⟩,⟨2332,5188146770798182401,7895206463547688091648⟩,⟨2333,18482772870729048192,7858312975400268988416⟩,⟨2334,9223723880577761284,4501005553985130594304⟩,⟨2335,648518759195082752,6677721354682857684992⟩,⟨2336,68753033217,7304910653188982439936⟩,⟨2337,1154047413103626496,3431094397709976600576⟩,⟨2338,1153765929536979202,4242751136953196871680⟩,⟨2339,72340168526266688,2029141848108050677760⟩,⟨2340,126171158310551553,8042780416137364504576⟩,⟨2341,72110379185995777,2176715800697727090688⟩,⟨2342,1152921916924755976,5275768805080931762176⟩,⟨2343,325385073362731008,7600058558368335265792⟩,⟨2344,576465289936371713,2176715800697727090688⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk17OK : chunk17.all valid=true := by decide +kernel

private def chunk18 : List Row := [⟨2345,20336569214828608,2287396265139984400384⟩,⟨2346,18446746547611762692,7341804141336401543168⟩,⟨2347,5075347821297665,2914585563646109155328⟩,⟨2348,41667092646199304,7489378093926077956096⟩,⟨2350,2306161867585748994,4353431601395454181376⟩,⟨2351,4611721203067912258,5570916710260284588032⟩,⟨2352,1157425104242614304,6161212520618990239744⟩,⟨2353,578712552117108888,3357307421415138394112⟩,⟨2354,648518347415093282,4058283696216101355520⟩,⟨2355,181269885538533380,7489378093926077956096⟩,⟨2356,18446744640713392128,5829171127292218310656⟩,⟨2357,288239172244734724,1733993942928697851904⟩,⟨2358,144185556826324993,1733993942928697851904⟩,⟨2359,54043195541061632,5275768805080931762176⟩,⟨2360,4611721752589107200,6161212520618990239744⟩,⟨2361,9223653511832143872,6308786473208666652672⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk18OK : chunk18.all valid=true := by decide +kernel

private def chunk19 : List Row := [⟨2362,1189020670378377232,4501005553985130594304⟩,⟨2363,1153484458872012801,3800029279184167632896⟩,⟨2364,9223934986875305990,7341804141336401543168⟩,⟨2365,18446746272733336064,3947603231773844045824⟩,⟨2366,18446744073710862345,2287396265139984400384⟩,⟨2367,596726950626607108,6825295307272534097920⟩,⟨2368,18447870111189565442,7784525999105430781952⟩,⟨2369,2306405959167181328,2287396265139984400384⟩,⟨2371,9223372185031147584,5718490662849961000960⟩,⟨2372,1157425104502784004,3947603231773844045824⟩,⟨2373,1152991942071025696,5570916710260284588032⟩,⟨2374,432345564230713856,3431094397709976600576⟩,⟨2375,2314867800654483460,7563165070220916162560⟩,⟨2376,18446889211391901760,6714614842830276788224⟩,⟨2377,2324983307630149760,6862188795419953201152⟩,⟨2378,9223376469269413892,3947603231773844045824⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk19OK : chunk19.all valid=true := by decide +kernel

private def chunk20 : List Row := [⟨2379,18446763864918851714,6603934378388019478528⟩,⟨2380,108086393204899842,2250502776992565297152⟩,⟨2381,216313657041092609,7489378093926077956096⟩,⟨2382,72130299244314626,5275768805080931762176⟩,⟨2383,9223374261647835144,5792277639144799207424⟩,⟨2384,585467951558172706,5718490662849961000960⟩,⟨2385,292733978463436816,2287396265139984400384⟩,⟨2386,2594073660251701250,7784525999105430781952⟩,⟨2387,1152939238526814208,3800029279184167632896⟩,⟨2388,2305843146652651556,2914585563646109155328⟩,⟨2389,1153765929536979201,4242751136953196871680⟩,⟨2390,9223372037660090372,2250502776992565297152⟩,⟨2391,4611687117939147392,5275768805080931762176⟩,⟨2392,9295430180656906241,6935975771714791407616⟩,⟨2393,9223372312001122308,3800029279184167632896⟩,⟨2394,4613937818241073352,3947603231773844045824⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk20OK : chunk20.all valid=true := by decide +kernel

private def chunk21 : List Row := [⟨2395,9259401400809422976,8005886927989945401344⟩,⟨2396,10133099166302224,1733993942928697851904⟩,⟨2397,4899918593602371840,6862188795419953201152⟩,⟨2398,4629709213113778176,4464112065837711491072⟩,⟨2399,1729382261205499936,4574792530279968800768⟩,⟨2400,9227875653796249600,4464112065837711491072⟩,⟨2401,2306161867585748993,4353431601395454181376⟩,⟨2402,4611721203067912257,5570916710260284588032⟩,⟨2403,4611721204946960420,3357307421415138394112⟩,⟨2404,18446746547611762690,7341804141336401543168⟩,⟨2405,648518347415093281,4058283696216101355520⟩,⟨2406,4611689316962275344,2287396265139984400384⟩,⟨2407,18446885017356337184,4464112065837711491072⟩,⟨2408,2306968926300406080,3467987885857395703808⟩,⟨2409,5764607531624169601,8448608785758974640128⟩,⟨2410,9439544818985337856,9149585060559937601536⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk21OK : chunk21.all valid=true := by decide +kernel

private def chunk22 : List Row := [⟨2412,10155089394139138,3357307421415138394112⟩,⟨2413,181269885538533378,7489378093926077956096⟩,⟨2414,9223380833488896000,3947603231773844045824⟩,⟨2415,9223934986875305989,7341804141336401543168⟩,⟨2416,18446884811215732740,6382573449503504859136⟩,⟨2417,2305913515396825856,3800029279184167632896⟩,⟨2418,81065892837851144,2287396265139984400384⟩,⟨2419,18447870111189565441,7784525999105430781952⟩,⟨2420,4612250068160872512,4021390208068682252288⟩,⟨2421,45036013487128584,2176715800697727090688⟩,⟨2422,9223407221768192000,4021390208068682252288⟩,⟨2423,18447307023667167312,6419466937650923962368⟩,⟨2424,1188950301630005320,6308786473208666652672⟩,⟨2425,596726950626607106,6825295307272534097920⟩,⟨2426,18446761665929187328,7341804141336401543168⟩,⟨2427,9223407221382053888,4021390208068682252288⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk22OK : chunk22.all valid=true := by decide +kernel

private def chunk23 : List Row := [⟨2428,6917538373489918976,8928224131675422982144⟩,⟨2429,18448996973034866692,6825295307272534097920⟩,⟨2430,18446763864918851713,6603934378388019478528⟩,⟨2431,108086393204899841,2250502776992565297152⟩,⟨2432,9223372599495491616,3947603231773844045824⟩,⟨2433,72130299244314625,5275768805080931762176⟩,⟨2434,576465150651924608,2029141848108050677760⟩,⟨2435,585467951558172705,5718490662849961000960⟩,⟨2436,9223376469269413890,3947603231773844045824⟩,⟨2437,2594073660251701249,7784525999105430781952⟩,⟨2438,4683779071715311624,8448608785758974640128⟩,⟨2439,18446744348688121872,3467987885857395703808⟩,⟨2441,9223372036871619588,3209733468825461981184⟩,⟨2442,162129587122209796,3209733468825461981184⟩,⟨2443,9223723880577761281,4501005553985130594304⟩,⟨2444,9224497936761630752,4242751136953196871680⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk23OK : chunk23.all valid=true := by decide +kernel

private def chunk24 : List Row := [⟨2445,288520647221968904,2250502776992565297152⟩,⟨2446,2305843146652651554,2914585563646109155328⟩,⟨2447,1152921504606847202,1733993942928697851904⟩,⟨2448,9223372037660090370,2250502776992565297152⟩,⟨2449,1152930301907828744,2176715800697727090688⟩,⟨2450,4683744711977467908,4464112065837711491072⟩,⟨2451,9223372312001122306,3800029279184167632896⟩,⟨2452,580964360520728644,3467987885857395703808⟩,⟨2453,1152921779495240704,2914585563646109155328⟩,⟨2454,1224996690830966784,4501005553985130594304⟩,⟨2455,18446746547611762689,7341804141336401543168⟩,⟨2456,2314850225648304145,7341804141336401543168⟩,⟨2457,4611686019534716936,2914585563646109155328⟩,⟨2458,288230928122118148,1733993942928697851904⟩,⟨2459,9241386452544127236,4501005553985130594304⟩,⟨2460,9224497936761651217,4242751136953196871680⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk24OK : chunk24.all valid=true := by decide +kernel

private def chunk25 : List Row := [⟨2461,4611721204946960418,3357307421415138394112⟩,⟨2462,432346113983643650,4021390208068682252288⟩,⟨2463,10155089394139137,3357307421415138394112⟩,⟨2464,181269885538533377,7489378093926077956096⟩,⟨2465,5084141766836496,2914585563646109155328⟩,⟨2466,288239172244734721,1733993942928697851904⟩,⟨2467,9511602417368565760,8448608785758974640128⟩,⟨2468,4899916394580410376,6677721354682857684992⟩,⟨2469,2342997783448911872,8116567392432202711040⟩,⟨2470,1152921504606847239,1733993942928697851904⟩,⟨2471,4611827340031295504,4021390208068682252288⟩,⟨2472,576531258486555152,2250502776992565297152⟩,⟨2473,9223934986875305987,7341804141336401543168⟩,⟨2474,18446884811215732738,6382573449503504859136⟩,⟨2475,5664683910498304,5275768805080931762176⟩,⟨2476,596726950626607105,6825295307272534097920⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk25OK : chunk25.all valid=true := by decide +kernel

private def chunk26 : List Row := [⟨2477,1157425104369483778,3947603231773844045824⟩,⟨2478,4611686020575134212,2914585563646109155328⟩,⟨2479,295003367778811912,6862188795419953201152⟩,⟨2480,27092035227877380,3467987885857395703808⟩,⟨2481,1157425104502784001,3947603231773844045824⟩,⟨2482,18446744142462583824,3431094397709976600576⟩,⟨2483,13835093239654320128,9149585060559937601536⟩,⟨2484,2314867800654483457,7563165070220916162560⟩,⟨2485,9232379237183520776,7600058558368335265792⟩,⟨2486,4611756391466537984,3800029279184167632896⟩,⟨2487,9223376469269413889,3947603231773844045824⟩,⟨2488,2310351006889672705,6382573449503504859136⟩,⟨2489,1100049023008,7415591117631239749632⟩,⟨2490,2305844246172925952,3209733468825461981184⟩,⟨2491,2308095083913678848,4021390208068682252288⟩,⟨2492,18446744083373760512,3431094397709976600576⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk26OK : chunk26.all valid=true := by decide +kernel

private def chunk27 : List Row := [⟨2493,576777412189094016,4021390208068682252288⟩,⟨2494,1008806316530995216,8891330643528003878912⟩,⟨2495,35184405676036,7526271582073497059328⟩,⟨2496,2305843077949952008,2914585563646109155328⟩,⟨2497,2305843146652651553,2914585563646109155328⟩,⟨2498,1152921504606847201,1733993942928697851904⟩,⟨2499,9223372037660090369,2250502776992565297152⟩,⟨2500,162129587122209794,3209733468825461981184⟩,⟨2501,2322305996816648,1143698132569992200192⟩,⟨2502,9223372312001122305,3800029279184167632896⟩,⟨2504,4616471093031473216,7784525999105430781952⟩,⟨2505,310748374292758530,7600058558368335265792⟩,⟨2506,4611703611687702528,2287396265139984400384⟩,⟨2507,2305930978734899200,4058283696216101355520⟩,⟨2508,4683744711977467906,4464112065837711491072⟩,⟨2509,580969849488932868,7489378093926077956096⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk27OK : chunk27.all valid=true := by decide +kernel

private def chunk28 : List Row := [⟨2510,580964360520728642,3467987885857395703808⟩,⟨2511,18590894463337365760,8891330643528003878912⟩,⟨2512,4611721204946960417,3357307421415138394112⟩,⟨2513,432346113983643649,4021390208068682252288⟩,⟨2514,1172061803157397504,6862188795419953201152⟩,⟨2515,2319353808096854080,6935975771714791407616⟩,⟨2516,288230928122118146,1733993942928697851904⟩,⟨2517,9241386452544127234,4501005553985130594304⟩,⟨2518,288309540989452288,3209733468825461981184⟩,⟨2519,1441151881026994496,4353431601395454181376⟩,⟨2520,5188146770730814528,6862188795419953201152⟩,⟨2521,4647749999818448900,6825295307272534097920⟩,⟨2522,1297038891974393858,6677721354682857684992⟩,⟨2523,4611703611691368456,5570916710260284588032⟩,⟨2524,218424856805408768,4501005553985130594304⟩,⟨2525,18446884811215732737,6382573449503504859136⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk28OK : chunk28.all valid=true := by decide +kernel

private def chunk29 : List Row := [⟨2526,9223654061587365920,7489378093926077956096⟩,⟨2527,1153000944321953796,5829171127292218310656⟩,⟨2528,1157425104369483777,3947603231773844045824⟩,⟨2529,9223372039069368848,2250502776992565297152⟩,⟨2531,18446779259163770884,6382573449503504859136⟩,⟨2532,9241388668747251776,6935975771714791407616⟩,⟨2533,11529215320946376744,8891330643528003878912⟩,⟨2534,4611826755915743778,5570916710260284588032⟩,⟨2535,9223512776491139074,4058283696216101355520⟩,⟨2536,4611686020575134210,2914585563646109155328⟩,⟨2537,1729382265500205092,7858312975400268988416⟩,⟨2538,18448996973034866689,6825295307272534097920⟩,⟨2539,2341871806232659264,4058283696216101355520⟩,⟨2540,4611703610615530000,2250502776992565297152⟩,⟨2542,2314850225648304140,7341804141336401543168⟩,⟨2543,9232380335621210128,6825295307272534097920⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk29OK : chunk29.all valid=true := by decide +kernel

private def chunk30 : List Row := [⟨2544,18446744073710862342,2287396265139984400384⟩,⟨2545,360287970458337282,3431094397709976600576⟩,⟨2546,9224497936761651212,4242751136953196871680⟩,⟨2547,594615888302440448,7563165070220916162560⟩,⟨2548,4611686019517974528,2914585563646109155328⟩,⟨2549,18446744142462583360,3431094397709976600576⟩,⟨2550,9223372036871619585,3209733468825461981184⟩,⟨2551,162129587122209793,3209733468825461981184⟩,⟨2552,72761283627188228,5570916710260284588032⟩,⟨2553,2310346643200802856,5829171127292218310656⟩,⟨2554,4899916403169165440,4501005553985130594304⟩,⟨2555,18446752887259267072,4242751136953196871680⟩,⟨2556,310748374292758529,7600058558368335265792⟩,⟨2557,1189020670378377224,4501005553985130594304⟩,⟨2558,4611686022722371714,2914585563646109155328⟩,⟨2559,4683744711977467905,4464112065837711491072⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk30OK : chunk30.all valid=true := by decide +kernel

private def suffix30 : List Row := chunk30
private theorem suffix30OK : suffix30.all valid=true := chunk30OK

private def suffix29 : List Row := chunk29 ++ suffix30
private theorem suffix29OK : suffix29.all valid=true :=
  allAppendOK valid chunk29 suffix30 chunk29OK suffix30OK

private def suffix28 : List Row := chunk28 ++ suffix29
private theorem suffix28OK : suffix28.all valid=true :=
  allAppendOK valid chunk28 suffix29 chunk28OK suffix29OK

private def suffix27 : List Row := chunk27 ++ suffix28
private theorem suffix27OK : suffix27.all valid=true :=
  allAppendOK valid chunk27 suffix28 chunk27OK suffix28OK

private def suffix26 : List Row := chunk26 ++ suffix27
private theorem suffix26OK : suffix26.all valid=true :=
  allAppendOK valid chunk26 suffix27 chunk26OK suffix27OK

private def suffix25 : List Row := chunk25 ++ suffix26
private theorem suffix25OK : suffix25.all valid=true :=
  allAppendOK valid chunk25 suffix26 chunk25OK suffix26OK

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

private def rows : List Row := suffix0

private def cover (ls hs : List ℕ) : ℕ :=
  ((mark ls ||| mark hs) >>> 2048) % 2^512

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked : cover (rows.map Row.offset) holes = 2^512-1 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem hereHit (entries missing : List ℕ)
    (same : cover entries missing = 2^512-1) (i : ℕ) (inside : i<512) :
    2048+i ∈ entries ∨ 2048+i ∈ missing := by
  have test := congrArg (fun x : ℕ => x.testBit i) same
  rw [cover,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true inside] at test
  change (mark entries ||| mark missing).testBit (2048+i)=true at test
  rwa [Nat.testBit_or,Bool.or_eq_true,mark_mem,mark_mem] at test

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro q lo hi outside
  let i := q-906616592
  have within : i<512 := by dsimp [i]; omega
  have rel : 2048+i=q-906614544 := by dsimp [i]; omega
  have hit := hereHit (rows.map Row.offset) holes checked i within
  rw [rel] at hit
  have listed := hit.resolve_right outside
  obtain ⟨row,mem,offset⟩ := List.mem_map.mp listed
  have proof := row_sound row (List.all_eq_true.mp suffix0OK row mem)
  have point : 906614544+row.offset=q := by omega
  rw [point] at proof
  exact proof

end WitnessLedger
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := WitnessLedger.answer
