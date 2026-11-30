import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

private def chunk0 : List Row := [⟨1024,4647714815446355978,4242751136953196871680⟩,⟨1025,1441151880792121346,6603934378388019478528⟩,⟨1026,288793326138688513,2029141848108050677760⟩,⟨1027,1152921504606847276,1733993942928697851904⟩,⟨1028,9223653511965720578,7341804141336401543168⟩,⟨1029,288511851128422425,2914585563646109155328⟩,⟨1030,9223934986875306024,7341804141336401543168⟩,⟨1031,289426645876473858,3947603231773844045824⟩,⟨1032,9295429639482638342,7858312975400268988416⟩,⟨1033,2307109646676004864,4316538113248035078144⟩,⟨1034,4611967562123579400,6161212520618990239744⟩,⟨1035,9228438586439761984,8042780416137364504576⟩,⟨1036,2377900740757684225,4353431601395454181376⟩,⟨1037,4629700485924783104,4316538113248035078144⟩,⟨1038,4647714815446354464,4242751136953196871680⟩,⟨1039,11529215320946376770,8891330643528003878912⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk0OK : chunk0.all valid=true := by decide +kernel

private def chunk1 : List Row := [⟨1040,9223513049757909000,6419466937650923962368⟩,⟨1041,585503135934447617,6603934378388019478528⟩,⟨1042,1152939096797347841,2176715800697727090688⟩,⟨1043,288230384808755272,1143698132569992200192⟩,⟨1044,38350965576826898,2287396265139984400384⟩,⟨1045,18446761665899807232,4058283696216101355520⟩,⟨1046,9012147057067520,1143698132569992200192⟩,⟨1047,2306124484257548288,5570916710260284588032⟩,⟨1048,9529616811516002320,9149585060559937601536⟩,⟨1049,9223512774410506240,5829171127292218310656⟩,⟨1050,4683748010511828480,6714614842830276788224⟩,⟨1051,2305983746704277568,2250502776992565297152⟩,⟨1052,4611721203369902088,3357307421415138394112⟩,⟨1053,18446744108203508228,3431094397709976600576⟩,⟨1054,10376297973867872258,9002011107970261188608⟩,⟨1055,4755818798689290256,6862188795419953201152⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk1OK : chunk1.all valid=true := by decide +kernel

private def chunk2 : List Row := [⟨1056,288230377368125440,1143698132569992200192⟩,⟨1057,612489619115606032,6382573449503504859136⟩,⟨1058,4612952655822589960,4353431601395454181376⟩,⟨1059,2310346643200802882,5829171127292218310656⟩,⟨1060,288248002697502736,2914585563646109155328⟩,⟨1061,4611967768282136578,3947603231773844045824⟩,⟨1062,18647717207081092,5275768805080931762176⟩,⟨1063,288230380471848960,1143698132569992200192⟩,⟨1065,288239172244736020,1733993942928697851904⟩,⟨1066,2306405959167246369,2287396265139984400384⟩,⟨1067,865007787803935232,8706863202790908362752⟩,⟨1068,5764642707407372800,8706863202790908362752⟩,⟨1069,333266372962287648,7858312975400268988416⟩,⟨1070,432350512029892864,4316538113248035078144⟩,⟨1071,9223372105576357889,2287396265139984400384⟩,⟨1072,18455751273506406400,6825295307272534097920⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk2OK : chunk2.all valid=true := by decide +kernel

private def chunk3 : List Row := [⟨1073,144118486611263744,1733993942928697851904⟩,⟨1075,4647714815446355977,4242751136953196871680⟩,⟨1076,1441151880792121345,6603934378388019478528⟩,⟨1077,18313603111194624,3209733468825461981184⟩,⟨1079,9223653511965720577,7341804141336401543168⟩,⟨1080,4611712415296389128,5829171127292218310656⟩,⟨1081,6917537825881588224,8706863202790908362752⟩,⟨1082,289426645876473857,3947603231773844045824⟩,⟨1083,9295429639482638341,7858312975400268988416⟩,⟨1084,1297037794341814784,7600058558368335265792⟩,⟨1085,1152921504606847274,1733993942928697851904⟩,⟨1086,9592139440726016,2250502776992565297152⟩,⟨1087,2450028574623662088,8374821809464136433664⟩,⟨1088,2594075653108137988,8374821809464136433664⟩,⟨1089,576751160812109828,4021390208068682252288⟩,⟨1090,11529215320946376769,8891330643528003878912⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk3OK : chunk3.all valid=true := by decide +kernel

private def chunk4 : List Row := [⟨1091,18446755068960309248,4316538113248035078144⟩,⟨1092,1170935904190332929,5829171127292218310656⟩,⟨1093,9232379236110571520,7563165070220916162560⟩,⟨1094,2306973307167113224,5829171127292218310656⟩,⟨1095,38350965576826897,2287396265139984400384⟩,⟨1096,4611697014080536592,3431094397709976600576⟩,⟨1097,9367489423953889288,8005886927989945401344⟩,⟨1099,1152921779519357056,2914585563646109155328⟩,⟨1100,6917669765129478144,8891330643528003878912⟩,⟨1102,18446884845557645348,7489378093926077956096⟩,⟨1103,4899916394847537216,4464112065837711491072⟩,⟨1104,153210348260820992,6603934378388019478528⟩,⟨1105,10376297973867872257,9002011107970261188608⟩,⟨1106,2305843043611189248,2914585563646109155328⟩,⟨1107,1147890156175364,1143698132569992200192⟩,⟨1108,1152921577629681664,2029141848108050677760⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk4OK : chunk4.all valid=true := by decide +kernel

private def chunk5 : List Row := [⟨1109,4683743613002186764,4316538113248035078144⟩,⟨1110,2310346643200802881,5829171127292218310656⟩,⟨1111,18446744108203508226,3431094397709976600576⟩,⟨1112,4611967768282136577,3947603231773844045824⟩,⟨1113,1441151883442913284,6677721354682857684992⟩,⟨1114,108649343157798912,4242751136953196871680⟩,⟨1115,18446744074787488896,3800029279184167632896⟩,⟨1116,4611690966229713412,2287396265139984400384⟩,⟨1117,18446744211148521508,3431094397709976600576⟩,⟨1118,1188952500783300608,4353431601395454181376⟩,⟨1119,4611686568184316032,5275768805080931762176⟩,⟨1120,18647717207081090,5275768805080931762176⟩,⟨1121,146929937851351296,6161212520618990239744⟩,⟨1122,162129586652446726,2176715800697727090688⟩,⟨1123,288239172244736018,1733993942928697851904⟩,⟨1124,4613937818241073426,3947603231773844045824⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk5OK : chunk5.all valid=true := by decide +kernel

private def chunk6 : List Row := [⟨1125,2305913515396827152,3800029279184167632896⟩,⟨1126,28147499819597824,4021390208068682252288⟩,⟨1127,1152992560545792004,3947603231773844045824⟩,⟨1128,1188959102080909312,6714614842830276788224⟩,⟨1129,1225119836267347970,4574792530279968800768⟩,⟨1130,4683743612465578752,6419466937650923962368⟩,⟨1131,45071181727924224,6161212520618990239744⟩,⟨1132,9223518271901270080,6714614842830276788224⟩,⟨1133,216172782113792192,2250502776992565297152⟩,⟨1134,72356661200683042,2176715800697727090688⟩,⟨1135,162133984631850000,3800029279184167632896⟩,⟨1136,1152921504606847273,1733993942928697851904⟩,⟨1137,2310355404934094850,6419466937650923962368⟩,⟨1138,1154117773526306816,6419466937650923962368⟩,⟨1139,3458905423107588096,9002011107970261188608⟩,⟨1140,18455751272964304904,7784525999105430781952⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk6OK : chunk6.all valid=true := by decide +kernel

private def chunk7 : List Row := [⟨1141,9295429639482638339,7858312975400268988416⟩,⟨1142,36591746974486532,1733993942928697851904⟩,⟨1143,1159113954094481412,8633076226496070156288⟩,⟨1144,13510807472048144,2914585563646109155328⟩,⟨1145,4611686156940095488,5275768805080931762176⟩,⟨1146,2594075653108137986,8374821809464136433664⟩,⟨1147,576751160812109826,4021390208068682252288⟩,⟨1148,9263904433501110296,8891330643528003878912⟩,⟨1149,9225659158479519744,8448608785758974640128⟩,⟨1150,198167179697326080,6935975771714791407616⟩,⟨1151,1154082606065647620,4316538113248035078144⟩,⟨1152,4647714884199383056,4353431601395454181376⟩,⟨1153,1441151881026994696,4353431601395454181376⟩,⟨1154,4611686087450951680,5275768805080931762176⟩,⟨1155,1153202979583705600,2250502776992565297152⟩,⟨1156,144257025092620288,2029141848108050677760⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk7OK : chunk7.all valid=true := by decide +kernel

private def chunk8 : List Row := [⟨1157,2306124570089750544,3947603231773844045824⟩,⟨1158,576522324954578960,4242751136953196871680⟩,⟨1159,306245049807536160,5718490662849961000960⟩,⟨1160,18446884845557645346,7489378093926077956096⟩,⟨1161,4611826755915744261,5570916710260284588032⟩,⟨1162,18446744108203508225,3431094397709976600576⟩,⟨1163,4611721203067912328,5570916710260284588032⟩,⟨1164,4683743616760348680,6603934378388019478528⟩,⟨1165,1147890156175362,1143698132569992200192⟩,⟨1166,4521194111893504,1143698132569992200192⟩,⟨1167,4683743613002186762,4316538113248035078144⟩,⟨1168,288459074570289154,7341804141336401543168⟩,⟨1169,76569989758844930,5570916710260284588032⟩,⟨1170,4620693767437975560,4316538113248035078144⟩,⟨1171,18647717207081089,5275768805080931762176⟩,⟨1172,72919611154105344,6308786473208666652672⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk8OK : chunk8.all valid=true := by decide +kernel

private def chunk9 : List Row := [⟨1173,162129586652446725,2176715800697727090688⟩,⟨1174,288239172244736017,1733993942928697851904⟩,⟨1175,4613937818241073425,3947603231773844045824⟩,⟨1176,5188146770798182432,7895206463547688091648⟩,⟨1177,576812596158531584,5829171127292218310656⟩,⟨1178,666550337037008896,8928224131675422982144⟩,⟨1179,4611686052787134470,2029141848108050677760⟩,⟨1180,1225119836267347969,4574792530279968800768⟩,⟨1181,38350965576826892,2287396265139984400384⟩,⟨1182,1152923703630137600,2029141848108050677760⟩,⟨1183,9223372036871619200,3209733468825461981184⟩,⟨1184,126171158310551584,8042780416137364504576⟩,⟨1185,72356661200683041,2176715800697727090688⟩,⟨1186,288810918358286352,3800029279184167632896⟩,⟨1188,2310355404934094849,6419466937650923962368⟩,⟨1189,9223376435438174272,3431094397709976600576⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk9OK : chunk9.all valid=true := by decide +kernel

private def chunk10 : List Row := [⟨1190,216243150891515912,7341804141336401543168⟩,⟨1191,5075347821297696,2914585563646109155328⟩,⟨1192,10133099178393664,1733993942928697851904⟩,⟨1193,9511883887983460360,8891330643528003878912⟩,⟨1194,45044792400281604,3357307421415138394112⟩,⟨1195,4683743612599664896,7489378093926077956096⟩,⟨1196,9223407221505785856,4021390208068682252288⟩,⟨1197,2594075653108137985,8374821809464136433664⟩,⟨1198,576751160812109825,4021390208068682252288⟩,⟨1199,15762633055535108,5829171127292218310656⟩,⟨1200,36591746974486530,1733993942928697851904⟩,⟨1201,1159113954094481410,8633076226496070156288⟩,⟨1202,72340168526266884,2029141848108050677760⟩,⟨1204,1153079834281771136,5792277639144799207424⟩,⟨1205,41658313733046336,6308786473208666652672⟩,⟨1206,1161929803373232256,4242751136953196871680⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk10OK : chunk10.all valid=true := by decide +kernel

private def chunk11 : List Row := [⟨1207,288511851128422422,2914585563646109155328⟩,⟨1208,1297038891706220672,7563165070220916162560⟩,⟨1209,1154082606065647618,4316538113248035078144⟩,⟨1210,18446744073710862376,2287396265139984400384⟩,⟨1211,18446884845557645345,7489378093926077956096⟩,⟨1212,292733993026125824,5570916710260284588032⟩,⟨1213,9223517172393836552,7489378093926077956096⟩,⟨1214,23058430092136956420,8928224131675422982144⟩,⟨1215,2449958197427961872,6419466937650923962368⟩,⟨1216,1147890156175361,1143698132569992200192⟩,⟨1217,10273836649944064,3209733468825461981184⟩,⟨1218,4683743613002186761,4316538113248035078144⟩,⟨1219,4611826755915744259,5570916710260284588032⟩,⟨1220,76569989758844929,5570916710260284588032⟩,⟨1221,5764609726352458240,8633076226496070156288⟩,⟨1222,1441151883442913281,6677721354682857684992⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk11OK : chunk11.all valid=true := by decide +kernel

private def chunk12 : List Row := [⟨1223,37154834364762114,2029141848108050677760⟩,⟨1224,2305844110873067584,5275768805080931762176⟩,⟨1225,4611690966229713409,2287396265139984400384⟩,⟨1226,18446744211148521505,3431094397709976600576⟩,⟨1227,595605998522073088,8596182738348651053056⟩,⟨1228,648518346377003012,6308786473208666652672⟩,⟨1229,18446748746633969794,7341804141336401543168⟩,⟨1230,4611686052787134469,2029141848108050677760⟩,⟨1231,162129586652446723,2176715800697727090688⟩,⟨1232,4612319337158557696,6419466937650923962368⟩,⟨1233,18446744073845866516,3357307421415138394112⟩,⟨1234,198439858581012484,8116567392432202711040⟩,⟨1235,1242993497187844096,8596182738348651053056⟩,⟨1236,1152992560545792001,3947603231773844045824⟩,⟨1237,218424650646945794,6714614842830276788224⟩,⟨1238,9223513053549559808,4316538113248035078144⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk12OK : chunk12.all valid=true := by decide +kernel

private def chunk13 : List Row := [⟨1239,38350965576826890,2287396265139984400384⟩,⟨1240,308496608834618368,6714614842830276788224⟩,⟨1241,18446752938656269312,6382573449503504859136⟩,⟨1242,45071181182664768,5718490662849961000960⟩,⟨1243,9529616811516002312,9149585060559937601536⟩,⟨1244,9223442427073806336,4242751136953196871680⟩,⟨1245,2306161867585749024,4353431601395454181376⟩,⟨1246,4611721203067912288,5570916710260284588032⟩,⟨1247,9223459997787095044,7563165070220916162560⟩,⟨1248,36592296996634880,2029141848108050677760⟩,⟨1249,18447026648202084360,7600058558368335265792⟩,⟨1250,4755818798689290248,6862188795419953201152⟩,⟨1251,36591746974486529,1733993942928697851904⟩,⟨1252,1159113954094481409,8633076226496070156288⟩,⟨1253,4647714815446355974,4242751136953196871680⟩,⟨1254,18518801667748004368,7895206463547688091648⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk13OK : chunk13.all valid=true := by decide +kernel

private def chunk14 : List Row := [⟨1255,4611967493404116994,3800029279184167632896⟩,⟨1256,288301298946670596,2176715800697727090688⟩,⟨1257,15762633055535106,5829171127292218310656⟩,⟨1258,288511851128422421,2914585563646109155328⟩,⟨1259,9223934986875306020,7341804141336401543168⟩,⟨1260,1154082606065647617,4316538113248035078144⟩,⟨1261,4613937818241073420,3947603231773844045824⟩,⟨1262,1152923705844695168,5275768805080931762176⟩,⟨1263,4611967562123579396,6161212520618990239744⟩,⟨1264,9223934986816586000,4058283696216101355520⟩,⟨1265,720575940379804162,6308786473208666652672⟩,⟨1266,37156904538996800,2176715800697727090688⟩,⟨1267,19423972416290818,5718490662849961000960⟩,⟨1268,289356276125679872,5275768805080931762176⟩,⟨1269,9223513049757908996,6419466937650923962368⟩,⟨1270,9223389646287798528,6308786473208666652672⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk14OK : chunk14.all valid=true := by decide +kernel

private def chunk15 : List Row := [⟨1271,2306968926300406276,3467987885857395703808⟩,⟨1272,23058430092136956418,8928224131675422982144⟩,⟨1273,9289241704005632,2029141848108050677760⟩,⟨1274,37154834364762113,2029141848108050677760⟩,⟨1275,1297036761402212368,4316538113248035078144⟩,⟨1276,576469548396478977,2029141848108050677760⟩,⟨1277,36099182943027201,1733993942928697851904⟩,⟨1278,297237575406649856,2250502776992565297152⟩,⟨1279,216172784265461824,3357307421415138394112⟩,⟨1280,18446748746633969793,7341804141336401543168⟩,⟨1281,4611721203369902084,3357307421415138394112⟩,⟨1282,18590859261785688064,8374821809464136433664⟩,⟨1283,162164908396380416,4058283696216101355520⟩,⟨1284,2310416981880209424,7600058558368335265792⟩,⟨1285,1152922612775520256,5275768805080931762176⟩,⟨1286,648518346377003010,6308786473208666652672⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk15OK : chunk15.all valid=true := by decide +kernel

private def chunk16 : List Row := [⟨1287,4612952655822589956,4353431601395454181376⟩,⟨1288,4611686052787134467,2029141848108050677760⟩,⟨1289,18446744108203508096,3431094397709976600576⟩,⟨1290,38350965576826889,2287396265139984400384⟩,⟨1291,18446744073845866514,3357307421415138394112⟩,⟨1292,198439858581012482,8116567392432202711040⟩,⟨1293,594486145929184256,4464112065837711491072⟩,⟨1294,288234775272062976,1733993942928697851904⟩,⟨1295,9223372036871684164,3209733468825461981184⟩,⟨1296,90362263617144832,6603934378388019478528⟩,⟨1297,9223442405875777538,5829171127292218310656⟩,⟨1298,18446814442990862352,6382573449503504859136⟩,⟨1299,18446746547611762720,7341804141336401543168⟩,⟨1300,2314850225648304176,7341804141336401543168⟩,⟨1301,4612389774588641344,7563165070220916162560⟩,⟨1302,1153484456707817480,3357307421415138394112⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk16OK : chunk16.all valid=true := by decide +kernel

private def chunk17 : List Row := [⟨1303,45044792400281601,3357307421415138394112⟩,⟨1304,4647714815446355973,4242751136953196871680⟩,⟨1305,9223459997787095042,7563165070220916162560⟩,⟨1306,4611967493404116993,3800029279184167632896⟩,⟨1307,9241386573876953096,4574792530279968800768⟩,⟨1308,15762633055535105,5829171127292218310656⟩,⟨1309,4611712415296389124,5829171127292218310656⟩,⟨1310,288239172244734752,1733993942928697851904⟩,⟨1311,72340168526266881,2029141848108050677760⟩,⟨1312,1153765929537503296,6382573449503504859136⟩,⟨1313,4612811918334558224,5718490662849961000960⟩,⟨1314,1152921504606847270,1733993942928697851904⟩,⟨1315,144258124587499536,2029141848108050677760⟩,⟨1316,288511851128422419,2914585563646109155328⟩,⟨1317,9223934986875306018,7341804141336401543168⟩,⟨1318,19423972416290817,5718490662849961000960⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk17OK : chunk17.all valid=true := by decide +kernel

private def chunk18 : List Row := [⟨1319,4613937818241073418,3947603231773844045824⟩,⟨1320,2305913515396827144,3800029279184167632896⟩,⟨1321,4611967562123579394,6161212520618990239744⟩,⟨1322,580964360520728712,3467987885857395703808⟩,⟨1323,23058430092136956417,8928224131675422982144⟩,⟨1324,18446744073710682116,2287396265139984400384⟩,⟨1325,54183933017325584,3467987885857395703808⟩,⟨1326,9367489423953889284,8005886927989945401344⟩,⟨1327,9223513049757908994,6419466937650923962368⟩,⟨1328,4611694818816425985,2250502776992565297152⟩,⟨1329,2306968926300406274,3467987885857395703808⟩,⟨1330,288230384808755266,1143698132569992200192⟩,⟨1331,9223376469269413920,3947603231773844045824⟩,⟨1332,2310351006889672736,6382573449503504859136⟩,⟨1334,148625384772993536,3467987885857395703808⟩,⟨1335,4611756662049489920,3431094397709976600576⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk18OK : chunk18.all valid=true := by decide +kernel

private def chunk19 : List Row := [⟨1336,18448995874328543248,6714614842830276788224⟩,⟨1337,648518346377003009,6308786473208666652672⟩,⟨1338,1154082588885794832,4242751136953196871680⟩,⟨1339,4611721203369902082,3357307421415138394112⟩,⟨1340,36662150210519040,5570916710260284588032⟩,⟨1341,1188950301627122688,6308786473208666652672⟩,⟨1342,18446744073845866513,3357307421415138394112⟩,⟨1343,198439858581012481,8116567392432202711040⟩,⟨1344,4611687117939056656,5275768805080931762176⟩,⟨1345,4612952655822589954,4353431601395454181376⟩,⟨1346,292769160151187464,5792277639144799207424⟩,⟨1347,4647714884199383048,4353431601395454181376⟩,⟨1348,9223442405875777537,5829171127292218310656⟩,⟨1349,81064793292935184,5275768805080931762176⟩,⟨1351,18446745190468157444,4021390208068682252288⟩,⟨1352,2306124570089750536,3947603231773844045824⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk19OK : chunk19.all valid=true := by decide +kernel

private def chunk20 : List Row := [⟨1353,9223372036871684162,3209733468825461981184⟩,⟨1354,144123993295683712,1733993942928697851904⟩,⟨1355,72339081899544576,2914585563646109155328⟩,⟨1356,9223459997787095041,7563165070220916162560⟩,⟨1357,432346113983643680,4021390208068682252288⟩,⟨1358,325385073079615504,7563165070220916162560⟩,⟨1359,2305983746710439952,2250502776992565297152⟩,⟨1360,216172782113790080,2250502776992565297152⟩,⟨1361,146378051725295616,5829171127292218310656⟩,⟨1362,4647714815446355971,4242751136953196871680⟩,⟨1363,1153204079103590400,5718490662849961000960⟩,⟨1364,23643898052085760,6161212520618990239744⟩,⟨1365,1152921504606847269,1733993942928697851904⟩,⟨1366,2323892592095266880,7600058558368335265792⟩,⟨1367,288265569113735185,2914585563646109155328⟩,⟨1368,9223934986875306017,7341804141336401543168⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk20OK : chunk20.all valid=true := by decide +kernel

private def chunk21 : List Row := [⟨1369,288239172244736009,1733993942928697851904⟩,⟨1370,4613937818241073417,3947603231773844045824⟩,⟨1371,432345565305504256,6161212520618990239744⟩,⟨1372,4611967562123579393,6161212520618990239744⟩,⟨1373,2882391722447339584,9002011107970261188608⟩,⟨1374,2450028574623662082,8374821809464136433664⟩,⟨1375,2314850517706080264,4316538113248035078144⟩,⟨1376,1152956693282324480,2250502776992565297152⟩,⟨1377,9263904433501110292,8891330643528003878912⟩,⟨1378,9223513049757908993,6419466937650923962368⟩,⟨1379,576460752505020416,1733993942928697851904⟩,⟨1380,2306968926300406273,3467987885857395703808⟩,⟨1381,288230384808755265,1143698132569992200192⟩,⟨1382,18446744073710682114,2287396265139984400384⟩,⟨1383,18455751275111841856,6825295307272534097920⟩,⟨1384,9367489423953889282,8005886927989945401344⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk21OK : chunk21.all valid=true := by decide +kernel

private def chunk22 : List Row := [⟨1385,585679057799086080,8005886927989945401344⟩,⟨1386,9223935124266024960,7489378093926077956096⟩,⟨1387,1188950301894247440,7341804141336401543168⟩,⟨1388,18447025600225873920,7600058558368335265792⟩,⟨1389,4899916394713579648,4464112065837711491072⟩,⟨1390,4611721203369902081,3357307421415138394112⟩,⟨1391,36310890504519680,5275768805080931762176⟩,⟨1392,4611721203067912324,5570916710260284588032⟩,⟨1393,4683743616760348676,6603934378388019478528⟩,⟨1394,9223372036871619616,3209733468825461981184⟩,⟨1395,720575958632890384,6419466937650923962368⟩,⟨1396,4612952655822589953,4353431601395454181376⟩,⟨1397,36314670075871232,2029141848108050677760⟩,⟨1398,576882965041119232,4058283696216101355520⟩,⟨1399,4620693767437975556,4316538113248035078144⟩,⟨1400,4899917768968634372,8005886927989945401344⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk22OK : chunk22.all valid=true := by decide +kernel

private def chunk23 : List Row := [⟨1401,4629713611109957632,7895206463547688091648⟩,⟨1402,288511851128422414,2914585563646109155328⟩,⟨1403,4683744711977467936,4464112065837711491072⟩,⟨1404,9223372036871684161,3209733468825461981184⟩,⟨1405,580964360520728672,3467987885857395703808⟩,⟨1406,148900262679937168,3947603231773844045824⟩,⟨1407,9225628234782085120,4501005553985130594304⟩,⟨1409,18446745190468157442,4021390208068682252288⟩,⟨1410,2449958197427961864,6419466937650923962368⟩,⟨1411,288230928122118176,1733993942928697851904⟩,⟨1412,9241386452544127264,4501005553985130594304⟩,⟨1413,81205805658931201,4058283696216101355520⟩,⟨1414,72145572148019202,3209733468825461981184⟩,⟨1415,144959887883898880,5718490662849961000960⟩,⟨1416,4611844348101820672,7341804141336401543168⟩,⟨1417,4612812193212153864,4021390208068682252288⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk23OK : chunk23.all valid=true := by decide +kernel

private def chunk24 : List Row := [⟨1418,4611712415296389121,5829171127292218310656⟩,⟨1419,216243150891515908,7341804141336401543168⟩,⟨1420,18735678139400192,3467987885857395703808⟩,⟨1421,40813871623046208,3431094397709976600576⟩,⟨1422,9511883887983460356,8891330643528003878912⟩,⟨1423,1152921504606847267,1733993942928697851904⟩,⟨1425,2450028574623662081,8374821809464136433664⟩,⟨1427,18455751272964304898,7784525999105430781952⟩,⟨1428,18446744073845866508,3357307421415138394112⟩,⟨1429,2882338945889210432,8596182738348651053056⟩,⟨1430,2305843146652650512,2914585563646109155328⟩,⟨1431,4611686020575134240,2914585563646109155328⟩,⟨1432,2306973307167113217,5829171127292218310656⟩,⟨1433,18446744073710682113,2287396265139984400384⟩,⟨1434,9259400834007958032,7784525999105430781952⟩,⟨1435,9367489423953889281,8005886927989945401344⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk24OK : chunk24.all valid=true := by decide +kernel

private def chunk25 : List Row := [⟨1436,9223373144973115648,5718490662849961000960⟩,⟨1437,108367874623537216,4242751136953196871680⟩,⟨1438,4611721752555814916,5718490662849961000960⟩,⟨1439,18446744073710862372,2287396265139984400384⟩,⟨1440,1441151881026994690,4353431601395454181376⟩,⟨1441,18446748506384236800,7341804141336401543168⟩,⟨1442,9223517172393836548,7489378093926077956096⟩,⟨1443,720575940379804032,6308786473208666652672⟩,⟨1444,9223372331060035592,3467987885857395703808⟩,⟨1445,756604737666679296,8633076226496070156288⟩,⟨1447,4683743613002186757,4316538113248035078144⟩,⟨1448,8266,7194230188746725130240⟩,⟨1449,18518801667748004360,7895206463547688091648⟩,⟨1450,4611721203067912322,5570916710260284588032⟩,⟨1451,4683743616760348674,6603934378388019478528⟩,⟨1452,369295169444382728,7858312975400268988416⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk25OK : chunk25.all valid=true := by decide +kernel

private def chunk26 : List Row := [⟨1453,288511851128422413,2914585563646109155328⟩,⟨1454,18446744142445821956,3431094397709976600576⟩,⟨1456,9223372311799793920,3357307421415138394112⟩,⟨1457,4620693767437975554,4316538113248035078144⟩,⟨1458,4899917768968634370,8005886927989945401344⟩,⟨1459,9223934986816585992,4058283696216101355520⟩,⟨1460,18446745190468157441,4021390208068682252288⟩,⟨1461,36043090671173632,2029141848108050677760⟩,⟨1462,580969849488932896,7489378093926077956096⟩,⟨1463,18464759571730661920,6935975771714791407616⟩,⟨1464,2594073385365561344,4353431601395454181376⟩,⟨1465,72145572148019201,3209733468825461981184⟩,⟨1466,4611826755926229024,3357307421415138394112⟩,⟨1467,18446744095184392194,5718490662849961000960⟩,⟨1468,38350965576826886,2287396265139984400384⟩,⟨1469,9229142273877344272,9002011107970261188608⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk26OK : chunk26.all valid=true := by decide +kernel

private def chunk27 : List Row := [⟨1470,72356661200683032,2176715800697727090688⟩,⟨1471,594475563129765896,6419466937650923962368⟩,⟨1472,9529616811516002308,9149585060559937601536⟩,⟨1473,145254282122233856,3431094397709976600576⟩,⟨1474,4647749999818448928,6825295307272534097920⟩,⟨1475,18446889211391901824,6714614842830276788224⟩,⟨1476,13510799553200136,2914585563646109155328⟩,⟨1477,216243150891515906,7341804141336401543168⟩,⟨1478,18455751272964304897,7784525999105430781952⟩,⟨1479,4755818798689290244,6862188795419953201152⟩,⟨1480,9511883887983460354,8891330643528003878912⟩,⟨1481,612489619115606020,6382573449503504859136⟩,⟨1483,145311456735264832,3357307421415138394112⟩,⟨1484,288248002697502724,2914585563646109155328⟩,⟨1485,9223372036863688724,3209733468825461981184⟩,⟨1486,9263904433501110289,8891330643528003878912⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk27OK : chunk27.all valid=true := by decide +kernel

private def chunk28 : List Row := [⟨1487,4626744929681424,2250502776992565297152⟩,⟨1488,18482773557923283200,8596182738348651053056⟩,⟨1489,90388660486144000,7784525999105430781952⟩,⟨1490,18464758747096942608,8374821809464136433664⟩,⟨1491,1441151881026994689,4353431601395454181376⟩,⟨1492,18446744073718014016,5570916710260284588032⟩,⟨1493,18446814442990862344,6382573449503504859136⟩,⟨1494,289360674138619920,5570916710260284588032⟩,⟨1495,2314850225648304168,7341804141336401543168⟩,⟨1496,4611721752555814914,5718490662849961000960⟩,⟨1497,18446744073710862370,2287396265139984400384⟩,⟨1498,90089584800563202,6161212520618990239744⟩,⟨1499,9224497936761651240,4242751136953196871680⟩,⟨1500,9223517172393836546,7489378093926077956096⟩,⟨1501,4611721203067912321,5570916710260284588032⟩,⟨1502,4683743616760348673,6603934378388019478528⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk28OK : chunk28.all valid=true := by decide +kernel

private def chunk29 : List Row := [⟨1503,297272794138279944,6382573449503504859136⟩,⟨1504,4611826761284452360,3431094397709976600576⟩,⟨1505,4683743613002186755,4316538113248035078144⟩,⟨1506,18451247948216926464,7858312975400268988416⟩,⟨1507,1152930300733685824,5275768805080931762176⟩,⟨1508,4620693767437975553,4316538113248035078144⟩,⟨1509,4899917768968634369,8005886927989945401344⟩,⟨1510,144258124587499528,2029141848108050677760⟩,⟨1511,288511851128422411,2914585563646109155328⟩,⟨1512,18446744142445821954,3431094397709976600576⟩,⟨1513,74311661594345536,2287396265139984400384⟩,⟨1514,288794442863738880,2287396265139984400384⟩,⟨1515,8933533024288,6640827866535438581760⟩,⟨1516,1159676904064712704,6825295307272534097920⟩,⟨1518,18446744095184392193,5718490662849961000960⟩,⟨1519,38350965576826885,2287396265139984400384⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem chunk29OK : chunk29.all valid=true := by decide +kernel

private def chunk30 : List Row := [⟨1520,4611697014080536580,3431094397709976600576⟩,⟨1521,4612812193212170248,5829171127292218310656⟩,⟨1522,18447307023667167376,6419466937650923962368⟩,⟨1523,1188950301630005384,6308786473208666652672⟩,⟨1524,289357379865149456,3357307421415138394112⟩,⟨1525,290484374988656656,3357307421415138394112⟩,⟨1526,2310909558794493984,4464112065837711491072⟩,⟨1528,216243150891515905,7341804141336401543168⟩,⟨1529,578923658350166016,6862188795419953201152⟩,⟨1530,9529616811516002306,9149585060559937601536⟩,⟨1531,9511883887983460353,8891330643528003878912⟩,⟨1532,4611756387176284192,2287396265139984400384⟩,⟨1533,1154082588885794824,4242751136953196871680⟩,⟨1534,289426644802995200,5718490662849961000960⟩,⟨1535,578712552117108912,3357307421415138394112⟩]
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
  ((mark ls ||| mark hs) >>> 1024) % 2^512

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked : cover (rows.map Row.offset) holes = 2^512-1 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem hereHit (entries missing : List ℕ)
    (same : cover entries missing = 2^512-1) (i : ℕ) (inside : i<512) :
    1024+i ∈ entries ∨ 1024+i ∈ missing := by
  have test := congrArg (fun x : ℕ => x.testBit i) same
  rw [cover,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true inside] at test
  change (mark entries ||| mark missing).testBit (1024+i)=true at test
  rwa [Nat.testBit_or,Bool.or_eq_true,mark_mem,mark_mem] at test

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro q lo hi outside
  let i := q-906615568
  have within : i<512 := by dsimp [i]; omega
  have rel : 1024+i=q-906614544 := by dsimp [i]; omega
  have hit := hereHit (rows.map Row.offset) holes checked i within
  rw [rel] at hit
  have listed := hit.resolve_right outside
  obtain ⟨row,mem,offset⟩ := List.mem_map.mp listed
  have proof := row_sound row (List.all_eq_true.mp suffix0OK row mem)
  have point : 906614544+row.offset=q := by omega
  rw [point] at proof
  exact proof

end WitnessLedger
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := WitnessLedger.answer
