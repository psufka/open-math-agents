import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib


namespace FourthRep
open Finset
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

end FourthRep

namespace SparseExchangePoints

open Finset

/-- Search only subsets with the requested cardinality and cost within the remaining cap. -/
def scan (hit : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], k, _, acc => k == 0 && hit acc
  | x::xs, k, cap, acc =>
      if k = 0 then hit acc
      else if cap < k*x then false
      else scan hit xs k cap acc || scan hit xs (k-1) (cap-x) (acc+x)

/-- Every actual subset is detected. The order assumption justifies the cheap product bound. -/
theorem detects (hit : ℕ → Bool) (xs : List ℕ) (s : Finset ℕ) (k cap acc : ℕ)
    (ordered : xs.Pairwise (· ≤ ·)) (contained : s ⊆ xs.toFinset) (card : s.card = k)
    (fits : (∑ i ∈ s, i) ≤ cap) (found : hit (acc + (∑ i ∈ s, i)) = true) :
    scan hit xs k cap acc = true := by
  induction xs generalizing s k cap acc with
  | nil =>
      have empty : s = ∅ := Finset.subset_empty.mp (by simpa using contained)
      subst s
      simp only [Finset.card_empty] at card
      subst k
      simpa [scan] using found
  | cons x xs ih =>
      by_cases zero : k = 0
      · have empty : s = ∅ := Finset.card_eq_zero.mp (card.trans zero)
        subst s
        subst k
        simpa [scan] using found
      have ord := List.pairwise_cons.mp ordered
      have minEvery (t : ℕ) (ht : t ∈ s) : x ≤ t := by
        rcases List.mem_cons.mp (List.mem_toFinset.mp (contained ht)) with same | tail
        · omega
        · exact ord.1 t tail
      have lb : k*x ≤ ∑ t ∈ s, t := by
        calc
          k*x = ∑ _t ∈ s, x := by simp [card, Nat.mul_comm]
          _ ≤ _ := sum_le_sum minEvery
      have enough : ¬cap < k*x := by omega
      rw [scan,if_neg zero,if_neg enough,Bool.or_eq_true]
      by_cases picked : x ∈ s
      · right
        let t := s.erase x
        have tSub : t ⊆ xs.toFinset := by
          intro v hv
          have er := mem_erase.mp hv
          rcases List.mem_cons.mp (List.mem_toFinset.mp (contained er.2)) with eq | tail
          · exact False.elim (er.1 eq)
          · exact List.mem_toFinset.mpr tail
        have tCard : t.card = k-1 := by
          simp [t,card_erase_of_mem picked,card]
        have tSum : (∑ i ∈ t, i) + x = ∑ i ∈ s, i := sum_erase_add s (fun v => v) picked
        have tFit : (∑ i ∈ t, i) ≤ cap-x := by omega
        have tFound : hit (acc+x + (∑ i ∈ t, i))=true := by
          rw [show acc+x + (∑ i ∈ t, i) = acc + (∑ i ∈ s, i) by omega]
          exact found
        exact ih t (k-1) (cap-x) (acc+x) ord.2 tSub tCard tFit tFound
      · left
        have tail : s ⊆ xs.toFinset := by
          intro v hv
          rcases List.mem_cons.mp (List.mem_toFinset.mp (contained hv)) with eq | inside
          · exact False.elim (picked (eq ▸ hv))
          · exact List.mem_toFinset.mpr inside
        exact ih s k cap acc ord.2 tail card fits found

def rejectedDemand (pts : List ℕ) (base small : ℕ) (hit : ℕ → Bool) (u : ℕ) : Bool :=
  pts.any (fun q => decide (base+u+small ≤ q) && !(hit (q-base-u)))

private theorem excludes (base cap jA jB smallA smallB : ℕ)
    (down up qs : List ℕ) (hit : ℕ → Bool)
    (downSorted : down.Pairwise (· ≤ ·)) (upSorted : up.Pairwise (· ≤ ·))
    (upper : ∀ q ∈ qs, q ≤ base+cap)
    (floorA : ∀ a ⊆ down.toFinset, a.card=jA → smallA ≤ ∑ i ∈ a,i)
    (floorB : ∀ b ⊆ up.toFinset, b.card=jB → smallB ≤ ∑ i ∈ b,i)
    (high : scan (rejectedDemand qs base smallA hit) up jB (cap-smallA) 0 = false)
    (low : scan hit down jA (cap-smallB) 0 = false)
    (a b : Finset ℕ) (ha : a ⊆ down.toFinset) (hb : b ⊆ up.toFinset)
    (ca : a.card=jA) (cb : b.card=jB) {q : ℕ} (hq : q∈qs) :
    q ≠ base + (∑ i ∈ a,i) + (∑ i ∈ b,i) := by
  intro equality
  let ca' := ∑ i ∈ a,i
  let cb' := ∑ i ∈ b,i
  have ma : smallA ≤ ca' := floorA a ha ca
  have mb : smallB ≤ cb' := floorB b hb cb
  have qmax := upper q hq
  have eql : q = base+ca'+cb' := equality
  have hbfit : cb' ≤ cap-smallA := by omega
  have hafit : ca' ≤ cap-smallB := by omega
  have valid : hit (q-base-cb')=true := by
    cases bit : hit (q-base-cb') with
    | true => rfl
    | false =>
        have bad : rejectedDemand qs base smallA hit cb'=true := by
          apply List.any_eq_true.mpr
          exact ⟨q,hq,by simp [bit,show base+cb'+smallA≤q by omega]⟩
        have yes := detects (rejectedDemand qs base smallA hit) up b jB (cap-smallA) 0
          upSorted hb cb hbfit (by simpa only [Nat.zero_add] using bad)
        rw [high] at yes
        contradiction
  have hitA : hit ca'=true := by
    rw [show ca'=q-base-cb' by omega]
    exact valid
  have yes := detects hit down a jA (cap-smallB) 0
    downSorted ha ca hafit (by simpa only [Nat.zero_add] using hitA)
  rw [low] at yes
  contradiction


private theorem scan_reassemble (hit : Nat → Bool) (x : Nat) (xs : List Nat) (k cap acc : Nat)
    (notZero : k ≠ 0) (enough : ¬ cap < k*x)
    (skipNoHit : scan hit xs k cap acc = false)
    (takeNoHit : scan hit xs (k-1) (cap-x) (acc+x) = false) :
    scan hit (x::xs) k cap acc = false := by
  rw [scan,if_neg notZero,if_neg enough,skipNoHit,takeNoHit] <;> rfl



private def downCost : List ℕ := [13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893,75601084,81352677,89446643,93681496,102539710,114367759,116837373,129723944,132411344,140699922,146417781,155289836,167685426,174132387,177419440,184122539,205290708,220315550,228111025,244283731,252667298,265623175,292945058,297686297,342869855,358969263,387004331,404566435,422699094,428872213,447784652,480643305,501181736,522353146,529553166,551588596,574287245,589794634,597662289,646494914,689374140,698194471,716083718,743546803,771777435,781360657,840713652,861216957,892660769,935894595,992089751,1038811605,1099480304,1149872922,1188775279,1228644767,1255769566,1311348856,1354215641,1383365542]
private def queries : List ℕ := [216570283,220883324]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+80762030 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩))
    (by omega)


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def hit4 (q : ℕ) : Bool := (if q < 56205443 then (if q < 55549334 then (if q < 54583257 then (q == 54474780) else (if q < 55266588 then (q == 54583257) else (q == 55266588))) else (if q < 55609594 then (q == 55549334) else (if q < 55922697 then (q == 55609594) else (q == 55922697)))) else (if q < 57805046 then (if q < 56222192 then (q == 56205443) else (if q < 56357129 then (q == 56222192) else (q == 56357129))) else (if q < 59862375 then (if q < 57980026 then (q == 57805046) else (q == 57980026)) else (if q < 60518484 then (q == 59862375) else (q == 60518484)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 140121294 54186505 hit4) (upCost.drop 0) 4 26575525 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 15) 4 60518484 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 15) 3 46482972 14035512 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 14) 4 60518484 0 = false := by
  change scan (hit4) (14035512 :: downCost.drop 15) 4 60518484 0 = false
  exact scan_reassemble (hit4) 14035512 (downCost.drop 15) 4 60518484 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 14) 3 46495517 14022967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 13) 4 60518484 0 = false := by
  change scan (hit4) (14022967 :: downCost.drop 14) 4 60518484 0 = false
  exact scan_reassemble (hit4) 14022967 (downCost.drop 14) 4 60518484 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 3 46513129 14005355 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 12) 4 60518484 0 = false := by
  change scan (hit4) (14005355 :: downCost.drop 13) 4 60518484 0 = false
  exact scan_reassemble (hit4) 14005355 (downCost.drop 13) 4 60518484 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 3 46520331 13998153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 4 60518484 0 = false := by
  change scan (hit4) (13998153 :: downCost.drop 12) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13998153 (downCost.drop 12) 4 60518484 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 11) 3 46546603 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 10) 4 60518484 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 11) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 11) 4 60518484 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 11) 3 46568522 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 11) 2 32596641 27921843 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 10) 3 46568522 13949962 = false := by
  change scan (hit4) (13971881 :: downCost.drop 11) 3 46568522 13949962 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 11) 3 46568522 13949962
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 9) 4 60518484 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 10) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 10) 4 60518484 0
    (by decide) (by decide) down4Chunk10 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 11) 3 46580966 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 11) 2 32609085 27909399 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 10) 3 46580966 13937518 = false := by
  change scan (hit4) (13971881 :: downCost.drop 11) 3 46580966 13937518 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 11) 3 46580966 13937518
    (by decide) (by decide) down4Chunk15 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 10) 2 32631004 27887480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 9) 3 46580966 13937518 = false := by
  change scan (hit4) (13949962 :: downCost.drop 10) 3 46580966 13937518 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 10) 3 46580966 13937518
    (by decide) (by decide) down4Chunk17 down4Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 8) 4 60518484 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 9) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 9) 4 60518484 0
    (by decide) (by decide) down4Chunk14 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 11) 3 46624932 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 11) 2 32653051 27865433 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 10) 3 46624932 13893552 = false := by
  change scan (hit4) (13971881 :: downCost.drop 11) 3 46624932 13893552 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 11) 3 46624932 13893552
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 10) 2 32674970 27843514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 9) 3 46624932 13893552 = false := by
  change scan (hit4) (13949962 :: downCost.drop 10) 3 46624932 13893552 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 10) 3 46624932 13893552
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 9) 2 32687414 27831070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 8) 3 46624932 13893552 = false := by
  change scan (hit4) (13937518 :: downCost.drop 9) 3 46624932 13893552 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 9) 3 46624932 13893552
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 7) 4 60518484 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 8) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 8) 4 60518484 0
    (by decide) (by decide) down4Chunk20 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 11) 3 46660383 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 11) 2 32688502 27829982 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 10) 3 46660383 13858101 = false := by
  change scan (hit4) (13971881 :: downCost.drop 11) 3 46660383 13858101 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 11) 3 46660383 13858101
    (by decide) (by decide) down4Chunk29 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 10) 2 32710421 27808063 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 9) 3 46660383 13858101 = false := by
  change scan (hit4) (13949962 :: downCost.drop 10) 3 46660383 13858101 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 10) 3 46660383 13858101
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 9) 2 32722865 27795619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 8) 3 46660383 13858101 = false := by
  change scan (hit4) (13937518 :: downCost.drop 9) 3 46660383 13858101 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 9) 3 46660383 13858101
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 8) 2 32766831 27751653 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 7) 3 46660383 13858101 = false := by
  change scan (hit4) (13893552 :: downCost.drop 8) 3 46660383 13858101 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 8) 3 46660383 13858101
    (by decide) (by decide) down4Chunk35 down4Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 6) 4 60518484 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 7) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 7) 4 60518484 0
    (by decide) (by decide) down4Chunk28 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 11) 3 46724066 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 11) 2 32752185 27766299 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 10) 3 46724066 13794418 = false := by
  change scan (hit4) (13971881 :: downCost.drop 11) 3 46724066 13794418 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 11) 3 46724066 13794418
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 10) 2 32774104 27744380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 9) 3 46724066 13794418 = false := by
  change scan (hit4) (13949962 :: downCost.drop 10) 3 46724066 13794418 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 10) 3 46724066 13794418
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 9) 2 32786548 27731936 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 8) 3 46724066 13794418 = false := by
  change scan (hit4) (13937518 :: downCost.drop 9) 3 46724066 13794418 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 9) 3 46724066 13794418
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 8) 2 32830514 27687970 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 7) 3 46724066 13794418 = false := by
  change scan (hit4) (13893552 :: downCost.drop 8) 3 46724066 13794418 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 8) 3 46724066 13794418
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 7) 2 32865965 27652519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 6) 3 46724066 13794418 = false := by
  change scan (hit4) (13858101 :: downCost.drop 7) 3 46724066 13794418 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 7) 3 46724066 13794418
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 5) 4 60518484 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 6) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 6) 4 60518484 0
    (by decide) (by decide) down4Chunk38 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 11) 3 46831512 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 11) 2 32859631 27658853 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 10) 3 46831512 13686972 = false := by
  change scan (hit4) (13971881 :: downCost.drop 11) 3 46831512 13686972 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 11) 3 46831512 13686972
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 10) 2 32881550 27636934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 9) 3 46831512 13686972 = false := by
  change scan (hit4) (13949962 :: downCost.drop 10) 3 46831512 13686972 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 10) 3 46831512 13686972
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 9) 2 32893994 27624490 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 8) 3 46831512 13686972 = false := by
  change scan (hit4) (13937518 :: downCost.drop 9) 3 46831512 13686972 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 9) 3 46831512 13686972
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 8) 2 32937960 27580524 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 7) 3 46831512 13686972 = false := by
  change scan (hit4) (13893552 :: downCost.drop 8) 3 46831512 13686972 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 8) 3 46831512 13686972
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 7) 2 32973411 27545073 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 6) 3 46831512 13686972 = false := by
  change scan (hit4) (13858101 :: downCost.drop 7) 3 46831512 13686972 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 7) 3 46831512 13686972
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 6) 2 33037094 27481390 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 5) 3 46831512 13686972 = false := by
  change scan (hit4) (13794418 :: downCost.drop 6) 3 46831512 13686972 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 6) 3 46831512 13686972
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 4) 4 60518484 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 5) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 5) 4 60518484 0
    (by decide) (by decide) down4Chunk50 down4Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 11) 3 46896225 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 11) 2 32924344 27594140 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 10) 3 46896225 13622259 = false := by
  change scan (hit4) (13971881 :: downCost.drop 11) 3 46896225 13622259 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 11) 3 46896225 13622259
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 10) 2 32946263 27572221 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 9) 3 46896225 13622259 = false := by
  change scan (hit4) (13949962 :: downCost.drop 10) 3 46896225 13622259 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 10) 3 46896225 13622259
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 9) 2 32958707 27559777 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 8) 3 46896225 13622259 = false := by
  change scan (hit4) (13937518 :: downCost.drop 9) 3 46896225 13622259 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 9) 3 46896225 13622259
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 8) 2 33002673 27515811 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 7) 3 46896225 13622259 = false := by
  change scan (hit4) (13893552 :: downCost.drop 8) 3 46896225 13622259 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 8) 3 46896225 13622259
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 7) 2 33038124 27480360 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 6) 3 46896225 13622259 = false := by
  change scan (hit4) (13858101 :: downCost.drop 7) 3 46896225 13622259 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 7) 3 46896225 13622259
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 6) 2 33101807 27416677 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 5) 3 46896225 13622259 = false := by
  change scan (hit4) (13794418 :: downCost.drop 6) 3 46896225 13622259 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 6) 3 46896225 13622259
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 5) 2 33209253 27309231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 4) 3 46896225 13622259 = false := by
  change scan (hit4) (13686972 :: downCost.drop 5) 3 46896225 13622259 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 5) 3 46896225 13622259
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 3) 4 60518484 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 4) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 4) 4 60518484 0
    (by decide) (by decide) down4Chunk64 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 11) 3 46931602 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 11) 2 32959721 27558763 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 10) 3 46931602 13586882 = false := by
  change scan (hit4) (13971881 :: downCost.drop 11) 3 46931602 13586882 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 11) 3 46931602 13586882
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 10) 2 32981640 27536844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 9) 3 46931602 13586882 = false := by
  change scan (hit4) (13949962 :: downCost.drop 10) 3 46931602 13586882 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 10) 3 46931602 13586882
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 9) 2 32994084 27524400 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 8) 3 46931602 13586882 = false := by
  change scan (hit4) (13937518 :: downCost.drop 9) 3 46931602 13586882 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 9) 3 46931602 13586882
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 8) 2 33038050 27480434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 7) 3 46931602 13586882 = false := by
  change scan (hit4) (13893552 :: downCost.drop 8) 3 46931602 13586882 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 8) 3 46931602 13586882
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 7) 2 33073501 27444983 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 6) 3 46931602 13586882 = false := by
  change scan (hit4) (13858101 :: downCost.drop 7) 3 46931602 13586882 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 7) 3 46931602 13586882
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 6) 2 33137184 27381300 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 5) 3 46931602 13586882 = false := by
  change scan (hit4) (13794418 :: downCost.drop 6) 3 46931602 13586882 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 6) 3 46931602 13586882
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 5) 2 33244630 27273854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 4) 3 46931602 13586882 = false := by
  change scan (hit4) (13686972 :: downCost.drop 5) 3 46931602 13586882 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 5) 3 46931602 13586882
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 4) 2 33309343 27209141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 3) 3 46931602 13586882 = false := by
  change scan (hit4) (13622259 :: downCost.drop 4) 3 46931602 13586882 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 4) 3 46931602 13586882
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 2) 4 60518484 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 3) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 3) 4 60518484 0
    (by decide) (by decide) down4Chunk80 down4Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 11) 3 47008805 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 11) 2 33036924 27481560 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 10) 3 47008805 13509679 = false := by
  change scan (hit4) (13971881 :: downCost.drop 11) 3 47008805 13509679 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 11) 3 47008805 13509679
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 10) 2 33058843 27459641 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 9) 3 47008805 13509679 = false := by
  change scan (hit4) (13949962 :: downCost.drop 10) 3 47008805 13509679 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 10) 3 47008805 13509679
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 9) 2 33071287 27447197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 8) 3 47008805 13509679 = false := by
  change scan (hit4) (13937518 :: downCost.drop 9) 3 47008805 13509679 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 9) 3 47008805 13509679
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 8) 2 33115253 27403231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 7) 3 47008805 13509679 = false := by
  change scan (hit4) (13893552 :: downCost.drop 8) 3 47008805 13509679 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 8) 3 47008805 13509679
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 7) 2 33150704 27367780 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 6) 3 47008805 13509679 = false := by
  change scan (hit4) (13858101 :: downCost.drop 7) 3 47008805 13509679 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 7) 3 47008805 13509679
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 6) 2 33214387 27304097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 5) 3 47008805 13509679 = false := by
  change scan (hit4) (13794418 :: downCost.drop 6) 3 47008805 13509679 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 6) 3 47008805 13509679
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 5) 2 33321833 27196651 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 4) 3 47008805 13509679 = false := by
  change scan (hit4) (13686972 :: downCost.drop 5) 3 47008805 13509679 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 5) 3 47008805 13509679
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 4) 2 33386546 27131938 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 3) 3 47008805 13509679 = false := by
  change scan (hit4) (13622259 :: downCost.drop 4) 3 47008805 13509679 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 4) 3 47008805 13509679
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 3) 2 33421923 27096561 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 2) 3 47008805 13509679 = false := by
  change scan (hit4) (13586882 :: downCost.drop 3) 3 47008805 13509679 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 3) 3 47008805 13509679
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 1) 4 60518484 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 2) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 2) 4 60518484 0
    (by decide) (by decide) down4Chunk98 down4Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 11) 3 47050799 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 11) 2 33078918 27439566 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 10) 3 47050799 13467685 = false := by
  change scan (hit4) (13971881 :: downCost.drop 11) 3 47050799 13467685 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 11) 3 47050799 13467685
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 10) 2 33100837 27417647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 9) 3 47050799 13467685 = false := by
  change scan (hit4) (13949962 :: downCost.drop 10) 3 47050799 13467685 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 10) 3 47050799 13467685
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 9) 2 33113281 27405203 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 8) 3 47050799 13467685 = false := by
  change scan (hit4) (13937518 :: downCost.drop 9) 3 47050799 13467685 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 9) 3 47050799 13467685
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 8) 2 33157247 27361237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 7) 3 47050799 13467685 = false := by
  change scan (hit4) (13893552 :: downCost.drop 8) 3 47050799 13467685 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 8) 3 47050799 13467685
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 7) 2 33192698 27325786 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 6) 3 47050799 13467685 = false := by
  change scan (hit4) (13858101 :: downCost.drop 7) 3 47050799 13467685 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 7) 3 47050799 13467685
    (by decide) (by decide) down4Chunk127 down4Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 6) 2 33256381 27262103 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 5) 3 47050799 13467685 = false := by
  change scan (hit4) (13794418 :: downCost.drop 6) 3 47050799 13467685 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 6) 3 47050799 13467685
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 5) 2 33363827 27154657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 4) 3 47050799 13467685 = false := by
  change scan (hit4) (13686972 :: downCost.drop 5) 3 47050799 13467685 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 5) 3 47050799 13467685
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 4) 2 33428540 27089944 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 3) 3 47050799 13467685 = false := by
  change scan (hit4) (13622259 :: downCost.drop 4) 3 47050799 13467685 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 4) 3 47050799 13467685
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 3) 2 33463917 27054567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 2) 3 47050799 13467685 = false := by
  change scan (hit4) (13586882 :: downCost.drop 3) 3 47050799 13467685 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 3) 3 47050799 13467685
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 2) 2 33541120 26977364 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 1) 3 47050799 13467685 = false := by
  change scan (hit4) (13509679 :: downCost.drop 2) 3 47050799 13467685 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 2) 3 47050799 13467685
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 4 60518484 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 1) 4 60518484 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 1) 4 60518484 0
    (by decide) (by decide) down4Chunk118 down4Chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 80762030 4 4 54186505 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([13467685,13509679,13586882,13622259] : List ℕ).toFinset downCost.toFinset 4 13622259 54186505
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299] : List ℕ).toFinset upCost.toFinset 4 7761299 20243546
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up4
  · simpa only [List.drop_zero] using down4
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := SparseExchangePoints.answer
