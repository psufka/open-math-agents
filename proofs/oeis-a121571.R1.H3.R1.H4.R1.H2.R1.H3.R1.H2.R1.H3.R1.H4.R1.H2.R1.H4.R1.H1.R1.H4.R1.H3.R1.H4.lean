import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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



private def downCost : List ℕ := [8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 143873082+77010242 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 39783466 then (if q < 37817563 then (if q < 37245008 then (if q < 36851486 then (if q < 36234709 then (q == 36195377) else (if q < 36294969 then (q == 36234709) else (q == 36294969))) else (if q < 37070028 then (q == 36851486) else (if q < 37086777 then (q == 37070028) else (q == 37086777)))) else (if q < 37575537 then (if q < 37396694 then (q == 37245008) else (if q < 37400557 then (q == 37396694) else (q == 37400557))) else (if q < 37682626 then (q == 37575537) else (if q < 37742886 then (q == 37682626) else (q == 37742886))))) else (if q < 38844611 then (if q < 38052803 then (if q < 37834312 then (q == 37817563) else (if q < 37992543 then (q == 37834312) else (q == 37992543))) else (if q < 38161280 then (q == 38052803) else (if q < 38490421 then (q == 38161280) else (q == 38490421)))) else (if q < 39440460 then (if q < 38908815 then (q == 38844611) else (if q < 39127357 then (q == 38908815) else (q == 39127357))) else (if q < 39500720 then (if q < 39457886 then (q == 39440460) else (q == 39457886)) else (if q < 39592146 then (q == 39500720) else (q == 39592146)))))) else (if q < 41978918 then (if q < 40356732 then (if q < 39935152 then (if q < 39800215 then (q == 39783466) else (if q < 39874892 then (q == 39800215) else (q == 39874892))) else (if q < 40113995 then (q == 39935152) else (if q < 40248255 then (q == 40113995) else (q == 40248255)))) else (if q < 41322809 then (if q < 40531001 then (q == 40356732) else (if q < 40547750 then (q == 40531001) else (q == 40547750))) else (if q < 41383069 then (q == 41322809) else (if q < 41558049 then (q == 41383069) else (q == 41558049))))) else (if q < 44036247 then (if q < 42305584 then (if q < 41995667 then (q == 41978918) else (if q < 42130604 then (q == 41995667) else (q == 42130604))) else (if q < 43440398 then (q == 42305584) else (if q < 43753501 then (q == 43440398) else (q == 43753501)))) else (if q < 44844042 then (if q < 44096507 then (q == 44036247) else (if q < 44187933 then (q == 44096507) else (q == 44187933))) else (if q < 46291959 then (if q < 45635850 then (q == 44844042) else (q == 45635850)) else (if q < 48349288 then (q == 46291959) else (q == 48349288)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 143873082 36147292 hit5) (upCost.drop 0) 5 40862950 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 5) 4 48349288 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 6) 3 38025715 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 6) 2 27210689 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 5) 3 38025715 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 3 38025715 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 3 38025715 10323573
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 4) 4 48349288 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 4 48349288 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 4 48349288 0
    (by decide) (by decide) down5Chunk0 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 7) 3 38571051 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 7) 2 27456506 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 6) 3 38571051 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 3 38571051 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 3 38571051 9778237
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 6) 2 27756025 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 5) 3 38571051 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 3 38571051 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 3 38571051 9778237
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 7) 2 28247478 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 7) 1 17132933 31216355 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 6) 2 28247478 20101810 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 28247478 20101810 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 28247478 20101810
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 6) 1 17432452 30916836 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 5) 2 28247478 20101810 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 28247478 20101810 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 28247478 20101810
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 4) 3 38571051 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 3 38571051 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 3 38571051 9778237
    (by decide) (by decide) down5Chunk9 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 3) 4 48349288 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 4 48349288 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 4 48349288 0
    (by decide) (by decide) down5Chunk4 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 7) 3 38765457 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 7) 2 27650912 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 6) 3 38765457 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 3 38765457 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 3 38765457 9583831
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 6) 2 27950431 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 5) 3 38765457 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 3 38765457 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 3 38765457 9583831
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 7) 2 28441884 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 7) 1 17327339 31021949 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 6) 2 28441884 19907404 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 28441884 19907404 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 28441884 19907404
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 6) 1 17626858 30722430 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 5) 2 28441884 19907404 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 28441884 19907404 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 28441884 19907404
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 4) 3 38765457 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 3 38765457 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 3 38765457 9583831
    (by decide) (by decide) down5Chunk21 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 7) 2 28987220 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 7) 1 17872675 30476613 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 6) 2 28987220 19362068 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 28987220 19362068 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 28987220 19362068
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 6) 1 18172194 30177094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 5) 2 28987220 19362068 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 28987220 19362068 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 28987220 19362068
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 5) 1 18663647 29685641 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 4) 2 28987220 19362068 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 28987220 19362068 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 28987220 19362068
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 3) 3 38765457 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 3 38765457 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 3 38765457 9583831
    (by decide) (by decide) down5Chunk27 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 2) 4 48349288 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 4 48349288 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 4 48349288 0
    (by decide) (by decide) down5Chunk16 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 9) 3 39838708 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 9) 2 27949054 20400234 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 8) 3 39838708 8510580 = false := by
  change scan (hit5) (11889654 :: downCost.drop 9) 3 39838708 8510580 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 9) 3 39838708 8510580
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 8) 2 28314419 20034869 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 7) 3 39838708 8510580 = false := by
  change scan (hit5) (11524289 :: downCost.drop 8) 3 39838708 8510580 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 8) 3 39838708 8510580
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 7) 2 28724163 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 6) 3 39838708 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 3 39838708 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 3 39838708 8510580
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 2 29023682 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 7) 1 17909137 30440151 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 6) 2 29023682 19325606 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 29023682 19325606 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 29023682 19325606
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 5) 3 39838708 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 3 39838708 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 3 39838708 8510580
    (by decide) (by decide) down5Chunk43 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 7) 2 29515135 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 1 18400590 29948698 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 6) 2 29515135 18834153 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 29515135 18834153 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 29515135 18834153
    (by decide) (by decide) down5Chunk48 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 6) 1 18700109 29649179 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 5) 2 29515135 18834153 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 29515135 18834153 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 29515135 18834153
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 4) 3 39838708 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 3 39838708 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 3 39838708 8510580
    (by decide) (by decide) down5Chunk47 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 7) 2 30060471 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 7) 1 18945926 29403362 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 6) 2 30060471 18288817 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 30060471 18288817 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 30060471 18288817
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 6) 1 19245445 29103843 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 5) 2 30060471 18288817 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 30060471 18288817 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 30060471 18288817
    (by decide) (by decide) down5Chunk56 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 5) 1 19736898 28612390 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 4) 2 30060471 18288817 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 30060471 18288817 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 30060471 18288817
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 3) 3 39838708 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 3 39838708 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 3 39838708 8510580
    (by decide) (by decide) down5Chunk53 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 7) 2 30254877 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 7) 1 19140332 29208956 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 6) 2 30254877 18094411 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 30254877 18094411 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 30254877 18094411
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 6) 1 19439851 28909437 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 5) 2 30254877 18094411 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 30254877 18094411 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 30254877 18094411
    (by decide) (by decide) down5Chunk64 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 5) 1 19931304 28417984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 4) 2 30254877 18094411 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 30254877 18094411 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 30254877 18094411
    (by decide) (by decide) down5Chunk66 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 4) 1 20476640 27872648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 3) 2 30254877 18094411 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 30254877 18094411 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 30254877 18094411
    (by decide) (by decide) down5Chunk68 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 2) 3 39838708 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 3 39838708 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 3 39838708 8510580
    (by decide) (by decide) down5Chunk61 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 1) 4 48349288 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 2) 4 48349288 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 2) 4 48349288 0
    (by decide) (by decide) down5Chunk36 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 3 40074644 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 10) 2 28072485 20276803 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 3 40074644 8274644 = false := by
  change scan (hit5) (12002159 :: downCost.drop 10) 3 40074644 8274644 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 10) 3 40074644 8274644
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 9) 2 28184990 20164298 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 8) 3 40074644 8274644 = false := by
  change scan (hit5) (11889654 :: downCost.drop 9) 3 40074644 8274644 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 9) 3 40074644 8274644
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 8) 2 28550355 19798933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 7) 3 40074644 8274644 = false := by
  change scan (hit5) (11524289 :: downCost.drop 8) 3 40074644 8274644 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 8) 3 40074644 8274644
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 7) 2 28960099 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 6) 3 40074644 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 3 40074644 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 3 40074644 8274644
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 7) 2 29259618 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 7) 1 18145073 30204215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 6) 2 29259618 19089670 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 29259618 19089670 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 29259618 19089670
    (by decide) (by decide) down5Chunk82 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 5) 3 40074644 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 3 40074644 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 3 40074644 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 7) 2 29751071 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 7) 1 18636526 29712762 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 6) 2 29751071 18598217 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 29751071 18598217 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 29751071 18598217
    (by decide) (by decide) down5Chunk86 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 6) 1 18936045 29413243 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 5) 2 29751071 18598217 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 29751071 18598217 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 29751071 18598217
    (by decide) (by decide) down5Chunk88 down5Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 4) 3 40074644 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 3 40074644 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 3 40074644 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 7) 2 30296407 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 7) 1 19181862 29167426 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 6) 2 30296407 18052881 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 30296407 18052881 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 30296407 18052881
    (by decide) (by decide) down5Chunk92 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 6) 1 19481381 28867907 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 5) 2 30296407 18052881 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 30296407 18052881 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 30296407 18052881
    (by decide) (by decide) down5Chunk94 down5Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 5) 1 19972834 28376454 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 4) 2 30296407 18052881 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 30296407 18052881 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 30296407 18052881
    (by decide) (by decide) down5Chunk96 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 3) 3 40074644 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 3 40074644 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 3 40074644 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 7) 2 30490813 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 7) 1 19376268 28973020 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 6) 2 30490813 17858475 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 30490813 17858475 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 30490813 17858475
    (by decide) (by decide) down5Chunk100 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 6) 1 19675787 28673501 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 5) 2 30490813 17858475 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 30490813 17858475 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 30490813 17858475
    (by decide) (by decide) down5Chunk102 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 5) 1 20167240 28182048 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 4) 2 30490813 17858475 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 30490813 17858475 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 30490813 17858475
    (by decide) (by decide) down5Chunk104 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 4) 1 20712576 27636712 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 3) 2 30490813 17858475 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 30490813 17858475 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 30490813 17858475
    (by decide) (by decide) down5Chunk106 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 2) 3 40074644 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 3 40074644 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 3 40074644 8274644
    (by decide) (by decide) down5Chunk99 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 7) 2 31564064 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 7) 1 20449519 27899769 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 6) 2 31564064 16785224 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 31564064 16785224 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 31564064 16785224
    (by decide) (by decide) down5Chunk110 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 6) 1 20749038 27600250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 5) 2 31564064 16785224 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 31564064 16785224 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 31564064 16785224
    (by decide) (by decide) down5Chunk112 down5Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 5) 1 21240491 27108797 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 4) 2 31564064 16785224 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 31564064 16785224 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 31564064 16785224
    (by decide) (by decide) down5Chunk114 down5Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 4) 1 21785827 26563461 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 3) 2 31564064 16785224 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 31564064 16785224 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 31564064 16785224
    (by decide) (by decide) down5Chunk116 down5Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 3) 1 21980233 26369055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 2) 2 31564064 16785224 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 2 31564064 16785224 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 2 31564064 16785224
    (by decide) (by decide) down5Chunk118 down5Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 1) 3 40074644 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 2) 3 40074644 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 2) 3 40074644 8274644
    (by decide) (by decide) down5Chunk109 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 4 48349288 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 1) 4 48349288 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 1) 4 48349288 0
    (by decide) (by decide) down5Chunk72 down5Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143873082 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143873082 77010242 4 5 36147292 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8274644,8510580,9583831,9778237] : List ℕ).toFinset downCost.toFinset 4 9778237 36147292
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408] : List ℕ).toFinset upCost.toFinset 5 8417408 28660954
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up5
  · simpa only [List.drop_zero] using down5
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := SparseExchangePoints.answer
