import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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



private def downCost : List ℕ := [7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 148910660+71972664 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 28702184 then (if q < 25988746 then (if q < 24545403 then (if q < 24177200 then (if q < 23972137 then (if q < 23803837 then (if q < 23753646 then (q == 23709799) else (q == 23753646)) else (if q < 23813906 then (q == 23803837) else (if q < 23864097 then (q == 23813906) else (q == 23864097)))) else (if q < 24063563 then (if q < 23988886 then (q == 23972137) else (q == 23988886)) else (if q < 24092558 then (q == 24063563) else (if q < 24123823 then (q == 24092558) else (q == 24123823))))) else (if q < 24366560 then (if q < 24230912 then (if q < 24214874 then (q == 24177200) else (q == 24214874)) else (if q < 24232300 then (q == 24230912) else (if q < 24267538 then (q == 24232300) else (q == 24267538)))) else (if q < 24409755 then (if q < 24405892 then (q == 24366560) else (q == 24405892)) else (if q < 24459946 then (q == 24409755) else (if q < 24476695 then (q == 24459946) else (q == 24476695)))))) else (if q < 25022669 then (if q < 24736421 then (if q < 24611632 then (if q < 24561441 then (q == 24545403) else (q == 24561441)) else (if q < 24649306 then (q == 24611632) else (if q < 24719672 then (q == 24649306) else (q == 24719672)))) else (if q < 24888409 then (if q < 24828149 then (q == 24736421) else (q == 24828149)) else (if q < 24962409 then (q == 24888409) else (if q < 24979835 then (q == 24962409) else (q == 24979835))))) else (if q < 25571740 then (if q < 25305415 then (if q < 25137499 then (q == 25022669) else (q == 25137499)) else (if q < 25322164 then (q == 25305415) else (if q < 25511480 then (q == 25322164) else (q == 25511480)))) else (if q < 25853809 then (if q < 25635944 then (q == 25571740) else (if q < 25793608 then (q == 25635944) else (q == 25793608))) else (if q < 25854486 then (q == 25853809) else (if q < 25871235 then (q == 25854486) else (q == 25871235))))))) else (if q < 26844758 then (if q < 26427752 then (if q < 26167589 then (if q < 26059549 then (if q < 26005495 then (q == 25988746) else (q == 26005495)) else (if q < 26097223 then (q == 26059549) else (if q < 26149887 then (q == 26097223) else (q == 26149887)))) else (if q < 26234529 then (if q < 26184338 then (q == 26167589) else (q == 26184338)) else (if q < 26288241 then (q == 26234529) else (if q < 26319275 then (q == 26288241) else (q == 26319275))))) else (if q < 26618770 then (if q < 26527344 then (if q < 26467084 then (q == 26427752) else (q == 26467084)) else (if q < 26601344 then (q == 26527344) else (if q < 26602021 then (q == 26601344) else (q == 26602021)))) else (if q < 26753332 then (if q < 26661604 then (q == 26618770) else (q == 26661604)) else (if q < 26770081 then (q == 26753332) else (if q < 26805996 then (q == 26770081) else (q == 26805996)))))) else (if q < 28046075 then (if q < 27274879 then (if q < 26944350 then (if q < 26905018 then (q == 26844758) else (q == 26905018)) else (if q < 27079998 then (q == 26944350) else (if q < 27083861 then (q == 27079998) else (q == 27083861)))) else (if q < 27517616 then (if q < 27500867 then (q == 27274879) else (q == 27500867)) else (if q < 27629069 then (q == 27517616) else (if q < 27736158 then (q == 27629069) else (q == 27736158))))) else (if q < 28285178 then (if q < 28066687 then (if q < 28049938 then (q == 28046075) else (q == 28049938)) else (if q < 28116878 then (q == 28066687) else (if q < 28224918 then (q == 28116878) else (q == 28224918)))) else (if q < 28483693 then (if q < 28376604 then (q == 28285178) else (if q < 28392267 then (q == 28376604) else (q == 28392267))) else (if q < 28527915 then (q == 28483693) else (if q < 28543953 then (q == 28527915) else (q == 28543953)))))))) else (if q < 32537959 then (if q < 30410264 then (if q < 29493992 then (if q < 28962347 then (if q < 28722796 then (if q < 28718933 then (q == 28702184) else (q == 28718933)) else (if q < 28772987 then (q == 28722796) else (if q < 28810661 then (q == 28772987) else (q == 28810661)))) else (if q < 29139802 then (if q < 29032713 then (q == 28962347) else (q == 29032713)) else (if q < 29141190 then (q == 29139802) else (if q < 29275450 then (q == 29141190) else (q == 29275450))))) else (if q < 30150101 then (if q < 29618456 then (if q < 29558196 then (q == 29493992) else (q == 29558196)) else (if q < 29824521 then (q == 29618456) else (if q < 30107267 then (q == 29824521) else (q == 30107267)))) else (if q < 30167527 then (if q < 30166850 then (q == 30150101) else (q == 30166850)) else (if q < 30241527 then (q == 30167527) else (if q < 30301787 then (q == 30241527) else (q == 30301787)))))) else (if q < 31006113 then (if q < 30763376 then (if q < 30480630 then (if q < 30449596 then (q == 30410264) else (q == 30449596)) else (if q < 30584533 then (q == 30480630) else (if q < 30601282 then (q == 30584533) else (q == 30601282)))) else (if q < 30897636 then (if q < 30780125 then (q == 30763376) else (q == 30780125)) else (if q < 30914385 then (q == 30897636) else (if q < 30915062 then (q == 30914385) else (q == 30915062))))) else (if q < 31813908 then (if q < 31157799 then (if q < 31066373 then (q == 31006113) else (q == 31066373)) else (if q < 31197131 then (q == 31157799) else (if q < 31257391 then (q == 31197131) else (q == 31257391)))) else (if q < 32207430 then (if q < 32032450 then (q == 31813908) else (if q < 32049199 then (q == 32032450) else (q == 32049199))) else (if q < 32359116 then (q == 32207430) else (if q < 32362979 then (q == 32359116) else (q == 32362979))))))) else (if q < 35076417 then (if q < 33871237 then (if q < 32954965 then (if q < 32705308 then (if q < 32645048 then (q == 32537959) else (q == 32645048)) else (if q < 32779985 then (q == 32705308) else (if q < 32796734 then (q == 32779985) else (q == 32796734)))) else (if q < 33123702 then (if q < 33015225 then (q == 32954965) else (q == 33015225)) else (if q < 33452843 then (q == 33123702) else (if q < 33807033 then (q == 33452843) else (q == 33807033))))) else (if q < 34554568 then (if q < 34402882 then (if q < 34089779 then (q == 33871237) else (q == 34089779)) else (if q < 34420308 then (q == 34402882) else (if q < 34463142 then (q == 34420308) else (q == 34463142)))) else (if q < 34762637 then (if q < 34745888 then (q == 34554568) else (q == 34745888)) else (if q < 34837314 then (q == 34762637) else (if q < 34897574 then (q == 34837314) else (q == 34897574)))))) else (if q < 37093026 then (if q < 36285231 then (if q < 35319154 then (if q < 35210677 then (q == 35076417) else (q == 35210677)) else (if q < 35493423 then (q == 35319154) else (if q < 35510172 then (q == 35493423) else (q == 35510172)))) else (if q < 36520471 then (if q < 36345491 then (q == 36285231) else (q == 36345491)) else (if q < 36941340 then (q == 36520471) else (if q < 36958089 then (q == 36941340) else (q == 36958089))))) else (if q < 39058929 then (if q < 38402820 then (if q < 37268006 then (q == 37093026) else (q == 37268006)) else (if q < 38715923 then (q == 38402820) else (if q < 38998669 then (q == 38715923) else (q == 38998669)))) else (if q < 40598272 then (if q < 39150355 then (q == 39058929) else (if q < 39806464 then (q == 39150355) else (q == 39806464))) else (if q < 41254381 then (q == 40598272) else (if q < 43311710 then (q == 41254381) else (q == 43311710)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 148910660 23576425 hit5) (upCost.drop 0) 5 48396239 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 28) 3 43311710 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 28) 2 29339829 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 27) 3 43311710 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 28) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 28) 3 43311710 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 27) 2 29361748 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 26) 3 43311710 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 27) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 27) 3 43311710 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 26) 2 29374192 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 25) 3 43311710 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 26) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 26) 3 43311710 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 25) 2 29418158 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 24) 3 43311710 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 25) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 25) 3 43311710 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 24) 2 29453609 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 23) 3 43311710 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 24) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 24) 3 43311710 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 23) 2 29517292 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 22) 3 43311710 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 23) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 23) 3 43311710 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 22) 2 29624738 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 21) 3 43311710 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 22) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 22) 3 43311710 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 21) 2 29689451 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 20) 3 43311710 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 21) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 21) 3 43311710 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 20) 2 29724828 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 19) 3 43311710 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 20) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 20) 3 43311710 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 19) 2 29802031 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 18) 3 43311710 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 19) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 19) 3 43311710 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 18) 2 29844025 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 17) 3 43311710 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 18) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 18) 3 43311710 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 17) 2 29935230 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 16) 3 43311710 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 17) 3 43311710 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 17) 3 43311710 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 16) 2 30339802 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 15) 3 43311710 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 16) 3 43311710 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 16) 3 43311710 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 15) 2 30482949 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 14) 3 43311710 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 15) 3 43311710 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 15) 3 43311710 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 14) 2 30723680 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 13) 3 43311710 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 14) 3 43311710 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 14) 3 43311710 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 13) 2 30811287 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 12) 3 43311710 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 13) 3 43311710 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 13) 3 43311710 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 12) 2 31309551 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 11) 3 43311710 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 12) 3 43311710 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 12) 3 43311710 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 11) 2 31422056 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 10) 3 43311710 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 11) 3 43311710 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 11) 3 43311710 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 10) 2 31787421 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 9) 3 43311710 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 10) 3 43311710 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 10) 3 43311710 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 9) 2 32197165 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 8) 3 43311710 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 3 43311710 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 3 43311710 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 9) 2 32496684 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 9) 1 21382139 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 8) 2 32496684 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 32496684 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 32496684 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 3 43311710 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 3 43311710 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 3 43311710 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 2 32988137 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 9) 1 21873592 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 32988137 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 32988137 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 32988137 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 8) 1 22173111 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 2 32988137 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 32988137 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 32988137 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 6) 3 43311710 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 3 43311710 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 3 43311710 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 9) 2 33533473 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 9) 1 22418928 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 8) 2 33533473 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 33533473 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 33533473 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 8) 1 22718447 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 7) 2 33533473 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 33533473 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 33533473 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 7) 1 23209900 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 6) 2 33533473 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 33533473 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 33533473 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 5) 3 43311710 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 3 43311710 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 3 43311710 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 9) 2 33727879 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 9) 1 22613334 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 8) 2 33727879 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 33727879 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 33727879 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 8) 1 22912853 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 7) 2 33727879 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 33727879 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 33727879 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 1 23404306 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 6) 2 33727879 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 33727879 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 33727879 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 6) 1 23949642 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 5) 2 33727879 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 33727879 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 33727879 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 4) 3 43311710 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 3 43311710 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 3 43311710 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 9) 2 34801130 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 9) 1 23686585 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 8) 2 34801130 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 34801130 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 34801130 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 8) 1 23986104 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 7) 2 34801130 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 34801130 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 34801130 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 7) 1 24477557 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 6) 2 34801130 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 34801130 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 34801130 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 6) 1 25022893 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 5) 2 34801130 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 34801130 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 34801130 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 5) 1 25217299 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 4) 2 34801130 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 34801130 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 34801130 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 3) 3 43311710 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 3 43311710 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 3 43311710 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 9) 2 35037066 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 9) 1 23922521 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 35037066 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 35037066 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 35037066 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 8) 1 24222040 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 7) 2 35037066 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 35037066 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 35037066 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 7) 1 24713493 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 6) 2 35037066 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 35037066 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 35037066 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 6) 1 25258829 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 5) 2 35037066 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 35037066 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 35037066 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 5) 1 25453235 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 4) 2 35037066 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 35037066 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 35037066 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 4) 1 26526486 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 3) 2 35037066 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 35037066 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 35037066 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 2) 3 43311710 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 3 43311710 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 3 43311710 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 9) 2 35531443 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 9) 1 24416898 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 8) 2 35531443 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 35531443 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 35531443 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 8) 1 24716417 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 7) 2 35531443 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 35531443 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 35531443 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 7) 1 25207870 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 6) 2 35531443 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 35531443 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 35531443 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 6) 1 25753206 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 5) 2 35531443 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 35531443 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 35531443 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 5) 1 25947612 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 4) 2 35531443 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 35531443 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 35531443 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 4) 1 27020863 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 3) 2 35531443 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 35531443 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 35531443 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 3) 1 27256799 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 2) 2 35531443 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 35531443 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 35531443 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 1) 3 43311710 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 3 43311710 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 3 43311710 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 9) 2 35790196 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 9) 1 24675651 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 8) 2 35790196 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 35790196 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 35790196 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 8) 1 24975170 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 7) 2 35790196 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 35790196 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 35790196 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 7) 1 25466623 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 6) 2 35790196 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 35790196 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 35790196 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 6) 1 26011959 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 5) 2 35790196 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 35790196 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 35790196 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 5) 1 26206365 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 4) 2 35790196 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 35790196 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 35790196 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 4) 1 27279616 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 3) 2 35790196 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 35790196 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 35790196 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 3) 1 27515552 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 2) 2 35790196 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 35790196 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 35790196 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 2) 1 28009929 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 1) 2 35790196 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 2 35790196 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 2 35790196 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 43311710 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 1) 3 43311710 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 1) 3 43311710 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 148910660 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 148910660 71972664 3 5 23576425 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([7521514,7780267,8274644] : List ℕ).toFinset downCost.toFinset 3 8274644 23576425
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := SparseExchangePoints.answer
