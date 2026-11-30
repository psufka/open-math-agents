import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1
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



private def downCost : List ℕ := [8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 247478876+99542607 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 47941999 then (if q < 44478549 then (if q < 42916680 then (if q < 42131854 then (if q < 41866423 then (if q < 41696325 then (q == 41573761) else (if q < 41697224 then (q == 41696325) else (q == 41697224))) else (if q < 41901390 then (q == 41866423) else (if q < 41953465 then (q == 41901390) else (q == 41953465)))) else (if q < 42583539 then (if q < 42150695 then (q == 42131854) else (if q < 42321296 then (q == 42150695) else (q == 42321296))) else (if q < 42878811 then (if q < 42586149 then (q == 42583539) else (q == 42586149)) else (if q < 42879389 then (q == 42878811) else (q == 42879389))))) else (if q < 43663316 then (if q < 43222041 then (if q < 43083876 then (q == 42916680) else (if q < 43144242 then (q == 43083876) else (q == 43144242))) else (if q < 43333684 then (if q < 43314340 then (q == 43222041) else (q == 43314340)) else (if q < 43555513 then (q == 43333684) else (q == 43555513)))) else (if q < 43891777 then (if q < 43664215 then (q == 43663316) else (if q < 43780134 then (q == 43664215) else (q == 43780134))) else (if q < 44061875 then (if q < 43920456 then (q == 43891777) else (q == 43920456)) else (if q < 44326728 then (q == 44061875) else (q == 44326728)))))) else (if q < 45975586 then (if q < 45111233 then (if q < 44845802 then (if q < 44667348 then (q == 44478549) else (if q < 44669958 then (q == 44667348) else (q == 44669958))) else (if q < 44962620 then (q == 44845802) else (if q < 45074263 then (q == 44962620) else (q == 45074263)))) else (if q < 45661035 then (if q < 45228051 then (q == 45111233) else (if q < 45417493 then (q == 45228051) else (q == 45417493))) else (if q < 45747125 then (if q < 45679736 then (q == 45661035) else (q == 45679736)) else (if q < 45858768 then (q == 45747125) else (q == 45858768))))) else (if q < 47041254 then (if q < 46429274 then (if q < 46293719 then (q == 45975586) else (if q < 46410537 then (q == 46293719) else (q == 46410537))) else (if q < 46861901 then (if q < 46759513 then (q == 46429274) else (q == 46759513)) else (if q < 46929611 then (q == 46861901) else (q == 46929611)))) else (if q < 47441662 then (if q < 47158072 then (q == 47041254) else (if q < 47195042 then (q == 47158072) else (q == 47195042))) else (if q < 47874289 then (if q < 47646727 then (q == 47441662) else (q == 47646727)) else (if q < 47877191 then (q == 47874289) else (q == 47877191))))))) else (if q < 51925089 then (if q < 49408653 then (if q < 48624726 then (if q < 48204820 then (if q < 47942577 then (q == 47941999) else (if q < 48044387 then (q == 47942577) else (q == 48044387))) else (if q < 48207430 then (q == 48204820) else (if q < 48377528 then (q == 48207430) else (q == 48377528)))) else (if q < 49056775 then (if q < 48889579 then (q == 48624726) else (if q < 48954965 then (q == 48889579) else (q == 48954965))) else (if q < 49387306 then (if q < 49125063 then (q == 49056775) else (q == 49125063)) else (if q < 49389916 then (q == 49387306) else (q == 49389916))))) else (if q < 50856570 then (if q < 49841280 then (if q < 49525471 then (q == 49408653) else (if q < 49637114 then (q == 49525471) else (q == 49637114))) else (if q < 50137451 then (if q < 49958098 then (q == 49841280) else (q == 49958098)) else (if q < 50223886 then (q == 50137451) else (q == 50223886)))) else (if q < 51140584 then (if q < 50973388 then (q == 50856570) else (if q < 51023766 then (q == 50973388) else (q == 51023766))) else (if q < 51604105 then (if q < 51492462 then (q == 51140584) else (q == 51492462)) else (if q < 51720923 then (q == 51604105) else (q == 51720923)))))) else (if q < 56144710 then (if q < 53687914 then (if q < 52937477 then (if q < 52504850 then (q == 51925089) else (if q < 52607238 then (q == 52504850) else (q == 52607238))) else (if q < 53107575 then (if q < 52940379 then (q == 52937477) else (q == 52940379)) else (if q < 53619626 then (q == 53107575) else (q == 53619626)))) else (if q < 54119963 then (if q < 53950157 then (q == 53687914) else (if q < 53952767 then (q == 53950157) else (q == 53952767))) else (if q < 55586617 then (if q < 54700302 then (q == 54119963) else (q == 54700302)) else (if q < 55703435 then (q == 55586617) else (q == 55703435))))) else (if q < 60423393 then (if q < 58228519 then (if q < 57327196 then (q == 56144710) else (if q < 57670426 then (q == 57327196) else (q == 57670426))) else (if q < 59240907 then (if q < 58682814 then (q == 58228519) else (q == 58682814)) else (if q < 59411005 then (q == 59240907) else (q == 59411005)))) else (if q < 62390384 then (if q < 61207898 then (q == 60423393) else (if q < 61890047 then (q == 61207898) else (q == 61890047))) else (if q < 64986244 then (if q < 63973856 then (q == 62390384) else (q == 63973856)) else (if q < 66953235 then (q == 64986244) else (q == 66953235))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 247478876 41495506 hit5) (upCost.drop 0) 5 58047101 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 4) 4 66953235 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 6) 3 55543474 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 6) 2 41329053 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 5) 3 55543474 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 55543474 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 55543474 11409761
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 5) 2 43374278 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 4) 3 55543474 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 55543474 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 55543474 11409761
    (by decide) (by decide) down5Chunk3 down5Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 3) 4 66953235 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 4 66953235 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 4 66953235 0
    (by decide) (by decide) down5Chunk0 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 6) 3 55938560 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 6) 2 41724139 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 5) 3 55938560 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 55938560 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 55938560 11014675
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 5) 2 43769364 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 4) 3 55938560 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 55938560 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 55938560 11014675
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 8) 2 44528799 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 8) 1 28331124 38622111 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 7) 2 44528799 22424436 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 44528799 22424436 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 44528799 22424436
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 7) 1 28589877 38363358 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 2 44528799 22424436 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 44528799 22424436 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 44528799 22424436
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 6) 1 30314378 36638857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 2 44528799 22424436 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 44528799 22424436 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 44528799 22424436
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 5) 1 32359603 34593632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 4) 2 44528799 22424436 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 44528799 22424436 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 44528799 22424436
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 3) 3 55938560 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 55938560 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 55938560 11014675
    (by decide) (by decide) down5Chunk11 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 2) 4 66953235 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 4 66953235 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 4 66953235 0
    (by decide) (by decide) down5Chunk6 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 6) 3 56760381 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 6) 2 42545960 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 5) 3 56760381 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 56760381 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 56760381 10192854
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 9) 2 44591185 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 9) 1 27899133 39054102 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 8) 2 44591185 22362050 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 44591185 22362050 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 44591185 22362050
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 8) 1 28393510 38559725 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 7) 2 44591185 22362050 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 44591185 22362050 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 44591185 22362050
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 7) 1 28652263 38300972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 6) 2 44591185 22362050 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 44591185 22362050 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 44591185 22362050
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 6) 1 30376764 36576471 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 5) 2 44591185 22362050 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 44591185 22362050 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 44591185 22362050
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 4) 3 56760381 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 56760381 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 56760381 10192854
    (by decide) (by decide) down5Chunk25 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 15) 2 45350620 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 15) 1 25818667 41134568 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 14) 2 45350620 21602615 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 45350620 21602615 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 45350620 21602615
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 14) 1 26118186 40835049 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 13) 2 45350620 21602615 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 45350620 21602615 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 45350620 21602615
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 13) 1 26609639 40343596 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 12) 2 45350620 21602615 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 45350620 21602615 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 45350620 21602615
    (by decide) (by decide) down5Chunk40 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 12) 1 27154975 39798260 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 11) 2 45350620 21602615 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 45350620 21602615 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 45350620 21602615
    (by decide) (by decide) down5Chunk42 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 11) 1 27349381 39603854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 10) 2 45350620 21602615 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 45350620 21602615 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 45350620 21602615
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 10) 1 28422632 38530603 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 9) 2 45350620 21602615 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 45350620 21602615 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 45350620 21602615
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 9) 1 28658568 38294667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 8) 2 45350620 21602615 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 45350620 21602615 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 45350620 21602615
    (by decide) (by decide) down5Chunk48 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 8) 1 29152945 37800290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 7) 2 45350620 21602615 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 45350620 21602615 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 45350620 21602615
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 7) 1 29411698 37541537 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 6) 2 45350620 21602615 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 45350620 21602615 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 45350620 21602615
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 6) 1 31136199 35817036 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 5) 2 45350620 21602615 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 45350620 21602615 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 45350620 21602615
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 5) 1 33181424 33771811 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 4) 2 45350620 21602615 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 45350620 21602615 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 45350620 21602615
    (by decide) (by decide) down5Chunk56 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 3) 3 56760381 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 56760381 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 56760381 10192854
    (by decide) (by decide) down5Chunk35 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 15) 2 45745706 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 15) 1 26213753 40739482 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 14) 2 45745706 21207529 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 45745706 21207529
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 14) 1 26513272 40439963 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 13) 2 45745706 21207529 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 45745706 21207529
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 13) 1 27004725 39948510 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 12) 2 45745706 21207529 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 45745706 21207529
    (by decide) (by decide) down5Chunk64 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 12) 1 27550061 39403174 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 11) 2 45745706 21207529 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 45745706 21207529
    (by decide) (by decide) down5Chunk66 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 11) 1 27744467 39208768 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 10) 2 45745706 21207529 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 45745706 21207529
    (by decide) (by decide) down5Chunk68 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 10) 1 28817718 38135517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 9) 2 45745706 21207529 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 45745706 21207529
    (by decide) (by decide) down5Chunk70 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 9) 1 29053654 37899581 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 8) 2 45745706 21207529 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 45745706 21207529
    (by decide) (by decide) down5Chunk72 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 8) 1 29548031 37405204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 7) 2 45745706 21207529 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 45745706 21207529
    (by decide) (by decide) down5Chunk74 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 7) 1 29806784 37146451 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 6) 2 45745706 21207529 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 45745706 21207529
    (by decide) (by decide) down5Chunk76 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 6) 1 31531285 35421950 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 5) 2 45745706 21207529 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 45745706 21207529
    (by decide) (by decide) down5Chunk78 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 5) 1 33576510 33376725 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 4) 2 45745706 21207529 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 45745706 21207529
    (by decide) (by decide) down5Chunk80 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 4) 1 34335945 32617290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 3) 2 45745706 21207529 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 45745706 21207529 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 45745706 21207529
    (by decide) (by decide) down5Chunk82 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 2) 3 56760381 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 3 56760381 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 3 56760381 10192854
    (by decide) (by decide) down5Chunk59 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 1) 4 66953235 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 4 66953235 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 4 66953235 0
    (by decide) (by decide) down5Chunk22 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 8) 3 58075019 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 8) 2 41877344 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 7) 3 58075019 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 3 58075019 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 3 58075019 8878216
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 7) 2 42136097 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 6) 3 58075019 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 3 58075019 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 3 58075019 8878216
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 6) 2 43860598 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 5) 3 58075019 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 58075019 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 58075019 8878216
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 15) 2 45905823 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 15) 1 26373870 40579365 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 14) 2 45905823 21047412 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 45905823 21047412 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 45905823 21047412
    (by decide) (by decide) down5Chunk94 down5Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 14) 1 26673389 40279846 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 13) 2 45905823 21047412 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 45905823 21047412 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 45905823 21047412
    (by decide) (by decide) down5Chunk96 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 13) 1 27164842 39788393 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 12) 2 45905823 21047412 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 45905823 21047412 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 45905823 21047412
    (by decide) (by decide) down5Chunk98 down5Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 12) 1 27710178 39243057 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 11) 2 45905823 21047412 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 45905823 21047412 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 45905823 21047412
    (by decide) (by decide) down5Chunk100 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 11) 1 27904584 39048651 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 10) 2 45905823 21047412 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 45905823 21047412 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 45905823 21047412
    (by decide) (by decide) down5Chunk102 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 10) 1 28977835 37975400 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 9) 2 45905823 21047412 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 45905823 21047412 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 45905823 21047412
    (by decide) (by decide) down5Chunk104 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 9) 1 29213771 37739464 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 8) 2 45905823 21047412 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 45905823 21047412 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 45905823 21047412
    (by decide) (by decide) down5Chunk106 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 8) 1 29708148 37245087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 7) 2 45905823 21047412 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 45905823 21047412 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 45905823 21047412
    (by decide) (by decide) down5Chunk108 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 7) 1 29966901 36986334 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 6) 2 45905823 21047412 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 45905823 21047412 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 45905823 21047412
    (by decide) (by decide) down5Chunk110 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 6) 1 31691402 35261833 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 5) 2 45905823 21047412 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 45905823 21047412 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 45905823 21047412
    (by decide) (by decide) down5Chunk112 down5Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 4) 3 58075019 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 58075019 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 58075019 8878216
    (by decide) (by decide) down5Chunk93 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 15) 2 46665258 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 15) 1 27133305 39819930 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 14) 2 46665258 20287977 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 46665258 20287977 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 46665258 20287977
    (by decide) (by decide) down5Chunk116 down5Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 14) 1 27432824 39520411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 13) 2 46665258 20287977 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 46665258 20287977 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 46665258 20287977
    (by decide) (by decide) down5Chunk118 down5Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 13) 1 27924277 39028958 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 12) 2 46665258 20287977 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 46665258 20287977 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 46665258 20287977
    (by decide) (by decide) down5Chunk120 down5Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 12) 1 28469613 38483622 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 11) 2 46665258 20287977 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 46665258 20287977 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 46665258 20287977
    (by decide) (by decide) down5Chunk122 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 11) 1 28664019 38289216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 10) 2 46665258 20287977 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 46665258 20287977 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 46665258 20287977
    (by decide) (by decide) down5Chunk124 down5Chunk125

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 10) 1 29737270 37215965 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 9) 2 46665258 20287977 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 46665258 20287977 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 46665258 20287977
    (by decide) (by decide) down5Chunk126 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 9) 1 29973206 36980029 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 8) 2 46665258 20287977 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 46665258 20287977 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 46665258 20287977
    (by decide) (by decide) down5Chunk128 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 8) 1 30467583 36485652 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 7) 2 46665258 20287977 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 46665258 20287977 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 46665258 20287977
    (by decide) (by decide) down5Chunk130 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 7) 1 30726336 36226899 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 6) 2 46665258 20287977 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 46665258 20287977 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 46665258 20287977
    (by decide) (by decide) down5Chunk132 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 6) 1 32450837 34502398 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 5) 2 46665258 20287977 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 46665258 20287977 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 46665258 20287977
    (by decide) (by decide) down5Chunk134 down5Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 5) 1 34496062 32457173 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 4) 2 46665258 20287977 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 46665258 20287977 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 46665258 20287977
    (by decide) (by decide) down5Chunk136 down5Chunk137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 3) 3 58075019 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 58075019 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 58075019 8878216
    (by decide) (by decide) down5Chunk115 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 15) 2 47060344 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 15) 1 27528391 39424844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 14) 2 47060344 19892891 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 47060344 19892891
    (by decide) (by decide) down5Chunk140 down5Chunk141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 14) 1 27827910 39125325 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 13) 2 47060344 19892891 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 47060344 19892891
    (by decide) (by decide) down5Chunk142 down5Chunk143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 13) 1 28319363 38633872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 12) 2 47060344 19892891 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 47060344 19892891
    (by decide) (by decide) down5Chunk144 down5Chunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 12) 1 28864699 38088536 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 11) 2 47060344 19892891 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 47060344 19892891
    (by decide) (by decide) down5Chunk146 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 11) 1 29059105 37894130 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 10) 2 47060344 19892891 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 47060344 19892891
    (by decide) (by decide) down5Chunk148 down5Chunk149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 10) 1 30132356 36820879 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 9) 2 47060344 19892891 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 47060344 19892891
    (by decide) (by decide) down5Chunk150 down5Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 9) 1 30368292 36584943 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 8) 2 47060344 19892891 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 47060344 19892891
    (by decide) (by decide) down5Chunk152 down5Chunk153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 8) 1 30862669 36090566 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 7) 2 47060344 19892891 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 47060344 19892891
    (by decide) (by decide) down5Chunk154 down5Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 7) 1 31121422 35831813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 6) 2 47060344 19892891 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 47060344 19892891
    (by decide) (by decide) down5Chunk156 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 6) 1 32845923 34107312 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 5) 2 47060344 19892891 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 47060344 19892891
    (by decide) (by decide) down5Chunk158 down5Chunk159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 5) 1 34891148 32062087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 4) 2 47060344 19892891 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 47060344 19892891
    (by decide) (by decide) down5Chunk160 down5Chunk161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 4) 1 35650583 31302652 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 3) 2 47060344 19892891 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 47060344 19892891 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 47060344 19892891
    (by decide) (by decide) down5Chunk162 down5Chunk163

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 2) 3 58075019 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 3 58075019 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 3 58075019 8878216
    (by decide) (by decide) down5Chunk139 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 15) 2 47882165 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 15) 1 28350212 38603023 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 14) 2 47882165 19071070 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 47882165 19071070
    (by decide) (by decide) down5Chunk166 down5Chunk167

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 14) 1 28649731 38303504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 13) 2 47882165 19071070 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 47882165 19071070
    (by decide) (by decide) down5Chunk168 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 13) 1 29141184 37812051 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 12) 2 47882165 19071070 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 47882165 19071070
    (by decide) (by decide) down5Chunk170 down5Chunk171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 12) 1 29686520 37266715 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 11) 2 47882165 19071070 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 47882165 19071070
    (by decide) (by decide) down5Chunk172 down5Chunk173

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 11) 1 29880926 37072309 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 10) 2 47882165 19071070 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 47882165 19071070
    (by decide) (by decide) down5Chunk174 down5Chunk175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 10) 1 30954177 35999058 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 9) 2 47882165 19071070 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 47882165 19071070
    (by decide) (by decide) down5Chunk176 down5Chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 9) 1 31190113 35763122 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 8) 2 47882165 19071070 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 47882165 19071070
    (by decide) (by decide) down5Chunk178 down5Chunk179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 8) 1 31684490 35268745 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 7) 2 47882165 19071070 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 47882165 19071070
    (by decide) (by decide) down5Chunk180 down5Chunk181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 7) 1 31943243 35009992 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 6) 2 47882165 19071070 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 47882165 19071070
    (by decide) (by decide) down5Chunk182 down5Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 6) 1 33667744 33285491 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 5) 2 47882165 19071070 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 47882165 19071070
    (by decide) (by decide) down5Chunk184 down5Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 5) 1 35712969 31240266 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 4) 2 47882165 19071070 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 47882165 19071070
    (by decide) (by decide) down5Chunk186 down5Chunk187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 4) 1 36472404 30480831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 3) 2 47882165 19071070 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 47882165 19071070
    (by decide) (by decide) down5Chunk188 down5Chunk189

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 3) 1 36867490 30085745 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 2) 2 47882165 19071070 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 47882165 19071070 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 47882165 19071070
    (by decide) (by decide) down5Chunk190 down5Chunk191

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 1) 3 58075019 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 3 58075019 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 3 58075019 8878216
    (by decide) (by decide) down5Chunk165 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 4 66953235 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 4 66953235 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 4 66953235 0
    (by decide) (by decide) down5Chunk86 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247478876 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247478876 99542607 4 5 41495506 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 4 11409761 41495506
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293,14538723] : List ℕ).toFinset upCost.toFinset 5 14538723 32589372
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := SparseExchangePoints.answer
