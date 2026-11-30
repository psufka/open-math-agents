import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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



private def downCost : List ℕ := [10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 243357760+103663723 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 51562778 then (if q < 47784432 then (if q < 46074581 then (if q < 45259348 then (if q < 44975758 then (if q < 44805952 then (q == 44805053) else (if q < 44808562 then (q == 44805952) else (q == 44808562))) else (if q < 45070805 then (if q < 45062193 then (q == 44975758) else (q == 45062193)) else (if q < 45238001 then (q == 45070805) else (q == 45238001)))) else (if q < 45817441 then (if q < 45589879 then (q == 45259348) else (if q < 45694877 then (q == 45589879) else (q == 45694877))) else (if q < 45987539 then (if q < 45818340 then (q == 45817441) else (q == 45818340)) else (if q < 46022506 then (q == 45987539) else (q == 46022506))))) else (if q < 47000505 then (if q < 46442412 then (if q < 46252970 then (q == 46074581) else (if q < 46271811 then (q == 46252970) else (q == 46271811))) else (if q < 46707265 then (if q < 46704655 then (q == 46442412) else (q == 46704655)) else (if q < 46999927 then (q == 46707265) else (q == 46999927)))) else (if q < 47343157 then (if q < 47204992 then (if q < 47037796 then (q == 47000505) else (q == 47037796)) else (if q < 47265358 then (q == 47204992) else (q == 47265358))) else (if q < 47454800 then (if q < 47435456 then (q == 47343157) else (q == 47435456)) else (if q < 47676629 then (q == 47454800) else (q == 47676629)))))) else (if q < 49538609 then (if q < 48599665 then (if q < 48012893 then (if q < 47785331 then (q == 47784432) else (if q < 47901250 then (q == 47785331) else (q == 47901250))) else (if q < 48182991 then (if q < 48041572 then (q == 48012893) else (q == 48041572)) else (if q < 48447844 then (q == 48182991) else (q == 48447844)))) else (if q < 49083736 then (if q < 48791074 then (if q < 48788464 then (q == 48599665) else (q == 48788464)) else (if q < 48966918 then (q == 48791074) else (q == 48966918))) else (if q < 49232349 then (if q < 49195379 then (q == 49083736) else (q == 49195379)) else (if q < 49349167 then (q == 49232349) else (q == 49349167))))) else (if q < 50531653 then (if q < 49868241 then (if q < 49782151 then (q == 49538609) else (if q < 49800852 then (q == 49782151) else (q == 49800852))) else (if q < 50096702 then (if q < 49979884 then (q == 49868241) else (q == 49979884)) else (if q < 50414835 then (q == 50096702) else (q == 50414835)))) else (if q < 51050727 then (if q < 50880629 then (if q < 50550390 then (q == 50531653) else (q == 50550390)) else (if q < 50983017 then (q == 50880629) else (q == 50983017))) else (if q < 51279188 then (if q < 51162370 then (q == 51050727) else (q == 51162370)) else (if q < 51316158 then (q == 51279188) else (q == 51316158))))))) else (if q < 55725221 then (if q < 53246179 then (if q < 52325936 then (if q < 51998307 then (if q < 51767843 then (q == 51562778) else (if q < 51995405 then (q == 51767843) else (q == 51995405))) else (if q < 52063693 then (if q < 52063115 then (q == 51998307) else (q == 52063115)) else (if q < 52165503 then (q == 52063693) else (q == 52165503)))) else (if q < 52745842 then (if q < 52328546 then (q == 52325936) else (if q < 52498644 then (q == 52328546) else (q == 52498644))) else (if q < 53076081 then (if q < 53010695 then (q == 52745842) else (q == 53010695)) else (if q < 53177891 then (q == 53076081) else (q == 53177891))))) else (if q < 54079214 then (if q < 53529769 then (if q < 53508422 then (q == 53246179) else (if q < 53511032 then (q == 53508422) else (q == 53511032))) else (if q < 53758230 then (if q < 53646587 then (q == 53529769) else (q == 53646587)) else (if q < 53962396 then (q == 53758230) else (q == 53962396)))) else (if q < 55094504 then (if q < 54345002 then (if q < 54258567 then (q == 54079214) else (q == 54258567)) else (if q < 54977686 then (q == 54345002) else (q == 54977686))) else (if q < 55261700 then (if q < 55144882 then (q == 55094504) else (q == 55144882)) else (if q < 55613578 then (q == 55261700) else (q == 55613578)))))) else (if q < 59824551 then (if q < 57228691 then (if q < 56625966 then (if q < 55842039 then (q == 55725221) else (if q < 56046205 then (q == 55842039) else (q == 56046205))) else (if q < 57058593 then (if q < 56728354 then (q == 56625966) else (q == 56728354)) else (if q < 57061495 then (q == 57058593) else (q == 57061495)))) else (if q < 58073883 then (if q < 57809030 then (if q < 57740742 then (q == 57228691) else (q == 57740742)) else (if q < 58071273 then (q == 57809030) else (q == 58071273))) else (if q < 58821418 then (if q < 58241079 then (q == 58073883) else (q == 58241079)) else (if q < 59707733 then (q == 58821418) else (q == 59707733))))) else (if q < 63532121 then (if q < 61791542 then (if q < 60265826 then (q == 59824551) else (if q < 61448312 then (q == 60265826) else (q == 61448312))) else (if q < 62803930 then (if q < 62349635 then (q == 61791542) else (q == 62349635)) else (if q < 63362023 then (q == 62803930) else (q == 63362023)))) else (if q < 66511500 then (if q < 65329014 then (if q < 64544509 then (q == 63532121) else (q == 64544509)) else (if q < 66011163 then (q == 65329014) else (q == 66011163))) else (if q < 69107360 then (if q < 68094972 then (q == 66511500) else (q == 68094972)) else (if q < 71074351 then (q == 69107360) else (q == 71074351))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 243357760 44786486 hit5) (upCost.drop 0) 5 58877237 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 5) 4 71074351 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 5) 3 56859930 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 4) 4 71074351 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 4 71074351 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 4 71074351 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 7) 3 58905155 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 7) 2 42707480 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 6) 3 58905155 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 58905155 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 58905155 12169196
    (by decide) (by decide) down5Chunk3 down5Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 6) 2 42966233 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 5) 3 58905155 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 58905155 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 58905155 12169196
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 8) 2 44690734 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 8) 1 27998682 43075669 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 7) 2 44690734 26383617 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 44690734 26383617 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 44690734 26383617
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 7) 1 28493059 42581292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 6) 2 44690734 26383617 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 44690734 26383617 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 44690734 26383617
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 6) 1 28751812 42322539 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 5) 2 44690734 26383617 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 44690734 26383617 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 44690734 26383617
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 4) 3 58905155 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 58905155 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 58905155 12169196
    (by decide) (by decide) down5Chunk7 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 3) 4 71074351 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 4 71074351 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 4 71074351 0
    (by decide) (by decide) down5Chunk2 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 3 59664590 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 8) 2 42972538 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 7) 3 59664590 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 3 59664590 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 3 59664590 11409761
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 7) 2 43466915 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 6) 3 59664590 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 59664590 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 59664590 11409761
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 6) 2 43725668 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 5) 3 59664590 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 59664590 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 59664590 11409761
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 14) 2 45450169 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 14) 1 25918216 45156135 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 13) 2 45450169 25624182 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 45450169 25624182 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 45450169 25624182
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 13) 1 26217735 44856616 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 12) 2 45450169 25624182 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 45450169 25624182 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 45450169 25624182
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 12) 1 26709188 44365163 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 11) 2 45450169 25624182 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 45450169 25624182 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 45450169 25624182
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 11) 1 27254524 43819827 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 10) 2 45450169 25624182 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 45450169 25624182 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 45450169 25624182
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 10) 1 27448930 43625421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 9) 2 45450169 25624182 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 45450169 25624182 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 45450169 25624182
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 9) 1 28522181 42552170 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 8) 2 45450169 25624182 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 45450169 25624182 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 45450169 25624182
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 8) 1 28758117 42316234 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 7) 2 45450169 25624182 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 45450169 25624182 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 45450169 25624182
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 7) 1 29252494 41821857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 6) 2 45450169 25624182 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 45450169 25624182 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 45450169 25624182
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 6) 1 29511247 41563104 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 5) 2 45450169 25624182 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 45450169 25624182 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 45450169 25624182
    (by decide) (by decide) down5Chunk40 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 4) 3 59664590 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 59664590 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 59664590 11409761
    (by decide) (by decide) down5Chunk23 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 14) 2 47495394 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 14) 1 27963441 43110910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 13) 2 47495394 23578957 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 47495394 23578957 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 47495394 23578957
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 13) 1 28262960 42811391 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 12) 2 47495394 23578957 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 47495394 23578957 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 47495394 23578957
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 12) 1 28754413 42319938 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 11) 2 47495394 23578957 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 47495394 23578957 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 47495394 23578957
    (by decide) (by decide) down5Chunk48 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 11) 1 29299749 41774602 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 10) 2 47495394 23578957 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 47495394 23578957 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 47495394 23578957
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 10) 1 29494155 41580196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 9) 2 47495394 23578957 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 47495394 23578957 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 47495394 23578957
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 9) 1 30567406 40506945 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 8) 2 47495394 23578957 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 47495394 23578957 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 47495394 23578957
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 8) 1 30803342 40271009 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 7) 2 47495394 23578957 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 47495394 23578957 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 47495394 23578957
    (by decide) (by decide) down5Chunk56 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 7) 1 31297719 39776632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 6) 2 47495394 23578957 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 47495394 23578957 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 47495394 23578957
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 6) 1 31556472 39517879 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 5) 2 47495394 23578957 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 47495394 23578957 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 47495394 23578957
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 5) 1 33280973 37793378 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 4) 2 47495394 23578957 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 47495394 23578957 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 47495394 23578957
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 3) 3 59664590 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 3 59664590 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 3 59664590 11409761
    (by decide) (by decide) down5Chunk43 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 2) 4 71074351 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 4 71074351 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 4 71074351 0
    (by decide) (by decide) down5Chunk16 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 9) 3 60059676 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 9) 2 43131688 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 8) 3 60059676 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 3 60059676 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 3 60059676 11014675
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 8) 2 43367624 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 7) 3 60059676 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 3 60059676 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 3 60059676 11014675
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 7) 2 43862001 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 6) 3 60059676 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 60059676 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 60059676 11014675
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 6) 2 44120754 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 5) 3 60059676 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 60059676 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 60059676 11014675
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 14) 2 45845255 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 14) 1 26313302 44761049 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 13) 2 45845255 25229096 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 45845255 25229096 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 45845255 25229096
    (by decide) (by decide) down5Chunk76 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 13) 1 26612821 44461530 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 12) 2 45845255 25229096 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 45845255 25229096 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 45845255 25229096
    (by decide) (by decide) down5Chunk78 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 12) 1 27104274 43970077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 11) 2 45845255 25229096 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 45845255 25229096 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 45845255 25229096
    (by decide) (by decide) down5Chunk80 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 11) 1 27649610 43424741 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 10) 2 45845255 25229096 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 45845255 25229096 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 45845255 25229096
    (by decide) (by decide) down5Chunk82 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 10) 1 27844016 43230335 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 9) 2 45845255 25229096 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 45845255 25229096 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 45845255 25229096
    (by decide) (by decide) down5Chunk84 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 9) 1 28917267 42157084 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 8) 2 45845255 25229096 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 45845255 25229096 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 45845255 25229096
    (by decide) (by decide) down5Chunk86 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 8) 1 29153203 41921148 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 7) 2 45845255 25229096 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 45845255 25229096 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 45845255 25229096
    (by decide) (by decide) down5Chunk88 down5Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 7) 1 29647580 41426771 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 6) 2 45845255 25229096 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 45845255 25229096 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 45845255 25229096
    (by decide) (by decide) down5Chunk90 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 6) 1 29906333 41168018 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 5) 2 45845255 25229096 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 45845255 25229096 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 45845255 25229096
    (by decide) (by decide) down5Chunk92 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 4) 3 60059676 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 60059676 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 60059676 11014675
    (by decide) (by decide) down5Chunk75 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 14) 2 47890480 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 14) 1 28358527 42715824 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 13) 2 47890480 23183871 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 47890480 23183871 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 47890480 23183871
    (by decide) (by decide) down5Chunk96 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 13) 1 28658046 42416305 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 12) 2 47890480 23183871 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 47890480 23183871 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 47890480 23183871
    (by decide) (by decide) down5Chunk98 down5Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 12) 1 29149499 41924852 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 11) 2 47890480 23183871 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 47890480 23183871 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 47890480 23183871
    (by decide) (by decide) down5Chunk100 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 11) 1 29694835 41379516 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 10) 2 47890480 23183871 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 47890480 23183871 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 47890480 23183871
    (by decide) (by decide) down5Chunk102 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 10) 1 29889241 41185110 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 9) 2 47890480 23183871 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 47890480 23183871 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 47890480 23183871
    (by decide) (by decide) down5Chunk104 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 9) 1 30962492 40111859 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 8) 2 47890480 23183871 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 47890480 23183871 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 47890480 23183871
    (by decide) (by decide) down5Chunk106 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 8) 1 31198428 39875923 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 7) 2 47890480 23183871 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 47890480 23183871 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 47890480 23183871
    (by decide) (by decide) down5Chunk108 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 7) 1 31692805 39381546 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 6) 2 47890480 23183871 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 47890480 23183871 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 47890480 23183871
    (by decide) (by decide) down5Chunk110 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 6) 1 31951558 39122793 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 5) 2 47890480 23183871 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 47890480 23183871 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 47890480 23183871
    (by decide) (by decide) down5Chunk112 down5Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 5) 1 33676059 37398292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 4) 2 47890480 23183871 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 47890480 23183871 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 47890480 23183871
    (by decide) (by decide) down5Chunk114 down5Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 3) 3 60059676 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 3 60059676 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 3 60059676 11014675
    (by decide) (by decide) down5Chunk95 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 14) 2 48649915 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 14) 1 29117962 41956389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 13) 2 48649915 22424436 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 48649915 22424436 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 48649915 22424436
    (by decide) (by decide) down5Chunk118 down5Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 13) 1 29417481 41656870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 12) 2 48649915 22424436 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 48649915 22424436 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 48649915 22424436
    (by decide) (by decide) down5Chunk120 down5Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 12) 1 29908934 41165417 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 11) 2 48649915 22424436 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 48649915 22424436 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 48649915 22424436
    (by decide) (by decide) down5Chunk122 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 11) 1 30454270 40620081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 10) 2 48649915 22424436 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 48649915 22424436 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 48649915 22424436
    (by decide) (by decide) down5Chunk124 down5Chunk125

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 10) 1 30648676 40425675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 9) 2 48649915 22424436 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 48649915 22424436 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 48649915 22424436
    (by decide) (by decide) down5Chunk126 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 9) 1 31721927 39352424 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 8) 2 48649915 22424436 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 48649915 22424436 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 48649915 22424436
    (by decide) (by decide) down5Chunk128 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 8) 1 31957863 39116488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 7) 2 48649915 22424436 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 48649915 22424436 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 48649915 22424436
    (by decide) (by decide) down5Chunk130 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 7) 1 32452240 38622111 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 6) 2 48649915 22424436 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 48649915 22424436 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 48649915 22424436
    (by decide) (by decide) down5Chunk132 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 6) 1 32710993 38363358 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 5) 2 48649915 22424436 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 48649915 22424436 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 48649915 22424436
    (by decide) (by decide) down5Chunk134 down5Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 5) 1 34435494 36638857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 4) 2 48649915 22424436 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 48649915 22424436 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 48649915 22424436
    (by decide) (by decide) down5Chunk136 down5Chunk137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 4) 1 36480719 34593632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 3) 2 48649915 22424436 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 48649915 22424436 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 48649915 22424436
    (by decide) (by decide) down5Chunk138 down5Chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 2) 3 60059676 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 3 60059676 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 3 60059676 11014675
    (by decide) (by decide) down5Chunk117 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 1) 4 71074351 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 4 71074351 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 4 71074351 0
    (by decide) (by decide) down5Chunk66 down5Chunk141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 9) 3 60881497 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 9) 2 43953509 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 8) 3 60881497 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 3 60881497 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 3 60881497 10192854
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 8) 2 44189445 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 7) 3 60881497 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 3 60881497 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 3 60881497 10192854
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 8) 2 44683822 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 8) 1 27991770 43082581 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 7) 2 44683822 26390529 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 44683822 26390529 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 44683822 26390529
    (by decide) (by decide) down5Chunk148 down5Chunk149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 6) 3 60881497 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 60881497 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 60881497 10192854
    (by decide) (by decide) down5Chunk147 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 13) 2 44942575 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 13) 1 25710141 45364210 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 12) 2 44942575 26131776 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 44942575 26131776 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 44942575 26131776
    (by decide) (by decide) down5Chunk152 down5Chunk153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 12) 1 26201594 44872757 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 11) 2 44942575 26131776 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 44942575 26131776 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 44942575 26131776
    (by decide) (by decide) down5Chunk154 down5Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 11) 1 26746930 44327421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 10) 2 44942575 26131776 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 44942575 26131776 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 44942575 26131776
    (by decide) (by decide) down5Chunk156 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 10) 1 26941336 44133015 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 9) 2 44942575 26131776 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 44942575 26131776 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 44942575 26131776
    (by decide) (by decide) down5Chunk158 down5Chunk159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 9) 1 28014587 43059764 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 8) 2 44942575 26131776 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 44942575 26131776 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 44942575 26131776
    (by decide) (by decide) down5Chunk160 down5Chunk161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 8) 1 28250523 42823828 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 7) 2 44942575 26131776 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 44942575 26131776 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 44942575 26131776
    (by decide) (by decide) down5Chunk162 down5Chunk163

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 7) 1 28744900 42329451 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 6) 2 44942575 26131776 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 44942575 26131776 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 44942575 26131776
    (by decide) (by decide) down5Chunk164 down5Chunk165

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 5) 3 60881497 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 60881497 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 60881497 10192854
    (by decide) (by decide) down5Chunk151 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 14) 2 46667076 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 14) 1 27135123 43939228 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 13) 2 46667076 24407275 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 46667076 24407275 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 46667076 24407275
    (by decide) (by decide) down5Chunk168 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 13) 1 27434642 43639709 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 12) 2 46667076 24407275 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 46667076 24407275 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 46667076 24407275
    (by decide) (by decide) down5Chunk170 down5Chunk171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 12) 1 27926095 43148256 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 11) 2 46667076 24407275 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 46667076 24407275 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 46667076 24407275
    (by decide) (by decide) down5Chunk172 down5Chunk173

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 11) 1 28471431 42602920 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 10) 2 46667076 24407275 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 46667076 24407275 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 46667076 24407275
    (by decide) (by decide) down5Chunk174 down5Chunk175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 10) 1 28665837 42408514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 9) 2 46667076 24407275 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 46667076 24407275 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 46667076 24407275
    (by decide) (by decide) down5Chunk176 down5Chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 9) 1 29739088 41335263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 8) 2 46667076 24407275 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 46667076 24407275 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 46667076 24407275
    (by decide) (by decide) down5Chunk178 down5Chunk179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 8) 1 29975024 41099327 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 7) 2 46667076 24407275 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 46667076 24407275 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 46667076 24407275
    (by decide) (by decide) down5Chunk180 down5Chunk181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 7) 1 30469401 40604950 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 6) 2 46667076 24407275 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 46667076 24407275 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 46667076 24407275
    (by decide) (by decide) down5Chunk182 down5Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 6) 1 30728154 40346197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 5) 2 46667076 24407275 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 46667076 24407275 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 46667076 24407275
    (by decide) (by decide) down5Chunk184 down5Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 4) 3 60881497 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 60881497 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 60881497 10192854
    (by decide) (by decide) down5Chunk167 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 14) 2 48712301 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 14) 1 29180348 41894003 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 13) 2 48712301 22362050 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 48712301 22362050 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 48712301 22362050
    (by decide) (by decide) down5Chunk188 down5Chunk189

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 13) 1 29479867 41594484 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 12) 2 48712301 22362050 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 48712301 22362050 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 48712301 22362050
    (by decide) (by decide) down5Chunk190 down5Chunk191

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 12) 1 29971320 41103031 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 11) 2 48712301 22362050 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 48712301 22362050 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 48712301 22362050
    (by decide) (by decide) down5Chunk192 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 11) 1 30516656 40557695 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 10) 2 48712301 22362050 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 48712301 22362050 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 48712301 22362050
    (by decide) (by decide) down5Chunk194 down5Chunk195

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 10) 1 30711062 40363289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 9) 2 48712301 22362050 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 48712301 22362050 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 48712301 22362050
    (by decide) (by decide) down5Chunk196 down5Chunk197

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 9) 1 31784313 39290038 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 8) 2 48712301 22362050 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 48712301 22362050 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 48712301 22362050
    (by decide) (by decide) down5Chunk198 down5Chunk199

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 8) 1 32020249 39054102 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 7) 2 48712301 22362050 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 48712301 22362050 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 48712301 22362050
    (by decide) (by decide) down5Chunk200 down5Chunk201

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 7) 1 32514626 38559725 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 6) 2 48712301 22362050 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 48712301 22362050 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 48712301 22362050
    (by decide) (by decide) down5Chunk202 down5Chunk203

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 6) 1 32773379 38300972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 5) 2 48712301 22362050 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 48712301 22362050 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 48712301 22362050
    (by decide) (by decide) down5Chunk204 down5Chunk205

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 5) 1 34497880 36576471 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 4) 2 48712301 22362050 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 48712301 22362050 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 48712301 22362050
    (by decide) (by decide) down5Chunk206 down5Chunk207

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 3) 3 60881497 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 3 60881497 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 3 60881497 10192854
    (by decide) (by decide) down5Chunk187 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 14) 2 49471736 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 14) 1 29939783 41134568 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 13) 2 49471736 21602615 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49471736 21602615 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49471736 21602615
    (by decide) (by decide) down5Chunk210 down5Chunk211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 13) 1 30239302 40835049 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 12) 2 49471736 21602615 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 49471736 21602615 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 49471736 21602615
    (by decide) (by decide) down5Chunk212 down5Chunk213

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 12) 1 30730755 40343596 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 11) 2 49471736 21602615 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 49471736 21602615 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 49471736 21602615
    (by decide) (by decide) down5Chunk214 down5Chunk215

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 11) 1 31276091 39798260 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 10) 2 49471736 21602615 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 49471736 21602615 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 49471736 21602615
    (by decide) (by decide) down5Chunk216 down5Chunk217

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 10) 1 31470497 39603854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 9) 2 49471736 21602615 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 49471736 21602615 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 49471736 21602615
    (by decide) (by decide) down5Chunk218 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 9) 1 32543748 38530603 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 8) 2 49471736 21602615 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 49471736 21602615 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 49471736 21602615
    (by decide) (by decide) down5Chunk220 down5Chunk221

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 8) 1 32779684 38294667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 7) 2 49471736 21602615 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 49471736 21602615 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 49471736 21602615
    (by decide) (by decide) down5Chunk222 down5Chunk223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 7) 1 33274061 37800290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 6) 2 49471736 21602615 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 49471736 21602615 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 49471736 21602615
    (by decide) (by decide) down5Chunk224 down5Chunk225

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 6) 1 33532814 37541537 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 5) 2 49471736 21602615 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 49471736 21602615 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 49471736 21602615
    (by decide) (by decide) down5Chunk226 down5Chunk227

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 5) 1 35257315 35817036 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 4) 2 49471736 21602615 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 49471736 21602615 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 49471736 21602615
    (by decide) (by decide) down5Chunk228 down5Chunk229

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 4) 1 37302540 33771811 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 3) 2 49471736 21602615 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 49471736 21602615 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 49471736 21602615
    (by decide) (by decide) down5Chunk230 down5Chunk231

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 2) 3 60881497 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 3 60881497 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 3 60881497 10192854
    (by decide) (by decide) down5Chunk209 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 14) 2 49866822 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 14) 1 30334869 40739482 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 13) 2 49866822 21207529 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49866822 21207529
    (by decide) (by decide) down5Chunk234 down5Chunk235

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 13) 1 30634388 40439963 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 12) 2 49866822 21207529 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 49866822 21207529
    (by decide) (by decide) down5Chunk236 down5Chunk237

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 12) 1 31125841 39948510 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 11) 2 49866822 21207529 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 49866822 21207529
    (by decide) (by decide) down5Chunk238 down5Chunk239

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 11) 1 31671177 39403174 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 10) 2 49866822 21207529 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 49866822 21207529
    (by decide) (by decide) down5Chunk240 down5Chunk241

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 10) 1 31865583 39208768 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 9) 2 49866822 21207529 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 49866822 21207529
    (by decide) (by decide) down5Chunk242 down5Chunk243

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 9) 1 32938834 38135517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 8) 2 49866822 21207529 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 49866822 21207529
    (by decide) (by decide) down5Chunk244 down5Chunk245

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 8) 1 33174770 37899581 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk248 : scan (hit5) (downCost.drop 7) 2 49866822 21207529 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 49866822 21207529
    (by decide) (by decide) down5Chunk246 down5Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk249 : scan (hit5) (downCost.drop 7) 1 33669147 37405204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk250 : scan (hit5) (downCost.drop 6) 2 49866822 21207529 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 49866822 21207529
    (by decide) (by decide) down5Chunk248 down5Chunk249

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk251 : scan (hit5) (downCost.drop 6) 1 33927900 37146451 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk252 : scan (hit5) (downCost.drop 5) 2 49866822 21207529 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 49866822 21207529
    (by decide) (by decide) down5Chunk250 down5Chunk251

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk253 : scan (hit5) (downCost.drop 5) 1 35652401 35421950 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk254 : scan (hit5) (downCost.drop 4) 2 49866822 21207529 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 49866822 21207529
    (by decide) (by decide) down5Chunk252 down5Chunk253

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk255 : scan (hit5) (downCost.drop 4) 1 37697626 33376725 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk256 : scan (hit5) (downCost.drop 3) 2 49866822 21207529 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 49866822 21207529
    (by decide) (by decide) down5Chunk254 down5Chunk255

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk257 : scan (hit5) (downCost.drop 3) 1 38457061 32617290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk258 : scan (hit5) (downCost.drop 2) 2 49866822 21207529 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 49866822 21207529 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 49866822 21207529
    (by decide) (by decide) down5Chunk256 down5Chunk257

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk259 : scan (hit5) (downCost.drop 1) 3 60881497 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 3 60881497 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 3 60881497 10192854
    (by decide) (by decide) down5Chunk233 down5Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 4 71074351 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 4 71074351 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 4 71074351 0
    (by decide) (by decide) down5Chunk142 down5Chunk259

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 243357760 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 243357760 103663723 4 5 44786486 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([10192854,11014675,11409761,12169196] : List ℕ).toFinset downCost.toFinset 4 12169196 44786486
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := SparseExchangePoints.answer
