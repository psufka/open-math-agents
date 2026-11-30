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
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+107960015 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 58554859 then (if q < 56294599 then (if q < 55176921 then (if q < 54276176 then (if q < 54097144 then (if q < 54078443 then (q == 53834901) else (q == 54078443)) else (if q < 54164533 then (q == 54097144) else (q == 54164533))) else (if q < 54711127 then (if q < 54392994 then (q == 54276176) else (q == 54392994)) else (if q < 54827945 then (q == 54711127) else (if q < 54846682 then (q == 54827945) else (q == 54846682))))) else (if q < 55575480 then (if q < 55347019 then (if q < 55279309 then (q == 55176921) else (q == 55279309)) else (if q < 55458662 then (q == 55347019) else (q == 55458662))) else (if q < 55859070 then (if q < 55612450 then (q == 55575480) else (q == 55612450)) else (if q < 56064135 then (q == 55859070) else (if q < 56291697 then (q == 56064135) else (q == 56291697)))))) else (if q < 57372373 then (if q < 56622228 then (if q < 56359985 then (if q < 56359407 then (q == 56294599) else (q == 56359407)) else (if q < 56461795 then (q == 56359985) else (q == 56461795))) else (if q < 56794936 then (if q < 56624838 then (q == 56622228) else (q == 56624838)) else (if q < 57042134 then (q == 56794936) else (if q < 57306987 then (q == 57042134) else (q == 57306987))))) else (if q < 57826061 then (if q < 57542471 then (if q < 57474183 then (q == 57372373) else (q == 57474183)) else (if q < 57804714 then (q == 57542471) else (if q < 57807324 then (q == 57804714) else (q == 57807324)))) else (if q < 58054522 then (if q < 57942879 then (q == 57826061) else (q == 57942879)) else (if q < 58258688 then (q == 58054522) else (if q < 58375506 then (q == 58258688) else (q == 58375506))))))) else (if q < 62370175 then (if q < 60342497 then (if q < 59441174 then (if q < 59273978 then (if q < 58641294 then (q == 58554859) else (q == 58641294)) else (if q < 59390796 then (q == 59273978) else (q == 59390796))) else (if q < 59909870 then (if q < 59557992 then (q == 59441174) else (q == 59557992)) else (if q < 60021513 then (q == 59909870) else (if q < 60138331 then (q == 60021513) else (q == 60138331))))) else (if q < 61357787 then (if q < 61024646 then (if q < 60922258 then (q == 60342497) else (q == 60922258)) else (if q < 61354885 then (q == 61024646) else (q == 61354885))) else (if q < 62037034 then (if q < 61524983 then (q == 61357787) else (q == 61524983)) else (if q < 62105322 then (q == 62037034) else (if q < 62367565 then (q == 62105322) else (q == 62367565)))))) else (if q < 67100222 then (if q < 64120843 then (if q < 63117710 then (if q < 62537371 then (q == 62370175) else (q == 62537371)) else (if q < 64004025 then (q == 63117710) else (q == 64004025))) else (if q < 65744604 then (if q < 64562118 then (q == 64120843) else (q == 64562118)) else (if q < 66087834 then (q == 65744604) else (if q < 66645927 then (q == 66087834) else (q == 66645927))))) else (if q < 70307455 then (if q < 67828413 then (if q < 67658315 then (q == 67100222) else (q == 67658315)) else (if q < 68840801 then (q == 67828413) else (if q < 69625306 then (q == 68840801) else (q == 69625306)))) else (if q < 72391264 then (if q < 70807792 then (q == 70307455) else (q == 70807792)) else (if q < 73403652 then (q == 72391264) else (if q < 75370643 then (q == 73403652) else (q == 75370643))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 239061468 53664702 hit5) (upCost.drop 0) 5 54295313 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 3) 5 75370643 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 4) 4 64355968 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 4) 3 52946207 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 3) 4 64355968 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 4 64355968 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 4 64355968 11014675
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 2) 5 75370643 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 5 75370643 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 5 75370643 0
    (by decide) (by decide) down5Chunk0 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 4) 4 65177789 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 5) 3 53768028 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 5) 2 41598832 33771811 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 4) 3 53768028 21602615 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 53768028 21602615 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 53768028 21602615
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 3) 4 65177789 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 4 65177789 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 4 65177789 10192854
    (by decide) (by decide) down5Chunk5 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 5) 3 54163114 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 5) 2 41993918 33376725 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 4) 3 54163114 21207529 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 54163114 21207529 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 54163114 21207529
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 4) 2 42753353 32617290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 3) 3 54163114 21207529 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 54163114 21207529 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 54163114 21207529
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 2) 4 65177789 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 4 65177789 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 4 65177789 10192854
    (by decide) (by decide) down5Chunk9 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 1) 5 75370643 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 5 75370643 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 5 75370643 0
    (by decide) (by decide) down5Chunk4 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 4) 4 66492427 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 3 55082666 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 5) 2 42913470 32457173 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 4) 3 55082666 20287977 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 55082666 20287977 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 55082666 20287977
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 3) 4 66492427 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 4 66492427 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 4 66492427 8878216
    (by decide) (by decide) down5Chunk17 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 5) 3 55477752 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 5) 2 43308556 32062087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 4) 3 55477752 19892891 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 55477752 19892891 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 55477752 19892891
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 6) 2 44067991 31302652 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 6) 1 29853570 45517073 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 5) 2 44067991 31302652 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 44067991 31302652 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 44067991 31302652
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 5) 1 31898795 43471848 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 4) 2 44067991 31302652 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 44067991 31302652 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 44067991 31302652
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 3) 3 55477752 19892891 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 55477752 19892891 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 55477752 19892891
    (by decide) (by decide) down5Chunk24 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 2) 4 66492427 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 4 66492427 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 4 66492427 8878216
    (by decide) (by decide) down5Chunk21 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 6) 3 56299573 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 6) 2 42085152 33285491 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 5) 3 56299573 19071070 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 56299573 19071070 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 56299573 19071070
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 6) 2 44130377 31240266 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 6) 1 29915956 45454687 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 5) 2 44130377 31240266 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 44130377 31240266 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 44130377 31240266
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 4) 3 56299573 19071070 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 56299573 19071070 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 56299573 19071070
    (by decide) (by decide) down5Chunk34 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 12) 2 44889812 30480831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 1 26694167 48676476 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 44889812 30480831 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 44889812 30480831 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 44889812 30480831
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 11) 1 26888573 48482070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 10) 2 44889812 30480831 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 44889812 30480831 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 44889812 30480831
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 10) 1 27961824 47408819 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 2 44889812 30480831 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 44889812 30480831 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 44889812 30480831
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 9) 1 28197760 47172883 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 44889812 30480831 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 44889812 30480831 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 44889812 30480831
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 8) 1 28692137 46678506 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 2 44889812 30480831 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 44889812 30480831 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 44889812 30480831
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 1 28950890 46419753 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 6) 2 44889812 30480831 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 44889812 30480831 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 44889812 30480831
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 6) 1 30675391 44695252 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 5) 2 44889812 30480831 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 44889812 30480831 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 44889812 30480831
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 5) 1 32720616 42650027 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 4) 2 44889812 30480831 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 44889812 30480831 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 44889812 30480831
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 3) 3 56299573 19071070 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 56299573 19071070 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 56299573 19071070
    (by decide) (by decide) down5Chunk38 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 15) 2 45284898 30085745 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 15) 1 25752945 49617698 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 14) 2 45284898 30085745 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 45284898 30085745
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 14) 1 26052464 49318179 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 13) 2 45284898 30085745 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 45284898 30085745
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 13) 1 26543917 48826726 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 12) 2 45284898 30085745 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 45284898 30085745
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 12) 1 27089253 48281390 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 11) 2 45284898 30085745 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 45284898 30085745
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 11) 1 27283659 48086984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 10) 2 45284898 30085745 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 45284898 30085745
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 10) 1 28356910 47013733 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 9) 2 45284898 30085745 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 45284898 30085745
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 9) 1 28592846 46777797 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 8) 2 45284898 30085745 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 45284898 30085745
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 8) 1 29087223 46283420 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 7) 2 45284898 30085745 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 45284898 30085745
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 7) 1 29345976 46024667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 6) 2 45284898 30085745 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 45284898 30085745
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 6) 1 31070477 44300166 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 5) 2 45284898 30085745 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 45284898 30085745
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 5) 1 33115702 42254941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 4) 2 45284898 30085745 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 45284898 30085745
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 4) 1 33875137 41495506 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 3) 2 45284898 30085745 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 45284898 30085745 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 45284898 30085745
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 2) 3 56299573 19071070 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 3 56299573 19071070 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 3 56299573 19071070
    (by decide) (by decide) down5Chunk56 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 1) 4 66492427 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 4 66492427 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 4 66492427 8878216
    (by decide) (by decide) down5Chunk31 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 5 75370643 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 5 75370643 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 5 75370643 0
    (by decide) (by decide) down5Chunk16 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 107960015 5 5 53664702 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675,11409761,12169196] : List ℕ).toFinset downCost.toFinset 5 12169196 53664702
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H4 := SparseExchangePoints.answer
