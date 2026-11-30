import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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



private def downCost : List ℕ := [11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 244996695+102024788 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 53455569 then (if q < 50689611 then (if q < 49923843 then (if q < 49411792 then (if q < 49241694 then (if q < 48911455 then (q == 48892718) else (q == 48911455)) else (if q < 49344082 then (q == 49241694) else (q == 49344082))) else (if q < 49640253 then (if q < 49523435 then (q == 49411792) else (q == 49523435)) else (if q < 49677223 then (q == 49640253) else (q == 49677223)))) else (if q < 50424180 then (if q < 50356470 then (if q < 50128908 then (q == 49923843) else (q == 50128908)) else (if q < 50359372 then (q == 50356470) else (q == 50359372))) else (if q < 50526568 then (if q < 50424758 then (q == 50424180) else (q == 50424758)) else (if q < 50687001 then (q == 50526568) else (q == 50687001))))) else (if q < 51872097 then (if q < 51437146 then (if q < 51106907 then (if q < 50859709 then (q == 50689611) else (q == 50859709)) else (if q < 51371760 then (q == 51106907) else (q == 51371760))) else (if q < 51607244 then (if q < 51538956 then (q == 51437146) else (q == 51538956)) else (if q < 51869487 then (q == 51607244) else (q == 51869487)))) else (if q < 52323461 then (if q < 52007652 then (if q < 51890834 then (q == 51872097) else (q == 51890834)) else (if q < 52119295 then (q == 52007652) else (q == 52119295))) else (if q < 52619632 then (if q < 52440279 then (q == 52323461) else (q == 52440279)) else (if q < 52706067 then (q == 52619632) else (if q < 53338751 then (q == 52706067) else (q == 53338751))))))) else (if q < 57182483 then (if q < 55089419 then (if q < 54086286 then (if q < 53622765 then (if q < 53505947 then (q == 53455569) else (q == 53505947)) else (if q < 53974643 then (q == 53622765) else (q == 53974643))) else (if q < 54407270 then (if q < 54203104 then (q == 54086286) else (q == 54203104)) else (if q < 54987031 then (q == 54407270) else (q == 54987031)))) else (if q < 56101807 then (if q < 55422560 then (if q < 55419658 then (q == 55089419) else (q == 55419658)) else (if q < 55589756 then (q == 55422560) else (q == 55589756))) else (if q < 56432338 then (if q < 56170095 then (q == 56101807) else (q == 56170095)) else (if q < 56434948 then (q == 56432338) else (if q < 56602144 then (q == 56434948) else (q == 56602144)))))) else (if q < 61723088 then (if q < 59809377 then (if q < 58185616 then (if q < 58068798 then (q == 57182483) else (q == 58068798)) else (if q < 58626891 then (q == 58185616) else (q == 58626891))) else (if q < 60710700 then (if q < 60152607 then (q == 59809377) else (q == 60152607)) else (if q < 61164995 then (q == 60710700) else (q == 61164995)))) else (if q < 64372228 then (if q < 62905574 then (if q < 61893186 then (q == 61723088) else (q == 61893186)) else (if q < 63690079 then (q == 62905574) else (q == 63690079))) else (if q < 66456037 then (if q < 64872565 then (q == 64372228) else (q == 64872565)) else (if q < 67468425 then (q == 66456037) else (if q < 69435416 then (q == 67468425) else (q == 69435416))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 244996695 48808053 hit5) (upCost.drop 0) 5 53216735 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 3) 4 69435416 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 5) 3 57266220 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 5) 2 41327298 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 4) 3 57266220 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 3 57266220 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 3 57266220 12169196
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 4) 2 43051799 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 3) 3 57266220 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 3 57266220 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 3 57266220 12169196
    (by decide) (by decide) down5Chunk3 down5Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 2) 4 69435416 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 4 69435416 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 4 69435416 0
    (by decide) (by decide) down5Chunk0 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 6) 3 58025655 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 6) 2 41827980 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 5) 3 58025655 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 3 58025655 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 3 58025655 11409761
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 5) 2 42086733 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 4) 3 58025655 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 3 58025655 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 3 58025655 11409761
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 4) 2 43811234 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 3) 3 58025655 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 3 58025655 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 3 58025655 11409761
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 13) 2 45856459 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 13) 1 26324506 43110910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 12) 2 45856459 23578957 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 45856459 23578957 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 45856459 23578957
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 12) 1 26624025 42811391 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 11) 2 45856459 23578957 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 45856459 23578957 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 45856459 23578957
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 11) 1 27115478 42319938 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 10) 2 45856459 23578957 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 45856459 23578957 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 45856459 23578957
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 10) 1 27660814 41774602 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 9) 2 45856459 23578957 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 45856459 23578957 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 45856459 23578957
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 9) 1 27855220 41580196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 8) 2 45856459 23578957 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 45856459 23578957 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 45856459 23578957
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 8) 1 28928471 40506945 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 7) 2 45856459 23578957 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 45856459 23578957 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 45856459 23578957
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 7) 1 29164407 40271009 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 6) 2 45856459 23578957 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 45856459 23578957 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 45856459 23578957
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 6) 1 29658784 39776632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 5) 2 45856459 23578957 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 45856459 23578957 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 45856459 23578957
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 5) 1 29917537 39517879 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 4) 2 45856459 23578957 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 45856459 23578957 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 45856459 23578957
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 4) 1 31642038 37793378 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 3) 2 45856459 23578957 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 45856459 23578957 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 45856459 23578957
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 2) 3 58025655 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 3 58025655 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 3 58025655 11409761
    (by decide) (by decide) down5Chunk13 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 1) 4 69435416 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 4 69435416 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 4 69435416 0
    (by decide) (by decide) down5Chunk6 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 6) 3 58420741 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 6) 2 42223066 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 5) 3 58420741 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 3 58420741 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 3 58420741 11014675
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 5) 2 42481819 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 4) 3 58420741 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 3 58420741 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 3 58420741 11014675
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 4) 2 44206320 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 3) 3 58420741 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 3 58420741 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 3 58420741 11014675
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 13) 2 46251545 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 13) 1 26719592 42715824 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 12) 2 46251545 23183871 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 46251545 23183871 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 46251545 23183871
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 12) 1 27019111 42416305 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 11) 2 46251545 23183871 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 46251545 23183871 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 46251545 23183871
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 11) 1 27510564 41924852 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 10) 2 46251545 23183871 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 46251545 23183871 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 46251545 23183871
    (by decide) (by decide) down5Chunk48 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 10) 1 28055900 41379516 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 9) 2 46251545 23183871 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 46251545 23183871 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 46251545 23183871
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 9) 1 28250306 41185110 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 8) 2 46251545 23183871 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 46251545 23183871 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 46251545 23183871
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 8) 1 29323557 40111859 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 7) 2 46251545 23183871 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 46251545 23183871 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 46251545 23183871
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 7) 1 29559493 39875923 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 6) 2 46251545 23183871 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 46251545 23183871 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 46251545 23183871
    (by decide) (by decide) down5Chunk56 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 6) 1 30053870 39381546 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 5) 2 46251545 23183871 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 46251545 23183871 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 46251545 23183871
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 5) 1 30312623 39122793 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 4) 2 46251545 23183871 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 46251545 23183871 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 46251545 23183871
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 4) 1 32037124 37398292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 3) 2 46251545 23183871 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 46251545 23183871 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 46251545 23183871
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 2) 3 58420741 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 3 58420741 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 3 58420741 11014675
    (by decide) (by decide) down5Chunk43 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 13) 2 47010980 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 13) 1 27479027 41956389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 12) 2 47010980 22424436 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 47010980 22424436 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 47010980 22424436
    (by decide) (by decide) down5Chunk66 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 12) 1 27778546 41656870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 11) 2 47010980 22424436 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 47010980 22424436 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 47010980 22424436
    (by decide) (by decide) down5Chunk68 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 11) 1 28269999 41165417 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 10) 2 47010980 22424436 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 47010980 22424436 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 47010980 22424436
    (by decide) (by decide) down5Chunk70 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 1 28815335 40620081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 9) 2 47010980 22424436 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 47010980 22424436 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 47010980 22424436
    (by decide) (by decide) down5Chunk72 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 1 29009741 40425675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 8) 2 47010980 22424436 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 47010980 22424436 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 47010980 22424436
    (by decide) (by decide) down5Chunk74 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 8) 1 30082992 39352424 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 7) 2 47010980 22424436 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 47010980 22424436 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 47010980 22424436
    (by decide) (by decide) down5Chunk76 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 7) 1 30318928 39116488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 6) 2 47010980 22424436 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 47010980 22424436 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 47010980 22424436
    (by decide) (by decide) down5Chunk78 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 6) 1 30813305 38622111 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 5) 2 47010980 22424436 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 47010980 22424436 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 47010980 22424436
    (by decide) (by decide) down5Chunk80 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 5) 1 31072058 38363358 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 4) 2 47010980 22424436 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 47010980 22424436 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 47010980 22424436
    (by decide) (by decide) down5Chunk82 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 4) 1 32796559 36638857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 3) 2 47010980 22424436 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 47010980 22424436 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 47010980 22424436
    (by decide) (by decide) down5Chunk84 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 3) 1 34841784 34593632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 2) 2 47010980 22424436 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 47010980 22424436 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 47010980 22424436
    (by decide) (by decide) down5Chunk86 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 1) 3 58420741 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 3 58420741 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 3 58420741 11014675
    (by decide) (by decide) down5Chunk65 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 4 69435416 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 1) 4 69435416 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 1) 4 69435416 0
    (by decide) (by decide) down5Chunk36 down5Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244996695 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244996695 102024788 4 5 48808053 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([11014675,11409761,12169196,14214421] : List ℕ).toFinset downCost.toFinset 4 14214421 48808053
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H4 := SparseExchangePoints.answer
