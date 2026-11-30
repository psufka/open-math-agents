import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 255000390+92021093 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 55743713 then (if q < 52434702 then (if q < 50684034 then (if q < 50122432 then (if q < 50101085 then (if q < 49933889 then (q == 49838842) else (q == 49933889)) else (if q < 50103695 then (q == 50101085) else (q == 50103695))) else (if q < 50350893 then (if q < 50239250 then (q == 50122432) else (q == 50239250)) else (if q < 50680525 then (q == 50350893) else (if q < 50681424 then (q == 50680525) else (q == 50681424))))) else (if q < 51687167 then (if q < 50937665 then (if q < 50851230 then (q == 50684034) else (q == 50851230)) else (if q < 51570349 then (q == 50937665) else (q == 51570349))) else (if q < 52128442 then (if q < 51863011 then (q == 51687167) else (q == 51863011)) else (if q < 52206241 then (q == 52128442) else (if q < 52317884 then (q == 52206241) else (q == 52317884)))))) else (if q < 54212251 then (if q < 53310928 then (if q < 52875977 then (if q < 52764334 then (q == 52434702) else (q == 52764334)) else (if q < 53218629 then (q == 52875977) else (q == 53218629))) else (if q < 53776722 then (if q < 53654158 then (q == 53310928) else (q == 53654158)) else (if q < 53946820 then (q == 53776722) else (if q < 54058463 then (q == 53946820) else (q == 54058463))))) else (if q < 54959208 then (if q < 54663936 then (if q < 54401693 then (q == 54212251) else (q == 54401693)) else (if q < 54666546 then (q == 54663936) else (q == 54666546))) else (if q < 55224639 then (if q < 54959786 then (q == 54959208) else (q == 54959786)) else (if q < 55394737 then (q == 55224639) else (if q < 55414081 then (q == 55394737) else (q == 55414081))))))) else (if q < 59954686 then (if q < 57873779 then (if q < 56425862 then (if q < 56142272 then (if q < 55972174 then (q == 55743713) else (q == 55972174)) else (if q < 56407125 then (q == 56142272) else (q == 56407125))) else (if q < 56926199 then (if q < 56858489 then (q == 56425862) else (q == 56858489)) else (if q < 57154660 then (q == 56926199) else (if q < 57191630 then (q == 57154660) else (q == 57191630))))) else (if q < 58509671 then (if q < 58040975 then (if q < 57939165 then (q == 57873779) else (q == 57939165)) else (if q < 58374116 then (q == 58040975) else (q == 58374116))) else (if q < 58942298 then (if q < 58621314 then (q == 58509671) else (q == 58621314)) else (if q < 59121651 then (q == 58942298) else (if q < 59522059 then (q == 59121651) else (q == 59522059)))))) else (if q < 62603826 then (if q < 60969976 then (if q < 60124784 then (if q < 59957588 then (q == 59954686) else (q == 59957588)) else (if q < 60705123 then (q == 60124784) else (q == 60705123))) else (if q < 61489050 then (if q < 61137172 then (q == 60969976) else (q == 61137172)) else (if q < 61717511 then (q == 61489050) else (if q < 61921677 then (q == 61717511) else (q == 61921677))))) else (if q < 65700023 then (if q < 63104163 then (if q < 62936967 then (q == 62603826) else (q == 62936967)) else (if q < 63684502 then (q == 63104163) else (if q < 64687635 then (q == 63684502) else (q == 64687635)))) else (if q < 68225107 then (if q < 67667014 then (q == 65700023) else (q == 67667014)) else (if q < 69407593 then (q == 68225107) else (if q < 73970444 then (q == 69407593) else (q == 73970444))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 255000390 49817715 hit4) (upCost.drop 0) 4 42203378 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 27) 3 73970444 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 27) 2 51581155 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 26) 3 73970444 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 27) 3 73970444 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 27) 3 73970444 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 26) 2 51603074 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 25) 3 73970444 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 26) 3 73970444 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 26) 3 73970444 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 25) 2 51615518 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 24) 3 73970444 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 25) 3 73970444 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 25) 3 73970444 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 24) 2 51659484 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 23) 3 73970444 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 24) 3 73970444 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 24) 3 73970444 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 23) 2 51694935 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 22) 3 73970444 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 23) 3 73970444 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 23) 3 73970444 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 22) 2 51758618 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 21) 3 73970444 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 22) 3 73970444 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 22) 3 73970444 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 21) 2 51866064 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 20) 3 73970444 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 21) 3 73970444 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 21) 3 73970444 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 20) 2 51930777 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 19) 3 73970444 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 20) 3 73970444 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 20) 3 73970444 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 19) 2 51966154 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 18) 3 73970444 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 19) 3 73970444 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 19) 3 73970444 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 18) 2 52043357 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 17) 3 73970444 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 18) 3 73970444 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 18) 3 73970444 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 17) 2 52085351 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 16) 3 73970444 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 17) 3 73970444 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 17) 3 73970444 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 16) 2 52176556 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 15) 3 73970444 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 16) 3 73970444 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 16) 3 73970444 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 15) 2 52581128 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 14) 3 73970444 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 15) 3 73970444 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 15) 3 73970444 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 14) 2 52724275 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 13) 3 73970444 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 14) 3 73970444 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 14) 3 73970444 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 13) 2 52965006 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 12) 3 73970444 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 13) 3 73970444 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 13) 3 73970444 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 12) 2 53052613 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 11) 3 73970444 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 12) 3 73970444 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 12) 3 73970444 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 11) 2 53550877 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 10) 3 73970444 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 11) 3 73970444 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 11) 3 73970444 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 10) 2 53663382 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 9) 3 73970444 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 10) 3 73970444 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 10) 3 73970444 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 9) 2 54028747 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 8) 3 73970444 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 9) 3 73970444 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 9) 3 73970444 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 8) 2 54438491 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 7) 3 73970444 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 8) 3 73970444 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 8) 3 73970444 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 8) 2 54738010 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 8) 1 35206057 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 7) 2 54738010 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 8) 2 54738010 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 8) 2 54738010 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 6) 3 73970444 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 7) 3 73970444 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 7) 3 73970444 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 8) 2 55229463 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 8) 1 35697510 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 7) 2 55229463 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 8) 2 55229463 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 8) 2 55229463 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 7) 1 35997029 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 6) 2 55229463 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 7) 2 55229463 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 7) 2 55229463 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 5) 3 73970444 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 6) 3 73970444 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 6) 3 73970444 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 8) 2 55774799 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 8) 1 36242846 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 7) 2 55774799 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 8) 2 55774799 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 8) 2 55774799 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 7) 1 36542365 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 6) 2 55774799 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 7) 2 55774799 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 7) 2 55774799 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 6) 1 37033818 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 5) 2 55774799 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 6) 2 55774799 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 6) 2 55774799 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 4) 3 73970444 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 5) 3 73970444 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 5) 3 73970444 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 8) 2 55969205 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 8) 1 36437252 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 7) 2 55969205 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 8) 2 55969205 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 8) 2 55969205 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 7) 1 36736771 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 6) 2 55969205 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 7) 2 55969205 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 7) 2 55969205 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 6) 1 37228224 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 5) 2 55969205 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 6) 2 55969205 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 6) 2 55969205 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 5) 1 37773560 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 4) 2 55969205 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 5) 2 55969205 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 5) 2 55969205 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 3) 3 73970444 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 4) 3 73970444 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 4) 3 73970444 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 8) 2 57042456 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 8) 1 37510503 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 7) 2 57042456 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 8) 2 57042456 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 8) 2 57042456 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 7) 1 37810022 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 6) 2 57042456 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 7) 2 57042456 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 7) 2 57042456 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 6) 1 38301475 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 5) 2 57042456 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 6) 2 57042456 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 6) 2 57042456 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 5) 1 38846811 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 4) 2 57042456 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 5) 2 57042456 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 5) 2 57042456 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 4) 1 39041217 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 3) 2 57042456 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 4) 2 57042456 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 4) 2 57042456 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 2) 3 73970444 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 3) 3 73970444 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 3) 3 73970444 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 8) 2 57278392 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 8) 1 37746439 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 7) 2 57278392 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 8) 2 57278392 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 8) 2 57278392 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 7) 1 38045958 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 6) 2 57278392 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 7) 2 57278392 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 7) 2 57278392 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 6) 1 38537411 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 5) 2 57278392 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 6) 2 57278392 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 6) 2 57278392 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 5) 1 39082747 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 4) 2 57278392 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 5) 2 57278392 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 5) 2 57278392 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 4) 1 39277153 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 3) 2 57278392 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 4) 2 57278392 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 4) 2 57278392 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 3) 1 40350404 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 2) 2 57278392 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 3) 2 57278392 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 3) 2 57278392 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 1) 3 73970444 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 2) 3 73970444 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 2) 3 73970444 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 8) 2 57772769 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 8) 1 38240816 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 7) 2 57772769 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 8) 2 57772769 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 8) 2 57772769 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 7) 1 38540335 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 6) 2 57772769 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 7) 2 57772769 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 7) 2 57772769 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 6) 1 39031788 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 5) 2 57772769 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 6) 2 57772769 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 6) 2 57772769 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 5) 1 39577124 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 4) 2 57772769 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 5) 2 57772769 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 5) 2 57772769 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 4) 1 39771530 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 3) 2 57772769 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 4) 2 57772769 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 4) 2 57772769 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 3) 1 40844781 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 2) 2 57772769 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 3) 2 57772769 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 3) 2 57772769 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 2) 1 41080717 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 1) 2 57772769 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 2) 2 57772769 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 2) 2 57772769 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 73970444 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 1) 3 73970444 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 1) 3 73970444 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 255000390 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 255000390 92021093 3 4 49817715 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([16197675,16692052,16927988] : List ℕ).toFinset downCost.toFinset 3 16927988 49817715
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293] : List ℕ).toFinset upCost.toFinset 4 8235293 18050649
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
