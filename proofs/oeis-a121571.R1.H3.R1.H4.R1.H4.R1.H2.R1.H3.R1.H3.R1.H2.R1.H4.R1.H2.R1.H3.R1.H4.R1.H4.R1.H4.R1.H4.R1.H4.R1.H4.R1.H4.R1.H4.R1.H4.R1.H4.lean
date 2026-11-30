import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private def hit4 (q : ℕ) : Bool := (q == 89909366)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 239061468 88075424 hit4) (upCost.drop 0) 4 19884591 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 14) 4 89909366 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 14) 3 67456446 22452920 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 13) 4 89909366 0 = false := by
  change scan (hit4) (22452920 :: downCost.drop 14) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22452920 (downCost.drop 14) 4 89909366 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 13) 3 67468991 22440375 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 12) 4 89909366 0 = false := by
  change scan (hit4) (22440375 :: downCost.drop 13) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22440375 (downCost.drop 13) 4 89909366 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 12) 3 67486603 22422763 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 11) 4 89909366 0 = false := by
  change scan (hit4) (22422763 :: downCost.drop 12) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22422763 (downCost.drop 12) 4 89909366 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 11) 3 67493805 22415561 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 10) 4 89909366 0 = false := by
  change scan (hit4) (22415561 :: downCost.drop 11) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22415561 (downCost.drop 11) 4 89909366 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 10) 3 67520077 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 9) 4 89909366 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 10) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 10) 4 89909366 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 10) 3 67541996 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 10) 2 45152707 44756659 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 9) 3 67541996 22367370 = false := by
  change scan (hit4) (22389289 :: downCost.drop 10) 3 67541996 22367370 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 10) 3 67541996 22367370
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 8) 4 89909366 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 9) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 9) 4 89909366 0
    (by decide) (by decide) down4Chunk10 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 10) 3 67554440 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 10) 2 45165151 44744215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 9) 3 67554440 22354926 = false := by
  change scan (hit4) (22389289 :: downCost.drop 10) 3 67554440 22354926 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 10) 3 67554440 22354926
    (by decide) (by decide) down4Chunk15 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 9) 2 45187070 44722296 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 8) 3 67554440 22354926 = false := by
  change scan (hit4) (22367370 :: downCost.drop 9) 3 67554440 22354926 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 9) 3 67554440 22354926
    (by decide) (by decide) down4Chunk17 down4Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 7) 4 89909366 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 8) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 8) 4 89909366 0
    (by decide) (by decide) down4Chunk14 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 10) 3 67598406 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 10) 2 45209117 44700249 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 9) 3 67598406 22310960 = false := by
  change scan (hit4) (22389289 :: downCost.drop 10) 3 67598406 22310960 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 10) 3 67598406 22310960
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 9) 2 45231036 44678330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 8) 3 67598406 22310960 = false := by
  change scan (hit4) (22367370 :: downCost.drop 9) 3 67598406 22310960 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 9) 3 67598406 22310960
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 8) 2 45243480 44665886 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 7) 3 67598406 22310960 = false := by
  change scan (hit4) (22354926 :: downCost.drop 8) 3 67598406 22310960 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 8) 3 67598406 22310960
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 6) 4 89909366 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 7) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 7) 4 89909366 0
    (by decide) (by decide) down4Chunk20 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 10) 3 67633857 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 10) 2 45244568 44664798 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 9) 3 67633857 22275509 = false := by
  change scan (hit4) (22389289 :: downCost.drop 10) 3 67633857 22275509 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 10) 3 67633857 22275509
    (by decide) (by decide) down4Chunk29 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 9) 2 45266487 44642879 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 8) 3 67633857 22275509 = false := by
  change scan (hit4) (22367370 :: downCost.drop 9) 3 67633857 22275509 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 9) 3 67633857 22275509
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 8) 2 45278931 44630435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 7) 3 67633857 22275509 = false := by
  change scan (hit4) (22354926 :: downCost.drop 8) 3 67633857 22275509 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 8) 3 67633857 22275509
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 7) 2 45322897 44586469 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 6) 3 67633857 22275509 = false := by
  change scan (hit4) (22310960 :: downCost.drop 7) 3 67633857 22275509 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 7) 3 67633857 22275509
    (by decide) (by decide) down4Chunk35 down4Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 5) 4 89909366 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 6) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 6) 4 89909366 0
    (by decide) (by decide) down4Chunk28 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 10) 3 67697540 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 10) 2 45308251 44601115 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 9) 3 67697540 22211826 = false := by
  change scan (hit4) (22389289 :: downCost.drop 10) 3 67697540 22211826 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 10) 3 67697540 22211826
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 9) 2 45330170 44579196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 8) 3 67697540 22211826 = false := by
  change scan (hit4) (22367370 :: downCost.drop 9) 3 67697540 22211826 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 9) 3 67697540 22211826
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 8) 2 45342614 44566752 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 7) 3 67697540 22211826 = false := by
  change scan (hit4) (22354926 :: downCost.drop 8) 3 67697540 22211826 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 8) 3 67697540 22211826
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 7) 2 45386580 44522786 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 6) 3 67697540 22211826 = false := by
  change scan (hit4) (22310960 :: downCost.drop 7) 3 67697540 22211826 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 7) 3 67697540 22211826
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 6) 2 45422031 44487335 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 5) 3 67697540 22211826 = false := by
  change scan (hit4) (22275509 :: downCost.drop 6) 3 67697540 22211826 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 6) 3 67697540 22211826
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 4) 4 89909366 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 5) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 5) 4 89909366 0
    (by decide) (by decide) down4Chunk38 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 10) 3 67804986 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 10) 2 45415697 44493669 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 9) 3 67804986 22104380 = false := by
  change scan (hit4) (22389289 :: downCost.drop 10) 3 67804986 22104380 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 10) 3 67804986 22104380
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 9) 2 45437616 44471750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 8) 3 67804986 22104380 = false := by
  change scan (hit4) (22367370 :: downCost.drop 9) 3 67804986 22104380 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 9) 3 67804986 22104380
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 8) 2 45450060 44459306 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 7) 3 67804986 22104380 = false := by
  change scan (hit4) (22354926 :: downCost.drop 8) 3 67804986 22104380 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 8) 3 67804986 22104380
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 7) 2 45494026 44415340 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 6) 3 67804986 22104380 = false := by
  change scan (hit4) (22310960 :: downCost.drop 7) 3 67804986 22104380 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 7) 3 67804986 22104380
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 6) 2 45529477 44379889 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 5) 3 67804986 22104380 = false := by
  change scan (hit4) (22275509 :: downCost.drop 6) 3 67804986 22104380 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 6) 3 67804986 22104380
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 5) 2 45593160 44316206 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 4) 3 67804986 22104380 = false := by
  change scan (hit4) (22211826 :: downCost.drop 5) 3 67804986 22104380 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 5) 3 67804986 22104380
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 3) 4 89909366 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 4) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 4) 4 89909366 0
    (by decide) (by decide) down4Chunk50 down4Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 10) 3 67869699 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 10) 2 45480410 44428956 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 9) 3 67869699 22039667 = false := by
  change scan (hit4) (22389289 :: downCost.drop 10) 3 67869699 22039667 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 10) 3 67869699 22039667
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 9) 2 45502329 44407037 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 8) 3 67869699 22039667 = false := by
  change scan (hit4) (22367370 :: downCost.drop 9) 3 67869699 22039667 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 9) 3 67869699 22039667
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 8) 2 45514773 44394593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 7) 3 67869699 22039667 = false := by
  change scan (hit4) (22354926 :: downCost.drop 8) 3 67869699 22039667 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 8) 3 67869699 22039667
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 7) 2 45558739 44350627 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 6) 3 67869699 22039667 = false := by
  change scan (hit4) (22310960 :: downCost.drop 7) 3 67869699 22039667 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 7) 3 67869699 22039667
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 6) 2 45594190 44315176 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 5) 3 67869699 22039667 = false := by
  change scan (hit4) (22275509 :: downCost.drop 6) 3 67869699 22039667 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 6) 3 67869699 22039667
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 5) 2 45657873 44251493 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 4) 3 67869699 22039667 = false := by
  change scan (hit4) (22211826 :: downCost.drop 5) 3 67869699 22039667 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 5) 3 67869699 22039667
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 4) 2 45765319 44144047 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 3) 3 67869699 22039667 = false := by
  change scan (hit4) (22104380 :: downCost.drop 4) 3 67869699 22039667 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 4) 3 67869699 22039667
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 2) 4 89909366 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 3) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 3) 4 89909366 0
    (by decide) (by decide) down4Chunk64 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 10) 3 67905076 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 10) 2 45515787 44393579 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 9) 3 67905076 22004290 = false := by
  change scan (hit4) (22389289 :: downCost.drop 10) 3 67905076 22004290 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 10) 3 67905076 22004290
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 9) 2 45537706 44371660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 8) 3 67905076 22004290 = false := by
  change scan (hit4) (22367370 :: downCost.drop 9) 3 67905076 22004290 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 9) 3 67905076 22004290
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 8) 2 45550150 44359216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 7) 3 67905076 22004290 = false := by
  change scan (hit4) (22354926 :: downCost.drop 8) 3 67905076 22004290 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 8) 3 67905076 22004290
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 7) 2 45594116 44315250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 6) 3 67905076 22004290 = false := by
  change scan (hit4) (22310960 :: downCost.drop 7) 3 67905076 22004290 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 7) 3 67905076 22004290
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 6) 2 45629567 44279799 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 5) 3 67905076 22004290 = false := by
  change scan (hit4) (22275509 :: downCost.drop 6) 3 67905076 22004290 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 6) 3 67905076 22004290
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 5) 2 45693250 44216116 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 4) 3 67905076 22004290 = false := by
  change scan (hit4) (22211826 :: downCost.drop 5) 3 67905076 22004290 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 5) 3 67905076 22004290
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 4) 2 45800696 44108670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 3) 3 67905076 22004290 = false := by
  change scan (hit4) (22104380 :: downCost.drop 4) 3 67905076 22004290 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 4) 3 67905076 22004290
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 3) 2 45865409 44043957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 2) 3 67905076 22004290 = false := by
  change scan (hit4) (22039667 :: downCost.drop 3) 3 67905076 22004290 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 3) 3 67905076 22004290
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 1) 4 89909366 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 2) 4 89909366 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 2) 4 89909366 0
    (by decide) (by decide) down4Chunk80 down4Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 10) 3 67982279 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 10) 2 45592990 44316376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 9) 3 67982279 21927087 = false := by
  change scan (hit4) (22389289 :: downCost.drop 10) 3 67982279 21927087 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 10) 3 67982279 21927087
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 9) 2 45614909 44294457 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 8) 3 67982279 21927087 = false := by
  change scan (hit4) (22367370 :: downCost.drop 9) 3 67982279 21927087 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 9) 3 67982279 21927087
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 8) 2 45627353 44282013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 7) 3 67982279 21927087 = false := by
  change scan (hit4) (22354926 :: downCost.drop 8) 3 67982279 21927087 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 8) 3 67982279 21927087
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 7) 2 45671319 44238047 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 6) 3 67982279 21927087 = false := by
  change scan (hit4) (22310960 :: downCost.drop 7) 3 67982279 21927087 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 7) 3 67982279 21927087
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 6) 2 45706770 44202596 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 5) 3 67982279 21927087 = false := by
  change scan (hit4) (22275509 :: downCost.drop 6) 3 67982279 21927087 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 6) 3 67982279 21927087
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 5) 2 45770453 44138913 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 4) 3 67982279 21927087 = false := by
  change scan (hit4) (22211826 :: downCost.drop 5) 3 67982279 21927087 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 5) 3 67982279 21927087
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 4) 2 45877899 44031467 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 3) 3 67982279 21927087 = false := by
  change scan (hit4) (22104380 :: downCost.drop 4) 3 67982279 21927087 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 4) 3 67982279 21927087
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 3) 2 45942612 43966754 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 2) 3 67982279 21927087 = false := by
  change scan (hit4) (22039667 :: downCost.drop 3) 3 67982279 21927087 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 3) 3 67982279 21927087
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 2) 2 45977989 43931377 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 1) 3 67982279 21927087 = false := by
  change scan (hit4) (22004290 :: downCost.drop 2) 3 67982279 21927087 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 2) 3 67982279 21927087
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 4 89909366 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 1) 4 89909366 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 1) 4 89909366 0
    (by decide) (by decide) down4Chunk98 down4Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 107960015 4 4 88075424 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([21927087,22004290,22039667,22104380] : List ℕ).toFinset downCost.toFinset 4 22104380 88075424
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := SparseExchangePoints.answer
