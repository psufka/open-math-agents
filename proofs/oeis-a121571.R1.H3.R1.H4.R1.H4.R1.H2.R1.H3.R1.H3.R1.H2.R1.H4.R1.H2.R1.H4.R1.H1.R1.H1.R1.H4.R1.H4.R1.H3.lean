import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 250471229+96550254 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 47145098 then (if q < 44884838 then (if q < 43767160 then (if q < 42866415 then (if q < 42687383 then (if q < 42668682 then (q == 42425140) else (q == 42668682)) else (if q < 42754772 then (q == 42687383) else (q == 42754772))) else (if q < 43301366 then (if q < 42983233 then (q == 42866415) else (q == 42983233)) else (if q < 43418184 then (q == 43301366) else (if q < 43436921 then (q == 43418184) else (q == 43436921))))) else (if q < 44165719 then (if q < 43937258 then (if q < 43869548 then (q == 43767160) else (q == 43869548)) else (if q < 44048901 then (q == 43937258) else (q == 44048901))) else (if q < 44449309 then (if q < 44202689 then (q == 44165719) else (q == 44202689)) else (if q < 44654374 then (q == 44449309) else (if q < 44881936 then (q == 44654374) else (q == 44881936)))))) else (if q < 45962612 then (if q < 45212467 then (if q < 44950224 then (if q < 44949646 then (q == 44884838) else (q == 44949646)) else (if q < 45052034 then (q == 44950224) else (q == 45052034))) else (if q < 45385175 then (if q < 45215077 then (q == 45212467) else (q == 45215077)) else (if q < 45632373 then (q == 45385175) else (if q < 45897226 then (q == 45632373) else (q == 45897226))))) else (if q < 46416300 then (if q < 46132710 then (if q < 46064422 then (q == 45962612) else (q == 46064422)) else (if q < 46394953 then (q == 46132710) else (if q < 46397563 then (q == 46394953) else (q == 46397563)))) else (if q < 46644761 then (if q < 46533118 then (q == 46416300) else (q == 46533118)) else (if q < 46848927 then (q == 46644761) else (if q < 46965745 then (q == 46848927) else (q == 46965745))))))) else (if q < 50960414 then (if q < 48932736 then (if q < 48031413 then (if q < 47864217 then (if q < 47231533 then (q == 47145098) else (q == 47231533)) else (if q < 47981035 then (q == 47864217) else (q == 47981035))) else (if q < 48500109 then (if q < 48148231 then (q == 48031413) else (q == 48148231)) else (if q < 48611752 then (q == 48500109) else (if q < 48728570 then (q == 48611752) else (q == 48728570))))) else (if q < 49948026 then (if q < 49614885 then (if q < 49512497 then (q == 48932736) else (q == 49512497)) else (if q < 49945124 then (q == 49614885) else (q == 49945124))) else (if q < 50627273 then (if q < 50115222 then (q == 49948026) else (q == 50115222)) else (if q < 50695561 then (q == 50627273) else (if q < 50957804 then (q == 50695561) else (q == 50957804)))))) else (if q < 55690461 then (if q < 52711082 then (if q < 51707949 then (if q < 51127610 then (q == 50960414) else (q == 51127610)) else (if q < 52594264 then (q == 51707949) else (q == 52594264))) else (if q < 54334843 then (if q < 53152357 then (q == 52711082) else (q == 53152357)) else (if q < 54678073 then (q == 54334843) else (if q < 55236166 then (q == 54678073) else (q == 55236166))))) else (if q < 58897694 then (if q < 56418652 then (if q < 56248554 then (q == 55690461) else (q == 56248554)) else (if q < 57431040 then (q == 56418652) else (if q < 58215545 then (q == 57431040) else (q == 58215545)))) else (if q < 60981503 then (if q < 59398031 then (q == 58897694) else (q == 59398031)) else (if q < 61993891 then (q == 60981503) else (if q < 63960882 then (q == 61993891) else (q == 63960882))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 250471229 42322539 hit5) (upCost.drop 0) 5 54227715 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 11) 3 63960882 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 11) 2 44428929 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 10) 3 63960882 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 3 63960882 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 3 63960882 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 10) 2 44728448 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 9) 3 63960882 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 3 63960882 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 3 63960882 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 11) 2 45219901 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 11) 1 25687948 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 10) 2 45219901 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 45219901 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 45219901 18740981
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 10) 1 25987467 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 9) 2 45219901 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 45219901 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 45219901 18740981
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 8) 3 63960882 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 3 63960882 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 3 63960882 0
    (by decide) (by decide) down5Chunk4 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 2 45765237 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 11) 1 26233284 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 2 45765237 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 45765237 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 45765237 18195645
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 10) 1 26532803 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 2 45765237 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 45765237 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 45765237 18195645
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 9) 1 27024256 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 2 45765237 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 45765237 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 45765237 18195645
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 7) 3 63960882 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 3 63960882 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 3 63960882 0
    (by decide) (by decide) down5Chunk10 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 11) 2 45959643 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 11) 1 26427690 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 10) 2 45959643 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 45959643 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 45959643 18001239
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 10) 1 26727209 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 9) 2 45959643 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 45959643 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 45959643 18001239
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 9) 1 27218662 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 8) 2 45959643 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 45959643 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 45959643 18001239
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 8) 1 27763998 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 7) 2 45959643 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 45959643 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 45959643 18001239
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 6) 3 63960882 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 3 63960882 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 3 63960882 0
    (by decide) (by decide) down5Chunk18 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 11) 2 47032894 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 11) 1 27500941 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 10) 2 47032894 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 47032894 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 47032894 16927988
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 10) 1 27800460 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 9) 2 47032894 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 47032894 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 47032894 16927988
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 9) 1 28291913 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 8) 2 47032894 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 47032894 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 47032894 16927988
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 8) 1 28837249 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 7) 2 47032894 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 47032894 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 47032894 16927988
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 7) 1 29031655 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 6) 2 47032894 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 47032894 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 47032894 16927988
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 5) 3 63960882 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 3 63960882 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 3 63960882 0
    (by decide) (by decide) down5Chunk28 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 47268830 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 11) 1 27736877 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 10) 2 47268830 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 47268830 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 47268830 16692052
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 10) 1 28036396 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 2 47268830 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 47268830 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 47268830 16692052
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 9) 1 28527849 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 47268830 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 47268830 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 47268830 16692052
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 8) 1 29073185 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 2 47268830 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 47268830 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 47268830 16692052
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 1 29267591 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 6) 2 47268830 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 47268830 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 47268830 16692052
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 6) 1 30340842 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 5) 2 47268830 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 2 47268830 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 2 47268830 16692052
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 4) 3 63960882 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 5) 3 63960882 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 5) 3 63960882 0
    (by decide) (by decide) down5Chunk40 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 11) 2 47763207 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 11) 1 28231254 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 10) 2 47763207 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 47763207 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 47763207 16197675
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 10) 1 28530773 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 9) 2 47763207 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 47763207 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 47763207 16197675
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 9) 1 29022226 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 8) 2 47763207 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 47763207 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 47763207 16197675
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 8) 1 29567562 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 7) 2 47763207 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 47763207 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 47763207 16197675
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 1 29761968 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 6) 2 47763207 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 47763207 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 47763207 16197675
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 6) 1 30835219 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 5) 2 47763207 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 2 47763207 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 2 47763207 16197675
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 5) 1 31071155 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 4) 2 47763207 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 5) 2 47763207 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 5) 2 47763207 16197675
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 3) 3 63960882 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 4) 3 63960882 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 4) 3 63960882 0
    (by decide) (by decide) down5Chunk54 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 11) 2 48021960 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 11) 1 28490007 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 2 48021960 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 48021960 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 48021960 15938922
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 10) 1 28789526 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 2 48021960 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 48021960 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 48021960 15938922
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 9) 1 29280979 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 8) 2 48021960 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 48021960 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 48021960 15938922
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 8) 1 29826315 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 7) 2 48021960 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 48021960 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 48021960 15938922
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 7) 1 30020721 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 6) 2 48021960 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 48021960 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 48021960 15938922
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 6) 1 31093972 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 5) 2 48021960 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 2 48021960 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 2 48021960 15938922
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 5) 1 31329908 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 4) 2 48021960 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 5) 2 48021960 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 5) 2 48021960 15938922
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 4) 1 31824285 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 3) 2 48021960 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 4) 2 48021960 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 4) 2 48021960 15938922
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 2) 3 63960882 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 3) 3 63960882 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 3) 3 63960882 0
    (by decide) (by decide) down5Chunk70 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 11) 2 49746461 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 11) 1 30214508 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 10) 2 49746461 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 49746461 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 49746461 14214421
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 10) 1 30514027 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 9) 2 49746461 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 49746461 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 49746461 14214421
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 9) 1 31005480 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 8) 2 49746461 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 49746461 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 49746461 14214421
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 8) 1 31550816 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 7) 2 49746461 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 49746461 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 49746461 14214421
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 7) 1 31745222 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 6) 2 49746461 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 49746461 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 49746461 14214421
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 6) 1 32818473 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 5) 2 49746461 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 2 49746461 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 2 49746461 14214421
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 5) 1 33054409 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 4) 2 49746461 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 5) 2 49746461 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 5) 2 49746461 14214421
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 4) 1 33548786 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 3) 2 49746461 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 4) 2 49746461 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 4) 2 49746461 14214421
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 3) 1 33807539 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 2) 2 49746461 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 3) 2 49746461 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 3) 2 49746461 14214421
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 1) 3 63960882 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 2) 3 63960882 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 2) 3 63960882 0
    (by decide) (by decide) down5Chunk88 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 11) 2 51791686 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 11) 1 32259733 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 10) 2 51791686 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 11) 2 51791686 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 11) 2 51791686 12169196
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 10) 1 32559252 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 9) 2 51791686 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 10) 2 51791686 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 10) 2 51791686 12169196
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 9) 1 33050705 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 8) 2 51791686 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 9) 2 51791686 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 9) 2 51791686 12169196
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 8) 1 33596041 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 7) 2 51791686 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 8) 2 51791686 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 8) 2 51791686 12169196
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 7) 1 33790447 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 6) 2 51791686 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 7) 2 51791686 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 7) 2 51791686 12169196
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 6) 1 34863698 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 5) 2 51791686 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 6) 2 51791686 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 6) 2 51791686 12169196
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 5) 1 35099634 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 4) 2 51791686 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 5) 2 51791686 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 5) 2 51791686 12169196
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 4) 1 35594011 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 3) 2 51791686 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 4) 2 51791686 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 4) 2 51791686 12169196
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 3) 1 35852764 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 2) 2 51791686 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 3) 2 51791686 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 3) 2 51791686 12169196
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 2) 1 37577265 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 1) 2 51791686 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 2) 2 51791686 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 2) 2 51791686 12169196
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 63960882 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 1) 3 63960882 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 1) 3 63960882 0
    (by decide) (by decide) down5Chunk108 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250471229 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250471229 96550254 3 5 42322539 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([12169196,14214421,15938922] : List ℕ).toFinset downCost.toFinset 3 15938922 42322539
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := SparseExchangePoints.answer
