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



private def downCost : List ℕ := [16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 255259143+91762340 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 56932877 then (if q < 54405183 then (if q < 53052175 then (if q < 52175949 then (if q < 51947488 then (q == 51869689) else (if q < 52059131 then (q == 51947488) else (q == 52059131))) else (if q < 52617224 then (if q < 52505581 then (q == 52175949) else (q == 52505581)) else (if q < 52959876 then (q == 52617224) else (q == 52959876)))) else (if q < 53688067 then (if q < 53395405 then (q == 53052175) else (if q < 53517969 then (q == 53395405) else (q == 53517969))) else (if q < 53953498 then (if q < 53799710 then (q == 53688067) else (q == 53799710)) else (if q < 54142940 then (q == 53953498) else (q == 54142940))))) else (if q < 55484960 then (if q < 54701033 then (if q < 54407793 then (q == 54405183) else (if q < 54700455 then (q == 54407793) else (q == 54700455))) else (if q < 55135984 then (if q < 54965886 then (q == 54701033) else (q == 54965886)) else (if q < 55155328 then (q == 55135984) else (q == 55155328)))) else (if q < 56167109 then (if q < 55883519 then (if q < 55713421 then (q == 55484960) else (q == 55713421)) else (if q < 56148372 then (q == 55883519) else (q == 56148372))) else (if q < 56667446 then (if q < 56599736 then (q == 56167109) else (q == 56599736)) else (if q < 56895907 then (q == 56667446) else (q == 56895907)))))) else (if q < 60711223 then (if q < 58683545 then (if q < 57782222 then (if q < 57615026 then (q == 56932877) else (if q < 57680412 then (q == 57615026) else (q == 57680412))) else (if q < 58250918 then (if q < 58115363 then (q == 57782222) else (q == 58115363)) else (if q < 58362561 then (q == 58250918) else (q == 58362561)))) else (if q < 59695933 then (if q < 58862898 then (q == 58683545) else (if q < 59263306 then (q == 58862898) else (q == 59263306))) else (if q < 59866031 then (if q < 59698835 then (q == 59695933) else (q == 59698835)) else (if q < 60446370 then (q == 59866031) else (q == 60446370))))) else (if q < 62845410 then (if q < 61458758 then (if q < 60878419 then (q == 60711223) else (if q < 61230297 then (q == 60878419) else (q == 61230297))) else (if q < 62345073 then (if q < 61662924 then (q == 61458758) else (q == 61662924)) else (if q < 62678214 then (q == 62345073) else (q == 62678214)))) else (if q < 67408261 then (if q < 64428882 then (if q < 63425749 then (q == 62845410) else (q == 63425749)) else (if q < 65441270 then (q == 64428882) else (q == 65441270))) else (if q < 69148840 then (if q < 67966354 then (q == 67408261) else (q == 67966354)) else (if q < 73711691 then (q == 69148840) else (q == 73711691)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 255259143 51621279 hit4) (upCost.drop 0) 4 40141061 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 26) 3 73711691 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 26) 2 51322402 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 25) 3 73711691 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 26) 3 73711691 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 26) 3 73711691 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 25) 2 51344321 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 24) 3 73711691 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 25) 3 73711691 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 25) 3 73711691 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 24) 2 51356765 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 23) 3 73711691 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 24) 3 73711691 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 24) 3 73711691 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 23) 2 51400731 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 22) 3 73711691 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 23) 3 73711691 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 23) 3 73711691 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 22) 2 51436182 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 21) 3 73711691 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 22) 3 73711691 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 22) 3 73711691 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 21) 2 51499865 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 20) 3 73711691 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 21) 3 73711691 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 21) 3 73711691 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 20) 2 51607311 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 19) 3 73711691 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 20) 3 73711691 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 20) 3 73711691 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 19) 2 51672024 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 18) 3 73711691 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 19) 3 73711691 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 19) 3 73711691 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 18) 2 51707401 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 17) 3 73711691 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 18) 3 73711691 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 18) 3 73711691 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 17) 2 51784604 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 16) 3 73711691 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 17) 3 73711691 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 17) 3 73711691 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 16) 2 51826598 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 15) 3 73711691 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 16) 3 73711691 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 16) 3 73711691 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 15) 2 51917803 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 14) 3 73711691 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 15) 3 73711691 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 15) 3 73711691 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 14) 2 52322375 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 13) 3 73711691 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 14) 3 73711691 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 14) 3 73711691 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 13) 2 52465522 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 12) 3 73711691 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 13) 3 73711691 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 13) 3 73711691 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 12) 2 52706253 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 11) 3 73711691 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 12) 3 73711691 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 12) 3 73711691 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 11) 2 52793860 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 10) 3 73711691 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 11) 3 73711691 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 11) 3 73711691 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 10) 2 53292124 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 9) 3 73711691 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 10) 3 73711691 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 10) 3 73711691 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 9) 2 53404629 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 8) 3 73711691 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 9) 3 73711691 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 9) 3 73711691 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 8) 2 53769994 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 7) 3 73711691 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 8) 3 73711691 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 8) 3 73711691 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 7) 2 54179738 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 6) 3 73711691 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 7) 3 73711691 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 7) 3 73711691 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 7) 2 54479257 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 7) 1 34947304 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 6) 2 54479257 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 7) 2 54479257 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 7) 2 54479257 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 5) 3 73711691 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 6) 3 73711691 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 6) 3 73711691 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 7) 2 54970710 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 7) 1 35438757 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 6) 2 54970710 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 7) 2 54970710 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 7) 2 54970710 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 6) 1 35738276 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 5) 2 54970710 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 6) 2 54970710 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 6) 2 54970710 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 4) 3 73711691 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 5) 3 73711691 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 5) 3 73711691 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 7) 2 55516046 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 7) 1 35984093 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 6) 2 55516046 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 7) 2 55516046 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 7) 2 55516046 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 6) 1 36283612 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 5) 2 55516046 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 6) 2 55516046 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 6) 2 55516046 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 5) 1 36775065 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 4) 2 55516046 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 5) 2 55516046 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 5) 2 55516046 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 3) 3 73711691 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 4) 3 73711691 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 4) 3 73711691 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 7) 2 55710452 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 7) 1 36178499 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 6) 2 55710452 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 7) 2 55710452 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 7) 2 55710452 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 6) 1 36478018 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 5) 2 55710452 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 6) 2 55710452 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 6) 2 55710452 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 5) 1 36969471 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 4) 2 55710452 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 5) 2 55710452 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 5) 2 55710452 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 4) 1 37514807 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 3) 2 55710452 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 4) 2 55710452 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 4) 2 55710452 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 2) 3 73711691 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 3) 3 73711691 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 3) 3 73711691 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 7) 2 56783703 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 7) 1 37251750 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 6) 2 56783703 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 7) 2 56783703 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 7) 2 56783703 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 6) 1 37551269 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 5) 2 56783703 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 6) 2 56783703 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 6) 2 56783703 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 5) 1 38042722 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 4) 2 56783703 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 5) 2 56783703 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 5) 2 56783703 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 4) 1 38588058 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 3) 2 56783703 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 4) 2 56783703 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 4) 2 56783703 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 3) 1 38782464 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 2) 2 56783703 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 3) 2 56783703 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 3) 2 56783703 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 1) 3 73711691 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 2) 3 73711691 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 2) 3 73711691 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 7) 2 57019639 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 7) 1 37487686 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 6) 2 57019639 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 7) 2 57019639 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 7) 2 57019639 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 6) 1 37787205 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 5) 2 57019639 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 6) 2 57019639 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 6) 2 57019639 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 5) 1 38278658 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 4) 2 57019639 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 5) 2 57019639 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 5) 2 57019639 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 4) 1 38823994 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 3) 2 57019639 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 4) 2 57019639 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 4) 2 57019639 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 3) 1 39018400 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 2) 2 57019639 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 3) 2 57019639 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 3) 2 57019639 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 2) 1 40091651 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 1) 2 57019639 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 2) 2 57019639 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 2) 2 57019639 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 73711691 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 1) 3 73711691 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 1) 3 73711691 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 255259143 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 255259143 91762340 3 4 51621279 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([16692052,16927988,18001239] : List ℕ).toFinset downCost.toFinset 3 18001239 51621279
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := SparseExchangePoints.answer
