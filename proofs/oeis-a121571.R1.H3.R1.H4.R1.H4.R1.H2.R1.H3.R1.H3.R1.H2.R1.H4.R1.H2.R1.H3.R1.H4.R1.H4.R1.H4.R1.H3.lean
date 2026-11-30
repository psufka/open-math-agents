import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 253275889+93745594 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 55501223 then (if q < 51396147 then (if q < 50210473 then (if q < 49429156 then (if q < 49200695 then (if q < 48867554 then (q == 48848817) else (if q < 49197793 then (q == 48867554) else (q == 49197793))) else (if q < 49312338 then (q == 49200695) else (if q < 49367891 then (q == 49312338) else (q == 49367891)))) else (if q < 49633322 then (if q < 49479534 then (q == 49429156) else (if q < 49596352 then (q == 49479534) else (q == 49596352))) else (if q < 49879942 then (q == 49633322) else (if q < 49948230 then (q == 49879942) else (q == 49948230))))) else (if q < 50645710 then (if q < 50380279 then (if q < 50213083 then (q == 50210473) else (if q < 50315471 then (q == 50213083) else (q == 50315471))) else (if q < 50380857 then (q == 50380279) else (if q < 50643100 then (q == 50380857) else (q == 50643100)))) else (if q < 51063006 then (if q < 50815808 then (q == 50645710) else (if q < 50960618 then (q == 50815808) else (q == 50960618))) else (if q < 51327859 then (q == 51063006) else (if q < 51393245 then (q == 51327859) else (q == 51393245)))))) else (if q < 52662166 then (if q < 51963751 then (if q < 51825586 then (if q < 51563343 then (q == 51396147) else (if q < 51658390 then (q == 51563343) else (q == 51658390))) else (if q < 51828196 then (q == 51825586) else (if q < 51846933 then (q == 51828196) else (q == 51846933)))) else (if q < 52405925 then (if q < 52075394 then (q == 51963751) else (if q < 52405026 then (q == 52075394) else (q == 52405026))) else (if q < 52408535 then (q == 52405925) else (if q < 52575731 then (q == 52408535) else (q == 52575731))))) else (if q < 54042385 then (if q < 53587512 then (if q < 53294850 then (q == 52662166) else (if q < 53411668 then (q == 53294850) else (q == 53411668))) else (if q < 53852943 then (q == 53587512) else (if q < 53930742 then (q == 53852943) else (q == 53930742)))) else (if q < 54600478 then (if q < 54159203 then (q == 54042385) else (if q < 54488835 then (q == 54159203) else (q == 54488835))) else (if q < 55035429 then (if q < 54943130 then (q == 54600478) else (q == 54943130)) else (if q < 55378659 then (q == 55035429) else (q == 55378659))))))) else (if q < 60098617 then (if q < 57468214 then (if q < 56391047 then (if q < 55936752 then (if q < 55671321 then (q == 55501223) else (if q < 55782964 then (q == 55671321) else (q == 55782964))) else (if q < 56126194 then (q == 55936752) else (if q < 56388437 then (q == 56126194) else (q == 56388437)))) else (if q < 56949140 then (if q < 56683709 then (q == 56391047) else (if q < 56684287 then (q == 56683709) else (q == 56684287))) else (if q < 57119238 then (q == 56949140) else (if q < 57138582 then (q == 57119238) else (q == 57138582))))) else (if q < 58650700 then (if q < 58131626 then (if q < 57696675 then (q == 57468214) else (if q < 57866773 then (q == 57696675) else (q == 57866773))) else (if q < 58150363 then (q == 58131626) else (if q < 58582990 then (q == 58150363) else (q == 58582990)))) else (if q < 59598280 then (if q < 58879161 then (q == 58650700) else (if q < 58916131 then (q == 58879161) else (q == 58916131))) else (if q < 59663666 then (q == 59598280) else (if q < 59765476 then (q == 59663666) else (q == 59765476)))))) else (if q < 63213551 then (if q < 61679187 then (if q < 60666799 then (if q < 60234172 then (q == 60098617) else (if q < 60345815 then (q == 60234172) else (q == 60345815))) else (if q < 60846152 then (q == 60666799) else (if q < 61246560 then (q == 60846152) else (q == 61246560)))) else (if q < 62429624 then (if q < 61682089 then (q == 61679187) else (if q < 61849285 then (q == 61682089) else (q == 61849285))) else (if q < 62694477 then (q == 62429624) else (if q < 62861673 then (q == 62694477) else (q == 62861673))))) else (if q < 65409003 then (if q < 64328327 then (if q < 63442012 then (q == 63213551) else (if q < 63646178 then (q == 63442012) else (q == 63646178))) else (if q < 64661468 then (q == 64328327) else (if q < 64828664 then (q == 64661468) else (q == 64828664)))) else (if q < 69391515 then (if q < 66412136 then (q == 65409003) else (if q < 67424524 then (q == 66412136) else (q == 67424524))) else (if q < 71132094 then (if q < 69949608 then (q == 69391515) else (q == 69949608)) else (if q < 75694945 then (q == 71132094) else (q == 75694945))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 253275889 48828649 hit4) (upCost.drop 0) 4 44916945 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 28) 3 75694945 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 28) 2 53305656 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 27) 3 75694945 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 28) 3 75694945 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 28) 3 75694945 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 27) 2 53327575 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 26) 3 75694945 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 27) 3 75694945 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 27) 3 75694945 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 26) 2 53340019 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 25) 3 75694945 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 26) 3 75694945 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 26) 3 75694945 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 25) 2 53383985 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 24) 3 75694945 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 25) 3 75694945 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 25) 3 75694945 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 24) 2 53419436 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 23) 3 75694945 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 24) 3 75694945 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 24) 3 75694945 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 23) 2 53483119 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 22) 3 75694945 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 23) 3 75694945 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 23) 3 75694945 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 22) 2 53590565 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 21) 3 75694945 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 22) 3 75694945 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 22) 3 75694945 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 21) 2 53655278 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 20) 3 75694945 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 21) 3 75694945 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 21) 3 75694945 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 20) 2 53690655 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 19) 3 75694945 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 20) 3 75694945 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 20) 3 75694945 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 19) 2 53767858 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 18) 3 75694945 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 19) 3 75694945 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 19) 3 75694945 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 18) 2 53809852 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 17) 3 75694945 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 18) 3 75694945 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 18) 3 75694945 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 17) 2 53901057 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 16) 3 75694945 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 17) 3 75694945 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 17) 3 75694945 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 16) 2 54305629 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 15) 3 75694945 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 16) 3 75694945 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 16) 3 75694945 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 15) 2 54448776 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 14) 3 75694945 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 15) 3 75694945 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 15) 3 75694945 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 14) 2 54689507 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 13) 3 75694945 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 14) 3 75694945 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 14) 3 75694945 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 13) 2 54777114 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 12) 3 75694945 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 13) 3 75694945 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 13) 3 75694945 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 12) 2 55275378 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 11) 3 75694945 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 12) 3 75694945 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 12) 3 75694945 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 11) 2 55387883 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 10) 3 75694945 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 11) 3 75694945 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 11) 3 75694945 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 10) 2 55753248 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 9) 3 75694945 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 10) 3 75694945 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 10) 3 75694945 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 9) 2 56162992 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 8) 3 75694945 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 9) 3 75694945 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 9) 3 75694945 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 9) 2 56462511 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 9) 1 36930558 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 8) 2 56462511 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 9) 2 56462511 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 9) 2 56462511 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 7) 3 75694945 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 8) 3 75694945 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 8) 3 75694945 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 9) 2 56953964 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 9) 1 37422011 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 8) 2 56953964 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 9) 2 56953964 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 9) 2 56953964 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 8) 1 37721530 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 7) 2 56953964 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 8) 2 56953964 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 8) 2 56953964 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 6) 3 75694945 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 7) 3 75694945 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 7) 3 75694945 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 9) 2 57499300 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 9) 1 37967347 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 8) 2 57499300 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 9) 2 57499300 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 9) 2 57499300 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 8) 1 38266866 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 7) 2 57499300 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 8) 2 57499300 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 8) 2 57499300 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 7) 1 38758319 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 6) 2 57499300 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 7) 2 57499300 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 7) 2 57499300 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 5) 3 75694945 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 6) 3 75694945 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 6) 3 75694945 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 9) 2 57693706 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 9) 1 38161753 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 8) 2 57693706 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 9) 2 57693706 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 9) 2 57693706 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 8) 1 38461272 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 7) 2 57693706 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 8) 2 57693706 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 8) 2 57693706 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 7) 1 38952725 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 6) 2 57693706 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 7) 2 57693706 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 7) 2 57693706 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 6) 1 39498061 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 5) 2 57693706 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 6) 2 57693706 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 6) 2 57693706 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 4) 3 75694945 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 5) 3 75694945 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 5) 3 75694945 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 9) 2 58766957 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 9) 1 39235004 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 8) 2 58766957 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 9) 2 58766957 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 9) 2 58766957 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 8) 1 39534523 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 7) 2 58766957 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 8) 2 58766957 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 8) 2 58766957 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 7) 1 40025976 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 6) 2 58766957 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 7) 2 58766957 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 7) 2 58766957 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 6) 1 40571312 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 5) 2 58766957 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 6) 2 58766957 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 6) 2 58766957 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 5) 1 40765718 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 4) 2 58766957 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 5) 2 58766957 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 5) 2 58766957 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 3) 3 75694945 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 4) 3 75694945 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 4) 3 75694945 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 9) 2 59002893 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 9) 1 39470940 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 8) 2 59002893 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 9) 2 59002893 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 9) 2 59002893 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 8) 1 39770459 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 7) 2 59002893 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 8) 2 59002893 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 8) 2 59002893 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 7) 1 40261912 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 6) 2 59002893 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 7) 2 59002893 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 7) 2 59002893 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 6) 1 40807248 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 5) 2 59002893 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 6) 2 59002893 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 6) 2 59002893 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 5) 1 41001654 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 4) 2 59002893 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 5) 2 59002893 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 5) 2 59002893 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 4) 1 42074905 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 3) 2 59002893 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 4) 2 59002893 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 4) 2 59002893 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 2) 3 75694945 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 3) 3 75694945 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 3) 3 75694945 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 9) 2 59497270 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 9) 1 39965317 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 8) 2 59497270 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 9) 2 59497270 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 9) 2 59497270 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 8) 1 40264836 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 7) 2 59497270 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 8) 2 59497270 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 8) 2 59497270 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 7) 1 40756289 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 6) 2 59497270 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 7) 2 59497270 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 7) 2 59497270 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 6) 1 41301625 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 5) 2 59497270 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 6) 2 59497270 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 6) 2 59497270 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 5) 1 41496031 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 4) 2 59497270 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 5) 2 59497270 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 5) 2 59497270 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 4) 1 42569282 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 3) 2 59497270 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 4) 2 59497270 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 4) 2 59497270 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 3) 1 42805218 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 2) 2 59497270 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 3) 2 59497270 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 3) 2 59497270 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 1) 3 75694945 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 2) 3 75694945 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 2) 3 75694945 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 9) 2 59756023 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 9) 1 40224070 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 8) 2 59756023 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 9) 2 59756023 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 9) 2 59756023 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 8) 1 40523589 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 7) 2 59756023 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 8) 2 59756023 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 8) 2 59756023 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 7) 1 41015042 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 6) 2 59756023 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 7) 2 59756023 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 7) 2 59756023 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 6) 1 41560378 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 5) 2 59756023 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 6) 2 59756023 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 6) 2 59756023 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 5) 1 41754784 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 4) 2 59756023 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 5) 2 59756023 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 5) 2 59756023 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 4) 1 42828035 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 3) 2 59756023 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 4) 2 59756023 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 4) 2 59756023 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 3) 1 43063971 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 2) 2 59756023 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 3) 2 59756023 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 3) 2 59756023 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 2) 1 43558348 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 1) 2 59756023 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 2) 2 59756023 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 2) 2 59756023 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 75694945 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 1) 3 75694945 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 1) 3 75694945 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 253275889 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 253275889 93745594 3 4 48828649 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([15938922,16197675,16692052] : List ℕ).toFinset downCost.toFinset 3 16692052 48828649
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := SparseExchangePoints.answer
