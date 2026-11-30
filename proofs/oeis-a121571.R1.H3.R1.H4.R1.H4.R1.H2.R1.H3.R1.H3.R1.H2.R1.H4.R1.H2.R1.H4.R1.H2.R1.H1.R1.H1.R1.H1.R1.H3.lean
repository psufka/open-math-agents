import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 245652804+101368679 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 33695276 then (if q < 30166738 then (if q < 28875871 then (if q < 28199747 then (if q < 27903897 then (if q < 27863483 then (q == 27641654) else (if q < 27885196 then (q == 27863483) else (q == 27885196))) else (if q < 27971286 then (q == 27903897) else (if q < 27972185 then (q == 27971286) else (q == 27972185)))) else (if q < 28404234 then (if q < 28228426 then (q == 28199747) else (if q < 28237038 then (q == 28228426) else (q == 28237038))) else (if q < 28634698 then (q == 28404234) else (if q < 28786519 then (q == 28634698) else (q == 28786519))))) else (if q < 29419203 then (if q < 29153772 then (if q < 28983674 then (q == 28875871) else (if q < 28984573 then (q == 28983674) else (q == 28984573))) else (if q < 29240814 then (q == 29153772) else (if q < 29382233 then (q == 29240814) else (q == 29382233)))) else (if q < 29870888 then (if q < 29438044 then (q == 29419203) else (if q < 29798907 then (q == 29438044) else (q == 29798907))) else (if q < 29987706 then (if q < 29969005 then (q == 29870888) else (q == 29969005)) else (if q < 30166160 then (q == 29987706) else (q == 30166160)))))) else (if q < 31954697 then (if q < 31067483 then (if q < 30601689 then (if q < 30428981 then (q == 30166738) else (if q < 30431591 then (q == 30428981) else (q == 30431591))) else (if q < 30842862 then (q == 30601689) else (if q < 30981393 then (q == 30842862) else (q == 30981393)))) else (if q < 31611467 then (if q < 31179126 then (q == 31067483) else (if q < 31349224 then (q == 31179126) else (q == 31349224))) else (if q < 31749632 then (if q < 31614077 then (q == 31611467) else (q == 31614077)) else (if q < 31765898 then (q == 31749632) else (q == 31765898))))) else (if q < 32515400 then (if q < 32361612 then (if q < 32182259 then (q == 31954697) else (if q < 32249969 then (q == 32182259) else (q == 32249969))) else (if q < 32448047 then (q == 32361612) else (if q < 32512790 then (q == 32448047) else (q == 32512790)))) else (if q < 33197549 then (if q < 32948384 then (q == 32515400) else (if q < 32967085 then (q == 32948384) else (q == 32967085))) else (if q < 33364745 then (if q < 33262935 then (q == 33197549) else (q == 33262935)) else (if q < 33525178 then (q == 33364745) else (q == 33525178))))))) else (if q < 38260737 then (if q < 35492169 then (if q < 34531856 then (if q < 33945084 then (if q < 33697886 then (q == 33695276) else (if q < 33716623 then (q == 33697886) else (q == 33716623))) else (if q < 34149250 then (q == 33945084) else (if q < 34445421 then (q == 34149250) else (q == 34445421)))) else (if q < 35161638 then (if q < 34707664 then (q == 34531856) else (if q < 34729011 then (q == 34707664) else (q == 34729011))) else (if q < 35164540 then (q == 35161638) else (if q < 35331736 then (q == 35164540) else (q == 35331736))))) else (if q < 36674655 then (if q < 36174318 then (if q < 35544244 then (q == 35492169) else (if q < 35912075 then (q == 35544244) else (q == 35912075))) else (if q < 36176928 then (q == 36174318) else (if q < 36344124 then (q == 36176928) else (q == 36344124)))) else (if q < 37245447 then (if q < 36812820 then (q == 36674655) else (if q < 36924463 then (q == 36812820) else (q == 36924463))) else (if q < 37927596 then (if q < 37511235 then (q == 37245447) else (q == 37511235)) else (if q < 38258127 then (q == 37927596) else (q == 38258127)))))) else (if q < 43548877 then (if q < 40906975 then (if q < 39270515 then (if q < 38427933 then (q == 38260737) else (if q < 39008272 then (q == 38427933) else (q == 39008272))) else (if q < 39894587 then (q == 39270515) else (if q < 40452680 then (q == 39894587) else (q == 40452680)))) else (if q < 41635166 then (if q < 41237506 then (q == 40906975) else (if q < 41465068 then (q == 41237506) else (q == 41465068))) else (if q < 42990784 then (if q < 42647554 then (q == 41635166) else (q == 42647554)) else (if q < 43432059 then (q == 42990784) else (q == 43432059))))) else (if q < 46698354 then (if q < 45515868 then (if q < 44614545 then (q == 43548877) else (if q < 44731363 then (q == 44614545) else (q == 44731363))) else (if q < 46198017 then (q == 45515868) else (if q < 46528256 then (q == 46198017) else (q == 46528256)))) else (if q < 49177396 then (if q < 47210405 then (q == 46698354) else (if q < 47710742 then (q == 47210405) else (q == 47710742))) else (if q < 51261205 then (if q < 49294214 then (q == 49177396) else (q == 49294214)) else (if q < 52273593 then (q == 51261205) else (q == 52273593))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 245652804 27488478 hit6) (upCost.drop 0) 6 73880201 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 5) 3 52273593 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 5) 2 40863832 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 4) 3 52273593 0 = false := by
  change scan (hit6) (11409761 :: downCost.drop 5) 3 52273593 0 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 5) 3 52273593 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 4) 2 41258918 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 3) 3 52273593 0 = false := by
  change scan (hit6) (11014675 :: downCost.drop 4) 3 52273593 0 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 4) 3 52273593 0
    (by decide) (by decide) down6Chunk2 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 3) 2 42080739 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 2) 3 52273593 0 = false := by
  change scan (hit6) (10192854 :: downCost.drop 3) 3 52273593 0 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 3) 3 52273593 0
    (by decide) (by decide) down6Chunk4 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 5) 2 43395377 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 5) 1 31985616 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 4) 2 43395377 8878216 = false := by
  change scan (hit6) (11409761 :: downCost.drop 5) 2 43395377 8878216 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 5) 2 43395377 8878216
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 4) 1 32380702 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 3) 2 43395377 8878216 = false := by
  change scan (hit6) (11014675 :: downCost.drop 4) 2 43395377 8878216 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 4) 2 43395377 8878216
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 3) 1 33202523 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 2) 2 43395377 8878216 = false := by
  change scan (hit6) (10192854 :: downCost.drop 3) 2 43395377 8878216 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 3) 2 43395377 8878216
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 1) 3 52273593 0 = false := by
  change scan (hit6) (8878216 :: downCost.drop 2) 3 52273593 0 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 2) 3 52273593 0
    (by decide) (by decide) down6Chunk6 down6Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 6) 2 43856185 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 6) 1 31686989 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 5) 2 43856185 8417408 = false := by
  change scan (hit6) (12169196 :: downCost.drop 6) 2 43856185 8417408 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 6) 2 43856185 8417408
    (by decide) (by decide) down6Chunk15 down6Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 5) 1 32446424 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 4) 2 43856185 8417408 = false := by
  change scan (hit6) (11409761 :: downCost.drop 5) 2 43856185 8417408 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 5) 2 43856185 8417408
    (by decide) (by decide) down6Chunk17 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 4) 1 32841510 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 3) 2 43856185 8417408 = false := by
  change scan (hit6) (11014675 :: downCost.drop 4) 2 43856185 8417408 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 4) 2 43856185 8417408
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 3) 1 33663331 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 2) 2 43856185 8417408 = false := by
  change scan (hit6) (10192854 :: downCost.drop 3) 2 43856185 8417408 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 3) 2 43856185 8417408
    (by decide) (by decide) down6Chunk21 down6Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 2) 1 34977969 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 1) 2 43856185 8417408 = false := by
  change scan (hit6) (8878216 :: downCost.drop 2) 2 43856185 8417408 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 2) 2 43856185 8417408
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 3 52273593 0 = false := by
  change scan (hit6) (8417408 :: downCost.drop 1) 3 52273593 0 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 1) 3 52273593 0
    (by decide) (by decide) down6Chunk14 down6Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 245652804 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 245652804 101368679 3 6 27488478 49095086 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([8417408,8878216,10192854] : List ℕ).toFinset downCost.toFinset 3 10192854 27488478
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293,14538723,16505714] : List ℕ).toFinset upCost.toFinset 6 16505714 49095086
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up6
  · simpa only [List.drop_zero] using down6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := SparseExchangePoints.answer
