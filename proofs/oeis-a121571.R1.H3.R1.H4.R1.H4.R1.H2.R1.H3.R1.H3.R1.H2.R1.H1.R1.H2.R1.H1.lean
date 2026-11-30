import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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



private def downCost : List ℕ := [0,656109,2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [293145297,293784923,293951818,296209826,296391046,296967323,297117031,297440133,297852077,298297341,298446465,300821654]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+61760186 := by decide +kernel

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
private def hit1 (q : ℕ) : Bool := (if q < 36565727 then (if q < 17807095 then (if q < 11319181 then (if q < 4940787 then (if q < 1608679 then (if q < 969053 then (if q < 610200 then (q == 198256) else (q == 610200)) else (if q < 1055464 then (q == 969053) else (if q < 1204588 then (q == 1055464) else (q == 1204588)))) else (if q < 4033582 then (if q < 1775574 then (q == 1608679) else (if q < 3579777 then (q == 1775574) else (q == 3579777))) else (if q < 4214802 then (q == 4033582) else (if q < 4791079 then (q == 4214802) else (q == 4791079))))) else (if q < 7987073 then (if q < 6121097 then (if q < 5263889 then (q == 4940787) else (if q < 5675833 then (q == 5263889) else (q == 5675833))) else (if q < 6270221 then (q == 6121097) else (if q < 7347447 then (q == 6270221) else (q == 7347447)))) else (if q < 10411976 then (if q < 8153968 then (q == 7987073) else (if q < 8645410 then (q == 8153968) else (q == 8645410))) else (if q < 10593196 then (q == 10411976) else (if q < 11169473 then (q == 10593196) else (q == 11169473)))))) else (if q < 15105318 then (if q < 12499491 then (if q < 11859569 then (if q < 11642283 then (q == 11319181) else (q == 11642283)) else (if q < 12054227 then (q == 11859569) else (if q < 12499195 then (q == 12054227) else (q == 12499195)))) else (if q < 14742566 then (if q < 12648615 then (q == 12499491) else (if q < 12666090 then (q == 12648615) else (q == 12666090))) else (if q < 14924098 then (q == 14742566) else (if q < 15023804 then (q == 14924098) else (q == 15023804))))) else (if q < 16154405 then (if q < 15681595 then (if q < 15382192 then (q == 15105318) else (if q < 15549087 then (q == 15382192) else (q == 15549087))) else (if q < 15831303 then (q == 15681595) else (if q < 16147384 then (q == 15831303) else (q == 16147384)))) else (if q < 16953905 then (if q < 16566349 then (q == 16154405) else (if q < 16787010 then (q == 16566349) else (q == 16787010))) else (if q < 17011613 then (q == 16953905) else (if q < 17160737 then (q == 17011613) else (q == 17160737))))))) else (if q < 26061506 then (if q < 20043734 then (if q < 19211913 then (if q < 18564592 then (if q < 17988315 then (q == 17807095) else (q == 17988315)) else (if q < 18714300 then (q == 18564592) else (if q < 19037402 then (q == 18714300) else (q == 19037402)))) else (if q < 19535926 then (if q < 19393133 then (q == 19211913) else (if q < 19449346 then (q == 19393133) else (q == 19449346))) else (if q < 19894610 then (q == 19535926) else (if q < 19969410 then (q == 19894610) else (q == 19969410))))) else (if q < 22418923 then (if q < 20854164 then (if q < 20119118 then (q == 20043734) else (if q < 20442220 then (q == 20119118) else (q == 20442220))) else (if q < 21299428 then (q == 20854164) else (if q < 21448552 then (q == 21299428) else (q == 21448552)))) else (if q < 23622278 then (if q < 22815757 then (q == 22418923) else (if q < 23455383 then (q == 22815757) else (q == 23455383))) else (if q < 23823741 then (q == 23622278) else (if q < 25880286 then (q == 23823741) else (q == 25880286)))))) else (if q < 29787777 then (if q < 27181654 then (if q < 26637783 then (if q < 26542028 then (q == 26061506) else (q == 26542028)) else (if q < 26787491 then (q == 26637783) else (if q < 27110593 then (q == 26787491) else (q == 27110593)))) else (if q < 27967801 then (if q < 27348549 then (q == 27181654) else (if q < 27522537 then (q == 27348549) else (q == 27522537))) else (if q < 28116925 then (q == 27967801) else (if q < 29606557 then (q == 28116925) else (q == 29606557))))) else (if q < 31694072 then (if q < 30513762 then (if q < 30364054 then (q == 29787777) else (if q < 30492114 then (q == 30364054) else (q == 30492114))) else (if q < 30836864 then (q == 30513762) else (if q < 31248808 then (q == 30836864) else (q == 31248808)))) else (if q < 34481918 then (if q < 31843196 then (q == 31694072) else (if q < 34218385 then (q == 31843196) else (q == 34218385))) else (if q < 35121544 then (q == 34481918) else (if q < 35288439 then (q == 35121544) else (q == 35288439)))))))) else (if q < 46655057 then (if q < 40860563 then (if q < 39188698 then (if q < 37727667 then (if q < 37372248 then (if q < 37205353 then (q == 36565727) else (q == 37205353)) else (if q < 37546447 then (q == 37372248) else (if q < 37578115 then (q == 37546447) else (q == 37578115)))) else (if q < 38384636 then (if q < 38217741 then (q == 37727667) else (if q < 38303944 then (q == 38217741) else (q == 38303944))) else (if q < 38453652 then (q == 38384636) else (if q < 38776754 then (q == 38453652) else (q == 38776754))))) else (if q < 40184732 then (if q < 39633962 then (if q < 39545106 then (q == 39188698) else (if q < 39630256 then (q == 39545106) else (q == 39630256))) else (if q < 39783086 then (q == 39633962) else (if q < 39811476 then (q == 39783086) else (q == 39811476)))) else (if q < 40537461 then (if q < 40351627 then (q == 40184732) else (if q < 40387753 then (q == 40351627) else (q == 40387753))) else (if q < 40642644 then (q == 40537461) else (if q < 40823864 then (q == 40642644) else (q == 40823864)))))) else (if q < 42790855 then (if q < 41866895 then (if q < 41400141 then (if q < 41272507 then (q == 40860563) else (q == 41272507)) else (if q < 41549849 then (q == 41400141) else (if q < 41717771 then (q == 41549849) else (q == 41717771)))) else (if q < 42284895 then (if q < 41872951 then (q == 41866895) else (if q < 42158275 then (q == 41872951) else (q == 42158275))) else (if q < 42609635 then (q == 42284895) else (if q < 42730159 then (q == 42609635) else (q == 42730159))))) else (if q < 44251886 then (if q < 43516840 then (if q < 42879283 then (q == 42790855) else (if q < 43367132 then (q == 42879283) else (q == 43367132))) else (if q < 43839942 then (q == 43516840) else (if q < 44242084 then (q == 43839942) else (q == 44242084)))) else (if q < 45254472 then (if q < 44697150 then (q == 44251886) else (if q < 44846274 then (q == 44697150) else (q == 44846274))) else (if q < 45848536 then (q == 45254472) else (if q < 46488162 then (q == 45848536) else (q == 46488162))))))) else (if q < 53653074 then (if q < 50637569 then (if q < 49820270 then (if q < 48913065 then (if q < 47221463 then (q == 46655057) else (q == 47221463)) else (if q < 49094285 then (q == 48913065) else (if q < 49670562 then (q == 49094285) else (q == 49670562)))) else (if q < 50470674 then (if q < 49831048 then (q == 49820270) else (if q < 50143372 then (q == 49831048) else (q == 50143372))) else (if q < 50555316 then (q == 50470674) else (if q < 50578583 then (q == 50555316) else (q == 50578583))))) else (if q < 52666126 then (if q < 51218209 then (if q < 51000580 then (q == 50637569) else (if q < 51149704 then (q == 51000580) else (q == 51149704))) else (if q < 51385104 then (q == 51218209) else (if q < 52026500 then (q == 51385104) else (q == 52026500)))) else (if q < 53076797 then (if q < 52833021 then (q == 52666126) else (if q < 52895577 then (q == 52833021) else (q == 52895577))) else (if q < 53524893 then (q == 53076797) else (if q < 53643112 then (q == 53524893) else (q == 53643112)))))) else (if q < 55285363 then (if q < 54550317 then (if q < 54125884 then (if q < 53802782 then (q == 53653074) else (if q < 53824332 then (q == 53802782) else (q == 53824332))) else (if q < 54400609 then (q == 54125884) else (if q < 54537828 then (q == 54400609) else (q == 54537828)))) else (if q < 55091029 then (if q < 54873419 then (q == 54550317) else (if q < 54983092 then (q == 54873419) else (q == 54983092))) else (if q < 55132216 then (q == 55091029) else (if q < 55272249 then (q == 55132216) else (q == 55272249))))) else (if q < 56733280 then (if q < 55879751 then (if q < 55730627 then (q == 55285363) else (if q < 55848526 then (q == 55730627) else (q == 55848526))) else (if q < 55998234 then (q == 55879751) else (if q < 56321336 then (q == 55998234) else (q == 56321336)))) else (if q < 57507405 then (if q < 57178544 then (q == 56733280) else (if q < 57327668 then (q == 57178544) else (q == 57327668))) else (if q < 58254940 then (q == 57507405) else (if q < 59702857 then (q == 58254940) else (q == 59702857)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up1 : scan (rejectedDemand queries 239061468 0 hit1) (upCost.drop 0) 1 61760186 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down1 : scan (hit1) (downCost.drop 0) 1 59702857 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 61760186 1 1 0 2057329 downCost upCost queries hit1 downOrder upOrder qBound
  · exact floor ([0] : List ℕ).toFinset downCost.toFinset 1 0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329] : List ℕ).toFinset upCost.toFinset 1 2057329 2057329
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up1
  · simpa only [List.drop_zero] using down1
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def hit2 (q : ℕ) : Bool := (if q < 20117032 then (if q < 10441866 then (if q < 4997203 then (if q < 2817012 then (if q < 1875031 then (if q < 1301381 then (if q < 1046490 then (if q < 843469 then (if q < 709556 then (q == 688006) else (if q < 840309 then (q == 709556) else (q == 840309))) else (if q < 1010364 then (q == 843469) else (if q < 1011108 then (q == 1010364) else (q == 1011108)))) else (if q < 1252253 then (if q < 1142872 then (q == 1046490) else (if q < 1196198 then (q == 1142872) else (q == 1196198))) else (if q < 1285833 then (q == 1252253) else (if q < 1292580 then (q == 1285833) else (q == 1292580))))) else (if q < 1608661 then (if q < 1482601 then (if q < 1423052 then (q == 1301381) else (if q < 1435541 then (q == 1423052) else (q == 1435541))) else (if q < 1519300 then (q == 1482601) else (if q < 1522448 then (q == 1519300) else (q == 1522448)))) else (if q < 1697517 then (if q < 1615682 then (q == 1608661) else (if q < 1693811 then (q == 1615682) else (q == 1693811))) else (if q < 1846641 then (if q < 1758643 then (q == 1697517) else (q == 1758643)) else (if q < 1868316 then (q == 1846641) else (q == 1868316)))))) else (if q < 2357903 then (if q < 2058878 then (if q < 2017440 then (if q < 1931244 then (q == 1875031) else (if q < 1976253 then (q == 1931244) else (q == 1976253))) else (if q < 2017824 then (q == 2017440) else (if q < 2027626 then (q == 2017824) else (q == 2027626)))) else (if q < 2176683 then (if q < 2157473 then (q == 2058878) else (if q < 2170587 then (q == 2157473) else (q == 2170587))) else (if q < 2208586 then (q == 2176683) else (if q < 2248287 then (q == 2208586) else (q == 2248287))))) else (if q < 2531688 then (if q < 2451308 then (if q < 2376508 then (q == 2357903) else (if q < 2415182 then (q == 2376508) else (q == 2415182))) else (if q < 2472890 then (q == 2451308) else (if q < 2525632 then (q == 2472890) else (q == 2525632)))) else (if q < 2622014 then (if q < 2601016 then (q == 2531688) else (if q < 2615851 then (q == 2601016) else (q == 2615851))) else (if q < 2733750 then (if q < 2706199 then (q == 2622014) else (q == 2706199)) else (if q < 2764975 then (q == 2733750) else (q == 2764975))))))) else (if q < 3842201 then (if q < 3268372 then (if q < 2950313 then (if q < 2924118 then (if q < 2883458 then (q == 2817012) else (if q < 2887419 then (q == 2883458) else (q == 2887419))) else (if q < 2934180 then (q == 2924118) else (if q < 2943632 then (q == 2934180) else (q == 2943632)))) else (if q < 3094666 then (if q < 3030212 then (q == 2950313) else (if q < 3083888 then (q == 3030212) else (q == 3083888))) else (if q < 3206560 then (q == 3094666) else (if q < 3213846 then (q == 3206560) else (q == 3213846))))) else (if q < 3538020 then (if q < 3406990 then (if q < 3336062 then (q == 3268372) else (if q < 3388896 then (q == 3336062) else (q == 3388896))) else (if q < 3449592 then (q == 3406990) else (if q < 3463696 then (q == 3449592) else (q == 3463696)))) else (if q < 3624276 then (if q < 3613404 then (q == 3538020) else (if q < 3618504 then (q == 3613404) else (q == 3618504))) else (if q < 3781326 then (if q < 3734292 then (q == 3624276) else (q == 3734292)) else (if q < 3818934 then (q == 3781326) else (q == 3818934)))))) else (if q < 4348450 then (if q < 4025869 then (if q < 3930450 then (if q < 3853472 then (q == 3842201) else (if q < 3901187 then (q == 3853472) else (q == 3901187))) else (if q < 3936506 then (q == 3930450) else (if q < 4020367 then (q == 3936506) else (q == 4020367)))) else (if q < 4212892 then (if q < 4063768 then (q == 4025869) else (if q < 4175577 then (q == 4063768) else (q == 4175577))) else (if q < 4263902 then (if q < 4221830 then (q == 4212892) else (q == 4221830)) else (if q < 4264198 then (q == 4263902) else (q == 4264198))))) else (if q < 4648722 then (if q < 4430797 then (if q < 4392629 then (q == 4348450) else (if q < 4413322 then (q == 4392629) else (q == 4413322))) else (if q < 4481827 then (q == 4430797) else (if q < 4498679 then (q == 4481827) else (q == 4498679)))) else (if q < 4854410 then (if q < 4673190 then (q == 4648722) else (if q < 4793714 then (q == 4673190) else (q == 4793714))) else (if q < 4910623 then (if q < 4900821 then (q == 4854410) else (q == 4900821)) else (if q < 4942838 then (q == 4910623) else (q == 4942838)))))))) else (if q < 7912091 then (if q < 6788511 then (if q < 6096639 then (if q < 5505011 then (if q < 5297655 then (if q < 5140164 then (q == 4997203) else (if q < 5290118 then (q == 5140164) else (q == 5290118))) else (if q < 5355887 then (q == 5297655) else (if q < 5430687 then (q == 5355887) else (q == 5430687)))) else (if q < 5913209 then (if q < 5580395 then (q == 5505011) else (if q < 5903497 then (q == 5580395) else (q == 5903497))) else (if q < 5929744 then (q == 5913209) else (if q < 5937281 then (q == 5929744) else (q == 5937281))))) else (if q < 6315441 then (if q < 6278375 then (if q < 6104176 then (q == 6096639) else (if q < 6159195 then (q == 6104176) else (q == 6159195))) else (if q < 6305639 then (q == 6278375) else (if q < 6310043 then (q == 6305639) else (q == 6310043)))) else (if q < 6507273 then (if q < 6340415 then (q == 6315441) else (if q < 6459595 then (q == 6340415) else (q == 6459595))) else (if q < 6688805 then (if q < 6588081 then (q == 6507273) else (q == 6588081)) else (if q < 6760705 then (q == 6688805) else (q == 6760705)))))) else (if q < 7313794 then (if q < 6949669 then (if q < 6909829 then (if q < 6870025 then (q == 6788511) else (if q < 6906730 then (q == 6870025) else (q == 6906730))) else (if q < 6916692 then (q == 6909829) else (if q < 6940117 then (q == 6916692) else (q == 6940117)))) else (if q < 7087950 then (if q < 7035872 then (q == 6949669) else (if q < 7066400 then (q == 7035872) else (q == 7066400))) else (if q < 7146899 then (if q < 7116564 then (q == 7087950) else (q == 7116564)) else (if q < 7185580 then (q == 7146899) else (q == 7185580))))) else (if q < 7596010 then (if q < 7446302 then (if q < 7318027 then (q == 7313794) else (if q < 7389502 then (q == 7318027) else (q == 7389502))) else (if q < 7508682 then (q == 7446302) else (if q < 7579743 then (q == 7508682) else (q == 7579743)))) else (if q < 7746638 then (if q < 7606788 then (q == 7596010) else (if q < 7664227 then (q == 7606788) else (q == 7664227))) else (if q < 7813935 then (if q < 7801446 then (q == 7746638) else (q == 7801446)) else (if q < 7880200 then (q == 7813935) else (q == 7880200))))))) else (if q < 9023926 then (if q < 8395834 then (if q < 8277034 then (if q < 8137037 then (if q < 7919112 then (q == 7912091) else (if q < 7920626 then (q == 7919112) else (q == 7920626))) else (if q < 8246414 then (q == 8137037) else (if q < 8246710 then (q == 8246414) else (q == 8246710)))) else (if q < 8354647 then (if q < 8331056 then (q == 8277034) else (if q < 8354323 then (q == 8331056) else (q == 8354323))) else (if q < 8362184 then (q == 8354647) else (if q < 8365890 then (q == 8362184) else (q == 8365890))))) else (if q < 8551717 then (if q < 8535867 then (if q < 8413309 then (q == 8395834) else (if q < 8515014 then (q == 8413309) else (q == 8515014))) else (if q < 8543404 then (q == 8535867) else (if q < 8548981 then (q == 8543404) else (q == 8548981)))) else (if q < 8916660 then (if q < 8718612 then (q == 8551717) else (if q < 8776320 then (q == 8718612) else (q == 8776320))) else (if q < 8993949 then (if q < 8925444 then (q == 8916660) else (q == 8925444)) else (if q < 8994245 then (q == 8993949) else (q == 8994245)))))) else (if q < 9592491 then (if q < 9261852 then (if q < 9119681 then (if q < 9083555 then (q == 9023926) else (if q < 9112144 then (q == 9083555) else (q == 9112144))) else (if q < 9143369 then (q == 9119681) else (if q < 9160844 then (q == 9143369) else (q == 9160844)))) else (if q < 9374572 then (if q < 9269389 then (q == 9261852) else (if q < 9285018 then (q == 9269389) else (q == 9285018))) else (if q < 9571802 then (if q < 9555792 then (q == 9374572) else (q == 9555792)) else (if q < 9584954 then (q == 9571802) else (q == 9584954))))) else (if q < 10004435 then (if q < 9802240 then (if q < 9663552 then (q == 9592491) else (if q < 9753022 then (q == 9663552) else (q == 9753022))) else (if q < 9830447 then (q == 9802240) else (if q < 9996898 then (q == 9830447) else (q == 9996898)))) else (if q < 10132069 then (if q < 10004646 then (q == 10004435) else (if q < 10036314 then (q == 10004646) else (q == 10036314))) else (if q < 10281777 then (if q < 10185866 then (q == 10132069) else (q == 10185866)) else (if q < 10329299 then (q == 10281777) else (q == 10329299))))))))) else (if q < 14325094 then (if q < 12241285 then (if q < 11296306 then (if q < 10771023 then (if q < 10598823 then (if q < 10479007 then (if q < 10442162 then (q == 10441866) else (if q < 10449699 then (q == 10442162) else (q == 10449699))) else (if q < 10489785 then (q == 10479007) else (if q < 10591286 then (q == 10489785) else (q == 10591286)))) else (if q < 10671317 then (if q < 10604879 then (q == 10598823) else (if q < 10608761 then (q == 10604879) else (q == 10608761))) else (if q < 10675940 then (q == 10671317) else (if q < 10762143 then (q == 10675940) else (q == 10762143))))) else (if q < 10976620 then (if q < 10852537 then (if q < 10802109 then (q == 10771023) else (if q < 10842835 then (q == 10802109) else (q == 10842835))) else (if q < 10890203 then (q == 10852537) else (if q < 10911851 then (q == 10890203) else (q == 10911851)))) else (if q < 11157840 then (if q < 11016823 then (q == 10976620) else (if q < 11129411 then (q == 11016823) else (q == 11129411))) else (if q < 11234953 then (if q < 11214053 then (q == 11157840) else (q == 11214053)) else (if q < 11237320 then (q == 11234953) else (q == 11237320)))))) else (if q < 11734117 then (if q < 11518558 then (if q < 11418852 then (if q < 11300633 then (q == 11296306) else (if q < 11341563 then (q == 11300633) else (q == 11341563))) else (if q < 11428814 then (q == 11418852) else (if q < 11462087 then (q == 11428814) else (q == 11462087)))) else (if q < 11600072 then (if q < 11522783 then (q == 11518558) else (if q < 11578522 then (q == 11522783) else (q == 11578522))) else (if q < 11646897 then (if q < 11611211 then (q == 11600072) else (q == 11611211)) else (if q < 11659317 then (q == 11646897) else (q == 11659317))))) else (if q < 12003305 then (if q < 11883825 then (if q < 11808441 then (q == 11734117) else (if q < 11876946 then (q == 11808441) else (q == 11876946))) else (if q < 11894603 then (q == 11883825) else (if q < 11901624 then (q == 11894603) else (q == 11901624)))) else (if q < 12092161 then (if q < 12043841 then (q == 12003305) else (if q < 12088455 then (q == 12043841) else (q == 12088455))) else (if q < 12176349 then (if q < 12099060 then (q == 12092161) else (q == 12099060)) else (if q < 12206927 then (q == 12176349) else (q == 12206927))))))) else (if q < 13100843 then (if q < 12701124 then (if q < 12571870 then (if q < 12313568 then (if q < 12248768 then (q == 12241285) else (if q < 12269675 then (q == 12248768) else (q == 12269675))) else (if q < 12326057 then (q == 12313568) else (if q < 12534229 then (q == 12326057) else (q == 12534229)))) else (if q < 12642931 then (if q < 12618871 then (q == 12571870) else (if q < 12642138 then (q == 12618871) else (q == 12642138))) else (if q < 12649159 then (q == 12642931) else (if q < 12685237 then (q == 12649159) else (q == 12685237))))) else (if q < 12966475 then (if q < 12845952 then (if q < 12758832 then (q == 12701124) else (if q < 12809826 then (q == 12758832) else (q == 12809826))) else (if q < 12866769 then (q == 12845952) else (if q < 12907956 then (q == 12866769) else (q == 12907956)))) else (if q < 12995660 then (if q < 12974012 then (q == 12966475) else (if q < 12983814 then (q == 12974012) else (q == 12983814))) else (if q < 13061103 then (if q < 13047989 then (q == 12995660) else (q == 13047989)) else (if q < 13064135 then (q == 13061103) else (q == 13064135)))))) else (if q < 13655491 then (if q < 13429078 then (if q < 13282063 then (if q < 13213259 then (q == 13100843) else (if q < 13281764 then (q == 13213259) else (q == 13281764))) else (if q < 13318762 then (q == 13282063) else (if q < 13324863 then (q == 13318762) else (q == 13324863)))) else (if q < 13506367 then (if q < 13448659 then (q == 13429078) else (if q < 13491758 then (q == 13448659) else (q == 13491758))) else (if q < 13578202 then (if q < 13554314 then (q == 13506367) else (q == 13554314)) else (if q < 13624266 then (q == 13578202) else (q == 13624266))))) else (if q < 14008048 then (if q < 13773974 then (if q < 13730706 then (q == 13655491) else (if q < 13735534 then (q == 13730706) else (q == 13735534))) else (if q < 13858340 then (q == 13773974) else (if q < 13986400 then (q == 13858340) else (q == 13986400)))) else (if q < 14175970 then (if q < 14090055 then (q == 14008048) else (if q < 14097076 then (q == 14090055) else (q == 14097076))) else (if q < 14301849 then (if q < 14183630 then (q == 14175970) else (q == 14183630)) else (if q < 14311811 then (q == 14301849) else (q == 14311811)))))))) else (if q < 16936974 then (if q < 15532156 then (if q < 14959132 then (if q < 14616474 then (if q < 14483069 then (if q < 14331150 then (q == 14325094) else (if q < 14461519 then (q == 14331150) else (q == 14461519))) else (if q < 14509020 then (q == 14483069) else (if q < 14580464 then (q == 14509020) else (q == 14580464)))) else (if q < 14784621 then (if q < 14729681 then (q == 14616474) else (if q < 14743094 then (q == 14729681) else (q == 14743094))) else (if q < 14896576 then (q == 14784621) else (if q < 14954284 then (q == 14896576) else (q == 14954284))))) else (if q < 15196565 then (if q < 15103408 then (if q < 15059346 then (q == 14959132) else (if q < 15067834 then (q == 15059346) else (q == 15067834))) else (if q < 15140352 then (q == 15103408) else (if q < 15188358 then (q == 15140352) else (q == 15188358)))) else (if q < 15249054 then (if q < 15209054 then (q == 15196565) else (if q < 15220090 then (q == 15209054) else (q == 15220090))) else (if q < 15337482 then (if q < 15283145 then (q == 15249054) else (q == 15283145)) else (if q < 15386985 then (q == 15337482) else (q == 15386985)))))) else (if q < 15975039 then (if q < 15790953 then (if q < 15706667 then (if q < 15588448 then (q == 15532156) else (if q < 15641829 then (q == 15588448) else (q == 15641829))) else (if q < 15716629 then (q == 15706667) else (if q < 15749766 then (q == 15716629) else (q == 15749766)))) else (if q < 15887887 then (if q < 15825331 then (q == 15790953) else (if q < 15866337 then (q == 15825331) else (q == 15866337))) else (if q < 15944100 then (if q < 15930986 then (q == 15887887) else (q == 15930986)) else (if q < 15953391 then (q == 15944100) else (q == 15953391))))) else (if q < 16507263 then (if q < 16298141 then (if q < 16030680 then (q == 15975039) else (if q < 16189439 then (q == 16030680) else (q == 16189439))) else (if q < 16389364 then (q == 16298141) else (if q < 16464164 then (q == 16389364) else (q == 16464164)))) else (if q < 16613872 then (if q < 16538488 then (q == 16507263) else (if q < 16601383 then (q == 16538488) else (q == 16601383))) else (if q < 16700283 then (if q < 16656971 then (q == 16613872) else (q == 16656971)) else (if q < 16710085 then (q == 16700283) else (q == 16710085))))))) else (if q < 18306735 then (if q < 17603442 then (if q < 17195771 then (if q < 17046647 then (if q < 16963816 then (q == 16936974) else (if q < 16980073 then (q == 16963816) else (q == 16980073))) else (if q < 17154584 then (q == 17046647) else (if q < 17155349 then (q == 17154584) else (q == 17155349)))) else (if q < 17348918 then (if q < 17304473 then (q == 17195771) else (if q < 17335804 then (q == 17304473) else (q == 17335804))) else (if q < 17392017 then (q == 17348918) else (if q < 17478597 then (q == 17392017) else (q == 17478597))))) else (if q < 17837281 then (if q < 17770337 then (if q < 17644993 then (q == 17603442) else (if q < 17712671 then (q == 17644993) else (q == 17712671))) else (if q < 17794182 then (q == 17770337) else (if q < 17826213 then (q == 17794182) else (q == 17826213)))) else (if q < 17976204 then (if q < 17912081 then (q == 17837281) else (if q < 17943306 then (q == 17912081) else (q == 17943306))) else (if q < 18061789 then (if q < 17986405 then (q == 17976204) else (q == 17986405)) else (if q < 18166142 then (q == 18061789) else (q == 18166142)))))) else (if q < 19242099 then (if q < 18782725 then (if q < 18552198 then (if q < 18384891 then (q == 18306735) else (if q < 18402490 then (q == 18384891) else (q == 18402490))) else (if q < 18562976 then (q == 18552198) else (if q < 18615830 then (q == 18562976) else (q == 18615830)))) else (if q < 18913677 then (if q < 18796835 then (q == 18782725) else (if q < 18875300 then (q == 18796835) else (q == 18875300))) else (if q < 19113256 then (if q < 18946361 then (q == 18913677) else (q == 18946361)) else (if q < 19202602 then (q == 19113256) else (q == 19202602))))) else (if q < 19679662 then (if q < 19369497 then (if q < 19287244 then (q == 19242099) else (if q < 19310511 then (q == 19287244) else (q == 19310511))) else (if q < 19391223 then (q == 19369497) else (if q < 19570960 then (q == 19391223) else (q == 19570960)))) else (if q < 19943195 then (if q < 19732508 then (q == 19679662) else (if q < 19881632 then (q == 19732508) else (q == 19881632))) else (if q < 20028345 then (if q < 19950137 then (q == 19943195) else (q == 19950137)) else (if q < 20060013 then (q == 20028345) else (q == 20060013)))))))))) else (if q < 34374342 then (if q < 26111273 then (if q < 23188944 then (if q < 22115860 then (if q < 21221953 then (if q < 20749716 then (if q < 20361594 then (if q < 20209565 then (q == 20117032) else (if q < 20318495 then (q == 20209565) else (q == 20318495))) else (if q < 20582821 then (q == 20361594) else (if q < 20699639 then (q == 20582821) else (q == 20699639)))) else (if q < 20866534 then (if q < 20758428 then (q == 20749716) else (if q < 20785842 then (q == 20758428) else (q == 20785842))) else (if q < 20935550 then (q == 20866534) else (if q < 21040733 then (q == 20935550) else (q == 21040733))))) else (if q < 21627505 then (if q < 21398054 then (if q < 21258652 then (q == 21221953) else (if q < 21371264 then (q == 21258652) else (q == 21371264))) else (if q < 21552484 then (q == 21398054) else (if q < 21564949 then (q == 21552484) else (q == 21564949)))) else (if q < 21798230 then (if q < 21670596 then (q == 21627505) else (if q < 21766412 then (q == 21670596) else (q == 21766412))) else (if q < 21947938 then (if q < 21808725 then (q == 21798230) else (q == 21808725)) else (if q < 22027004 then (q == 21947938) else (q == 22027004)))))) else (if q < 22666630 then (if q < 22289247 then (if q < 22264984 then (if q < 22128761 then (q == 22115860) else (if q < 22256821 then (q == 22128761) else (q == 22256821))) else (if q < 22271040 then (q == 22264984) else (if q < 22278469 then (q == 22271040) else (q == 22278469)))) else (if q < 22534710 then (if q < 22375040 then (q == 22289247) else (if q < 22385002 then (q == 22375040) else (q == 22385002))) else (if q < 22556260 then (q == 22534710) else (if q < 22601571 then (q == 22556260) else (q == 22601571))))) else (if q < 23013515 then (if q < 22857812 then (if q < 22682984 then (q == 22666630) else (if q < 22833525 then (q == 22682984) else (q == 22833525))) else (if q < 22928873 then (q == 22857812) else (if q < 23007724 then (q == 22928873) else (q == 23007724)))) else (if q < 23095768 then (if q < 23036782 then (q == 23013515) else (if q < 23039392 then (q == 23036782) else (q == 23039392))) else (if q < 23128248 then (if q < 23124542 then (q == 23095768) else (q == 23124542)) else (if q < 23132537 then (q == 23128248) else (q == 23132537))))))) else (if q < 24580454 then (if q < 23822957 then (if q < 23605347 then (if q < 23282245 then (if q < 23269756 then (q == 23188944) else (if q < 23277372 then (q == 23269756) else (q == 23277372))) else (if q < 23305762 then (q == 23282245) else (if q < 23458779 then (q == 23305762) else (q == 23458779)))) else (if q < 23679018 then (if q < 23607903 then (q == 23605347) else (if q < 23676408 then (q == 23607903) else (q == 23676408))) else (if q < 23715020 then (q == 23679018) else (if q < 23765221 then (q == 23715020) else (q == 23765221))))) else (if q < 24004177 then (if q < 23864144 then (if q < 23843303 then (q == 23822957) else (if q < 23845913 then (q == 23843303) else (q == 23845913))) else (if q < 23882039 then (q == 23864144) else (if q < 23914929 then (q == 23882039) else (q == 23914929)))) else (if q < 24238031 then (if q < 24017291 then (q == 24004177) else (if q < 24031747 then (q == 24017291) else (q == 24031747))) else (if q < 24462555 then (if q < 24354849 then (q == 24238031) else (q == 24354849)) else (if q < 24484699 then (q == 24462555) else (q == 24484699)))))) else (if q < 25291220 then (if q < 25053264 then (if q < 24649975 then (if q < 24611679 then (q == 24580454) else (if q < 24640173 then (q == 24611679) else (q == 24640173))) else (if q < 24730162 then (q == 24649975) else (if q < 24766793 then (q == 24730162) else (q == 24766793)))) else (if q < 25124325 then (if q < 25091533 then (q == 25053264) else (if q < 25095239 then (q == 25091533) else (q == 25095239))) else (if q < 25244363 then (if q < 25212057 then (q == 25124325) else (q == 25212057)) else (if q < 25272753 then (q == 25244363) else (q == 25272753))))) else (if q < 25849030 then (if q < 25465208 then (if q < 25353776 then (q == 25291220) else (if q < 25361181 then (q == 25353776) else (q == 25361181))) else (if q < 25534996 then (q == 25465208) else (if q < 25652561 then (q == 25534996) else (q == 25652561)))) else (if q < 25998738 then (if q < 25910472 then (q == 25849030) else (if q < 25983092 then (q == 25910472) else (q == 25983092))) else (if q < 26101311 then (if q < 26059596 then (q == 25998738) else (q == 26059596)) else (if q < 26103921 then (q == 26101311) else (q == 26103921)))))))) else (if q < 30218359 then (if q < 27730448 then (if q < 26986868 then (if q < 26321840 then (if q < 26260981 then (if q < 26239333 then (q == 26111273) else (if q < 26246625 then (q == 26239333) else (q == 26246625))) else (if q < 26282531 then (q == 26260981) else (if q < 26285141 then (q == 26282531) else (q == 26285141)))) else (if q < 26858808 then (if q < 26584083 then (q == 26321840) else (if q < 26733784 then (q == 26584083) else (q == 26733784))) else (if q < 26861418 then (q == 26858808) else (if q < 26886251 then (q == 26861418) else (q == 26886251))))) else (if q < 27328172 then (if q < 27011126 then (if q < 26996027 then (q == 26986868) else (if q < 27008516 then (q == 26996027) else (q == 27008516))) else (if q < 27053146 then (q == 27011126) else (if q < 27179048 then (q == 27053146) else (q == 27179048)))) else (if q < 27441291 then (if q < 27331618 then (q == 27328172) else (if q < 27334228 then (q == 27331618) else (q == 27334228))) else (if q < 27590415 then (if q < 27549228 then (q == 27441291) else (q == 27549228)) else (if q < 27619552 then (q == 27590415) else (q == 27619552)))))) else (if q < 28970060 then (if q < 28306725 then (if q < 27746172 then (if q < 27736370 then (q == 27730448) else (if q < 27743562 then (q == 27736370) else (q == 27743562))) else (if q < 28188826 then (q == 27746172) else (if q < 28191436 then (q == 28188826) else (q == 28191436)))) else (if q < 28340560 then (if q < 28330434 then (q == 28306725) else (if q < 28337950 then (q == 28330434) else (q == 28337950))) else (if q < 28456433 then (if q < 28434785 then (q == 28340560) else (q == 28434785)) else (if q < 28779535 then (q == 28456433) else (q == 28779535))))) else (if q < 29636743 then (if q < 29311154 then (if q < 29136955 then (q == 28970060) else (if q < 29191479 then (q == 29136955) else (q == 29191479))) else (if q < 29342822 then (q == 29311154) else (if q < 29492374 then (q == 29342822) else (q == 29492374)))) else (if q < 29965604 then (if q < 29703361 then (q == 29636743) else (if q < 29785867 then (q == 29703361) else (q == 29785867))) else (if q < 30068651 then (if q < 29982448 then (q == 29965604) else (q == 29982448)) else (if q < 30149343 then (q == 30068651) else (q == 30149343))))))) else (if q < 32625270 then (if q < 31547793 then (if q < 30953405 then (if q < 30713139 then (if q < 30229137 then (q == 30218359) else (if q < 30541461 then (q == 30229137) else (q == 30541461))) else (if q < 30715749 then (q == 30713139) else (if q < 30868763 then (q == 30715749) else (q == 30868763)))) else (if q < 31309813 then (if q < 30976672 then (q == 30953405) else (if q < 31035658 then (q == 30976672) else (q == 31035658))) else (if q < 31394963 then (q == 31309813) else (if q < 31398669 then (q == 31394963) else (q == 31398669))))) else (if q < 32152460 then (if q < 31783193 then (if q < 31576183 then (q == 31547793) else (if q < 31616298 then (q == 31576183) else (q == 31616298))) else (if q < 31949439 then (q == 31783193) else (if q < 32116334 then (q == 31949439) else (q == 32116334)))) else (if q < 32312946 then (if q < 32161056 then (q == 32152460) else (if q < 32302168 then (q == 32161056) else (q == 32302168))) else (if q < 32424589 then (if q < 32407351 then (q == 32312946) else (q == 32407351)) else (if q < 32588571 then (q == 32424589) else (q == 32588571)))))) else (if q < 33631602 then (if q < 33164848 then (if q < 33060481 then (if q < 32952572 then (q == 32625270) else (if q < 33037214 then (q == 32952572) else (q == 33037214))) else (if q < 33064215 then (q == 33060481) else (if q < 33119467 then (q == 33064215) else (q == 33119467)))) else (if q < 33314556 then (if q < 33231110 then (q == 33164848) else (if q < 33293666 then (q == 33231110) else (q == 33293666))) else (if q < 33474886 then (if q < 33325334 then (q == 33314556) else (q == 33325334)) else (if q < 33482478 then (q == 33474886) else (q == 33482478))))) else (if q < 34041201 then (if q < 33867002 then (if q < 33637658 then (q == 33631602) else (if q < 33700107 then (q == 33637658) else (q == 33700107))) else (if q < 33922982 then (q == 33867002) else (if q < 33964960 then (q == 33922982) else (q == 33964960)))) else (if q < 34072869 then (if q < 34049602 then (q == 34041201) else (if q < 34051163 then (q == 34049602) else (q == 34051163))) else (if q < 34200871 then (if q < 34131855 then (q == 34072869) else (q == 34131855)) else (if q < 34222421 then (q == 34200871) else (q == 34222421))))))))) else (if q < 39861886 then (if q < 37019726 then (if q < 35683452 then (if q < 35148024 then (if q < 34712495 then (if q < 34523973 then (if q < 34494866 then (q == 34374342) else (if q < 34508398 then (q == 34494866) else (q == 34508398))) else (if q < 34555562 then (q == 34523973) else (if q < 34643990 then (q == 34555562) else (q == 34643990)))) else (if q < 34935917 then (if q < 34798698 then (q == 34712495) else (if q < 34879390 then (q == 34798698) else (q == 34879390))) else (if q < 34948406 then (q == 34935917) else (if q < 35131839 then (q == 34948406) else (q == 35131839))))) else (if q < 35381181 then (if q < 35292325 then (if q < 35271508 then (q == 35148024) else (if q < 35281547 then (q == 35271508) else (q == 35281547))) else (if q < 35314919 then (q == 35292325) else (if q < 35377475 then (q == 35314919) else (q == 35377475)))) else (if q < 35530305 then (if q < 35489118 then (q == 35381181) else (if q < 35520786 then (q == 35489118) else (q == 35520786))) else (if q < 35604649 then (if q < 35558695 then (q == 35530305) else (q == 35558695)) else (if q < 35670338 then (q == 35604649) else (q == 35670338)))))) else (if q < 36306230 then (if q < 36125010 then (if q < 36016593 then (if q < 35931951 then (q == 35683452) else (if q < 36006791 then (q == 35931951) else (q == 36006791))) else (if q < 36039860 then (q == 36016593) else (if q < 36098846 then (q == 36039860) else (q == 36098846)))) else (if q < 36160412 then (if q < 36128716 then (q == 36125010) else (if q < 36134972 then (q == 36128716) else (q == 36134972))) else (if q < 36277840 then (if q < 36246615 then (q == 36160412) else (q == 36246615)) else (if q < 36284680 then (q == 36277840) else (q == 36284680))))) else (if q < 36607782 then (if q < 36396323 then (if q < 36327307 then (q == 36306230) else (if q < 36389863 then (q == 36327307) else (q == 36389863))) else (if q < 36461857 then (q == 36396323) else (if q < 36571083 then (q == 36461857) else (q == 36571083)))) else (if q < 36719425 then (if q < 36610981 then (q == 36607782) else (if q < 36679486 then (q == 36610981) else (q == 36679486))) else (if q < 36882507 then (if q < 36846381 then (q == 36719425) else (q == 36846381)) else (if q < 37019179 then (q == 36882507) else (q == 37019179))))))) else (if q < 38356854 then (if q < 37614114 then (if q < 37318618 then (if q < 37137398 then (if q < 37032215 then (q == 37019726) else (if q < 37131369 then (q == 37032215) else (q == 37131369))) else (if q < 37147360 then (q == 37137398) else (if q < 37297068 then (q == 37147360) else (q == 37297068)))) else (if q < 37487777 then (if q < 37355317 then (q == 37318618) else (if q < 37464990 then (q == 37355317) else (q == 37464990))) else (if q < 37572927 then (q == 37487777) else (if q < 37576633 then (q == 37572927) else (q == 37576633))))) else (if q < 37905494 then (if q < 37754147 then (if q < 37620170 then (q == 37614114) else (if q < 37725757 then (q == 37620170) else (q == 37725757))) else (if q < 37767261 then (q == 37754147) else (if q < 37894895 then (q == 37767261) else (q == 37894895)))) else (if q < 38127403 then (if q < 38032114 then (q == 37905494) else (if q < 38044603 then (q == 38032114) else (q == 38044603))) else (if q < 38294298 then (if q < 38212525 then (q == 38127403) else (q == 38212525)) else (if q < 38330424 then (q == 38294298) else (q == 38330424)))))) else (if q < 39104389 then (if q < 38585315 then (if q < 38477378 then (if q < 38361649 then (q == 38356854) else (if q < 38367705 then (q == 38361649) else (q == 38367705))) else (if q < 38480132 then (q == 38477378) else (if q < 38538074 then (q == 38480132) else (q == 38538074)))) else (if q < 38766535 then (if q < 38626502 then (q == 38585315) else (if q < 38653029 then (q == 38626502) else (q == 38653029))) else (if q < 38803234 then (if q < 38779649 then (q == 38766535) else (q == 38779649)) else (if q < 38986170 then (q == 38803234) else (q == 38986170))))) else (if q < 39342812 then (if q < 39224913 then (if q < 39114351 then (q == 39104389) else (if q < 39215178 then (q == 39114351) else (q == 39215178))) else (if q < 39264059 then (q == 39224913) else (if q < 39285609 then (q == 39264059) else (q == 39285609)))) else (if q < 39587161 then (if q < 39374037 then (q == 39342812) else (if q < 39492520 then (q == 39374037) else (q == 39492520))) else (if q < 39809566 then (if q < 39660442 then (q == 39587161) else (q == 39660442)) else (if q < 39815622 then (q == 39809566) else (q == 39815622)))))))) else (if q < 46747799 then (if q < 42235381 then (if q < 40736838 then (if q < 40334696 then (if q < 40011594 then (if q < 39989303 then (q == 39861886) else (if q < 39999105 then (q == 39989303) else (q == 39999105))) else (if q < 40100946 then (q == 40011594) else (if q < 40227566 then (q == 40100946) else (q == 40227566)))) else (if q < 40593493 then (if q < 40444369 then (q == 40334696) else (if q < 40552306 then (q == 40444369) else (q == 40552306))) else (if q < 40672830 then (q == 40593493) else (if q < 40733526 then (q == 40672830) else (q == 40733526))))) else (if q < 41341028 then (if q < 41001691 then (if q < 40746640 then (q == 40736838) else (if q < 40821954 then (q == 40746640) else (q == 40821954))) else (if q < 41191904 then (q == 41001691) else (if q < 41309803 then (q == 41191904) else (q == 41309803)))) else (if q < 41749226 then (if q < 41459511 then (q == 41341028) else (if q < 41595755 then (q == 41459511) else (q == 41595755))) else (if q < 42184755 then (if q < 41782613 then (q == 41749226) else (q == 41782613)) else (if q < 42194557 then (q == 42184755) else (q == 42194557)))))) else (if q < 44660284 then (if q < 42982916 then (if q < 42639821 then (if q < 42343290 then (q == 42235381) else (if q < 42402276 then (q == 42343290) else (q == 42402276))) else (if q < 42788945 then (q == 42639821) else (if q < 42968682 then (q == 42788945) else (q == 42968682)))) else (if q < 43716217 then (if q < 43149811 then (q == 42982916) else (if q < 43197143 then (q == 43149811) else (q == 43197143))) else (if q < 44430833 then (if q < 43791207 then (q == 43716217) else (q == 43791207)) else (if q < 44597728 then (q == 44430833) else (q == 44597728))))) else (if q < 45589039 then (if q < 45407819 then (if q < 44841504 then (q == 44660284) else (if q < 45164134 then (q == 44841504) else (q == 45164134))) else (if q < 45417781 then (q == 45407819) else (if q < 45567489 then (q == 45417781) else (q == 45567489)))) else (if q < 46302535 then (if q < 45890591 then (q == 45589039) else (if q < 46165316 then (q == 45890591) else (q == 46165316))) else (if q < 46325802 then (if q < 46315024 then (q == 46302535) else (q == 46315024)) else (if q < 46638126 then (q == 46325802) else (q == 46638126))))))) else (if q < 50147828 then (if q < 48086043 then (if q < 47132323 then (if q < 46965428 then (if q < 46855736 then (q == 46747799) else (if q < 46896923 then (q == 46855736) else (q == 46896923))) else (if q < 47036956 then (q == 46965428) else (if q < 47050070 then (q == 47036956) else (q == 47050070)))) else (if q < 47644458 then (if q < 47495334 then (q == 47132323) else (if q < 47613233 then (q == 47495334) else (q == 47613233))) else (if q < 47762941 then (q == 47644458) else (if q < 47773719 then (q == 47762941) else (q == 47773719))))) else (if q < 49092375 then (if q < 48521254 then (if q < 48413345 then (q == 48086043) else (if q < 48497987 then (q == 48413345) else (q == 48497987))) else (if q < 48580240 then (q == 48521254) else (if q < 48943251 then (q == 48580240) else (q == 48943251)))) else (if q < 49327775 then (if q < 49160880 then (q == 49092375) else (if q < 49272112 then (q == 49160880) else (q == 49272112))) else (if q < 49571551 then (if q < 49390331 then (q == 49327775) else (q == 49390331)) else (if q < 50019647 then (q == 49571551) else (q == 50019647)))))) else (if q < 52068555 then (if q < 51467564 then (if q < 50838248 then (if q < 50297536 then (q == 50147828) else (if q < 50620638 then (q == 50297536) else (q == 50620638))) else (if q < 51019468 then (q == 50838248) else (if q < 51032582 then (q == 51019468) else (q == 51032582)))) else (if q < 51595745 then (if q < 51477846 then (q == 51467564) else (if q < 51585783 then (q == 51477846) else (q == 51585783))) else (if q < 51745453 then (if q < 51626970 then (q == 51595745) else (q == 51626970)) else (if q < 51767003 then (q == 51745453) else (q == 51767003))))) else (if q < 53074887 then (if q < 52492988 then (if q < 52343280 then (q == 52068555) else (if q < 52480499 then (q == 52343280) else (q == 52480499))) else (if q < 52816090 then (q == 52492988) else (if q < 52925763 then (q == 52816090) else (q == 52925763)))) else (if q < 53822422 then (if q < 53228034 then (q == 53074887) else (if q < 53673298 then (q == 53228034) else (q == 53673298))) else (if q < 55450076 then (if q < 54002159 then (q == 53822422) else (q == 54002159)) else (if q < 56197611 then (q == 55450076) else (q == 56197611)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up2 : scan (rejectedDemand queries 239061468 656109 hit2) (upCost.drop 0) 2 61104077 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk0 : scan (hit2) (downCost.drop 21) 2 56197611 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk1 : scan (hit2) (downCost.drop 21) 1 36665658 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk2 : scan (hit2) (downCost.drop 20) 2 56197611 0 = false := by
  change scan (hit2) (19531953 :: downCost.drop 21) 2 56197611 0 = false
  exact scan_reassemble (hit2) 19531953 (downCost.drop 21) 2 56197611 0
    (by decide) (by decide) down2Chunk0 down2Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk3 : scan (hit2) (downCost.drop 20) 1 36965177 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk4 : scan (hit2) (downCost.drop 19) 2 56197611 0 = false := by
  change scan (hit2) (19232434 :: downCost.drop 20) 2 56197611 0 = false
  exact scan_reassemble (hit2) 19232434 (downCost.drop 20) 2 56197611 0
    (by decide) (by decide) down2Chunk2 down2Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk5 : scan (hit2) (downCost.drop 19) 1 37456630 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk6 : scan (hit2) (downCost.drop 18) 2 56197611 0 = false := by
  change scan (hit2) (18740981 :: downCost.drop 19) 2 56197611 0 = false
  exact scan_reassemble (hit2) 18740981 (downCost.drop 19) 2 56197611 0
    (by decide) (by decide) down2Chunk4 down2Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk7 : scan (hit2) (downCost.drop 18) 1 38001966 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk8 : scan (hit2) (downCost.drop 17) 2 56197611 0 = false := by
  change scan (hit2) (18195645 :: downCost.drop 18) 2 56197611 0 = false
  exact scan_reassemble (hit2) 18195645 (downCost.drop 18) 2 56197611 0
    (by decide) (by decide) down2Chunk6 down2Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk9 : scan (hit2) (downCost.drop 17) 1 38196372 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk10 : scan (hit2) (downCost.drop 16) 2 56197611 0 = false := by
  change scan (hit2) (18001239 :: downCost.drop 17) 2 56197611 0 = false
  exact scan_reassemble (hit2) 18001239 (downCost.drop 17) 2 56197611 0
    (by decide) (by decide) down2Chunk8 down2Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk11 : scan (hit2) (downCost.drop 16) 1 39269623 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk12 : scan (hit2) (downCost.drop 15) 2 56197611 0 = false := by
  change scan (hit2) (16927988 :: downCost.drop 16) 2 56197611 0 = false
  exact scan_reassemble (hit2) 16927988 (downCost.drop 16) 2 56197611 0
    (by decide) (by decide) down2Chunk10 down2Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk13 : scan (hit2) (downCost.drop 15) 1 39505559 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk14 : scan (hit2) (downCost.drop 14) 2 56197611 0 = false := by
  change scan (hit2) (16692052 :: downCost.drop 15) 2 56197611 0 = false
  exact scan_reassemble (hit2) 16692052 (downCost.drop 15) 2 56197611 0
    (by decide) (by decide) down2Chunk12 down2Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk15 : scan (hit2) (downCost.drop 14) 1 39999936 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk16 : scan (hit2) (downCost.drop 13) 2 56197611 0 = false := by
  change scan (hit2) (16197675 :: downCost.drop 14) 2 56197611 0 = false
  exact scan_reassemble (hit2) 16197675 (downCost.drop 14) 2 56197611 0
    (by decide) (by decide) down2Chunk14 down2Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk17 : scan (hit2) (downCost.drop 13) 1 40258689 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk18 : scan (hit2) (downCost.drop 12) 2 56197611 0 = false := by
  change scan (hit2) (15938922 :: downCost.drop 13) 2 56197611 0 = false
  exact scan_reassemble (hit2) 15938922 (downCost.drop 13) 2 56197611 0
    (by decide) (by decide) down2Chunk16 down2Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk19 : scan (hit2) (downCost.drop 12) 1 41983190 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk20 : scan (hit2) (downCost.drop 11) 2 56197611 0 = false := by
  change scan (hit2) (14214421 :: downCost.drop 12) 2 56197611 0 = false
  exact scan_reassemble (hit2) 14214421 (downCost.drop 12) 2 56197611 0
    (by decide) (by decide) down2Chunk18 down2Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk21 : scan (hit2) (downCost.drop 11) 1 44028415 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk22 : scan (hit2) (downCost.drop 10) 2 56197611 0 = false := by
  change scan (hit2) (12169196 :: downCost.drop 11) 2 56197611 0 = false
  exact scan_reassemble (hit2) 12169196 (downCost.drop 11) 2 56197611 0
    (by decide) (by decide) down2Chunk20 down2Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk23 : scan (hit2) (downCost.drop 10) 1 44787850 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk24 : scan (hit2) (downCost.drop 9) 2 56197611 0 = false := by
  change scan (hit2) (11409761 :: downCost.drop 10) 2 56197611 0 = false
  exact scan_reassemble (hit2) 11409761 (downCost.drop 10) 2 56197611 0
    (by decide) (by decide) down2Chunk22 down2Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk25 : scan (hit2) (downCost.drop 9) 1 45182936 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk26 : scan (hit2) (downCost.drop 8) 2 56197611 0 = false := by
  change scan (hit2) (11014675 :: downCost.drop 9) 2 56197611 0 = false
  exact scan_reassemble (hit2) 11014675 (downCost.drop 9) 2 56197611 0
    (by decide) (by decide) down2Chunk24 down2Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk27 : scan (hit2) (downCost.drop 8) 1 46004757 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk28 : scan (hit2) (downCost.drop 7) 2 56197611 0 = false := by
  change scan (hit2) (10192854 :: downCost.drop 8) 2 56197611 0 = false
  exact scan_reassemble (hit2) 10192854 (downCost.drop 8) 2 56197611 0
    (by decide) (by decide) down2Chunk26 down2Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk29 : scan (hit2) (downCost.drop 7) 1 47319395 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk30 : scan (hit2) (downCost.drop 6) 2 56197611 0 = false := by
  change scan (hit2) (8878216 :: downCost.drop 7) 2 56197611 0 = false
  exact scan_reassemble (hit2) 8878216 (downCost.drop 7) 2 56197611 0
    (by decide) (by decide) down2Chunk28 down2Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk31 : scan (hit2) (downCost.drop 6) 1 47780203 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk32 : scan (hit2) (downCost.drop 5) 2 56197611 0 = false := by
  change scan (hit2) (8417408 :: downCost.drop 6) 2 56197611 0 = false
  exact scan_reassemble (hit2) 8417408 (downCost.drop 6) 2 56197611 0
    (by decide) (by decide) down2Chunk30 down2Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk33 : scan (hit2) (downCost.drop 5) 1 50262384 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk34 : scan (hit2) (downCost.drop 4) 2 56197611 0 = false := by
  change scan (hit2) (5935227 :: downCost.drop 5) 2 56197611 0 = false
  exact scan_reassemble (hit2) 5935227 (downCost.drop 5) 2 56197611 0
    (by decide) (by decide) down2Chunk32 down2Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk35 : scan (hit2) (downCost.drop 4) 1 51901319 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk36 : scan (hit2) (downCost.drop 3) 2 56197611 0 = false := by
  change scan (hit2) (4296292 :: downCost.drop 4) 2 56197611 0 = false
  exact scan_reassemble (hit2) 4296292 (downCost.drop 4) 2 56197611 0
    (by decide) (by decide) down2Chunk34 down2Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk37 : scan (hit2) (downCost.drop 3) 1 53659153 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk38 : scan (hit2) (downCost.drop 2) 2 56197611 0 = false := by
  change scan (hit2) (2538458 :: downCost.drop 3) 2 56197611 0 = false
  exact scan_reassemble (hit2) 2538458 (downCost.drop 3) 2 56197611 0
    (by decide) (by decide) down2Chunk36 down2Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk39 : scan (hit2) (downCost.drop 2) 1 55541502 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk40 : scan (hit2) (downCost.drop 1) 2 56197611 0 = false := by
  change scan (hit2) (656109 :: downCost.drop 2) 2 56197611 0 = false
  exact scan_reassemble (hit2) 656109 (downCost.drop 2) 2 56197611 0
    (by decide) (by decide) down2Chunk38 down2Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk41 : scan (hit2) (downCost.drop 1) 1 56197611 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2 : scan (hit2) (downCost.drop 0) 2 56197611 0 = false := by
  change scan (hit2) (0 :: downCost.drop 1) 2 56197611 0 = false
  exact scan_reassemble (hit2) 0 (downCost.drop 1) 2 56197611 0
    (by decide) (by decide) down2Chunk40 down2Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 61760186 2 2 656109 5562575 downCost upCost queries hit2 downOrder upOrder qBound
  · exact floor ([0,656109] : List ℕ).toFinset downCost.toFinset 2 656109 656109
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246] : List ℕ).toFinset upCost.toFinset 2 3505246 5562575
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up2
  · simpa only [List.drop_zero] using down2
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro x y hx hy same lower upper q hq
  have ranks : y.card=1 ∨ y.card=2 := by omega
  rcases ranks with rank1 | rank2
  · exact row1 x y hx hy (by omega) rank1 hq
  · exact row2 x y hx hy (by omega) rank2 hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := SparseExchangePoints.answer
