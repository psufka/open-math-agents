import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 248134985+81612696 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 28977383 then (if q < 23534517 then (if q < 21325449 then (if q < 20203092 then (if q < 19694574 then (if q < 19359980 then (if q < 19190756 then (if q < 19133673 then (if q < 19097737 then (if q < 19097523 then (q == 19074740) else (q == 19097523)) else (if q < 19123006 then (q == 19097737) else (q == 19123006))) else (if q < 19184174 then (if q < 19146504 then (q == 19133673) else (q == 19146504)) else (if q < 19190704 then (q == 19184174) else (q == 19190704)))) else (if q < 19286748 then (if q < 19255938 then (if q < 19214984 then (q == 19190756) else (q == 19214984)) else (if q < 19259045 then (q == 19255938) else (q == 19259045))) else (if q < 19302144 then (if q < 19287138 then (q == 19286748) else (q == 19287138)) else (if q < 19309928 then (q == 19302144) else (q == 19309928))))) else (if q < 19497828 then (if q < 19387859 then (if q < 19385249 then (if q < 19367747 then (q == 19359980) else (q == 19367747)) else (if q < 19387217 then (q == 19385249) else (q == 19387217))) else (if q < 19455609 then (if q < 19412510 then (q == 19387859) else (q == 19412510)) else (if q < 19477441 then (q == 19455609) else (q == 19477441)))) else (if q < 19598211 then (if q < 19521212 then (if q < 19510269 then (q == 19497828) else (q == 19510269)) else (if q < 19549205 then (q == 19521212) else (q == 19549205))) else (if q < 19621291 then (if q < 19619703 then (q == 19598211) else (q == 19619703)) else (if q < 19650513 then (q == 19621291) else (q == 19650513)))))) else (if q < 19913221 then (if q < 19814248 then (if q < 19726289 then (if q < 19707424 then (if q < 19704814 then (q == 19694574) else (q == 19704814)) else (if q < 19718390 then (q == 19707424) else (q == 19718390))) else (if q < 19803276 then (if q < 19751676 then (q == 19726289) else (q == 19751676)) else (if q < 19803787 then (q == 19803276) else (q == 19803787)))) else (if q < 19847668 then (if q < 19821218 then (if q < 19816858 then (q == 19814248) else (q == 19816858)) else (if q < 19845058 then (q == 19821218) else (q == 19845058))) else (if q < 19877532 then (if q < 19848039 then (q == 19847668) else (q == 19848039)) else (if q < 19912970 then (q == 19877532) else (q == 19912970))))) else (if q < 20056820 then (if q < 19956741 then (if q < 19944031 then (if q < 19938239 then (q == 19913221) else (q == 19938239)) else (if q < 19946851 then (q == 19944031) else (q == 19946851))) else (if q < 19974683 then (if q < 19961055 then (q == 19956741) else (q == 19961055)) else (if q < 20049679 then (q == 19974683) else (q == 20049679)))) else (if q < 20107515 then (if q < 20074762 then (if q < 20070489 then (q == 20056820) else (q == 20070489)) else (if q < 20101299 then (q == 20074762) else (q == 20101299))) else (if q < 20135394 then (if q < 20110125 then (q == 20107515) else (q == 20110125)) else (if q < 20177446 then (q == 20135394) else (if q < 20184983 then (q == 20177446) else (q == 20184983)))))))) else (if q < 20722166 then (if q < 20450091 then (if q < 20338448 then (if q < 20294196 then (if q < 20206488 then (if q < 20203144 then (q == 20203092) else (q == 20203144)) else (if q < 20245363 then (q == 20206488) else (q == 20245363))) else (if q < 20313061 then (if q < 20296626 then (q == 20294196) else (q == 20296626)) else (if q < 20330911 then (q == 20313061) else (q == 20330911)))) else (if q < 20400322 then (if q < 20363756 then (if q < 20357223 then (q == 20338448) else (q == 20357223)) else (if q < 20371485 then (q == 20363756) else (q == 20371485))) else (if q < 20434440 then (if q < 20403630 then (q == 20400322) else (q == 20403630)) else (if q < 20442109 then (q == 20434440) else (q == 20442109))))) else (if q < 20570923 then (if q < 20510216 then (if q < 20480919 then (if q < 20465925 then (q == 20450091) else (q == 20465925)) else (if q < 20507606 then (q == 20480919) else (q == 20507606))) else (if q < 20522657 then (if q < 20511729 then (q == 20510216) else (q == 20511729)) else (if q < 20551322 then (q == 20522657) else (q == 20551322)))) else (if q < 20662901 then (if q < 20632091 then (if q < 20595574 then (q == 20570923) else (q == 20595574)) else (if q < 20660756 then (q == 20632091) else (q == 20660756))) else (if q < 20696897 then (if q < 20691566 then (q == 20662901) else (q == 20691566)) else (if q < 20706962 then (q == 20696897) else (if q < 20710557 then (q == 20706962) else (q == 20710557))))))) else (if q < 21060596 then (if q < 20924981 then (if q < 20833166 then (if q < 20815664 then (if q < 20774186 then (q == 20722166) else (q == 20774186)) else (if q < 20819991 then (q == 20815664) else (q == 20819991))) else (if q < 20850801 then (if q < 20840747 then (q == 20833166) else (q == 20840747)) else (if q < 20860427 then (q == 20850801) else (q == 20860427)))) else (if q < 20954023 then (if q < 20932518 then (if q < 20925358 then (q == 20924981) else (q == 20925358)) else (if q < 20950627 then (q == 20932518) else (q == 20950627))) else (if q < 21041088 then (if q < 20969129 then (q == 20954023) else (q == 20969129)) else (if q < 21041731 then (q == 21041088) else (q == 21041731))))) else (if q < 21152731 then (if q < 21113258 then (if q < 21078446 then (if q < 21069208 then (q == 21060596) else (q == 21069208)) else (if q < 21085983 then (q == 21078446) else (q == 21085983))) else (if q < 21150522 then (if q < 21147857 then (q == 21113258) else (q == 21147857)) else (if q < 21151165 then (q == 21150522) else (q == 21151165)))) else (if q < 21226036 then (if q < 21181975 then (if q < 21181332 then (q == 21152731) else (q == 21181332)) else (if q < 21197371 then (q == 21181975) else (q == 21197371))) else (if q < 21262165 then (if q < 21257751 then (q == 21226036) else (q == 21257751)) else (if q < 21269135 then (q == 21262165) else (if q < 21292975 then (q == 21269135) else (q == 21292975))))))))) else (if q < 22296751 then (if q < 21860793 then (if q < 21565202 then (if q < 21458092 then (if q < 21422600 then (if q < 21379501 then (if q < 21350836 then (q == 21325449) else (q == 21350836)) else (if q < 21408972 then (q == 21379501) else (q == 21408972))) else (if q < 21444432 then (if q < 21443789 then (q == 21422600) else (q == 21443789)) else (if q < 21454497 then (q == 21444432) else (q == 21454497)))) else (if q < 21518406 then (if q < 21471668 then (if q < 21469058 then (q == 21458092) else (q == 21469058)) else (if q < 21479580 then (q == 21471668) else (q == 21479580))) else (if q < 21549216 then (if q < 21522679 then (q == 21518406) else (q == 21522679)) else (if q < 21555432 then (q == 21549216) else (q == 21555432))))) else (if q < 21718667 then (if q < 21588282 then (if q < 21580701 then (if q < 21567526 then (q == 21565202) else (q == 21567526)) else (if q < 21583311 then (q == 21580701) else (q == 21583311))) else (if q < 21607962 then (if q < 21598336 then (q == 21588282) else (q == 21598336)) else (if q < 21693280 then (q == 21607962) else (q == 21693280)))) else (if q < 21811673 then (if q < 21791233 then (if q < 21788623 then (q == 21718667) else (q == 21788623)) else (if q < 21805140 then (q == 21791233) else (q == 21805140))) else (if q < 21827445 then (if q < 21819402 then (q == 21811673) else (q == 21819402)) else (if q < 21844523 then (q == 21827445) else (q == 21844523)))))) else (if q < 22098371 then (if q < 21955523 then (if q < 21928836 then (if q < 21900667 then (if q < 21898057 then (q == 21860793) else (q == 21898057)) else (if q < 21913842 then (q == 21900667) else (q == 21913842))) else (if q < 21931477 then (if q < 21928867 then (q == 21928836) else (q == 21928867)) else (if q < 21944906 then (q == 21931477) else (q == 21944906)))) else (if q < 22037327 then (if q < 21980910 then (if q < 21959646 then (q == 21955523) else (q == 21959646)) else (if q < 22016670 then (q == 21980910) else (q == 22016670))) else (if q < 22053476 then (if q < 22044864 then (q == 22037327) else (q == 22044864)) else (if q < 22072984 then (q == 22053476) else (q == 22072984))))) else (if q < 22185108 then (if q < 22162910 then (if q < 22154298 then (if q < 22146761 then (q == 22098371) else (q == 22146761)) else (if q < 22156507 then (q == 22154298) else (q == 22156507))) else (if q < 22170135 then (if q < 22170083 then (q == 22162910) else (q == 22170083)) else (if q < 22177571 then (q == 22170135) else (q == 22177571)))) else (if q < 22219203 then (if q < 22193720 then (if q < 22191324 then (q == 22185108) else (q == 22191324)) else (if q < 22193934 then (q == 22193720) else (q == 22193934))) else (if q < 22247372 then (if q < 22222103 then (q == 22219203) else (q == 22222103)) else (if q < 22265941 then (q == 22247372) else (if q < 22270214 then (q == 22265941) else (q == 22270214)))))))) else (if q < 22916975 then (if q < 22629892 then (if q < 22552675 then (if q < 22456177 then (if q < 22440028 then (if q < 22380435 then (q == 22296751) else (q == 22380435)) else (if q < 22447565 then (q == 22440028) else (q == 22447565))) else (if q < 22489648 then (if q < 22481446 then (q == 22456177) else (q == 22481446)) else (if q < 22533900 then (q == 22489648) else (q == 22533900)))) else (if q < 22577590 then (if q < 22566937 then (if q < 22559208 then (q == 22552675) else (q == 22559208)) else (if q < 22574980 then (q == 22566937) else (q == 22574980))) else (if q < 22594025 then (if q < 22591415 then (q == 22577590) else (q == 22591415)) else (if q < 22599082 then (q == 22594025) else (q == 22599082))))) else (if q < 22731055 then (if q < 22703058 then (if q < 22676371 then (if q < 22673953 then (q == 22629892) else (q == 22673953)) else (if q < 22677548 then (q == 22676371) else (q == 22677548))) else (if q < 22707181 then (if q < 22705668 then (q == 22703058) else (q == 22705668)) else (if q < 22728445 then (q == 22707181) else (q == 22728445)))) else (if q < 22827418 then (if q < 22801011 then (if q < 22786982 then (q == 22731055) else (q == 22786982)) else (if q < 22817792 then (q == 22801011) else (q == 22817792))) else (if q < 22892349 then (if q < 22831221 then (q == 22827418) else (q == 22831221)) else (if q < 22906009 then (q == 22892349) else (if q < 22910445 then (q == 22906009) else (q == 22910445))))))) else (if q < 23241651 then (if q < 23046253 then (if q < 22969638 then (if q < 22927497 then (if q < 22917618 then (q == 22916975) else (q == 22917618)) else (if q < 22941255 then (q == 22927497) else (q == 22941255))) else (if q < 23015443 then (if q < 22984686 then (q == 22969638) else (q == 22984686)) else (if q < 23036199 then (q == 23015443) else (q == 23036199)))) else (if q < 23166686 then (if q < 23080249 then (if q < 23057252 then (q == 23046253) else (q == 23057252)) else (if q < 23164362 then (q == 23080249) else (q == 23164362))) else (if q < 23203712 then (if q < 23197496 then (q == 23166686) else (q == 23197496)) else (if q < 23236540 then (q == 23203712) else (q == 23236540))))) else (if q < 23369729 then (if q < 23317827 then (if q < 23292440 then (if q < 23254482 then (q == 23241651) else (q == 23254482)) else (if q < 23308710 then (q == 23292440) else (q == 23308710))) else (if q < 23345974 then (if q < 23341560 then (q == 23317827) else (q == 23341560)) else (if q < 23363916 then (q == 23345974) else (q == 23363916)))) else (if q < 23395116 then (if q < 23392823 then (if q < 23376784 then (q == 23369729) else (q == 23376784)) else (if q < 23394726 then (q == 23392823) else (q == 23394726))) else (if q < 23425083 then (if q < 23421488 then (q == 23395116) else (q == 23421488)) else (if q < 23459953 then (q == 23425083) else (if q < 23492781 then (q == 23459953) else (q == 23492781)))))))))) else (if q < 25911379 then (if q < 24786867 then (if q < 24092637 then (if q < 23796760 then (if q < 23639241 then (if q < 23580723 then (if q < 23565327 then (if q < 23546288 then (q == 23534517) else (q == 23546288)) else (if q < 23574953 then (q == 23565327) else (q == 23574953))) else (if q < 23603803 then (if q < 23602215 then (q == 23580723) else (q == 23602215)) else (if q < 23633025 then (q == 23603803) else (q == 23633025)))) else (if q < 23675032 then (if q < 23664510 then (if q < 23657183 then (q == 23639241) else (q == 23657183)) else (if q < 23667120 then (q == 23664510) else (q == 23667120))) else (if q < 23689936 then (if q < 23687326 then (q == 23675032) else (q == 23687326)) else (if q < 23734188 then (q == 23689936) else (q == 23734188))))) else (if q < 23929363 then (if q < 23830180 then (if q < 23827570 then (if q < 23799370 then (q == 23796760) else (q == 23799370)) else (if q < 23827784 then (q == 23827570) else (q == 23827784))) else (if q < 23911254 then (if q < 23895482 then (q == 23830180) else (q == 23895482)) else (if q < 23911897 then (q == 23911254) else (q == 23911897)))) else (if q < 24039975 then (if q < 24022897 then (if q < 24020467 then (q == 23929363) else (q == 24020467)) else (if q < 24039332 then (q == 24022897) else (q == 24039332))) else (if q < 24065362 then (if q < 24064719 then (q == 24039975) else (q == 24064719)) else (if q < 24090027 then (q == 24065362) else (q == 24090027)))))) else (if q < 24481723 then (if q < 24349750 then (if q < 24240316 then (if q < 24160711 then (if q < 24129901 then (q == 24092637) else (q == 24129901)) else (if q < 24176362 then (q == 24160711) else (q == 24176362))) else (if q < 24279138 then (if q < 24248928 then (q == 24240316) else (q == 24248928)) else (if q < 24328258 then (q == 24279138) else (q == 24328258)))) else (if q < 24423168 then (if q < 24380560 then (if q < 24358362 then (q == 24349750) else (q == 24358362)) else (if q < 24389172 then (q == 24380560) else (q == 24389172))) else (if q < 24437471 then (if q < 24432603 then (q == 24423168) else (q == 24432603)) else (if q < 24448437 then (q == 24437471) else (q == 24448437))))) else (if q < 24658789 then (if q < 24614603 then (if q < 24546905 then (if q < 24505169 then (q == 24481723) else (q == 24505169)) else (if q < 24577715 then (q == 24546905) else (q == 24577715))) else (if q < 24645413 then (if q < 24643017 then (q == 24614603) else (q == 24643017)) else (if q < 24651629 then (q == 24645413) else (q == 24651629)))) else (if q < 24678901 then (if q < 24661399 then (if q < 24659300 then (q == 24658789) else (q == 24659300)) else (if q < 24676898 then (q == 24661399) else (q == 24676898))) else (if q < 24702399 then (if q < 24689568 then (q == 24678901) else (q == 24689568)) else (if q < 24768002 then (q == 24702399) else (if q < 24768734 then (q == 24768002) else (q == 24768734)))))))) else (if q < 25252704 then (if q < 24982434 then (if q < 24843033 then (if q < 24812254 then (if q < 24799544 then (if q < 24789477 then (q == 24786867) else (q == 24789477)) else (if q < 24811833 then (q == 24799544) else (q == 24811833))) else (if q < 24840172 then (if q < 24814864 then (q == 24812254) else (q == 24814864)) else (if q < 24842643 then (q == 24840172) else (q == 24842643)))) else (if q < 24907870 then (if q < 24877436 then (if q < 24873000 then (q == 24843033) else (q == 24873000)) else (if q < 24907493 then (q == 24877436) else (q == 24907493))) else (if q < 24915030 then (if q < 24908246 then (q == 24907870) else (q == 24908246)) else (if q < 24923642 then (q == 24915030) else (q == 24923642))))) else (if q < 25077107 then (if q < 25051720 then (if q < 25024243 then (if q < 25013244 then (q == 24982434) else (q == 25013244)) else (if q < 25026673 then (q == 25024243) else (q == 25026673))) else (if q < 25062001 then (if q < 25060958 then (q == 25051720) else (q == 25060958)) else (if q < 25068495 then (q == 25062001) else (q == 25068495)))) else (if q < 25135243 then (if q < 25130369 then (if q < 25105100 then (q == 25077107) else (q == 25105100)) else (if q < 25133677 then (q == 25130369) else (q == 25133677))) else (if q < 25170703 then (if q < 25164487 then (q == 25135243) else (q == 25164487)) else (if q < 25180138 then (q == 25170703) else (if q < 25244677 then (q == 25180138) else (q == 25244677))))))) else (if q < 25590568 then (if q < 25437103 then (if q < 25362138 then (if q < 25275701 then (if q < 25275487 then (q == 25252704) else (q == 25275487)) else (if q < 25359814 then (q == 25275701) else (q == 25359814))) else (if q < 25426436 then (if q < 25392948 then (q == 25362138) else (q == 25392948)) else (if q < 25426944 then (q == 25426436) else (q == 25426944)))) else (if q < 25547714 then (if q < 25513279 then (if q < 25449934 then (q == 25437103) else (q == 25449934)) else (if q < 25537944 then (q == 25513279) else (q == 25537944))) else (if q < 25570794 then (if q < 25559368 then (q == 25547714) else (q == 25559368)) else (if q < 25590178 then (q == 25570794) else (q == 25590178))))) else (if q < 25799255 then (if q < 25701179 then (if q < 25671177 then (if q < 25655405 then (q == 25590568) else (q == 25655405)) else (if q < 25691289 then (q == 25671177) else (q == 25691289))) else (if q < 25773745 then (if q < 25771135 then (q == 25701179) else (q == 25771135)) else (if q < 25776175 then (q == 25773745) else (q == 25776175)))) else (if q < 25880569 then (if q < 25824642 then (if q < 25801258 then (q == 25799255) else (q == 25801258)) else (if q < 25852635 then (q == 25824642) else (q == 25852635))) else (if q < 25883179 then (if q < 25882778 then (q == 25880569) else (q == 25882778)) else (if q < 25885388 then (q == 25883179) else (if q < 25896354 then (q == 25885388) else (q == 25896354))))))))) else (if q < 27219695 then (if q < 26548793 then (if q < 26247461 then (if q < 26080883 then (if q < 25992212 then (if q < 25927418 then (if q < 25913989 then (q == 25911379) else (q == 25913989)) else (if q < 25929640 then (q == 25927418) else (q == 25929640))) else (if q < 26023022 then (if q < 25994822 then (q == 25992212) else (q == 25994822)) else (if q < 26025632 then (q == 26023022) else (q == 26025632)))) else (if q < 26173836 then (if q < 26107217 then (if q < 26106706 then (q == 26080883) else (q == 26106706)) else (if q < 26124648 then (q == 26107217) else (q == 26124648))) else (if q < 26215919 then (if q < 26176446 then (q == 26173836) else (q == 26176446)) else (if q < 26216651 then (q == 26215919) else (q == 26216651))))) else (if q < 26356163 then (if q < 26285479 then (if q < 26260171 then (if q < 26252726 then (q == 26247461) else (q == 26252726)) else (if q < 26278113 then (q == 26260171) else (q == 26278113))) else (if q < 26295249 then (if q < 26288089 then (q == 26285479) else (q == 26288089)) else (if q < 26325353 then (q == 26295249) else (q == 26325353)))) else (if q < 26472160 then (if q < 26438824 then (if q < 26362947 then (q == 26356163) else (q == 26362947)) else (if q < 26448714 then (q == 26438824) else (q == 26448714))) else (if q < 26516412 then (if q < 26509918 then (q == 26472160) else (q == 26509918)) else (if q < 26521280 then (q == 26516412) else (if q < 26535187 then (q == 26521280) else (q == 26535187))))))) else (if q < 26854752 then (if q < 26643889 then (if q < 26581594 then (if q < 26557492 then (if q < 26549449 then (q == 26548793) else (q == 26549449)) else (if q < 26560102 then (q == 26557492) else (q == 26560102))) else (if q < 26618620 then (if q < 26612404 then (q == 26581594) else (q == 26612404)) else (if q < 26630714 then (q == 26618620) else (q == 26630714)))) else (if q < 26710957 then (if q < 26661524 then (if q < 26658883 then (q == 26643889) else (q == 26658883)) else (if q < 26689693 then (q == 26661524) else (q == 26689693))) else (if q < 26783523 then (if q < 26713567 then (q == 26710957) else (q == 26713567)) else (if q < 26813646 then (q == 26783523) else (q == 26813646))))) else (if q < 26964186 then (if q < 26892957 then (if q < 26874861 then (if q < 26874353 then (q == 26854752) else (q == 26874353)) else (if q < 26890633 then (q == 26874861) else (q == 26890633))) else (if q < 26923981 then (if q < 26923767 then (q == 26892957) else (q == 26923767)) else (if q < 26952150 then (q == 26923981) else (q == 26952150)))) else (if q < 27044098 then (if q < 27018711 then (if q < 26994996 then (q == 26964186) else (q == 26994996)) else (if q < 27025596 then (q == 27018711) else (q == 27025596))) else (if q < 27119094 then (if q < 27110482 then (q == 27044098) else (q == 27110482)) else (if q < 27186224 then (q == 27119094) else (if q < 27219052 then (q == 27186224) else (q == 27219052)))))))) else (if q < 28047874 then (if q < 27622396 then (if q < 27359939 then (if q < 27307637 then (if q < 27263947 then (if q < 27257453 then (q == 27219695) else (q == 27257453)) else (if q < 27272559 then (q == 27263947) else (q == 27272559))) else (if q < 27329129 then (if q < 27328486 then (q == 27307637) else (q == 27328486)) else (if q < 27359296 then (q == 27329129) else (q == 27359296)))) else (if q < 27529466 then (if q < 27461102 then (if q < 27375335 then (q == 27359939) else (q == 27375335)) else (if q < 27528800 then (q == 27461102) else (q == 27528800))) else (if q < 27572565 then (if q < 27561181 then (q == 27529466) else (q == 27561181)) else (if q < 27621753 then (q == 27572565) else (q == 27621753))))) else (if q < 27775098 then (if q < 27682931 then (if q < 27657544 then (if q < 27638168 then (q == 27622396) else (q == 27638168)) else (if q < 27658280 then (q == 27657544) else (q == 27658280))) else (if q < 27743166 then (if q < 27726030 then (q == 27682931) else (q == 27726030)) else (if q < 27766246 then (q == 27743166) else (q == 27766246)))) else (if q < 27896631 then (if q < 27886741 then (if q < 27791633 then (q == 27775098) else (q == 27791633)) else (if q < 27894409 then (q == 27886741) else (q == 27894409))) else (if q < 27969197 then (if q < 27966587 then (q == 27896631) else (q == 27966587)) else (if q < 27996710 then (q == 27969197) else (if q < 28005409 then (q == 27996710) else (q == 28005409))))))) else (if q < 28473513 then (if q < 28231440 then (if q < 28109441 then (if q < 28078631 then (if q < 28076021 then (q == 28047874) else (q == 28076021)) else (if q < 28106831 then (q == 28078631) else (q == 28106831))) else (if q < 28147953 then (if q < 28122870 then (q == 28109441) else (q == 28122870)) else (if q < 28158874 then (q == 28147953) else (q == 28158874)))) else (if q < 28369288 then (if q < 28320100 then (if q < 28276335 then (q == 28231440) else (q == 28276335)) else (if q < 28340874 then (q == 28320100) else (q == 28340874))) else (if q < 28371898 then (if q < 28371684 then (q == 28369288) else (q == 28371684)) else (if q < 28405815 then (q == 28371898) else (q == 28405815))))) else (if q < 28755554 then (if q < 28641301 then (if q < 28522633 then (if q < 28473565 then (q == 28473513) else (q == 28473565)) else (if q < 28634141 then (q == 28522633) else (q == 28634141))) else (if q < 28750514 then (if q < 28643911 then (q == 28641301) else (q == 28643911)) else (if q < 28752944 then (q == 28750514) else (q == 28752944)))) else (if q < 28859948 then (if q < 28794766 then (if q < 28780637 then (q == 28755554) else (q == 28780637)) else (if q < 28797376 then (q == 28794766) else (q == 28797376))) else (if q < 28897455 then (if q < 28890758 then (q == 28859948) else (q == 28890758)) else (if q < 28906409 then (q == 28897455) else (if q < 28909019 then (q == 28906409) else (q == 28909019))))))))))) else (if q < 36947466 then (if q < 32885024 then (if q < 30881145 then (if q < 29807154 then (if q < 29391446 then (if q < 29121222 then (if q < 29086085 then (if q < 28980978 then (if q < 28978975 then (q == 28977383) else (q == 28978975)) else (if q < 29009098 then (q == 28980978) else (q == 29009098))) else (if q < 29090412 then (if q < 29088409 then (q == 29086085) else (q == 29088409)) else (if q < 29119219 then (q == 29090412) else (q == 29119219)))) else (if q < 29239550 then (if q < 29153215 then (if q < 29130848 then (q == 29121222) else (q == 29130848)) else (if q < 29221048 then (q == 29153215) else (q == 29221048))) else (if q < 29381676 then (if q < 29342326 then (q == 29239550) else (q == 29342326)) else (if q < 29383679 then (q == 29381676) else (q == 29383679))))) else (if q < 29572690 then (if q < 29495791 then (if q < 29419615 then (if q < 29408948 then (q == 29391446) else (q == 29408948)) else (if q < 29432446 then (q == 29419615) else (q == 29432446))) else (if q < 29541880 then (if q < 29528172 then (q == 29495791) else (q == 29528172)) else (if q < 29544911 then (q == 29541880) else (q == 29544911)))) else (if q < 29653689 then (if q < 29595870 then (if q < 29573080 then (q == 29572690) else (q == 29573080)) else (if q < 29644990 then (q == 29595870) else (q == 29644990))) else (if q < 29728513 then (if q < 29724918 then (q == 29653689) else (q == 29724918)) else (if q < 29742089 then (q == 29728513) else (q == 29742089)))))) else (if q < 30307865 then (if q < 30089218 then (if q < 29868757 then (if q < 29837947 then (if q < 29835147 then (q == 29807154) else (q == 29835147)) else (if q < 29853732 then (q == 29837947) else (q == 29853732))) else (if q < 29970550 then (if q < 29878383 then (q == 29868757) else (q == 29878383)) else (if q < 29993366 then (q == 29970550) else (q == 29993366)))) else (if q < 30133610 then (if q < 30102800 then (if q < 30089861 then (q == 30089218) else (q == 30089861)) else (if q < 30131214 then (q == 30102800) else (q == 30131214))) else (if q < 30242683 then (if q < 30198431 then (q == 30133610) else (q == 30198431)) else (if q < 30243326 then (q == 30242683) else (q == 30243326))))) else (if q < 30740901 then (if q < 30421336 then (if q < 30343405 then (if q < 30338675 then (q == 30307865) else (q == 30338675)) else (if q < 30396067 then (q == 30343405) else (q == 30396067))) else (if q < 30531305 then (if q < 30489624 then (q == 30421336) else (q == 30489624)) else (if q < 30601132 then (q == 30531305) else (q == 30601132)))) else (if q < 30837264 then (if q < 30754477 then (if q < 30751867 then (q == 30740901) else (q == 30751867)) else (if q < 30836753 then (q == 30754477) else (q == 30836753))) else (if q < 30850335 then (if q < 30839363 then (q == 30837264) else (q == 30839363)) else (if q < 30856865 then (q == 30850335) else (if q < 30864446 then (q == 30856865) else (q == 30864446)))))))) else (if q < 31876834 then (if q < 31316674 then (if q < 31086210 then (if q < 30977508 then (if q < 30946698 then (if q < 30945966 then (q == 30881145) else (q == 30945966)) else (if q < 30976089 then (q == 30946698) else (q == 30976089))) else (if q < 30992828 then (if q < 30990218 then (q == 30977508) else (q == 30990218)) else (if q < 31055400 then (q == 30992828) else (q == 31055400)))) else (if q < 31176430 then (if q < 31101606 then (if q < 31092907 then (q == 31086210) else (q == 31092907)) else (if q < 31143602 then (q == 31101606) else (q == 31143602))) else (if q < 31255071 then (if q < 31239965 then (q == 31176430) else (q == 31239965)) else (if q < 31285864 then (q == 31255071) else (q == 31285864))))) else (if q < 31604400 then (if q < 31467917 then (if q < 31348667 then (if q < 31327673 then (q == 31316674) else (q == 31327673)) else (if q < 31437107 then (q == 31348667) else (q == 31437107))) else (if q < 31543693 then (if q < 31502012 then (q == 31467917) else (q == 31502012)) else (if q < 31579131 then (q == 31543693) else (q == 31579131)))) else (if q < 31774145 then (if q < 31620680 then (if q < 31611981 then (q == 31604400) else (q == 31611981)) else (if q < 31730374 then (q == 31620680) else (q == 31730374))) else (if q < 31851144 then (if q < 31849141 then (q == 31774145) else (q == 31849141)) else (if q < 31869253 then (q == 31851144) else (if q < 31874224 then (q == 31869253) else (q == 31874224))))))) else (if q < 32363058 then (if q < 32100601 then (if q < 32002606 then (if q < 31960357 then (if q < 31937541 then (q == 31876834) else (q == 31937541)) else (if q < 31979222 then (q == 31960357) else (q == 31979222))) else (if q < 32069791 then (if q < 32004609 then (q == 32002606) else (q == 32004609)) else (if q < 32077175 then (q == 32069791) else (q == 32077175)))) else (if q < 32217419 then (if q < 32188818 then (if q < 32186609 then (q == 32100601) else (q == 32186609)) else (if q < 32199784 then (q == 32188818) else (q == 32199784))) else (if q < 32302612 then (if q < 32298252 then (q == 32217419) else (q == 32298252)) else (if q < 32329062 then (q == 32302612) else (q == 32329062))))) else (if q < 32624369 then (if q < 32505145 then (if q < 32456077 then (if q < 32388327 then (q == 32363058) else (q == 32388327)) else (if q < 32479876 then (q == 32456077) else (q == 32479876))) else (if q < 32598679 then (if q < 32591519 then (q == 32505145) else (q == 32591519)) else (if q < 32616788 then (q == 32598679) else (q == 32616788)))) else (if q < 32775590 then (if q < 32726757 then (if q < 32707892 then (q == 32624369) else (q == 32707892)) else (if q < 32752144 then (q == 32726757) else (q == 32752144))) else (if q < 32824710 then (if q < 32817326 then (q == 32775590) else (q == 32817326)) else (if q < 32848136 then (q == 32824710) else (if q < 32863532 then (q == 32848136) else (q == 32863532))))))))) else (if q < 34958601 then (if q < 33953062 then (if q < 33510684 then (if q < 33059898 then (if q < 32949929 then (if q < 32934144 then (if q < 32915834 then (q == 32885024) else (q == 32915834)) else (if q < 32947319 then (q == 32934144) else (q == 32947319))) else (if q < 32991610 then (if q < 32964954 then (q == 32949929) else (q == 32964954)) else (if q < 33016997 then (q == 32991610) else (q == 33016997)))) else (if q < 33203560 then (if q < 33110593 then (if q < 33068597 then (q == 33059898) else (q == 33068597)) else (if q < 33178291 then (q == 33110593) else (q == 33178291))) else (if q < 33227411 then (if q < 33222062 then (q == 33203560) else (q == 33222062)) else (if q < 33322141 then (q == 33227411) else (q == 33322141))))) else (if q < 33739145 then (if q < 33632559 then (if q < 33611067 then (if q < 33523125 then (q == 33510684) else (q == 33523125)) else (if q < 33627502 then (q == 33611067) else (q == 33627502))) else (if q < 33707430 then (if q < 33663369 then (q == 33632559) else (q == 33663369)) else (if q < 33711025 then (q == 33707430) else (q == 33711025)))) else (if q < 33836244 then (if q < 33816132 then (if q < 33764532 then (q == 33739145) else (q == 33764532)) else (if q < 33820459 then (q == 33816132) else (q == 33820459))) else (if q < 33860895 then (if q < 33851269 then (q == 33836244) else (q == 33851269)) else (if q < 33925826 then (q == 33860895) else (q == 33925826)))))) else (if q < 34351304 then (if q < 34155809 then (if q < 34069676 then (if q < 34044166 then (if q < 33969597 then (q == 33953062) else (q == 33969597)) else (if q < 34046596 then (q == 34044166) else (q == 34046596))) else (if q < 34113726 then (if q < 34072286 then (q == 34069676) else (q == 34072286)) else (if q < 34153600 then (q == 34113726) else (q == 34153600)))) else (if q < 34265243 then (if q < 34197839 then (if q < 34184410 then (q == 34155809) else (q == 34184410)) else (if q < 34200061 then (q == 34197839) else (q == 34200061))) else (if q < 34296053 then (if q < 34272627 then (q == 34265243) else (q == 34272627)) else (if q < 34325917 then (q == 34296053) else (q == 34325917))))) else (if q < 34700597 then (if q < 34472136 then (if q < 34412871 then (if q < 34382061 then (q == 34351304) else (q == 34382061)) else (if q < 34446867 then (q == 34412871) else (q == 34446867))) else (if q < 34583779 then (if q < 34558510 then (q == 34472136) else (q == 34558510)) else (if q < 34675328 then (q == 34583779) else (q == 34675328)))) else (if q < 34832847 then (if q < 34791701 then (if q < 34723413 then (q == 34700597) else (q == 34723413)) else (if q < 34830523 then (q == 34791701) else (q == 34830523))) else (if q < 34901135 then (if q < 34863657 then (q == 34832847) else (q == 34863657)) else (if q < 34931945 then (q == 34901135) else (if q < 34947341 then (q == 34931945) else (q == 34947341)))))))) else (if q < 35920053 then (if q < 35299186 then (if q < 35158942 then (if q < 35058984 then (if q < 35053944 then (if q < 34983988 then (q == 34958601) else (q == 34983988)) else (if q < 35056554 then (q == 35053944) else (q == 35056554))) else (if q < 35100806 then (if q < 35075419 then (q == 35058984) else (q == 35075419)) else (if q < 35126114 then (q == 35100806) else (q == 35126114)))) else (if q < 35194402 then (if q < 35165988 then (if q < 35163378 then (q == 35158942) else (q == 35163378)) else (if q < 35194188 then (q == 35165988) else (q == 35194188))) else (if q < 35212449 then (if q < 35196798 then (q == 35194402) else (q == 35196798)) else (if q < 35268376 then (q == 35212449) else (q == 35268376))))) else (if q < 35694876 then (if q < 35561643 then (if q < 35459255 then (if q < 35456645 then (q == 35299186) else (q == 35456645)) else (if q < 35484524 then (q == 35459255) else (q == 35484524))) else (if q < 35594493 then (if q < 35578058 then (q == 35561643) else (q == 35578058)) else (if q < 35645756 then (q == 35594493) else (q == 35645756)))) else (if q < 35804089 then (if q < 35731523 then (if q < 35706136 then (q == 35694876) else (q == 35706136)) else (if q < 35799221 then (q == 35731523) else (q == 35799221))) else (if q < 35848341 then (if q < 35822954 then (q == 35804089) else (q == 35822954)) else (if q < 35906477 then (q == 35848341) else (if q < 35913523 then (q == 35906477) else (q == 35913523))))))) else (if q < 36581191 then (if q < 36309178 then (if q < 36171330 then (if q < 36015911 then (if q < 35944333 then (q == 35920053) else (q == 35944333)) else (if q < 36046721 then (q == 36015911) else (q == 36046721))) else (if q < 36239618 then (if q < 36206790 then (q == 36171330) else (q == 36206790)) else (if q < 36280764 then (q == 36239618) else (q == 36280764)))) else (if q < 36393291 then (if q < 36349052 then (if q < 36311574 then (q == 36309178) else (q == 36311574)) else (if q < 36379862 then (q == 36349052) else (q == 36379862))) else (if q < 36546756 then (if q < 36501861 then (q == 36393291) else (q == 36501861)) else (if q < 36574031 then (q == 36546756) else (q == 36574031))))) else (if q < 36799838 then (if q < 36642319 then (if q < 36611295 then (if q < 36606881 then (q == 36581191) else (q == 36606881)) else (if q < 36642105 then (q == 36611295) else (q == 36642105))) else (if q < 36690404 then (if q < 36667588 then (q == 36642319) else (q == 36667588)) else (if q < 36734656 then (q == 36690404) else (q == 36734656)))) else (if q < 36914332 then (if q < 36830648 then (if q < 36807222 then (q == 36799838) else (q == 36807222)) else (if q < 36904562 then (q == 36830648) else (q == 36904562))) else (if q < 36918865 then (if q < 36916656 then (q == 36914332) else (q == 36916656)) else (if q < 36929831 then (q == 36918865) else (if q < 36932441 then (q == 36929831) else (q == 36932441)))))))))) else (if q < 43103268 then (if q < 39263249 then (if q < 38029108 then (if q < 37389640 then (if q < 37179440 then (if q < 37059109 then (if q < 37028299 then (if q < 37025975 then (q == 36947466) else (q == 37025975)) else (if q < 37042410 then (q == 37028299) else (q == 37042410))) else (if q < 37093105 then (if q < 37067797 then (q == 37059109) else (q == 37067797)) else (if q < 37142793 then (q == 37093105) else (q == 37142793)))) else (if q < 37296258 then (if q < 37249396 then (if q < 37209923 then (q == 37179440) else (q == 37209923)) else (if q < 37252006 then (q == 37249396) else (q == 37252006))) else (if q < 37358830 then (if q < 37321566 then (q == 37296258) else (q == 37321566)) else (if q < 37361440 then (q == 37358830) else (q == 37361440))))) else (if q < 37661867 then (if q < 37615071 then (if q < 37505637 then (if q < 37392250 then (q == 37389640) else (q == 37392250)) else (if q < 37593579 then (q == 37505637) else (q == 37593579))) else (if q < 37652097 then (if q < 37645881 then (q == 37615071) else (q == 37645881)) else (if q < 37654707 then (q == 37652097) else (q == 37654707)))) else (if q < 37815332 then (if q < 37747044 then (if q < 37679976 then (q == 37661867) else (q == 37679976)) else (if q < 37789945 then (q == 37747044) else (q == 37789945))) else (if q < 37924110 then (if q < 37908338 then (q == 37815332) else (q == 37908338)) else (if q < 37926720 then (q == 37924110) else (q == 37926720)))))) else (if q < 38774213 then (if q < 38255139 then (if q < 38080185 then (if q < 38054798 then (if q < 38052188 then (q == 38029108) else (q == 38052188)) else (if q < 38077575 then (q == 38054798) else (q == 38077575))) else (if q < 38182573 then (if q < 38138321 then (q == 38080185) else (q == 38138321)) else (if q < 38247755 then (q == 38182573) else (q == 38247755)))) else (if q < 38541022 then (if q < 38364573 then (if q < 38278565 then (q == 38255139) else (q == 38278565)) else (if q < 38395383 then (q == 38364573) else (q == 38395383))) else (if q < 38674255 then (if q < 38657840 then (q == 38541022) else (q == 38657840)) else (if q < 38691757 then (q == 38674255) else (q == 38691757))))) else (if q < 38995290 then (if q < 38883647 then (if q < 38802333 then (if q < 38776643 then (q == 38774213) else (q == 38776643)) else (if q < 38827720 then (q == 38802333) else (q == 38827720))) else (if q < 38914457 then (if q < 38885856 then (q == 38883647) else (q == 38885856)) else (if q < 38930108 then (q == 38914457) else (q == 38930108)))) else (if q < 39109784 then (if q < 39026100 then (if q < 39002674 then (q == 38995290) else (q == 39002674)) else (if q < 39041496 then (q == 39026100) else (q == 39041496))) else (if q < 39142918 then (if q < 39112108 then (q == 39109784) else (q == 39112108)) else (if q < 39176914 then (q == 39142918) else (if q < 39194961 then (q == 39176914) else (q == 39194961)))))))) else (if q < 41125305 then (if q < 40122172 then (if q < 39786601 then (if q < 39525492 then (if q < 39372027 then (if q < 39288557 then (q == 39263249) else (q == 39288557)) else (if q < 39405375 then (q == 39372027) else (q == 39405375))) else (if q < 39677388 then (if q < 39560570 then (q == 39525492) else (q == 39560570)) else (if q < 39714035 then (q == 39677388) else (q == 39714035)))) else (if q < 39896035 then (if q < 39814114 then (if q < 39789031 then (q == 39786601) else (q == 39789031)) else (if q < 39830853 then (q == 39814114) else (q == 39830853))) else (if q < 39942496 then (if q < 39926845 then (q == 39896035) else (q == 39926845)) else (if q < 40119562 then (q == 39942496) else (q == 40119562))))) else (if q < 40375803 then (if q < 40273027 then (if q < 40189302 then (if q < 40139674 then (q == 40122172) else (q == 40139674)) else (if q < 40222130 then (q == 40189302) else (q == 40222130))) else (if q < 40331564 then (if q < 40275637 then (q == 40273027) else (q == 40275637)) else (if q < 40362374 then (q == 40331564) else (q == 40362374)))) else (if q < 40887209 then (if q < 40624831 then (if q < 40529268 then (q == 40375803) else (q == 40529268)) else (if q < 40775566 then (q == 40624831) else (q == 40775566))) else (if q < 41008487 then (if q < 40969665 then (q == 40887209) else (q == 40969665)) else (if q < 41079099 then (q == 41008487) else (if q < 41109909 then (q == 41079099) else (q == 41109909))))))) else (if q < 41797844 then (if q < 41372152 then (if q < 41262031 then (if q < 41231908 then (if q < 41161952 then (q == 41125305) else (q == 41161952)) else (if q < 41234518 then (q == 41231908) else (q == 41234518))) else (if q < 41341342 then (if q < 41278770 then (q == 41262031) else (q == 41278770)) else (if q < 41343952 then (q == 41341342) else (q == 41343952)))) else (if q < 41637219 then (if q < 41374762 then (if q < 41372366 then (q == 41372152) else (q == 41372366)) else (if q < 41634609 then (q == 41374762) else (q == 41634609))) else (if q < 41756022 then (if q < 41644379 then (q == 41637219) else (q == 41644379)) else (if q < 41787954 then (q == 41756022) else (q == 41787954))))) else (if q < 42122297 then (if q < 41982053 then (if q < 41897923 then (if q < 41872840 then (q == 41797844) else (q == 41872840)) else (if q < 41909487 then (q == 41897923) else (q == 41909487))) else (if q < 42026305 then (if q < 42009566 then (q == 41982053) else (q == 42009566)) else (if q < 42091487 then (q == 42026305) else (q == 42091487)))) else (if q < 42810232 then (if q < 42384754 then (if q < 42223483 then (q == 42122297) else (q == 42223483)) else (if q < 42656767 then (q == 42384754) else (q == 42656767))) else (if q < 42971018 then (if q < 42910311 then (q == 42810232) else (q == 42910311)) else (if q < 42993834 then (q == 42971018) else (if q < 43092296 then (q == 42993834) else (q == 43092296))))))))) else (if q < 48197266 then (if q < 45591987 then (if q < 44441751 then (if q < 43983406 then (if q < 43345840 then (if q < 43235871 then (if q < 43134078 then (q == 43103268) else (q == 43134078)) else (if q < 43245761 then (q == 43235871) else (q == 43245761))) else (if q < 43754945 then (if q < 43396535 then (q == 43345840) else (q == 43396535)) else (if q < 43839831 then (q == 43754945) else (q == 43839831)))) else (if q < 44104684 then (if q < 44093375 then (if q < 43993296 then (q == 43983406) else (q == 43993296)) else (if q < 44102074 then (q == 44093375) else (q == 44102074))) else (if q < 44258149 then (if q < 44255539 then (q == 44104684) else (q == 44255539)) else (if q < 44358228 then (q == 44258149) else (q == 44358228))))) else (if q < 45077643 then (if q < 44852219 then (if q < 44581995 then (if q < 44551185 then (q == 44441751) else (q == 44551185)) else (if q < 44844452 then (q == 44581995) else (q == 44844452))) else (if q < 44877302 then (if q < 44869721 then (q == 44852219) else (q == 44869721)) else (if q < 45005684 then (q == 44877302) else (q == 45005684)))) else (if q < 45202862 then (if q < 45187077 then (if q < 45105763 then (q == 45077643) else (q == 45105763)) else (if q < 45189286 then (q == 45187077) else (q == 45189286))) else (if q < 45298720 then (if q < 45217887 then (q == 45202862) else (q == 45217887)) else (if q < 45329530 then (q == 45298720) else (if q < 45480344 then (q == 45329530) else (q == 45480344))))))) else (if q < 47273095 then (if q < 46325219 then (if q < 46017465 then (if q < 45950397 then (if q < 45864000 then (q == 45591987) else (q == 45864000)) else (if q < 45992078 then (q == 45950397) else (q == 45992078))) else (if q < 46199465 then (if q < 46090031 then (q == 46017465) else (q == 46090031)) else (if q < 46230275 then (q == 46199465) else (q == 46230275)))) else (if q < 46665804 then (if q < 46525560 then (if q < 46492732 then (q == 46325219) else (q == 46492732)) else (if q < 46634994 then (q == 46525560) else (q == 46634994))) else (if q < 46953530 then (if q < 46928261 then (q == 46665804) else (q == 46928261)) else (if q < 47072754 then (q == 46953530) else (q == 47072754))))) else (if q < 47678192 then (if q < 47465382 then (if q < 47382529 then (if q < 47311917 then (q == 47273095) else (q == 47311917)) else (if q < 47413339 then (q == 47382529) else (q == 47413339))) else (if q < 47647382 then (if q < 47537948 then (q == 47465382) else (q == 47537948)) else (if q < 47675796 then (q == 47647382) else (q == 47675796)))) else (if q < 48057022 then (if q < 47947809 then (if q < 47940649 then (q == 47678192) else (q == 47940649)) else (if q < 47965918 then (q == 47947809) else (q == 47965918))) else (if q < 48075887 then (if q < 48059452 then (q == 48057022) else (q == 48059452)) else (if q < 48101274 then (q == 48075887) else (if q < 48166456 then (q == 48101274) else (q == 48166456)))))))) else (if q < 51255607 then (if q < 49574499 then (if q < 49088275 then (if q < 48425727 then (if q < 48285483 then (if q < 48212917 then (q == 48197266) else (q == 48212917)) else (if q < 48394917 then (q == 48285483) else (q == 48394917))) else (if q < 48688184 then (if q < 48459723 then (q == 48425727) else (q == 48459723)) else (if q < 48960197 then (q == 48688184) else (q == 48960197)))) else (if q < 49312042 then (if q < 49171798 then (if q < 49113662 then (q == 49088275) else (q == 49113662)) else (if q < 49281232 then (q == 49171798) else (q == 49281232))) else (if q < 49504939 then (if q < 49395726 then (q == 49312042) else (q == 49395726)) else (if q < 49549191 then (q == 49504939) else (q == 49549191))))) else (if q < 50361908 then (if q < 49932909 then (if q < 49645183 then (if q < 49614373 then (q == 49574499) else (q == 49614373)) else (if q < 49907640 then (q == 49645183) else (q == 49907640))) else (if q < 50252474 then (if q < 50143261 then (q == 49932909) else (q == 50143261)) else (if q < 50296726 then (q == 50252474) else (q == 50296726)))) else (if q < 50655175 then (if q < 50408114 then (if q < 50392718 then (q == 50361908) else (q == 50392718)) else (if q < 50561579 then (q == 50408114) else (q == 50561579))) else (if q < 51055266 then (if q < 50927188 then (q == 50655175) else (q == 50927188)) else (if q < 51080653 then (q == 51055266) else (if q < 51155649 then (q == 51080653) else (q == 51155649))))))) else (if q < 54234986 then (if q < 52375105 then (if q < 51658308 then (if q < 51365041 then (if q < 51309114 then (q == 51255607) else (q == 51309114)) else (if q < 51395851 then (q == 51365041) else (q == 51395851))) else (if q < 52195429 then (if q < 52041964 then (q == 51658308) else (q == 52041964)) else (if q < 52267995 then (q == 52195429) else (q == 52267995)))) else (if q < 52670696 then (if q < 52408239 then (if q < 52377429 then (q == 52375105) else (q == 52377429)) else (if q < 52528570 then (q == 52408239) else (q == 52528570))) else (if q < 53276105 then (if q < 53122640 then (q == 52670696) else (q == 53122640)) else (if q < 54125773 then (q == 53276105) else (q == 54125773))))) else (if q < 57105152 then (if q < 54637687 then (if q < 54344420 then (if q < 54279238 then (q == 54234986) else (q == 54279238)) else (if q < 54375230 then (q == 54344420) else (q == 54375230))) else (if q < 55291626 then (if q < 55138161 then (q == 54637687) else (q == 55138161)) else (if q < 56236339 then (q == 55291626) else (q == 56236339)))) else (if q < 60647850 then (if q < 57358696 then (if q < 57258617 then (q == 57105152) else (q == 57258617)) else (if q < 60538416 then (q == 57358696) else (q == 60538416))) else (if q < 60941117 then (if q < 60678660 then (q == 60647850) else (q == 60678660)) else (if q < 63408582 then (q == 60941117) else (if q < 63562047 then (q == 63408582) else (q == 63562047))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 248134985 19071070 hit4) (upCost.drop 0) 4 62541626 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 15) 2 63562047 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 15) 1 44030094 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 14) 2 63562047 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 63562047 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 63562047 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 14) 1 44329613 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 13) 2 63562047 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 63562047 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 63562047 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 1 44821066 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 12) 2 63562047 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 63562047 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 63562047 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 1 45366402 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 2 63562047 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 63562047 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 63562047 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 11) 1 45560808 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 10) 2 63562047 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 63562047 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 63562047 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 10) 1 46634059 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 9) 2 63562047 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 63562047 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 63562047 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 9) 1 46869995 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 8) 2 63562047 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 63562047 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 63562047 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 8) 1 47364372 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 7) 2 63562047 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 63562047 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 63562047 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 7) 1 47623125 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 6) 2 63562047 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 63562047 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 63562047 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 6) 1 49347626 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 5) 2 63562047 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 63562047 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 63562047 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 5) 1 51392851 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 4) 2 63562047 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 63562047 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 63562047 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 4) 1 52152286 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 3) 2 63562047 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 63562047 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 63562047 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 3) 1 52547372 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 2) 2 63562047 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 63562047 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 63562047 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 2) 1 53369193 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 1) 2 63562047 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 63562047 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 63562047 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 1) 1 54683831 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 63562047 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 2 63562047 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 2 63562047 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 248134985 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 248134985 81612696 2 4 19071070 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8878216,10192854] : List ℕ).toFinset downCost.toFinset 2 10192854 19071070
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := SparseExchangePoints.answer
