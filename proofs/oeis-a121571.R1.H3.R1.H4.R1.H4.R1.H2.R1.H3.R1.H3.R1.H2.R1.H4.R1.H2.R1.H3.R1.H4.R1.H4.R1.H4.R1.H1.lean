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
private def hit4 (q : ℕ) : Bool := (if q < 50470991 then (if q < 46192629 then (if q < 44139239 then (if q < 43096432 then (if q < 42663588 then (if q < 42414283 then (if q < 42379316 then (q == 42377313) else (if q < 42398660 then (q == 42379316) else (q == 42398660))) else (if q < 42466358 then (q == 42414283) else (if q < 42620489 then (q == 42466358) else (q == 42620489)))) else (if q < 42834189 then (if q < 42729191 then (q == 42663588) else (if q < 42830784 then (q == 42729191) else (q == 42830784))) else (if q < 42985432 then (if q < 42956753 then (q == 42834189) else (q == 42956753)) else (if q < 43053116 then (q == 42985432) else (q == 43053116))))) else (if q < 43543525 then (if q < 43213893 then (if q < 43126851 then (q == 43096432) else (if q < 43161818 then (q == 43126851) else (q == 43161818))) else (if q < 43392282 then (if q < 43391704 then (q == 43213893) else (q == 43391704)) else (if q < 43411123 then (q == 43392282) else (q == 43411123)))) else (if q < 43734934 then (if q < 43596769 then (q == 43543525) else (if q < 43732324 then (q == 43596769) else (q == 43732324))) else (if q < 43846577 then (if q < 43843967 then (q == 43734934) else (q == 43843967)) else (if q < 44068406 then (q == 43846577) else (q == 44068406)))))) else (if q < 44923744 then (if q < 44433349 then (if q < 44235602 then (if q < 44176209 then (q == 44139239) else (if q < 44177108 then (q == 44176209) else (q == 44177108))) else (if q < 44344304 then (if q < 44293027 then (q == 44235602) else (q == 44293027)) else (if q < 44404670 then (q == 44344304) else (q == 44404670)))) else (if q < 44574768 then (if q < 44482469 then (q == 44433349) else (if q < 44510638 then (q == 44482469) else (q == 44510638))) else (if q < 44744712 then (if q < 44726011 then (q == 44574768) else (q == 44726011)) else (if q < 44815941 then (q == 44744712) else (q == 44815941))))) else (if q < 45587156 then (if q < 45180241 then (if q < 44991442 then (q == 44923744) else (if q < 45040562 then (q == 44991442) else (q == 45040562))) else (if q < 45358695 then (if q < 45180884 then (q == 45180241) else (q == 45180884)) else (if q < 45475513 then (q == 45358695) else (q == 45475513)))) else (if q < 45927776 then (if q < 45738977 then (q == 45587156) else (if q < 45926877 then (q == 45738977) else (q == 45926877))) else (if q < 46106230 then (if q < 45930386 then (q == 45927776) else (q == 45930386)) else (if q < 46173928 then (q == 46106230) else (q == 46173928))))))) else (if q < 48452282 then (if q < 47272406 then (if q < 46921463 then (if q < 46371661 then (if q < 46223048 then (q == 46192629) else (if q < 46260018 then (q == 46223048) else (q == 46260018))) else (if q < 46488479 then (q == 46371661) else (if q < 46711703 then (q == 46488479) else (q == 46711703)))) else (if q < 46942167 then (if q < 46939265 then (q == 46921463) else (if q < 46940164 then (q == 46939265) else (q == 46940164))) else (if q < 47109363 then (if q < 47007553 then (q == 46942167) else (q == 47007553)) else (if q < 47269796 then (q == 47109363) else (q == 47269796))))) else (if q < 47954555 then (if q < 47442504 then (if q < 47374794 then (q == 47272406) else (if q < 47393635 then (q == 47374794) else (q == 47393635))) else (if q < 47670965 then (if q < 47554147 then (q == 47442504) else (q == 47554147)) else (if q < 47689702 then (q == 47670965) else (q == 47689702)))) else (if q < 48122329 then (if q < 48019941 then (q == 47954555) else (if q < 48121751 then (q == 48019941) else (q == 48121751))) else (if q < 48190039 then (if q < 48159620 then (q == 48122329) else (q == 48159620)) else (if q < 48387182 then (q == 48190039) else (q == 48387182)))))) else (if q < 49304815 then (if q < 48906256 then (if q < 48557280 then (if q < 48454892 then (q == 48452282) else (if q < 48455470 then (q == 48454892) else (q == 48455470))) else (if q < 48717713 then (if q < 48702090 then (q == 48557280) else (q == 48702090)) else (if q < 48798453 then (q == 48717713) else (q == 48798453)))) else (if q < 49134717 then (if q < 48907155 then (q == 48906256) else (if q < 49023074 then (q == 48907155) else (q == 49023074))) else (if q < 49202427 then (if q < 49137619 then (q == 49134717) else (q == 49137619)) else (if q < 49288862 then (q == 49202427) else (q == 49288862))))) else (if q < 49921546 then (if q < 49569668 then (if q < 49465248 then (q == 49304815) else (if q < 49467858 then (q == 49465248) else (q == 49467858))) else (if q < 49721489 then (if q < 49637956 then (q == 49569668) else (q == 49637956)) else (if q < 49900199 then (q == 49721489) else (q == 49900199)))) else (if q < 50150007 then (if q < 50038364 then (q == 49921546) else (if q < 50088742 then (q == 50038364) else (q == 50088742))) else (if q < 50317203 then (if q < 50205560 then (q == 50150007) else (q == 50205560)) else (if q < 50354173 then (q == 50317203) else (q == 50354173)))))))) else (if q < 56963863 then (if q < 53184939 then (if q < 51672214 then (if q < 50903975 then (if q < 50669081 then (if q < 50647734 then (q == 50470991) else (if q < 50650344 then (q == 50647734) else (q == 50650344))) else (if q < 50736779 then (q == 50669081) else (if q < 50785899 then (q == 50736779) else (q == 50785899)))) else (if q < 51218526 then (if q < 50990065 then (q == 50903975) else (if q < 51101708 then (q == 50990065) else (q == 51101708))) else (if q < 51536659 then (if q < 51484314 then (q == 51218526) else (q == 51484314)) else (if q < 51653477 then (q == 51536659) else (q == 51653477))))) else (if q < 52401012 then (if q < 52116998 then (if q < 52002453 then (q == 51672214) else (if q < 52005355 then (q == 52002453) else (q == 52005355))) else (if q < 52233816 then (if q < 52172551 then (q == 52116998) else (q == 52172551)) else (if q < 52284194 then (q == 52233816) else (q == 52284194)))) else (if q < 52752890 then (if q < 52437982 then (q == 52401012) else (if q < 52684602 then (q == 52437982) else (q == 52684602))) else (if q < 53017743 then (if q < 53015133 then (q == 52752890) else (q == 53015133)) else (if q < 53120131 then (q == 53017743) else (q == 53120131)))))) else (if q < 54651593 then (if q < 54132519 then (if q < 53450370 then (if q < 53185517 then (q == 53184939) else (if q < 53447760 then (q == 53185517) else (q == 53447760))) else (if q < 53765278 then (if q < 53620468 then (q == 53450370) else (q == 53620468)) else (if q < 53867666 then (q == 53765278) else (q == 53867666)))) else (if q < 54368003 then (if q < 54197905 then (q == 54132519) else (if q < 54200807 then (q == 54197905) else (q == 54200807))) else (if q < 54630246 then (if q < 54463050 then (q == 54368003) else (q == 54463050)) else (if q < 54632856 then (q == 54630246) else (q == 54632856))))) else (if q < 55466826 then (if q < 55209686 then (if q < 54768411 then (q == 54651593) else (if q < 54880054 then (q == 54768411) else (q == 54880054))) else (if q < 55213195 then (if q < 55210585 then (q == 55209686) else (q == 55210585)) else (if q < 55380391 then (q == 55213195) else (q == 55380391)))) else (if q < 56392172 then (if q < 56099510 then (q == 55466826) else (if q < 56216328 then (q == 56099510) else (q == 56216328))) else (if q < 56735402 then (if q < 56657603 then (q == 56392172) else (q == 56657603)) else (if q < 56847045 then (q == 56735402) else (q == 56847045))))))) else (if q < 62402940 then (if q < 59488369 then (if q < 58305883 then (if q < 57747790 then (if q < 57293495 then (q == 56963863) else (if q < 57405138 then (q == 57293495) else (q == 57405138))) else (if q < 57840089 then (q == 57747790) else (if q < 58183319 then (q == 57840089) else (q == 58183319)))) else (if q < 58741412 then (if q < 58475981 then (q == 58305883) else (if q < 58587624 then (q == 58475981) else (q == 58587624))) else (if q < 59193097 then (if q < 58930854 then (q == 58741412) else (q == 58930854)) else (if q < 59195707 then (q == 59193097) else (q == 59195707))))) else (if q < 60671433 then (if q < 59923898 then (if q < 59488947 then (q == 59488369) else (if q < 59753800 then (q == 59488947) else (q == 59753800))) else (if q < 60272874 then (if q < 59943242 then (q == 59923898) else (q == 59943242)) else (if q < 60501335 then (q == 60272874) else (q == 60501335)))) else (if q < 61387650 then (if q < 60936286 then (q == 60671433) else (if q < 60955023 then (q == 60936286) else (q == 60955023))) else (if q < 61683821 then (if q < 61455360 then (q == 61387650) else (q == 61455360)) else (if q < 61720791 then (q == 61683821) else (q == 61720791)))))) else (if q < 65666333 then (if q < 63650812 then (if q < 62903277 then (if q < 62468326 then (q == 62402940) else (if q < 62570136 then (q == 62468326) else (q == 62570136))) else (if q < 63150475 then (if q < 63038832 then (q == 62903277) else (q == 63038832)) else (if q < 63471459 then (q == 63150475) else (q == 63471459)))) else (if q < 64486749 then (if q < 64051220 then (q == 63650812) else (if q < 64483847 then (q == 64051220) else (q == 64483847))) else (if q < 65234284 then (if q < 64653945 then (q == 64486749) else (q == 64653945)) else (if q < 65499137 then (q == 65234284) else (q == 65499137))))) else (if q < 68213663 then (if q < 66450838 then (if q < 66018211 then (q == 65666333) else (if q < 66246672 then (q == 66018211) else (q == 66246672))) else (if q < 67466128 then (if q < 67132987 then (q == 66450838) else (q == 67132987)) else (if q < 67633324 then (q == 67466128) else (q == 67633324)))) else (if q < 72196175 then (if q < 69216796 then (q == 68213663) else (if q < 70229184 then (q == 69216796) else (q == 70229184))) else (if q < 73936754 then (if q < 72754268 then (q == 72196175) else (q == 72754268)) else (if q < 78499605 then (q == 73936754) else (q == 78499605)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 250471229 42322539 hit4) (upCost.drop 0) 4 54227715 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 30) 3 78499605 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 30) 2 56110316 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 29) 3 78499605 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 30) 3 78499605 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 30) 3 78499605 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 29) 2 56132235 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 28) 3 78499605 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 29) 3 78499605 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 29) 3 78499605 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 28) 2 56144679 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 27) 3 78499605 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 28) 3 78499605 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 28) 3 78499605 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 27) 2 56188645 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 26) 3 78499605 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 27) 3 78499605 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 27) 3 78499605 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 26) 2 56224096 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 25) 3 78499605 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 26) 3 78499605 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 26) 3 78499605 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 25) 2 56287779 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 24) 3 78499605 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 25) 3 78499605 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 25) 3 78499605 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 24) 2 56395225 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 23) 3 78499605 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 24) 3 78499605 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 24) 3 78499605 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 23) 2 56459938 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 22) 3 78499605 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 23) 3 78499605 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 23) 3 78499605 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 22) 2 56495315 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 21) 3 78499605 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 22) 3 78499605 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 22) 3 78499605 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 21) 2 56572518 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 20) 3 78499605 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 21) 3 78499605 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 21) 3 78499605 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 20) 2 56614512 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 19) 3 78499605 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 20) 3 78499605 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 20) 3 78499605 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 19) 2 56705717 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 18) 3 78499605 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 19) 3 78499605 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 19) 3 78499605 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 18) 2 57110289 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 17) 3 78499605 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 18) 3 78499605 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 18) 3 78499605 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 17) 2 57253436 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 16) 3 78499605 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 17) 3 78499605 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 17) 3 78499605 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 16) 2 57494167 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 15) 3 78499605 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 16) 3 78499605 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 16) 3 78499605 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 15) 2 57581774 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 14) 3 78499605 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 15) 3 78499605 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 15) 3 78499605 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 14) 2 58080038 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 13) 3 78499605 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 14) 3 78499605 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 14) 3 78499605 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 13) 2 58192543 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 12) 3 78499605 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 13) 3 78499605 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 13) 3 78499605 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 12) 2 58557908 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 11) 3 78499605 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 12) 3 78499605 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 12) 3 78499605 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 11) 2 58967652 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 10) 3 78499605 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 11) 3 78499605 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 11) 3 78499605 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 11) 2 59267171 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 11) 1 39735218 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 10) 2 59267171 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 11) 2 59267171 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 11) 2 59267171 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 9) 3 78499605 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 10) 3 78499605 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 10) 3 78499605 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 11) 2 59758624 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 11) 1 40226671 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 10) 2 59758624 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 11) 2 59758624 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 11) 2 59758624 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 10) 1 40526190 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 9) 2 59758624 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 10) 2 59758624 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 10) 2 59758624 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 8) 3 78499605 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 9) 3 78499605 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 9) 3 78499605 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 11) 2 60303960 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 11) 1 40772007 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 10) 2 60303960 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 11) 2 60303960 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 11) 2 60303960 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 10) 1 41071526 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 9) 2 60303960 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 10) 2 60303960 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 10) 2 60303960 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 9) 1 41562979 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 8) 2 60303960 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 9) 2 60303960 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 9) 2 60303960 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 7) 3 78499605 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 8) 3 78499605 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 8) 3 78499605 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 11) 2 60498366 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 11) 1 40966413 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 10) 2 60498366 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 11) 2 60498366 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 11) 2 60498366 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 10) 1 41265932 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 9) 2 60498366 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 10) 2 60498366 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 10) 2 60498366 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 9) 1 41757385 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 8) 2 60498366 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 9) 2 60498366 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 9) 2 60498366 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 8) 1 42302721 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 7) 2 60498366 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 8) 2 60498366 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 8) 2 60498366 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 6) 3 78499605 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 7) 3 78499605 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 7) 3 78499605 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 11) 2 61571617 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 11) 1 42039664 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 10) 2 61571617 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 11) 2 61571617 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 11) 2 61571617 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 10) 1 42339183 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 9) 2 61571617 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 10) 2 61571617 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 10) 2 61571617 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 9) 1 42830636 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 8) 2 61571617 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 9) 2 61571617 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 9) 2 61571617 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 8) 1 43375972 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 7) 2 61571617 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 8) 2 61571617 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 8) 2 61571617 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 7) 1 43570378 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 6) 2 61571617 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 7) 2 61571617 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 7) 2 61571617 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 5) 3 78499605 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 6) 3 78499605 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 6) 3 78499605 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 11) 2 61807553 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 11) 1 42275600 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 10) 2 61807553 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 11) 2 61807553 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 11) 2 61807553 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 10) 1 42575119 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 9) 2 61807553 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 10) 2 61807553 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 10) 2 61807553 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 9) 1 43066572 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 8) 2 61807553 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 9) 2 61807553 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 9) 2 61807553 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 8) 1 43611908 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 7) 2 61807553 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 8) 2 61807553 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 8) 2 61807553 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 7) 1 43806314 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 6) 2 61807553 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 7) 2 61807553 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 7) 2 61807553 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 6) 1 44879565 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 5) 2 61807553 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 6) 2 61807553 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 6) 2 61807553 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 4) 3 78499605 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 5) 3 78499605 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 5) 3 78499605 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 11) 2 62301930 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 11) 1 42769977 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 10) 2 62301930 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 11) 2 62301930 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 11) 2 62301930 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 10) 1 43069496 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 9) 2 62301930 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 10) 2 62301930 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 10) 2 62301930 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 9) 1 43560949 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 8) 2 62301930 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 9) 2 62301930 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 9) 2 62301930 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 8) 1 44106285 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 7) 2 62301930 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 8) 2 62301930 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 8) 2 62301930 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 7) 1 44300691 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 6) 2 62301930 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 7) 2 62301930 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 7) 2 62301930 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 6) 1 45373942 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 5) 2 62301930 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 6) 2 62301930 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 6) 2 62301930 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 5) 1 45609878 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 4) 2 62301930 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 5) 2 62301930 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 5) 2 62301930 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 3) 3 78499605 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 4) 3 78499605 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 4) 3 78499605 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 11) 2 62560683 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 11) 1 43028730 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 10) 2 62560683 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 11) 2 62560683 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 11) 2 62560683 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 10) 1 43328249 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 9) 2 62560683 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 10) 2 62560683 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 10) 2 62560683 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 9) 1 43819702 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 8) 2 62560683 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 9) 2 62560683 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 9) 2 62560683 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 8) 1 44365038 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 7) 2 62560683 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 8) 2 62560683 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 8) 2 62560683 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 7) 1 44559444 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 6) 2 62560683 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 7) 2 62560683 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 7) 2 62560683 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 6) 1 45632695 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 5) 2 62560683 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 6) 2 62560683 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 6) 2 62560683 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 5) 1 45868631 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 4) 2 62560683 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 5) 2 62560683 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 5) 2 62560683 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 4) 1 46363008 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 3) 2 62560683 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 4) 2 62560683 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 4) 2 62560683 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 2) 3 78499605 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 3) 3 78499605 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 3) 3 78499605 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 11) 2 64285184 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 11) 1 44753231 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 10) 2 64285184 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 11) 2 64285184 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 11) 2 64285184 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 10) 1 45052750 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 9) 2 64285184 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 10) 2 64285184 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 10) 2 64285184 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 9) 1 45544203 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 8) 2 64285184 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 9) 2 64285184 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 9) 2 64285184 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 8) 1 46089539 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 7) 2 64285184 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 8) 2 64285184 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 8) 2 64285184 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 7) 1 46283945 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 6) 2 64285184 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 7) 2 64285184 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 7) 2 64285184 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 6) 1 47357196 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 5) 2 64285184 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 6) 2 64285184 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 6) 2 64285184 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 5) 1 47593132 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 4) 2 64285184 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 5) 2 64285184 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 5) 2 64285184 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 4) 1 48087509 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 3) 2 64285184 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 4) 2 64285184 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 4) 2 64285184 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 3) 1 48346262 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 2) 2 64285184 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 3) 2 64285184 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 3) 2 64285184 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 1) 3 78499605 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 2) 3 78499605 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 2) 3 78499605 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 11) 2 66330409 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 11) 1 46798456 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 10) 2 66330409 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 11) 2 66330409 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 11) 2 66330409 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 10) 1 47097975 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 9) 2 66330409 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 10) 2 66330409 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 10) 2 66330409 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 9) 1 47589428 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 8) 2 66330409 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 9) 2 66330409 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 9) 2 66330409 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 8) 1 48134764 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 7) 2 66330409 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 8) 2 66330409 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 8) 2 66330409 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 7) 1 48329170 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 6) 2 66330409 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 7) 2 66330409 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 7) 2 66330409 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 6) 1 49402421 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 5) 2 66330409 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 6) 2 66330409 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 6) 2 66330409 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 5) 1 49638357 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 4) 2 66330409 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 5) 2 66330409 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 5) 2 66330409 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 4) 1 50132734 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 3) 2 66330409 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 4) 2 66330409 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 4) 2 66330409 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 3) 1 50391487 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 2) 2 66330409 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 3) 2 66330409 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 3) 2 66330409 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 2) 1 52115988 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 1) 2 66330409 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 2) 2 66330409 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 2) 2 66330409 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 78499605 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 1) 3 78499605 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 1) 3 78499605 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250471229 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250471229 96550254 3 4 42322539 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([12169196,14214421,15938922] : List ℕ).toFinset downCost.toFinset 3 15938922 42322539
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
