import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 247535153+99486330 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 26881199 then (if q < 21706368 then (if q < 19350169 then (if q < 18246406 then (if q < 17792718 then (if q < 17587344 then (if q < 17437613 then (if q < 17360091 then (if q < 17341250 then (q == 17338640) else (q == 17341250)) else (if q < 17369419 then (q == 17360091) else (if q < 17400643 then (q == 17369419) else (q == 17400643)))) else (if q < 17462479 then (if q < 17447218 then (q == 17437613) else (if q < 17454624 then (q == 17447218) else (q == 17454624))) else (if q < 17509935 then (q == 17462479) else (if q < 17558861 then (q == 17509935) else (q == 17558861))))) else (if q < 17675679 then (if q < 17598390 then (if q < 17594881 then (q == 17587344) else (if q < 17595780 then (q == 17594881) else (q == 17595780))) else (if q < 17603493 then (q == 17598390) else (if q < 17655054 then (q == 17603493) else (q == 17655054)))) else (if q < 17752521 then (if q < 17684233 then (q == 17675679) else (if q < 17727332 then (q == 17684233) else (q == 17727332))) else (if q < 17773591 then (q == 17752521) else (if q < 17774234 then (q == 17773591) else (q == 17774234)))))) else (if q < 18017374 then (if q < 17920485 then (if q < 17860633 then (if q < 17792935 then (q == 17792718) else (if q < 17795620 then (q == 17792935) else (q == 17795620))) else (if q < 17883515 then (q == 17860633) else (if q < 17891052 then (q == 17883515) else (q == 17891052)))) else (if q < 17962816 then (if q < 17928022 then (q == 17920485) else (if q < 17939196 then (q == 17928022) else (q == 17939196))) else (if q < 18005311 then (q == 17962816) else (if q < 18014764 then (q == 18005311) else (q == 18014764))))) else (if q < 18156483 then (if q < 18057863 then (if q < 18034963 then (q == 18017374) else (if q < 18039665 then (q == 18034963) else (q == 18039665))) else (if q < 18116954 then (q == 18057863) else (if q < 18119762 then (q == 18116954) else (q == 18119762)))) else (if q < 18225059 then (if q < 18184570 then (q == 18156483) else (if q < 18185148 then (q == 18184570) else (q == 18185148))) else (if q < 18227669 then (q == 18225059) else (if q < 18228464 then (q == 18227669) else (q == 18228464))))))) else (if q < 18804499 then (if q < 18607269 then (if q < 18459606 then (if q < 18379707 then (if q < 18351028 then (q == 18246406) else (if q < 18363224 then (q == 18351028) else (q == 18363224))) else (if q < 18447391 then (q == 18379707) else (if q < 18450001 then (q == 18447391) else (q == 18450001)))) else (if q < 18523736 then (if q < 18474867 then (q == 18459606) else (if q < 18521126 then (q == 18474867) else (q == 18521126))) else (if q < 18551905 then (q == 18523736) else (if q < 18602634 then (q == 18551905) else (q == 18602634))))) else (if q < 18692421 then (if q < 18620099 then (if q < 18608168 then (q == 18607269) else (if q < 18610171 then (q == 18608168) else (q == 18610171))) else (if q < 18668020 then (q == 18620099) else (if q < 18675557 then (q == 18668020) else (q == 18675557)))) else (if q < 18777367 then (if q < 18764909 then (q == 18692421) else (if q < 18769830 then (q == 18764909) else (q == 18769830))) else (if q < 18785979 then (q == 18777367) else (if q < 18786557 then (q == 18785979) else (q == 18786557)))))) else (if q < 19102971 then (if q < 18940410 then (if q < 18867297 then (if q < 18805398 then (q == 18804499) else (if q < 18808008 then (q == 18805398) else (q == 18808008))) else (if q < 18895135 then (q == 18867297) else (if q < 18937800 then (q == 18895135) else (q == 18937800)))) else (if q < 19038096 then (if q < 18975204 then (q == 18940410) else (if q < 19017699 then (q == 18975204) else (q == 19017699))) else (if q < 19042798 then (q == 19038096) else (if q < 19061639 then (q == 19042798) else (q == 19061639))))) else (if q < 19200438 then (if q < 19132150 then (if q < 19110508 then (q == 19102971) else (if q < 19129209 then (q == 19110508) else (q == 19129209))) else (if q < 19187797 then (q == 19132150) else (if q < 19197536 then (q == 19187797) else (q == 19197536)))) else (if q < 19240852 then (if q < 19222151 then (q == 19200438) else (if q < 19238526 then (q == 19222151) else (q == 19238526))) else (if q < 19299440 then (q == 19240852) else (if q < 19338969 then (q == 19299440) else (q == 19338969)))))))) else (if q < 20385717 then (if q < 19858043 then (if q < 19651224 then (if q < 19533514 then (if q < 19367634 then (if q < 19357706 then (q == 19350169) else (q == 19357706)) else (if q < 19453228 then (q == 19367634) else (if q < 19462681 then (q == 19453228) else (q == 19462681)))) else (if q < 19629877 then (if q < 19570484 then (q == 19533514) else (if q < 19622559 then (q == 19570484) else (q == 19622559))) else (if q < 19632487 then (q == 19629877) else (if q < 19642670 then (q == 19632487) else (q == 19642670))))) else (if q < 19789755 then (if q < 19687945 then (if q < 19671153 then (q == 19651224) else (if q < 19687302 then (q == 19671153) else (q == 19687302))) else (if q < 19694323 then (q == 19687945) else (if q < 19768042 then (q == 19694323) else (q == 19768042)))) else (if q < 19811141 then (if q < 19790333 then (q == 19789755) else (if q < 19798945 then (q == 19790333) else (q == 19798945))) else (if q < 19827624 then (q == 19811141) else (if q < 19850506 then (q == 19827624) else (q == 19850506)))))) else (if q < 20200185 then (if q < 19986985 then (if q < 19904913 then (if q < 19876744 then (q == 19858043) else (if q < 19879685 then (q == 19876744) else (q == 19879685))) else (if q < 19907523 then (q == 19904913) else (if q < 19969043 then (q == 19907523) else (q == 19969043)))) else (if q < 20120286 then (if q < 20050484 then (q == 19986985) else (if q < 20055186 then (q == 20050484) else (q == 20055186))) else (if q < 20122896 then (q == 20120286) else (if q < 20123474 then (q == 20122896) else (q == 20123474))))) else (if q < 20250914 then (if q < 20210216 then (if q < 20200763 then (q == 20200185) else (if q < 20209317 then (q == 20200763) else (q == 20209317))) else (if q < 20212826 then (q == 20210216) else (if q < 20225284 then (q == 20212826) else (q == 20225284)))) else (if q < 20330215 then (if q < 20252416 then (q == 20250914) else (if q < 20318019 then (q == 20252416) else (q == 20318019))) else (if q < 20370094 then (q == 20330215) else (if q < 20380022 then (q == 20370094) else (q == 20380022))))))) else (if q < 21099141 then (if q < 20691078 then (if q < 20574260 then (if q < 20465616 then (if q < 20434837 then (q == 20385717) else (if q < 20441858 then (q == 20434837) else (q == 20441858))) else (if q < 20466457 then (q == 20465616) else (if q < 20558676 then (q == 20466457) else (q == 20558676)))) else (if q < 20655058 then (if q < 20575159 then (q == 20574260) else (if q < 20635714 then (q == 20575159) else (q == 20635714))) else (if q < 20683541 then (q == 20655058) else (if q < 20686443 then (q == 20683541) else (q == 20686443))))) else (if q < 20870431 then (if q < 20805623 then (if q < 20752970 then (q == 20691078) else (if q < 20802721 then (q == 20752970) else (q == 20802721))) else (if q < 20853639 then (q == 20805623) else (if q < 20869788 then (q == 20853639) else (q == 20869788)))) else (if q < 20981431 then (if q < 20888308 then (q == 20870431) else (if q < 20972819 then (q == 20888308) else (q == 20972819))) else (if q < 20984690 then (q == 20981431) else (if q < 20999951 then (q == 20984690) else (q == 20999951)))))) else (if q < 21391803 then (if q < 21305960 then (if q < 21213151 then (if q < 21133252 then (q == 21099141) else (if q < 21135862 then (q == 21133252) else (q == 21135862))) else (if q < 21215959 then (q == 21213151) else (if q < 21237672 then (q == 21215959) else (q == 21237672)))) else (if q < 21324661 then (if q < 21321152 then (q == 21305960) else (if q < 21323762 then (q == 21321152) else (q == 21323762))) else (if q < 21342603 then (q == 21324661) else (if q < 21383249 then (q == 21342603) else (q == 21383249))))) else (if q < 21617323 then (if q < 21500505 then (if q < 21433978 then (q == 21391803) else (if q < 21434902 then (q == 21433978) else (q == 21434902))) else (if q < 21568203 then (q == 21500505) else (if q < 21589550 then (q == 21568203) else (q == 21589550)))) else (if q < 21657234 then (if q < 21648102 then (q == 21617323) else (if q < 21654293 then (q == 21648102) else (q == 21654293))) else (if q < 21666839 then (q == 21657234) else (if q < 21698831 then (q == 21666839) else (q == 21698831))))))))) else (if q < 23951555 then (if q < 22836779 then (if q < 22315738 then (if q < 21963494 then (if q < 21818011 then (if q < 21756746 then (if q < 21735033 then (q == 21706368) else (q == 21735033)) else (if q < 21765936 then (q == 21756746) else (if q < 21778132 then (q == 21765936) else (q == 21778132)))) else (if q < 21873564 then (if q < 21846676 then (q == 21818011) else (if q < 21866027 then (q == 21846676) else (q == 21866027))) else (if q < 21882754 then (q == 21873564) else (if q < 21900696 then (q == 21882754) else (q == 21900696))))) else (if q < 22099466 then (if q < 22022177 then (if q < 21985207 then (q == 21963494) else (if q < 22017475 then (q == 21985207) else (q == 22017475))) else (if q < 22070794 then (q == 22022177) else (if q < 22071297 then (q == 22070794) else (q == 22071297)))) else (if q < 22182437 then (if q < 22138995 then (q == 22099466) else (if q < 22167176 then (q == 22138995) else (q == 22167176))) else (if q < 22217905 then (q == 22182437) else (if q < 22293126 then (q == 22217905) else (q == 22293126)))))) else (if q < 22503638 then (if q < 22395637 then (if q < 22336225 then (if q < 22318348 then (q == 22315738) else (if q < 22333540 then (q == 22318348) else (q == 22333540))) else (if q < 22336442 then (q == 22336225) else (if q < 22337085 then (q == 22336442) else (q == 22337085)))) else (if q < 22432607 then (if q < 22401828 then (q == 22395637) else (if q < 22404769 then (q == 22401828) else (q == 22404769))) else (if q < 22446366 then (q == 22432607) else (if q < 22453903 then (q == 22446366) else (q == 22453903))))) else (if q < 22666681 then (if q < 22575568 then (if q < 22506248 then (q == 22503638) else (if q < 22525667 then (q == 22506248) else (q == 22525667))) else (if q < 22650532 then (q == 22575568) else (if q < 22658069 then (q == 22650532) else (q == 22658069)))) else (if q < 22769712 then (if q < 22747421 then (q == 22666681) else (if q < 22769069 then (q == 22747421) else (q == 22769069))) else (if q < 22787910 then (q == 22769712) else (if q < 22790520 then (q == 22787910) else (q == 22790520))))))) else (if q < 23516026 then (if q < 23204663 then (if q < 23083760 then (if q < 22948422 then (if q < 22839720 then (q == 22836779) else (if q < 22886530 then (q == 22839720) else (q == 22886530))) else (if q < 23065240 then (q == 22948422) else (if q < 23083182 then (q == 23065240) else (q == 23083182)))) else (if q < 23114756 then (if q < 23083977 then (q == 23083760) else (if q < 23086587 then (q == 23083977) else (q == 23086587))) else (if q < 23180142 then (q == 23114756) else (if q < 23182950 then (q == 23180142) else (q == 23182950))))) else (if q < 23332681 then (if q < 23281952 then (if q < 23253783 then (q == 23204663) else (if q < 23255272 then (q == 23253783) else (q == 23255272))) else (if q < 23305514 then (q == 23281952) else (if q < 23321481 then (q == 23305514) else (q == 23321481)))) else (if q < 23348830 then (if q < 23340218 then (q == 23332681) else (if q < 23348613 then (q == 23340218) else (q == 23348613))) else (if q < 23414216 then (q == 23348830) else (if q < 23475612 then (q == 23414216) else (q == 23475612)))))) else (if q < 23750648 then (if q < 23587255 then (if q < 23519214 then (if q < 23516604 then (q == 23516026) else (if q < 23518711 then (q == 23516604) else (q == 23518711))) else (if q < 23538055 then (q == 23519214) else (if q < 23584314 then (q == 23538055) else (q == 23584314)))) else (if q < 23670457 then (if q < 23615093 then (q == 23587255) else (if q < 23665822 then (q == 23615093) else (q == 23665822))) else (if q < 23673359 then (q == 23670457) else (if q < 23741043 then (q == 23673359) else (q == 23741043))))) else (if q < 23849167 then (if q < 23785002 then (if q < 23758054 then (q == 23750648) else (if q < 23781457 then (q == 23758054) else (q == 23781457))) else (if q < 23833018 then (q == 23785002) else (if q < 23840555 then (q == 23833018) else (q == 23840555)))) else (if q < 23867687 then (if q < 23849745 then (q == 23849167) else (if q < 23862291 then (q == 23849745) else (q == 23862291))) else (if q < 23901820 then (q == 23867687) else (if q < 23930485 then (q == 23901820) else (q == 23930485)))))))) else (if q < 25365761 then (if q < 24685747 then (if q < 24362628 then (if q < 24183275 then (if q < 24096148 then (if q < 23952198 then (q == 23951555) else (if q < 24069016 then (q == 23952198) else (q == 24069016))) else (if q < 24096365 then (q == 24096148) else (if q < 24105986 then (q == 24096365) else (q == 24105986)))) else (if q < 24266246 then (if q < 24192728 then (q == 24183275) else (if q < 24195338 then (q == 24192728) else (q == 24195338))) else (if q < 24300531 then (q == 24266246) else (if q < 24352606 then (q == 24300531) else (q == 24352606))))) else (if q < 24528992 then (if q < 24420894 then (if q < 24413357 then (q == 24362628) else (if q < 24417349 then (q == 24413357) else (q == 24417349))) else (if q < 24488000 then (q == 24420894) else (if q < 24488578 then (q == 24488000) else (q == 24488578)))) else (if q < 24549836 then (if q < 24531099 then (q == 24528992) else (if q < 24531894 then (q == 24531099) else (q == 24531894))) else (if q < 24596702 then (q == 24549836) else (if q < 24683137 then (q == 24596702) else (q == 24683137)))))) else (if q < 24982463 then (if q < 24852943 then (if q < 24753431 then (if q < 24699090 then (q == 24685747) else (if q < 24701700 then (q == 24699090) else (q == 24701700))) else (if q < 24763036 then (q == 24753431) else (if q < 24788135 then (q == 24763036) else (q == 24788135)))) else (if q < 24923529 then (if q < 24853521 then (q == 24852943) else (if q < 24862133 then (q == 24853521) else (q == 24862133))) else (if q < 24942873 then (q == 24923529) else (if q < 24963943 then (q == 24942873) else (q == 24963943))))) else (if q < 25198565 then (if q < 25115764 then (if q < 25032231 then (q == 24982463) else (if q < 25050173 then (q == 25032231) else (q == 25050173))) else (if q < 25118374 then (q == 25115764) else (if q < 25195663 then (q == 25118374) else (q == 25195663)))) else (if q < 25288472 then (if q < 25272505 then (q == 25198565) else (if q < 25278634 then (q == 25272505) else (q == 25278634))) else (if q < 25315604 then (q == 25288472) else (if q < 25315821 then (q == 25315604) else (q == 25315821))))))) else (if q < 26131054 then (if q < 25800523 then (if q < 25535670 then (if q < 25433282 then (if q < 25416490 then (q == 25365761) else (if q < 25432639 then (q == 25416490) else (q == 25432639))) else (if q < 25483017 then (q == 25433282) else (if q < 25500966 then (q == 25483017) else (q == 25500966)))) else (if q < 25671064 then (if q < 25544282 then (q == 25535670) else (if q < 25599835 then (q == 25544282) else (q == 25599835))) else (if q < 25711478 then (q == 25671064) else (if q < 25748448 then (q == 25711478) else (q == 25748448))))) else (if q < 25954654 then (if q < 25868811 then (if q < 25865266 then (q == 25800523) else (if q < 25865909 then (q == 25865266) else (q == 25865909))) else (if q < 25935917 then (q == 25868811) else (if q < 25946100 then (q == 25935917) else (q == 25946100)))) else (if q < 26044619 then (if q < 25997753 then (q == 25954654) else (if q < 26036007 then (q == 25997753) else (q == 26036007))) else (if q < 26063139 then (q == 26044619) else (if q < 26063356 then (q == 26063139) else (q == 26063356)))))) else (if q < 26454991 then (if q < 26319597 then (if q < 26210953 then (if q < 26164949 then (q == 26131054) else (if q < 26180174 then (q == 26164949) else (q == 26180174))) else (if q < 26298250 then (q == 26210953) else (if q < 26300860 then (q == 26298250) else (q == 26300860)))) else (if q < 26387281 then (if q < 26378149 then (q == 26319597) else (if q < 26384340 then (q == 26378149) else (q == 26384340))) else (if q < 26428878 then (q == 26387281) else (if q < 26436415 then (q == 26428878) else (q == 26436415))))) else (if q < 26683452 then (if q < 26548058 then (if q < 26495983 then (q == 26454991) else (if q < 26498090 then (q == 26495983) else (q == 26498090))) else (if q < 26612801 then (q == 26548058) else (if q < 26633645 then (q == 26612801) else (q == 26633645)))) else (if q < 26745288 then (if q < 26720422 then (q == 26683452) else (if q < 26730027 then (q == 26720422) else (q == 26730027))) else (if q < 26877690 then (q == 26745288) else (if q < 26878589 then (q == 26877690) else (q == 26878589)))))))))) else (if q < 35337517 then (if q < 30603961 then (if q < 28579214 then (if q < 27816634 then (if q < 27399630 then (if q < 27066272 then (if q < 26958488 then (if q < 26930934 then (q == 26881199) else (q == 26930934)) else (if q < 27047752 then (q == 26958488) else (if q < 27048395 then (q == 27047752) else (q == 27048395)))) else (if q < 27162654 then (if q < 27066489 then (q == 27066272) else (if q < 27069099 then (q == 27066489) else (q == 27069099))) else (if q < 27245625 then (q == 27162654) else (if q < 27396728 then (q == 27245625) else (q == 27396728))))) else (if q < 27627192 then (if q < 27511273 then (if q < 27402571 then (q == 27399630) else (if q < 27467957 then (q == 27402571) else (q == 27467957))) else (if q < 27566826 then (q == 27511273) else (if q < 27569767 then (q == 27566826) else (q == 27569767)))) else (if q < 27678469 then (if q < 27628091 then (q == 27627192) else (if q < 27646033 then (q == 27628091) else (q == 27646033))) else (if q < 27767514 then (q == 27678469) else (if q < 27795287 then (q == 27767514) else (q == 27795287)))))) else (if q < 28177944 then (if q < 28060176 then (if q < 27884332 then (if q < 27832257 then (q == 27816634) else (if q < 27844803 then (q == 27832257) else (q == 27844803))) else (if q < 27902908 then (q == 27884332) else (if q < 28038463 then (q == 27902908) else (q == 28038463)))) else (if q < 28081562 then (if q < 28078660 then (q == 28060176) else (if q < 28078877 then (q == 28078660) else (q == 28078877))) else (if q < 28147165 then (q == 28081562) else (if q < 28150106 then (q == 28147165) else (q == 28150106))))) else (if q < 28395869 then (if q < 28325607 then (if q < 28248758 then (q == 28177944) else (if q < 28320905 then (q == 28248758) else (q == 28320905))) else (if q < 28345140 then (q == 28325607) else (if q < 28374727 then (q == 28345140) else (q == 28374727)))) else (if q < 28471090 then (if q < 28403406 then (q == 28395869) else (if q < 28412018 then (q == 28403406) else (q == 28412018))) else (if q < 28514406 then (q == 28471090) else (if q < 28515049 then (q == 28514406) else (q == 28515049))))))) else (if q < 29592180 then (if q < 29073142 then (if q < 28844645 then (if q < 28650443 then (if q < 28579792 then (q == 28579214) else (if q < 28631867 then (q == 28579792) else (q == 28631867))) else (if q < 28809678 then (q == 28650443) else (if q < 28829097 then (q == 28809678) else (q == 28829097)))) else (if q < 28961499 then (if q < 28925479 then (q == 28844645) else (if q < 28953962 then (q == 28925479) else (q == 28953962))) else (if q < 29014743 then (q == 28961499) else (if q < 29050851 then (q == 29014743) else (q == 29050851))))) else (if q < 29415794 then (if q < 29261146 then (if q < 29093950 then (q == 29073142) else (if q < 29159553 then (q == 29093950) else (q == 29159553))) else (if q < 29261941 then (q == 29261146) else (if q < 29264551 then (q == 29261941) else (q == 29264551)))) else (if q < 29508093 then (if q < 29483478 then (q == 29415794) else (if q < 29486380 then (q == 29483478) else (q == 29486380))) else (if q < 29526794 then (q == 29508093) else (if q < 29557213 then (q == 29526794) else (q == 29557213)))))) else (if q < 30045651 then (if q < 29822644 then (if q < 29613024 then (if q < 29594183 then (q == 29592180) else (if q < 29595082 then (q == 29594183) else (q == 29595082))) else (if q < 29653576 then (q == 29613024) else (if q < 29762278 then (q == 29653576) else (q == 29762278)))) else (if q < 29928612 then (if q < 29841485 then (q == 29822644) else (if q < 29851323 then (q == 29841485) else (q == 29851323))) else (if q < 29973887 then (q == 29928612) else (if q < 30027131 then (q == 29973887) else (q == 30027131))))) else (if q < 30255628 then (if q < 30143985 then (if q < 30045868 then (q == 30045651) else (if q < 30136448 then (q == 30045868) else (q == 30136448))) else (if q < 30162686 then (q == 30143985) else (if q < 30233915 then (q == 30162686) else (q == 30233915)))) else (if q < 30409416 then (if q < 30274329 then (q == 30255628) else (if q < 30341718 then (q == 30274329) else (q == 30341718))) else (if q < 30498768 then (q == 30409416) else (if q < 30598858 then (q == 30498768) else (q == 30598858)))))))) else (if q < 32811609 then (if q < 31610603 then (if q < 31017842 then (if q < 30774666 then (if q < 30607470 then (if q < 30606571 then (q == 30603961) else (q == 30606571)) else (if q < 30665964 then (q == 30607470) else (if q < 30727800 then (q == 30665964) else (q == 30727800)))) else (if q < 30863711 then (if q < 30776669 then (q == 30774666) else (if q < 30861101 then (q == 30776669) else (q == 30861101))) else (if q < 30941000 then (q == 30863711) else (if q < 31005130 then (q == 30941000) else (q == 31005130))))) else (if q < 31354106 then (if q < 31156951 then (if q < 31060941 then (q == 31017842) else (if q < 31156373 then (q == 31060941) else (q == 31156373))) else (if q < 31228137 then (q == 31156951) else (if q < 31246303 then (q == 31228137) else (q == 31246303)))) else (if q < 31493785 then (if q < 31421804 then (q == 31354106) else (if q < 31450469 then (q == 31421804) else (q == 31450469))) else (if q < 31524204 then (q == 31493785) else (if q < 31591902 then (q == 31524204) else (q == 31591902)))))) else (if q < 32339437 then (if q < 31940878 then (if q < 31789057 then (if q < 31611246 then (q == 31610603) else (if q < 31786447 then (q == 31611246) else (q == 31786447))) else (if q < 31789635 then (q == 31789057) else (if q < 31808476 then (q == 31789635) else (q == 31808476)))) else (if q < 32132618 then (if q < 32051878 then (q == 31940878) else (if q < 32129677 then (q == 32051878) else (q == 32129677))) else (if q < 32169339 then (q == 32132618) else (if q < 32241320 then (q == 32169339) else (q == 32241320))))) else (if q < 32623027 then (if q < 32465759 then (if q < 32357239 then (q == 32339437) else (if q < 32358138 then (q == 32357239) else (q == 32358138))) else (if q < 32536592 then (q == 32465759) else (if q < 32604290 then (q == 32536592) else (q == 32604290)))) else (if q < 32690380 then (if q < 32632955 then (q == 32623027) else (if q < 32687770 then (q == 32632955) else (q == 32687770))) else (if q < 32799413 then (q == 32690380) else (if q < 32802023 then (q == 32799413) else (q == 32802023))))))) else (if q < 34135687 then (if q < 33466084 then (if q < 33213294 then (if q < 33055654 then (if q < 32907991 then (q == 32811609) else (if q < 32972121 then (q == 32907991) else (q == 32972121))) else (if q < 33123364 then (q == 33055654) else (if q < 33142065 then (q == 33123364) else (q == 33142065)))) else (if q < 33372529 then (if q < 33234364 then (q == 33213294) else (if q < 33351825 then (q == 33234364) else (q == 33351825))) else (if q < 33388795 then (q == 33372529) else (if q < 33437915 then (q == 33388795) else (q == 33437915))))) else (if q < 33870256 then (if q < 33700158 then (if q < 33539725 then (q == 33466084) else (if q < 33577594 then (q == 33539725) else (q == 33577594))) else (if q < 33805156 then (q == 33700158) else (if q < 33823997 then (q == 33805156) else (q == 33823997)))) else (if q < 33984509 then (if q < 33872866 then (q == 33870256) else (if q < 33981899 then (q == 33872866) else (q == 33981899))) else (if q < 34070944 then (q == 33984509) else (if q < 34120064 then (q == 34070944) else (q == 34120064)))))) else (if q < 34706836 then (if q < 34552691 then (if q < 34238140 then (if q < 34136330 then (q == 34135687) else (if q < 34216427 then (q == 34136330) else (q == 34216427))) else (if q < 34324230 then (q == 34238140) else (if q < 34325129 then (q == 34324230) else (q == 34325129)))) else (if q < 34620401 then (if q < 34571281 then (q == 34552691) else (if q < 34589982 then (q == 34571281) else (q == 34589982))) else (if q < 34648570 then (q == 34620401) else (if q < 34699299 then (q == 34648570) else (q == 34699299))))) else (if q < 35139463 then (if q < 34883222 then (if q < 34818479 then (q == 34706836) else (if q < 34882644 then (q == 34818479) else (q == 34882644))) else (if q < 34885832 then (q == 34883222) else (if q < 34987642 then (q == 34885832) else (q == 34987642)))) else (if q < 35318173 then (if q < 35148075 then (q == 35139463) else (if q < 35228815 then (q == 35148075) else (q == 35228815))) else (if q < 35318816 then (q == 35318173) else (if q < 35336618 then (q == 35318816) else (q == 35336618))))))))) else (if q < 42860403 then (if q < 38297552 then (if q < 36784535 then (if q < 36068318 then (if q < 35719224 then (if q < 35506716 then (if q < 35339520 then (q == 35337517) else (q == 35339520)) else (if q < 35567981 then (q == 35506716) else (if q < 35667149 then (q == 35567981) else (q == 35667149)))) else (if q < 35790988 then (if q < 35735177 then (q == 35719224) else (if q < 35772147 then (q == 35735177) else (q == 35772147))) else (if q < 35895610 then (q == 35790988) else (if q < 36065708 then (q == 35895610) else (q == 36065708))))) else (if q < 36349081 then (if q < 36154753 then (if q < 36087055 then (q == 36068318) else (if q < 36151851 then (q == 36087055) else (q == 36151851))) else (if q < 36321949 then (q == 36154753) else (if q < 36330561 then (q == 36321949) else (q == 36330561)))) else (if q < 36519104 then (if q < 36349298 then (q == 36349081) else (if q < 36351908 then (q == 36349298) else (q == 36351908))) else (if q < 36519682 then (q == 36519104) else (if q < 36781925 then (q == 36519682) else (q == 36781925)))))) else (if q < 37532070 then (if q < 37115066 then (if q < 36954633 then (if q < 36849635 then (q == 36784535) else (if q < 36902288 then (q == 36849635) else (q == 36902288))) else (if q < 37078096 then (q == 36954633) else (if q < 37099443 then (q == 37078096) else (q == 37099443)))) else (if q < 37334337 then (if q < 37167141 then (q == 37115066) else (if q < 37195806 then (q == 37167141) else (q == 37195806))) else (if q < 37420427 then (q == 37334337) else (if q < 37531567 then (q == 37420427) else (q == 37531567))))) else (if q < 37862601 then (if q < 37702168 then (if q < 37534972 then (q == 37532070) else (if q < 37686215 then (q == 37534972) else (q == 37686215))) else (if q < 37753899 then (q == 37702168) else (if q < 37797215 then (q == 37753899) else (q == 37797215)))) else (if q < 37967021 then (if q < 37914676 then (q == 37862601) else (if q < 37964411 then (q == 37914676) else (q == 37964411))) else (if q < 38102576 then (q == 37967021) else (if q < 38118842 then (q == 38102576) else (q == 38118842))))))) else (if q < 40069567 then (if q < 39134132 then (if q < 38714556 then (if q < 38544750 then (if q < 38433107 then (q == 38297552) else (if q < 38435717 then (q == 38433107) else (q == 38435717))) else (if q < 38547360 then (q == 38544750) else (if q < 38602913 then (q == 38547360) else (q == 38602913)))) else (if q < 38868344 then (if q < 38800991 then (q == 38714556) else (if q < 38865734 then (q == 38800991) else (q == 38865734))) else (if q < 38936385 then (q == 38868344) else (if q < 39045087 then (q == 38936385) else (q == 39045087))))) else (if q < 39615879 then (if q < 39301328 then (if q < 39183252 then (q == 39134132) else (if q < 39211421 then (q == 39183252) else (q == 39211421))) else (if q < 39445495 then (q == 39301328) else (if q < 39550493 then (q == 39445495) else (q == 39550493)))) else (if q < 39881667 then (if q < 39878122 then (q == 39615879) else (if q < 39881024 then (q == 39878122) else (q == 39881024))) else (if q < 40048220 then (q == 39881667) else (if q < 40050830 then (q == 40048220) else (q == 40050830)))))) else (if q < 41640048 then (if q < 40884800 then (if q < 40628559 then (if q < 40298028 then (q == 40069567) else (if q < 40627660 then (q == 40298028) else (q == 40627660))) else (if q < 40631169 then (q == 40628559) else (if q < 40798365 then (q == 40631169) else (q == 40798365)))) else (if q < 41081955 then (if q < 40893412 then (q == 40884800) else (if q < 41060608 then (q == 40893412) else (q == 41060608))) else (if q < 41412486 then (q == 41081955) else (if q < 41517484 then (q == 41412486) else (q == 41517484))))) else (if q < 42094418 then (if q < 41845113 then (if q < 41640947 then (q == 41640048) else (if q < 41810146 then (q == 41640947) else (q == 41810146))) else (if q < 41897188 then (q == 41845113) else (if q < 42075577 then (q == 41897188) else (q == 42075577)))) else (if q < 42529872 then (if q < 42265019 then (q == 42094418) else (if q < 42527262 then (q == 42265019) else (q == 42527262))) else (if q < 42822534 then (q == 42529872) else (if q < 42823112 then (q == 42822534) else (q == 42823112)))))))) else (if q < 48833302 then (if q < 45623459 then (if q < 44005598 then (if q < 43499236 then (if q < 43165764 then (if q < 43027599 then (q == 42860403) else (if q < 43087965 then (q == 43027599) else (q == 43087965))) else (if q < 43258063 then (q == 43165764) else (if q < 43277407 then (q == 43258063) else (q == 43277407)))) else (if q < 43723857 then (if q < 43607039 then (q == 43499236) else (if q < 43607938 then (q == 43607039) else (q == 43607938))) else (if q < 43835500 then (q == 43723857) else (if q < 43864179 then (q == 43835500) else (q == 43864179))))) else (if q < 44906343 then (if q < 44611071 then (if q < 44270451 then (q == 44005598) else (if q < 44422272 then (q == 44270451) else (q == 44422272))) else (if q < 44613681 then (q == 44611071) else (if q < 44789525 then (q == 44613681) else (q == 44789525)))) else (if q < 45171774 then (if q < 45017986 then (q == 44906343) else (if q < 45054956 then (q == 45017986) else (q == 45054956))) else (if q < 45361216 then (q == 45171774) else (if q < 45604758 then (q == 45361216) else (q == 45604758)))))) else (if q < 47138765 then (if q < 46372997 then (if q < 45919309 then (if q < 45690848 then (q == 45623459) else (if q < 45802491 then (q == 45690848) else (q == 45802491))) else (if q < 46237442 then (q == 45919309) else (if q < 46354260 then (q == 46237442) else (q == 46354260)))) else (if q < 46873334 then (if q < 46703236 then (q == 46372997) else (if q < 46805624 then (q == 46703236) else (q == 46805624))) else (if q < 46984977 then (q == 46873334) else (if q < 47101795 then (q == 46984977) else (q == 47101795))))) else (if q < 47886300 then (if q < 47818012 then (if q < 47385385 then (q == 47138765) else (if q < 47590450 then (q == 47385385) else (q == 47590450))) else (if q < 47820914 then (q == 47818012) else (if q < 47885722 then (q == 47820914) else (q == 47885722)))) else (if q < 48151153 then (if q < 47988110 then (q == 47886300) else (if q < 48148543 then (q == 47988110) else (q == 48148543))) else (if q < 48321251 then (q == 48151153) else (if q < 48568449 then (q == 48321251) else (q == 48568449))))))) else (if q < 52884102 then (if q < 50167609 then (if q < 49352376 then (if q < 49068786 then (if q < 48898688 then (q == 48833302) else (if q < 49000498 then (q == 48898688) else (q == 49000498))) else (if q < 49331029 then (q == 49068786) else (if q < 49333639 then (q == 49331029) else (q == 49333639)))) else (if q < 49785003 then (if q < 49469194 then (q == 49352376) else (if q < 49580837 then (q == 49469194) else (q == 49580837))) else (if q < 49901821 then (q == 49785003) else (if q < 50081174 then (q == 49901821) else (q == 50081174))))) else (if q < 51547828 then (if q < 50967489 then (if q < 50800293 then (q == 50167609) else (if q < 50917111 then (q == 50800293) else (q == 50917111))) else (if q < 51084307 then (q == 50967489) else (if q < 51436185 then (q == 51084307) else (q == 51436185)))) else (if q < 52448573 then (if q < 51664646 then (q == 51547828) else (if q < 51868812 then (q == 51664646) else (q == 51868812))) else (if q < 52550961 then (q == 52448573) else (if q < 52881200 then (q == 52550961) else (q == 52881200)))))) else (if q < 57614149 then (if q < 54063686 then (if q < 53631637 then (if q < 53051298 then (q == 52884102) else (if q < 53563349 then (q == 53051298) else (q == 53563349))) else (if q < 53893880 then (q == 53631637) else (if q < 53896490 then (q == 53893880) else (q == 53896490)))) else (if q < 55647158 then (if q < 54644025 then (q == 54063686) else (if q < 55530340 then (q == 54644025) else (q == 55530340))) else (if q < 56088433 then (q == 55647158) else (if q < 57270919 then (q == 56088433) else (q == 57270919))))) else (if q < 61151621 then (if q < 59184630 then (if q < 58172242 then (q == 57614149) else (if q < 58626537 then (q == 58172242) else (q == 58626537))) else (if q < 59354728 then (q == 59184630) else (if q < 60367116 then (q == 59354728) else (q == 60367116)))) else (if q < 63917579 then (if q < 61833770 then (q == 61151621) else (if q < 62334107 then (q == 61833770) else (q == 62334107))) else (if q < 64929967 then (q == 63917579) else (if q < 66896958 then (q == 64929967) else (q == 66896958)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 247535153 17295624 hit5) (upCost.drop 0) 5 82190706 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 16) 2 66896958 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 16) 1 47365005 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 15) 2 66896958 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 66896958 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 66896958 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 15) 1 47664524 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 14) 2 66896958 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 66896958 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 66896958 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 14) 1 48155977 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 13) 2 66896958 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 66896958 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 66896958 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 13) 1 48701313 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 12) 2 66896958 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 66896958 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 66896958 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 1 48895719 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 11) 2 66896958 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 66896958 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 66896958 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 1 49968970 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 10) 2 66896958 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 66896958 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 66896958 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 1 50204906 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 9) 2 66896958 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 66896958 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 66896958 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 1 50699283 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 8) 2 66896958 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 66896958 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 66896958 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 8) 1 50958036 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 7) 2 66896958 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 66896958 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 66896958 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 7) 1 52682537 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 6) 2 66896958 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 66896958 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 66896958 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 6) 1 54727762 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 5) 2 66896958 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 66896958 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 66896958 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 5) 1 55487197 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 4) 2 66896958 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 66896958 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 66896958 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 4) 1 55882283 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 3) 2 66896958 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 66896958 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 66896958 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 3) 1 56704104 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 2) 2 66896958 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 2 66896958 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 2 66896958 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 2) 1 58018742 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 1) 2 66896958 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 2) 2 66896958 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 2) 2 66896958 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 1) 1 58479550 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 66896958 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 1) 2 66896958 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 1) 2 66896958 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247535153 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247535153 99486330 2 5 17295624 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := SparseExchangePoints.answer
