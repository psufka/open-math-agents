import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 247478876+99542607 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 37970953 then (if q < 33756435 then (if q < 31842724 then (if q < 30832946 then (if q < 30465693 then (if q < 30218963 then (if q < 30192725 then (if q < 30102145 then (q == 30101928) else (q == 30102145)) else (if q < 30200262 then (q == 30192725) else (q == 30200262))) else (if q < 30311905 then (if q < 30290192 then (q == 30218963) else (q == 30290192)) else (if q < 30330606 then (q == 30311905) else (if q < 30397995 then (q == 30330606) else (q == 30397995))))) else (if q < 30662848 then (if q < 30655135 then (if q < 30555045 then (q == 30465693) else (q == 30555045)) else (if q < 30660238 then (q == 30655135) else (q == 30660238))) else (if q < 30722241 then (if q < 30663747 then (q == 30662848) else (q == 30663747)) else (if q < 30784077 then (q == 30722241) else (if q < 30830943 then (q == 30784077) else (q == 30830943)))))) else (if q < 31284414 then (if q < 31061407 then (if q < 30919988 then (if q < 30917378 then (q == 30832946) else (q == 30917378)) else (if q < 30997277 then (q == 30919988) else (q == 30997277))) else (if q < 31117218 then (if q < 31074119 then (q == 31061407) else (q == 31074119)) else (if q < 31212650 then (q == 31117218) else (if q < 31213228 then (q == 31212650) else (q == 31213228))))) else (if q < 31550062 then (if q < 31410383 then (if q < 31302580 then (q == 31284414) else (q == 31302580)) else (if q < 31478081 then (q == 31410383) else (if q < 31506746 then (q == 31478081) else (q == 31506746)))) else (if q < 31648179 then (if q < 31580481 then (q == 31550062) else (q == 31580481)) else (if q < 31666880 then (q == 31648179) else (if q < 31667523 then (q == 31666880) else (q == 31667523))))))) else (if q < 32744047 then (if q < 32297597 then (if q < 31997155 then (if q < 31845912 then (if q < 31845334 then (q == 31842724) else (q == 31845334)) else (if q < 31864753 then (q == 31845912) else (q == 31864753))) else (if q < 32185954 then (if q < 32108155 then (q == 31997155) else (q == 32108155)) else (if q < 32188895 then (q == 32185954) else (if q < 32225616 then (q == 32188895) else (q == 32225616))))) else (if q < 32522036 then (if q < 32413516 then (if q < 32395714 then (q == 32297597) else (q == 32395714)) else (if q < 32414415 then (q == 32413516) else (q == 32414415))) else (if q < 32660567 then (if q < 32592869 then (q == 32522036) else (q == 32592869)) else (if q < 32679304 then (q == 32660567) else (if q < 32689232 then (q == 32679304) else (q == 32689232)))))) else (if q < 33198342 then (if q < 32867886 then (if q < 32855690 then (if q < 32746657 then (q == 32744047) else (q == 32746657)) else (if q < 32858300 then (q == 32855690) else (q == 32858300))) else (if q < 33028398 then (if q < 32964268 then (q == 32867886) else (q == 32964268)) else (if q < 33111931 then (q == 33028398) else (if q < 33179641 then (q == 33111931) else (q == 33179641))))) else (if q < 33445072 then (if q < 33290641 then (if q < 33269571 then (q == 33198342) else (q == 33269571)) else (if q < 33408102 then (q == 33290641) else (if q < 33428806 then (q == 33408102) else (q == 33428806)))) else (if q < 33522361 then (if q < 33494192 then (q == 33445072) else (q == 33494192)) else (if q < 33596002 then (q == 33522361) else (if q < 33633871 then (q == 33596002) else (q == 33633871)))))))) else (if q < 35723426 then (if q < 34676678 then (if q < 34191964 then (if q < 33929143 then (if q < 33880274 then (if q < 33861433 then (q == 33756435) else (q == 33861433)) else (if q < 33926533 then (q == 33880274) else (q == 33926533))) else (if q < 34040786 then (if q < 34038176 then (q == 33929143) else (q == 34038176)) else (if q < 34127221 then (q == 34040786) else (if q < 34176341 then (q == 34127221) else (q == 34176341))))) else (if q < 34380507 then (if q < 34272704 then (if q < 34192607 then (q == 34191964) else (q == 34192607)) else (if q < 34294417 then (q == 34272704) else (q == 34294417))) else (if q < 34608968 then (if q < 34381406 then (q == 34380507) else (q == 34381406)) else (if q < 34627558 then (q == 34608968) else (if q < 34646259 then (q == 34627558) else (q == 34646259)))))) else (if q < 35195740 then (if q < 34874756 then (if q < 34755576 then (if q < 34704847 then (q == 34676678) else (q == 34704847)) else (if q < 34763113 then (q == 34755576) else (q == 34763113))) else (if q < 34939499 then (if q < 34938921 then (q == 34874756) else (q == 34938921)) else (if q < 34942109 then (q == 34939499) else (if q < 35043919 then (q == 34942109) else (q == 35043919))))) else (if q < 35392895 then (if q < 35285092 then (if q < 35204352 then (q == 35195740) else (q == 35204352)) else (if q < 35374450 then (q == 35285092) else (if q < 35375093 then (q == 35374450) else (q == 35375093)))) else (if q < 35395797 then (if q < 35393794 then (q == 35392895) else (q == 35393794)) else (if q < 35562993 then (q == 35395797) else (if q < 35624258 then (q == 35562993) else (q == 35624258))))))) else (if q < 36840812 then (if q < 36208128 then (if q < 35847265 then (if q < 35791454 then (if q < 35775501 then (q == 35723426) else (q == 35775501)) else (if q < 35828424 then (q == 35791454) else (q == 35828424))) else (if q < 36121985 then (if q < 35951887 then (q == 35847265) else (q == 35951887)) else (if q < 36124595 then (q == 36121985) else (if q < 36143332 then (q == 36124595) else (q == 36143332))))) else (if q < 36405575 then (if q < 36378226 then (if q < 36211030 then (q == 36208128) else (q == 36211030)) else (if q < 36386838 then (q == 36378226) else (if q < 36405358 then (q == 36386838) else (q == 36405358)))) else (if q < 36575381 then (if q < 36408185 then (q == 36405575) else (q == 36408185)) else (if q < 36575959 then (q == 36575381) else (if q < 36838202 then (q == 36575959) else (q == 36838202)))))) else (if q < 37390614 then (if q < 37134373 then (if q < 36958565 then (if q < 36905912 then (q == 36840812) else (q == 36905912)) else (if q < 37010910 then (q == 36958565) else (q == 37010910))) else (if q < 37171343 then (if q < 37155720 then (q == 37134373) else (q == 37155720)) else (if q < 37223418 then (q == 37171343) else (if q < 37252083 then (q == 37223418) else (q == 37252083))))) else (if q < 37742492 then (if q < 37587844 then (if q < 37476704 then (q == 37390614) else (q == 37476704)) else (if q < 37588347 then (q == 37587844) else (if q < 37591249 then (q == 37588347) else (q == 37591249)))) else (if q < 37810176 then (if q < 37758445 then (q == 37742492) else (q == 37758445)) else (if q < 37853492 then (q == 37810176) else (if q < 37918878 then (q == 37853492) else (q == 37918878))))))))) else (if q < 45228051 then (if q < 41116885 then (if q < 39239529 then (if q < 38603637 then (if q < 38175119 then (if q < 38023298 then (if q < 38020688 then (q == 37970953) else (q == 38020688)) else (if q < 38158853 then (q == 38023298) else (q == 38158853))) else (if q < 38489384 then (if q < 38353829 then (q == 38175119) else (q == 38353829)) else (if q < 38491994 then (q == 38489384) else (if q < 38601027 then (q == 38491994) else (q == 38601027))))) else (if q < 38922011 then (if q < 38770833 then (if q < 38659190 then (q == 38603637) else (q == 38659190)) else (if q < 38857268 then (q == 38770833) else (q == 38857268))) else (if q < 38992662 then (if q < 38924621 then (q == 38922011) else (q == 38924621)) else (if q < 39101364 then (q == 38992662) else (if q < 39190409 then (q == 39101364) else (q == 39190409)))))) else (if q < 40104497 then (if q < 39606770 then (if q < 39357605 then (if q < 39267698 then (q == 39239529) else (q == 39267698)) else (if q < 39501772 then (q == 39357605) else (q == 39501772))) else (if q < 39934399 then (if q < 39672156 then (q == 39606770) else (q == 39672156)) else (if q < 39937301 then (q == 39934399) else (if q < 39937944 then (q == 39937301) else (q == 39937944))))) else (if q < 40684836 then (if q < 40125844 then (if q < 40107107 then (q == 40104497) else (q == 40107107)) else (if q < 40354305 then (q == 40125844) else (if q < 40683937 then (q == 40354305) else (q == 40683937)))) else (if q < 40854642 then (if q < 40687446 then (q == 40684836) else (q == 40687446)) else (if q < 40941077 then (q == 40854642) else (if q < 40949689 then (q == 40941077) else (q == 40949689))))))) else (if q < 43144242 then (if q < 42131854 then (if q < 41696325 then (if q < 41468763 then (if q < 41138232 then (q == 41116885) else (q == 41138232)) else (if q < 41573761 then (q == 41468763) else (q == 41573761))) else (if q < 41866423 then (if q < 41697224 then (q == 41696325) else (q == 41697224)) else (if q < 41901390 then (q == 41866423) else (if q < 41953465 then (q == 41901390) else (q == 41953465))))) else (if q < 42586149 then (if q < 42321296 then (if q < 42150695 then (q == 42131854) else (q == 42150695)) else (if q < 42583539 then (q == 42321296) else (q == 42583539))) else (if q < 42879389 then (if q < 42878811 then (q == 42586149) else (q == 42878811)) else (if q < 42916680 then (q == 42879389) else (if q < 43083876 then (q == 42916680) else (q == 43083876)))))) else (if q < 43920456 then (if q < 43555513 then (if q < 43314340 then (if q < 43222041 then (q == 43144242) else (q == 43222041)) else (if q < 43333684 then (q == 43314340) else (q == 43333684))) else (if q < 43664215 then (if q < 43663316 then (q == 43555513) else (q == 43663316)) else (if q < 43780134 then (q == 43664215) else (if q < 43891777 then (q == 43780134) else (q == 43891777))))) else (if q < 44669958 then (if q < 44326728 then (if q < 44061875 then (q == 43920456) else (q == 44061875)) else (if q < 44478549 then (q == 44326728) else (if q < 44667348 then (q == 44478549) else (q == 44667348)))) else (if q < 44962620 then (if q < 44845802 then (q == 44669958) else (q == 44845802)) else (if q < 45074263 then (q == 44962620) else (if q < 45111233 then (q == 45074263) else (q == 45111233)))))))) else (if q < 49958098 then (if q < 47874289 then (if q < 46429274 then (if q < 45747125 then (if q < 45661035 then (if q < 45417493 then (q == 45228051) else (q == 45417493)) else (if q < 45679736 then (q == 45661035) else (q == 45679736))) else (if q < 45975586 then (if q < 45858768 then (q == 45747125) else (q == 45858768)) else (if q < 46293719 then (q == 45975586) else (if q < 46410537 then (q == 46293719) else (q == 46410537))))) else (if q < 47041254 then (if q < 46861901 then (if q < 46759513 then (q == 46429274) else (q == 46759513)) else (if q < 46929611 then (q == 46861901) else (q == 46929611))) else (if q < 47195042 then (if q < 47158072 then (q == 47041254) else (q == 47158072)) else (if q < 47441662 then (q == 47195042) else (if q < 47646727 then (q == 47441662) else (q == 47646727)))))) else (if q < 48889579 then (if q < 48044387 then (if q < 47941999 then (if q < 47877191 then (q == 47874289) else (q == 47877191)) else (if q < 47942577 then (q == 47941999) else (q == 47942577))) else (if q < 48207430 then (if q < 48204820 then (q == 48044387) else (q == 48204820)) else (if q < 48377528 then (q == 48207430) else (if q < 48624726 then (q == 48377528) else (q == 48624726))))) else (if q < 49389916 then (if q < 49056775 then (if q < 48954965 then (q == 48889579) else (q == 48954965)) else (if q < 49125063 then (q == 49056775) else (if q < 49387306 then (q == 49125063) else (q == 49387306)))) else (if q < 49525471 then (if q < 49408653 then (q == 49389916) else (q == 49408653)) else (if q < 49637114 then (q == 49525471) else (if q < 49841280 then (q == 49637114) else (q == 49841280))))))) else (if q < 53952767 then (if q < 51720923 then (if q < 50973388 then (if q < 50223886 then (if q < 50137451 then (q == 49958098) else (q == 50137451)) else (if q < 50856570 then (q == 50223886) else (q == 50856570))) else (if q < 51140584 then (if q < 51023766 then (q == 50973388) else (q == 51023766)) else (if q < 51492462 then (q == 51140584) else (if q < 51604105 then (q == 51492462) else (q == 51604105))))) else (if q < 52940379 then (if q < 52504850 then (if q < 51925089 then (q == 51720923) else (q == 51925089)) else (if q < 52607238 then (q == 52504850) else (if q < 52937477 then (q == 52607238) else (q == 52937477)))) else (if q < 53619626 then (if q < 53107575 then (q == 52940379) else (q == 53107575)) else (if q < 53687914 then (q == 53619626) else (if q < 53950157 then (q == 53687914) else (q == 53950157)))))) else (if q < 58682814 then (if q < 55703435 then (if q < 54700302 then (if q < 54119963 then (q == 53952767) else (q == 54119963)) else (if q < 55586617 then (q == 54700302) else (q == 55586617))) else (if q < 57327196 then (if q < 56144710 then (q == 55703435) else (q == 56144710)) else (if q < 57670426 then (q == 57327196) else (if q < 58228519 then (q == 57670426) else (q == 58228519))))) else (if q < 61890047 then (if q < 59411005 then (if q < 59240907 then (q == 58682814) else (q == 59240907)) else (if q < 60423393 then (q == 59411005) else (if q < 61207898 then (q == 60423393) else (q == 61207898)))) else (if q < 63973856 then (if q < 62390384 then (q == 61890047) else (q == 62390384)) else (if q < 64986244 then (q == 63973856) else (if q < 66953235 then (q == 64986244) else (q == 66953235))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 247478876 30085745 hit5) (upCost.drop 0) 5 69456862 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 25) 3 66953235 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 25) 2 45026148 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 24) 3 66953235 0 = false := by
  change scan (hit5) (21927087 :: downCost.drop 25) 3 66953235 0 = false
  exact scan_reassemble (hit5) 21927087 (downCost.drop 25) 3 66953235 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 24) 2 45068142 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 23) 3 66953235 0 = false := by
  change scan (hit5) (21885093 :: downCost.drop 24) 3 66953235 0 = false
  exact scan_reassemble (hit5) 21885093 (downCost.drop 24) 3 66953235 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 23) 2 45159347 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 22) 3 66953235 0 = false := by
  change scan (hit5) (21793888 :: downCost.drop 23) 3 66953235 0 = false
  exact scan_reassemble (hit5) 21793888 (downCost.drop 23) 3 66953235 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 22) 2 45563919 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 21) 3 66953235 0 = false := by
  change scan (hit5) (21389316 :: downCost.drop 22) 3 66953235 0 = false
  exact scan_reassemble (hit5) 21389316 (downCost.drop 22) 3 66953235 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 21) 2 45707066 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 20) 3 66953235 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 21) 3 66953235 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 21) 3 66953235 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 20) 2 45947797 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 19) 3 66953235 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 20) 3 66953235 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 20) 3 66953235 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 19) 2 46035404 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 18) 3 66953235 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 19) 3 66953235 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 19) 3 66953235 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 18) 2 46533668 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 17) 3 66953235 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 18) 3 66953235 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 18) 3 66953235 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 17) 2 46646173 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 16) 3 66953235 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 17) 3 66953235 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 17) 3 66953235 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 16) 2 47011538 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 15) 3 66953235 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 16) 3 66953235 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 16) 3 66953235 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 15) 2 47421282 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 14) 3 66953235 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 3 66953235 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 3 66953235 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 15) 2 47720801 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 15) 1 28188848 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 14) 2 47720801 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 47720801 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 47720801 19232434
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 13) 3 66953235 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 3 66953235 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 3 66953235 0
    (by decide) (by decide) down5Chunk22 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 15) 2 48212254 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 15) 1 28680301 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 14) 2 48212254 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 48212254 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 48212254 18740981
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 14) 1 28979820 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 13) 2 48212254 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 48212254 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 48212254 18740981
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 12) 3 66953235 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 3 66953235 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 3 66953235 0
    (by decide) (by decide) down5Chunk26 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 15) 2 48757590 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 15) 1 29225637 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 14) 2 48757590 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 48757590 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 48757590 18195645
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 14) 1 29525156 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 13) 2 48757590 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 48757590 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 48757590 18195645
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 13) 1 30016609 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 12) 2 48757590 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 48757590 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 48757590 18195645
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 11) 3 66953235 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 3 66953235 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 3 66953235 0
    (by decide) (by decide) down5Chunk32 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 15) 2 48951996 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 15) 1 29420043 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 14) 2 48951996 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 48951996 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 48951996 18001239
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 14) 1 29719562 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 13) 2 48951996 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 48951996 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 48951996 18001239
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 13) 1 30211015 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 12) 2 48951996 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 48951996 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 48951996 18001239
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 12) 1 30756351 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 11) 2 48951996 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 48951996 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 48951996 18001239
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 10) 3 66953235 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 3 66953235 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 3 66953235 0
    (by decide) (by decide) down5Chunk40 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 15) 2 50025247 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 15) 1 30493294 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 14) 2 50025247 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 50025247 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 50025247 16927988
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 14) 1 30792813 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 13) 2 50025247 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 50025247 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 50025247 16927988
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 13) 1 31284266 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 12) 2 50025247 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 50025247 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 50025247 16927988
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 12) 1 31829602 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 11) 2 50025247 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 50025247 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 50025247 16927988
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 11) 1 32024008 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 10) 2 50025247 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 50025247 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 50025247 16927988
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 9) 3 66953235 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 3 66953235 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 3 66953235 0
    (by decide) (by decide) down5Chunk50 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 15) 2 50261183 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 15) 1 30729230 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 14) 2 50261183 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 50261183 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 50261183 16692052
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 14) 1 31028749 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 13) 2 50261183 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 50261183 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 50261183 16692052
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 13) 1 31520202 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 12) 2 50261183 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 50261183 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 50261183 16692052
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 12) 1 32065538 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 11) 2 50261183 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 50261183 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 50261183 16692052
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 11) 1 32259944 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 2 50261183 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 50261183 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 50261183 16692052
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 10) 1 33333195 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 2 50261183 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 50261183 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 50261183 16692052
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 8) 3 66953235 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 3 66953235 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 3 66953235 0
    (by decide) (by decide) down5Chunk62 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 15) 2 50755560 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 15) 1 31223607 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 14) 2 50755560 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 50755560 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 50755560 16197675
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 14) 1 31523126 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 13) 2 50755560 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 50755560 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 50755560 16197675
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 13) 1 32014579 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 12) 2 50755560 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 50755560 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 50755560 16197675
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 12) 1 32559915 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 11) 2 50755560 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 50755560 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 50755560 16197675
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 11) 1 32754321 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 10) 2 50755560 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 50755560 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 50755560 16197675
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 10) 1 33827572 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 9) 2 50755560 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 50755560 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 50755560 16197675
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 9) 1 34063508 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 8) 2 50755560 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 50755560 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 50755560 16197675
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 7) 3 66953235 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 3 66953235 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 3 66953235 0
    (by decide) (by decide) down5Chunk76 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 15) 2 51014313 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 15) 1 31482360 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 14) 2 51014313 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 51014313 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 51014313 15938922
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 14) 1 31781879 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 13) 2 51014313 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 51014313 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 51014313 15938922
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 13) 1 32273332 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 12) 2 51014313 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 51014313 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 51014313 15938922
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 12) 1 32818668 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 11) 2 51014313 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 51014313 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 51014313 15938922
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 11) 1 33013074 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 10) 2 51014313 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 51014313 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 51014313 15938922
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 10) 1 34086325 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 9) 2 51014313 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 51014313 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 51014313 15938922
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 9) 1 34322261 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 8) 2 51014313 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 51014313 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 51014313 15938922
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 8) 1 34816638 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 7) 2 51014313 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 51014313 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 51014313 15938922
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 6) 3 66953235 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 3 66953235 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 3 66953235 0
    (by decide) (by decide) down5Chunk92 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 15) 2 52738814 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 15) 1 33206861 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 14) 2 52738814 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 52738814 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 52738814 14214421
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 14) 1 33506380 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 13) 2 52738814 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 52738814 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 52738814 14214421
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 13) 1 33997833 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 12) 2 52738814 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 52738814 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 52738814 14214421
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 12) 1 34543169 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 11) 2 52738814 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 52738814 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 52738814 14214421
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 11) 1 34737575 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 10) 2 52738814 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 52738814 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 52738814 14214421
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 10) 1 35810826 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 9) 2 52738814 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 52738814 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 52738814 14214421
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 9) 1 36046762 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 8) 2 52738814 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 52738814 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 52738814 14214421
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 8) 1 36541139 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 7) 2 52738814 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 52738814 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 52738814 14214421
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 7) 1 36799892 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 6) 2 52738814 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 52738814 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 52738814 14214421
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 5) 3 66953235 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 66953235 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 66953235 0
    (by decide) (by decide) down5Chunk110 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 15) 2 54784039 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 15) 1 35252086 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 14) 2 54784039 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 54784039 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 54784039 12169196
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 14) 1 35551605 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 13) 2 54784039 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 54784039 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 54784039 12169196
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 13) 1 36043058 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 12) 2 54784039 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 54784039 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 54784039 12169196
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 12) 1 36588394 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 11) 2 54784039 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 54784039 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 54784039 12169196
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 11) 1 36782800 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 10) 2 54784039 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 54784039 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 54784039 12169196
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 10) 1 37856051 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 9) 2 54784039 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 54784039 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 54784039 12169196
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 9) 1 38091987 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 8) 2 54784039 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 54784039 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 54784039 12169196
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 8) 1 38586364 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 7) 2 54784039 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 54784039 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 54784039 12169196
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 7) 1 38845117 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 6) 2 54784039 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 54784039 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 54784039 12169196
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 6) 1 40569618 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 5) 2 54784039 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 54784039 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 54784039 12169196
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 4) 3 66953235 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 66953235 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 66953235 0
    (by decide) (by decide) down5Chunk130 down5Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 15) 2 55543474 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 15) 1 36011521 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 14) 2 55543474 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 55543474 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 55543474 11409761
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 14) 1 36311040 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 13) 2 55543474 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 55543474 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 55543474 11409761
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 13) 1 36802493 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 12) 2 55543474 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 55543474 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 55543474 11409761
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 12) 1 37347829 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 11) 2 55543474 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 55543474 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 55543474 11409761
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 11) 1 37542235 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 10) 2 55543474 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 55543474 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 55543474 11409761
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 10) 1 38615486 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 9) 2 55543474 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 55543474 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 55543474 11409761
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 9) 1 38851422 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 8) 2 55543474 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 55543474 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 55543474 11409761
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 8) 1 39345799 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 7) 2 55543474 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 55543474 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 55543474 11409761
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 7) 1 39604552 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 6) 2 55543474 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 55543474 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 55543474 11409761
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 6) 1 41329053 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 5) 2 55543474 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 55543474 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 55543474 11409761
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 5) 1 43374278 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 4) 2 55543474 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 55543474 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 55543474 11409761
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 3) 3 66953235 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 66953235 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 66953235 0
    (by decide) (by decide) down5Chunk152 down5Chunk175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 15) 2 55938560 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 15) 1 36406607 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 14) 2 55938560 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 55938560 11014675
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 14) 1 36706126 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 13) 2 55938560 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 55938560 11014675
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 13) 1 37197579 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 12) 2 55938560 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 55938560 11014675
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 12) 1 37742915 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 11) 2 55938560 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 55938560 11014675
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 11) 1 37937321 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 10) 2 55938560 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 55938560 11014675
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 10) 1 39010572 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 9) 2 55938560 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 55938560 11014675
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 9) 1 39246508 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 8) 2 55938560 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 55938560 11014675
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 8) 1 39740885 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 7) 2 55938560 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 55938560 11014675
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 7) 1 39999638 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 6) 2 55938560 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 55938560 11014675
    (by decide) (by decide) down5Chunk193 down5Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 6) 1 41724139 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 5) 2 55938560 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 55938560 11014675
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 5) 1 43769364 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 4) 2 55938560 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 55938560 11014675
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 4) 1 44528799 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 3) 2 55938560 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 55938560 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 55938560 11014675
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 2) 3 66953235 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 3 66953235 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 3 66953235 0
    (by decide) (by decide) down5Chunk176 down5Chunk201

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 15) 2 56760381 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 15) 1 37228428 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 14) 2 56760381 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 56760381 10192854
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 14) 1 37527947 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 13) 2 56760381 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 56760381 10192854
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 13) 1 38019400 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 12) 2 56760381 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 56760381 10192854
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 12) 1 38564736 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 11) 2 56760381 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 56760381 10192854
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 11) 1 38759142 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 10) 2 56760381 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 56760381 10192854
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 10) 1 39832393 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 9) 2 56760381 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 56760381 10192854
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 9) 1 40068329 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 8) 2 56760381 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 56760381 10192854
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 8) 1 40562706 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 7) 2 56760381 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 56760381 10192854
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 7) 1 40821459 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 6) 2 56760381 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 56760381 10192854
    (by decide) (by decide) down5Chunk219 down5Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 6) 1 42545960 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 5) 2 56760381 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 56760381 10192854
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 5) 1 44591185 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 4) 2 56760381 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 56760381 10192854
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 4) 1 45350620 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 3) 2 56760381 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 56760381 10192854
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 3) 1 45745706 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 2) 2 56760381 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 56760381 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 56760381 10192854
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 1) 3 66953235 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 3 66953235 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 3 66953235 0
    (by decide) (by decide) down5Chunk202 down5Chunk229

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 15) 2 58075019 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 15) 1 38543066 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 14) 2 58075019 8878216 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 58075019 8878216
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 14) 1 38842585 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 13) 2 58075019 8878216 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 58075019 8878216
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 13) 1 39334038 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 12) 2 58075019 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 58075019 8878216
    (by decide) (by decide) down5Chunk235 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 12) 1 39879374 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 11) 2 58075019 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 58075019 8878216
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 11) 1 40073780 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 10) 2 58075019 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 58075019 8878216
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 10) 1 41147031 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 9) 2 58075019 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 58075019 8878216
    (by decide) (by decide) down5Chunk241 down5Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 9) 1 41382967 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 8) 2 58075019 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 58075019 8878216
    (by decide) (by decide) down5Chunk243 down5Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 8) 1 41877344 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 7) 2 58075019 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 58075019 8878216
    (by decide) (by decide) down5Chunk245 down5Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk248 : scan (hit5) (downCost.drop 7) 1 42136097 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk249 : scan (hit5) (downCost.drop 6) 2 58075019 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 58075019 8878216
    (by decide) (by decide) down5Chunk247 down5Chunk248

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk250 : scan (hit5) (downCost.drop 6) 1 43860598 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk251 : scan (hit5) (downCost.drop 5) 2 58075019 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 58075019 8878216
    (by decide) (by decide) down5Chunk249 down5Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk252 : scan (hit5) (downCost.drop 5) 1 45905823 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk253 : scan (hit5) (downCost.drop 4) 2 58075019 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 58075019 8878216
    (by decide) (by decide) down5Chunk251 down5Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk254 : scan (hit5) (downCost.drop 4) 1 46665258 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk255 : scan (hit5) (downCost.drop 3) 2 58075019 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 58075019 8878216
    (by decide) (by decide) down5Chunk253 down5Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk256 : scan (hit5) (downCost.drop 3) 1 47060344 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk257 : scan (hit5) (downCost.drop 2) 2 58075019 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 58075019 8878216
    (by decide) (by decide) down5Chunk255 down5Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk258 : scan (hit5) (downCost.drop 2) 1 47882165 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk259 : scan (hit5) (downCost.drop 1) 2 58075019 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 58075019 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 58075019 8878216
    (by decide) (by decide) down5Chunk257 down5Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 66953235 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 3 66953235 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 3 66953235 0
    (by decide) (by decide) down5Chunk230 down5Chunk259

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247478876 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247478876 99542607 3 5 30085745 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := SparseExchangePoints.answer
