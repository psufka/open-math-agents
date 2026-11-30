import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 244996695+102024788 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 31093877 then (if q < 23498328 then (if q < 20110368 then (if q < 18757973 then (if q < 17972132 then (if q < 17655848 then (if q < 17541419 then (if q < 17453084 then (if q < 17328219 then (if q < 17325317 then (q == 17320364) else (q == 17325317)) else (if q < 17403254 then (q == 17328219) else (if q < 17424601 then (q == 17403254) else (q == 17424601)))) else (if q < 17458618 then (if q < 17453983 then (q == 17453084) else (q == 17453983)) else (if q < 17461520 then (q == 17458618) else (if q < 17495415 then (q == 17461520) else (q == 17495415))))) else (if q < 17621179 then (if q < 17565117 then (if q < 17548825 then (q == 17541419) else (q == 17548825)) else (if q < 17567562 then (q == 17565117) else (if q < 17591797 then (q == 17567562) else (q == 17591797)))) else (if q < 17628716 then (if q < 17623789 then (q == 17621179) else (q == 17623789)) else (if q < 17631326 then (q == 17628716) else (if q < 17642526 then (q == 17631326) else (q == 17642526)))))) else (if q < 17760268 then (if q < 17710224 then (if q < 17659495 then (if q < 17658458 then (q == 17655848) else (q == 17658458)) else (if q < 17679470 then (q == 17659495) else (if q < 17708615 then (q == 17679470) else (q == 17708615)))) else (if q < 17745585 then (if q < 17717747 then (q == 17710224) else (q == 17717747)) else (if q < 17755038 then (q == 17745585) else (if q < 17759344 then (q == 17755038) else (q == 17759344))))) else (if q < 17893569 then (if q < 17828556 then (if q < 17760846 then (q == 17760268) else (q == 17760846)) else (if q < 17857228 then (q == 17828556) else (if q < 17888546 then (q == 17857228) else (q == 17888546)))) else (if q < 17912089 then (if q < 17894147 then (q == 17893569) else (q == 17894147)) else (if q < 17932358 then (q == 17912089) else (if q < 17964798 then (q == 17932358) else (q == 17964798))))))) else (if q < 18427734 then (if q < 18152698 then (if q < 18000189 then (if q < 17982600 then (if q < 17974046 then (q == 17972132) else (q == 17974046)) else (if q < 17983499 then (q == 17982600) else (if q < 17997744 then (q == 17983499) else (q == 17997744)))) else (if q < 18067899 then (if q < 18050888 then (q == 18000189) else (q == 18050888)) else (if q < 18090799 then (q == 18067899) else (if q < 18091302 then (q == 18090799) else (q == 18091302))))) else (if q < 18313131 then (if q < 18237563 then (if q < 18200619 then (q == 18152698) else (q == 18200619)) else (if q < 18239834 then (q == 18237563) else (if q < 18261400 then (q == 18239834) else (q == 18261400)))) else (if q < 18340607 then (if q < 18333330 then (q == 18313131) else (q == 18333330)) else (if q < 18407030 then (q == 18340607) else (if q < 18427005 then (q == 18407030) else (q == 18427005)))))) else (if q < 18545672 then (if q < 18473908 then (if q < 18435140 then (if q < 18432695 then (q == 18427734) else (q == 18432695)) else (if q < 18436970 then (q == 18435140) else (if q < 18457759 then (q == 18436970) else (q == 18457759)))) else (if q < 18502573 then (if q < 18493120 then (q == 18473908) else (q == 18493120)) else (if q < 18507803 then (q == 18502573) else (if q < 18544773 then (q == 18507803) else (q == 18544773))))) else (if q < 18678074 then (if q < 18635570 then (if q < 18568250 then (q == 18545672) else (q == 18568250)) else (if q < 18641104 then (q == 18635570) else (if q < 18661591 then (q == 18641104) else (q == 18661591)))) else (if q < 18730135 then (if q < 18679893 then (q == 18678074) else (q == 18679893)) else (if q < 18733037 then (q == 18730135) else (if q < 18755363 then (q == 18733037) else (q == 18755363)))))))) else (if q < 19360006 then (if q < 19076633 then (if q < 18928071 then (if q < 18900233 then (if q < 18838334 then (if q < 18773234 then (q == 18757973) else (q == 18773234)) else (if q < 18840944 then (q == 18838334) else (if q < 18847792 then (q == 18840944) else (q == 18847792)))) else (if q < 18903836 then (if q < 18900934 then (q == 18900233) else (q == 18900934)) else (if q < 18906535 then (q == 18903836) else (if q < 18927379 then (q == 18906535) else (q == 18927379))))) else (if q < 19015479 then (if q < 18978800 then (if q < 18943332 then (q == 18928071) else (q == 18943332)) else (if q < 18985098 then (q == 18978800) else (if q < 19013034 then (q == 18985098) else (q == 19013034)))) else (if q < 19060666 then (if q < 19039714 then (q == 19015479) else (q == 19039714)) else (if q < 19063276 then (q == 19060666) else (if q < 19071032 then (q == 19063276) else (q == 19071032)))))) else (if q < 19182675 then (if q < 19156532 then (if q < 19094575 then (if q < 19090443 then (q == 19076633) else (q == 19090443)) else (if q < 19097980 then (q == 19094575) else (if q < 19103765 then (q == 19097980) else (q == 19103765)))) else (if q < 19165664 then (if q < 19165086 then (q == 19156532) else (q == 19165086)) else (if q < 19175269 then (q == 19165664) else (if q < 19180230 then (q == 19175269) else (q == 19180230))))) else (if q < 19274163 then (if q < 19207261 then (if q < 19184505 then (q == 19182675) else (q == 19184505)) else (if q < 19233374 then (q == 19207261) else (if q < 19273788 then (q == 19233374) else (q == 19273788)))) else (if q < 19292308 then (if q < 19280419 then (q == 19274163) else (q == 19280419)) else (if q < 19316907 then (q == 19292308) else (if q < 19336463 then (q == 19316907) else (q == 19336463))))))) else (if q < 19745425 then (if q < 19515816 then (if q < 19425609 then (if q < 19383105 then (if q < 19360223 then (q == 19360006) else (q == 19360223)) else (if q < 19409126 then (q == 19383105) else (if q < 19420049 then (q == 19409126) else (q == 19420049)))) else (if q < 19495617 then (if q < 19440122 then (q == 19425609) else (q == 19440122)) else (if q < 19505508 then (q == 19495617) else (if q < 19508410 then (q == 19505508) else (q == 19508410))))) else (if q < 19656073 then (if q < 19580638 then (if q < 19536893 then (q == 19515816) else (q == 19536893)) else (if q < 19648536 then (q == 19580638) else (if q < 19651371 then (q == 19648536) else (q == 19651371)))) else (if q < 19675606 then (if q < 19674914 then (q == 19656073) else (q == 19674914)) else (if q < 19726335 then (q == 19675606) else (if q < 19727259 then (q == 19726335) else (q == 19727259)))))) else (if q < 19950490 then (if q < 19916224 then (if q < 19844077 then (if q < 19770653 then (q == 19745425) else (q == 19770653)) else (if q < 19860560 then (q == 19844077) else (if q < 19912621 then (q == 19860560) else (q == 19912621)))) else (if q < 19940459 then (if q < 19937849 then (q == 19916224) else (q == 19937849)) else (if q < 19941037 then (q == 19940459) else (if q < 19949591 then (q == 19941037) else (q == 19949591))))) else (if q < 20066409 then (if q < 19988578 then (if q < 19955720 then (q == 19950490) else (q == 19955720)) else (if q < 19991188 then (q == 19988578) else (if q < 20016167 then (q == 19991188) else (q == 20016167)))) else (if q < 20089021 then (if q < 20083420 then (q == 20066409) else (if q < 20083998 then (q == 20083420) else (q == 20083998))) else (if q < 20107541 then (q == 20089021) else (if q < 20107758 then (q == 20107541) else (q == 20107758))))))))) else (if q < 21712416 then (if q < 20813944 then (if q < 20508583 then (if q < 20295709 then (if q < 20203280 then (if q < 20175111 then (if q < 20167584 then (q == 20110368) else (q == 20167584)) else (if q < 20178052 then (q == 20175111) else (if q < 20187657 then (q == 20178052) else (q == 20187657)))) else (if q < 20245762 then (if q < 20243152 then (q == 20203280) else (q == 20243152)) else (if q < 20284428 then (q == 20245762) else (if q < 20286251 then (q == 20284428) else (q == 20286251))))) else (if q < 20424416 then (if q < 20332197 then (if q < 20307598 then (q == 20295709) else (q == 20307598)) else (if q < 20348150 then (q == 20332197) else (if q < 20348851 then (q == 20348150) else (q == 20348851)))) else (if q < 20462905 then (if q < 20440899 then (q == 20424416) else (q == 20440899)) else (if q < 20474794 then (q == 20462905) else (if q < 20499393 then (q == 20474794) else (q == 20499393)))))) else (if q < 20663759 then (if q < 20549281 then (if q < 20518949 then (if q < 20518188 then (q == 20508583) else (q == 20518188)) else (if q < 20520798 then (q == 20518949) else (if q < 20542492 then (q == 20520798) else (q == 20542492)))) else (if q < 20608095 then (if q < 20591612 then (q == 20549281) else (q == 20591612)) else (if q < 20623186 then (q == 20608095) else (if q < 20628582 then (q == 20623186) else (q == 20628582))))) else (if q < 20738723 then (if q < 20687994 then (if q < 20668461 then (q == 20663759) else (q == 20668461)) else (if q < 20697126 then (q == 20687994) else (if q < 20719379 then (q == 20697126) else (q == 20719379)))) else (if q < 20763702 then (if q < 20740225 then (q == 20738723) else (q == 20740225)) else (if q < 20764824 then (q == 20763702) else (if q < 20774429 then (q == 20764824) else (q == 20774429))))))) else (if q < 21290027 then (if q < 21043244 then (if q < 20867925 then (if q < 20838559 then (if q < 20831022 then (q == 20813944) else (q == 20831022)) else (if q < 20857043 then (q == 20838559) else (if q < 20857260 then (q == 20857043) else (q == 20857260)))) else (if q < 20950815 then (if q < 20873526 then (q == 20867925) else (q == 20873526)) else (if q < 20953425 then (q == 20950815) else (if q < 21028555 then (q == 20953425) else (q == 21028555))))) else (if q < 21123523 then (if q < 21096386 then (if q < 21079732 then (q == 21043244) else (q == 21079732)) else (if q < 21099288 then (q == 21096386) else (if q < 21122831 then (q == 21099288) else (q == 21122831)))) else (if q < 21174252 then (if q < 21132077 then (q == 21123523) else (q == 21132077)) else (if q < 21248895 then (q == 21174252) else (if q < 21266484 then (q == 21248895) else (q == 21266484)))))) else (if q < 21466914 then (if q < 21376117 then (if q < 21310731 then (if q < 21296816 then (q == 21290027) else (q == 21296816)) else (if q < 21357597 then (q == 21310731) else (if q < 21360538 then (q == 21357597) else (q == 21360538)))) else (if q < 21407113 then (if q < 21385766 then (q == 21376117) else (q == 21385766)) else (if q < 21436495 then (q == 21407113) else (if q < 21444032 then (q == 21436495) else (q == 21444032))))) else (if q < 21550074 then (if q < 21523931 then (if q < 21512359 then (q == 21466914) else (q == 21512359)) else (if q < 21531337 then (q == 21523931) else (if q < 21547629 then (q == 21531337) else (q == 21547629)))) else (if q < 21638360 then (if q < 21555675 then (q == 21550074) else (if q < 21635574 then (q == 21555675) else (q == 21635574))) else (if q < 21640970 then (q == 21638360) else (if q < 21691069 then (q == 21640970) else (q == 21691069)))))))) else (if q < 22516272 then (if q < 22111676 then (if q < 21947310 then (if q < 21829234 then (if q < 21732345 then (if q < 21731767 then (q == 21712416) else (q == 21731767)) else (if q < 21776090 then (q == 21732345) else (if q < 21811068 then (q == 21776090) else (q == 21811068)))) else (if q < 21879612 then (if q < 21850947 then (q == 21829234) else (q == 21850947)) else (if q < 21883215 then (q == 21879612) else (if q < 21922711 then (q == 21883215) else (q == 21922711))))) else (if q < 22039529 then (if q < 21966105 then (if q < 21965206 then (q == 21947310) else (q == 21965206)) else (if q < 21996430 then (q == 21966105) else (if q < 22033400 then (q == 21996430) else (q == 22033400)))) else (if q < 22056012 then (if q < 22050411 then (q == 22039529) else (q == 22050411)) else (if q < 22058266 then (q == 22056012) else (if q < 22105722 then (q == 22058266) else (q == 22105722)))))) else (if q < 22222346 then (if q < 22183131 then (if q < 22135911 then (if q < 22133301 then (q == 22111676) else (q == 22133301)) else (if q < 22145043 then (q == 22135911) else (if q < 22154648 then (q == 22145043) else (q == 22154648)))) else (if q < 22186640 then (if q < 22184030 then (q == 22183131) else (q == 22184030)) else (if q < 22191567 then (q == 22186640) else (if q < 22194177 then (q == 22191567) else (q == 22194177))))) else (if q < 22323119 then (if q < 22271466 then (if q < 22261861 then (q == 22222346) else (q == 22261861)) else (if q < 22278872 then (q == 22271466) else (if q < 22315842 then (q == 22278872) else (q == 22315842)))) else (if q < 22391407 then (if q < 22388505 then (q == 22323119) else (q == 22388505)) else (if q < 22456420 then (q == 22391407) else (if q < 22479302 then (q == 22456420) else (q == 22479302))))))) else (if q < 22995546 then (if q < 22744733 then (if q < 22635452 then (if q < 22534983 then (if q < 22527649 then (q == 22516272) else (q == 22527649)) else (if q < 22558603 then (q == 22534983) else (if q < 22630750 then (q == 22558603) else (q == 22630750)))) else (if q < 22694845 then (if q < 22653650 then (q == 22635452) else (q == 22653650)) else (if q < 22712741 then (q == 22694845) else (if q < 22715549 then (q == 22712741) else (q == 22715549))))) else (if q < 22824034 then (if q < 22780935 then (if q < 22752270 then (q == 22744733) else (q == 22752270)) else (if q < 22820846 then (q == 22780935) else (if q < 22823456 then (q == 22820846) else (q == 22823456)))) else (if q < 22914831 then (if q < 22824251 then (q == 22824034) else (q == 22824251)) else (if q < 22967610 then (q == 22914831) else (if q < 22969881 then (q == 22967610) else (q == 22969881)))))) else (if q < 23215886 then (if q < 23070654 then (if q < 23043178 then (if q < 22997991 then (q == 22995546) else (q == 22997991)) else (if q < 23045788 then (q == 23043178) else (if q < 23063377 then (q == 23045788) else (q == 23063377)))) else (if q < 23147692 then (if q < 23086277 then (q == 23070654) else (q == 23086277)) else (if q < 23198421 then (q == 23147692) else (if q < 23203955 then (q == 23198421) else (q == 23203955))))) else (if q < 23382344 then (if q < 23288208 then (if q < 23263807 then (q == 23215886) else (q == 23263807)) else (if q < 23327529 then (q == 23288208) else (if q < 23365617 then (q == 23327529) else (q == 23365617)))) else (if q < 23444347 then (if q < 23401185 then (q == 23382344) else (if q < 23403795 then (q == 23401185) else (q == 23403795))) else (if q < 23463084 then (q == 23444347) else (if q < 23490922 then (q == 23463084) else (q == 23490922)))))))))) else (if q < 27171355 then (if q < 25170946 then (if q < 24290110 then (if q < 23836639 then (if q < 23698758 then (if q < 23631048 then (if q < 23553639 then (if q < 23506183 then (q == 23498328) else (q == 23506183)) else (if q < 23570991 then (q == 23553639) else (if q < 23602565 then (q == 23570991) else (q == 23602565)))) else (if q < 23638585 then (if q < 23633883 then (q == 23631048) else (q == 23633883)) else (if q < 23639484 then (q == 23638585) else (if q < 23657426 then (q == 23639484) else (q == 23657426))))) else (if q < 23793323 then (if q < 23727937 then (if q < 23719383 then (q == 23698758) else (q == 23719383)) else (if q < 23743081 then (q == 23727937) else (if q < 23745526 then (q == 23743081) else (q == 23745526)))) else (if q < 23817938 then (if q < 23796225 then (q == 23793323) else (q == 23796225)) else (if q < 23833812 then (q == 23817938) else (if q < 23836422 then (q == 23833812) else (q == 23836422)))))) else (if q < 24078667 then (if q < 23963421 then (if q < 23927219 then (if q < 23895227 then (q == 23836639) else (q == 23895227)) else (if q < 23934756 then (q == 23927219) else (if q < 23945956 then (q == 23934756) else (q == 23945956)))) else (if q < 24006520 then (if q < 23982900 then (q == 23963421) else (q == 23982900)) else (if q < 24049015 then (q == 24006520) else (if q < 24058468 then (q == 24049015) else (q == 24058468))))) else (if q < 24228852 then (if q < 24160658 then (if q < 24150096 then (q == 24078667) else (q == 24150096)) else (if q < 24225664 then (q == 24160658) else (if q < 24228274 then (q == 24225664) else (q == 24228274)))) else (if q < 24245863 then (if q < 24238457 then (q == 24228852) else (q == 24238457)) else (if q < 24266940 then (q == 24245863) else (if q < 24268763 then (q == 24266940) else (q == 24268763))))))) else (if q < 24736125 then (if q < 24500700 then (if q < 24406928 then (if q < 24378583 then (if q < 24301174 then (q == 24290110) else (q == 24301174)) else (if q < 24386120 then (q == 24378583) else (if q < 24394732 then (q == 24386120) else (q == 24394732)))) else (if q < 24446293 then (if q < 24423411 then (q == 24406928) else (q == 24423411)) else (if q < 24475472 then (q == 24446293) else (if q < 24491095 then (q == 24475472) else (q == 24491095))))) else (if q < 24650973 then (if q < 24518571 then (if q < 24503310 then (q == 24500700) else (q == 24503310)) else (if q < 24564830 then (q == 24518571) else (if q < 24646271 then (q == 24564830) else (q == 24646271)))) else (if q < 24711724 then (if q < 24651872 then (q == 24650973) else (q == 24651872)) else (if q < 24719261 then (q == 24711724) else (if q < 24730435 then (q == 24719261) else (q == 24730435)))))) else (if q < 24981504 then (if q < 24821071 then (if q < 24806003 then (if q < 24796550 then (q == 24736125) else (q == 24796550)) else (if q < 24808613 then (q == 24806003) else (if q < 24813534 then (q == 24808613) else (q == 24813534)))) else (if q < 24849102 then (if q < 24848203 then (q == 24821071) else (q == 24848203)) else (if q < 24911001 then (q == 24849102) else (if q < 24975809 then (q == 24911001) else (q == 24975809))))) else (if q < 25061403 then (if q < 25018908 then (if q < 25016298 then (q == 24981504) else (q == 25016298)) else (if q < 25025756 then (q == 25018908) else (if q < 25037645 then (q == 25025756) else (q == 25037645)))) else (if q < 25081800 then (if q < 25062244 then (q == 25061403) else (q == 25062244)) else (if q < 25105343 then (q == 25081800) else (if q < 25154463 then (q == 25105343) else (q == 25154463)))))))) else (if q < 26243889 then (if q < 25694928 then (if q < 25401410 then (if q < 25279328 then (if q < 25238630 then (if q < 25231501 then (q == 25170946) else (q == 25231501)) else (if q < 25241240 then (q == 25238630) else (if q < 25250845 then (q == 25241240) else (q == 25250845)))) else (if q < 25343144 then (if q < 25282230 then (q == 25279328) else (q == 25282230)) else (if q < 25393873 then (q == 25343144) else (if q < 25398508 then (q == 25393873) else (q == 25398508))))) else (if q < 25568606 then (if q < 25449426 then (if q < 25411338 then (q == 25401410) else (q == 25411338)) else (if q < 25483660 then (q == 25449426) else (if q < 25561069 then (q == 25483660) else (q == 25561069)))) else (if q < 25595738 then (if q < 25577218 then (q == 25568606) else (q == 25577218)) else (if q < 25673581 then (q == 25595738) else (if q < 25686374 then (q == 25673581) else (q == 25686374)))))) else (if q < 25894210 then (if q < 25811746 then (if q < 25729039 then (if q < 25714857 then (q == 25694928) else (q == 25714857)) else (if q < 25731649 then (q == 25729039) else (if q < 25808938 then (q == 25731649) else (q == 25808938)))) else (if q < 25833459 then (if q < 25829335 then (q == 25811746) else (q == 25829335)) else (if q < 25834037 then (q == 25833459) else (if q < 25852878 then (q == 25834037) else (q == 25852878))))) else (if q < 25979036 then (if q < 25920448 then (if q < 25901747 then (q == 25894210) else (q == 25901747)) else (if q < 25923389 then (q == 25920448) else (if q < 25948617 then (q == 25923389) else (q == 25948617)))) else (if q < 26030689 then (if q < 26029765 then (q == 25979036) else (q == 26029765)) else (if q < 26094188 then (q == 26030689) else (if q < 26163990 then (q == 26094188) else (q == 26163990))))))) else (if q < 26617964 then (if q < 26442463 then (if q < 26361723 then (if q < 26253021 then (if q < 26244467 then (q == 26243889) else (q == 26244467)) else (if q < 26253920 then (q == 26253021) else (if q < 26294618 then (q == 26253920) else (q == 26294618)))) else (if q < 26413798 then (if q < 26373919 then (q == 26361723) else (q == 26373919)) else (if q < 26421116 then (q == 26413798) else (if q < 26423726 then (q == 26421116) else (q == 26423726))))) else (if q < 26510161 then (if q < 26462392 then (if q < 26461814 then (q == 26442463) else (q == 26461814)) else (if q < 26478541 then (q == 26462392) else (if q < 26485562 then (q == 26478541) else (q == 26485562)))) else (if q < 26580994 then (if q < 26559281 then (q == 26510161) else (q == 26559281)) else (if q < 26602380 then (q == 26580994) else (if q < 26613262 then (q == 26602380) else (q == 26613262)))))) else (if q < 26897343 then (if q < 26727245 then (if q < 26695253 then (if q < 26618863 then (q == 26617964) else (q == 26618863)) else (if q < 26696152 then (q == 26695253) else (if q < 26698762 then (q == 26696152) else (q == 26698762)))) else (if q < 26778224 then (if q < 26734782 then (q == 26727245) else (q == 26734782)) else (if q < 26841723 then (q == 26778224) else (if q < 26846425 then (q == 26841723) else (q == 26846425))))) else (if q < 27000556 then (if q < 26914135 then (if q < 26911525 then (q == 26897343) else (q == 26911525)) else (if q < 26932012 then (q == 26914135) else (if q < 26991424 then (q == 26932012) else (q == 26991424)))) else (if q < 27042153 then (if q < 27016523 then (q == 27000556) else (if q < 27028394 then (q == 27016523) else (q == 27028394))) else (if q < 27043655 then (q == 27042153) else (if q < 27121454 then (q == 27043655) else (q == 27121454))))))))) else (if q < 29223846 then (if q < 28261609 then (if q < 27778737 then (if q < 27435507 then (if q < 27364856 then (if q < 27246319 then (if q < 27176956 then (q == 27171355) else (q == 27176956)) else (if q < 27256855 then (q == 27246319) else (if q < 27257696 then (q == 27256855) else (q == 27257696)))) else (if q < 27383697 then (if q < 27365499 then (q == 27364856) else (q == 27365499)) else (if q < 27386307 then (q == 27383697) else (if q < 27426953 then (q == 27386307) else (q == 27426953))))) else (if q < 27644878 then (if q < 27477682 then (if q < 27474780 then (q == 27435507) else (q == 27474780)) else (if q < 27482317 then (q == 27477682) else (if q < 27544209 then (q == 27482317) else (q == 27544209)))) else (if q < 27679547 then (if q < 27661027 then (q == 27644878) else (q == 27661027)) else (if q < 27710543 then (q == 27679547) else (if q < 27775929 then (q == 27710543) else (q == 27775929)))))) else (if q < 28028911 then (if q < 27909731 then (if q < 27851059 then (if q < 27800450 then (q == 27778737) else (q == 27800450)) else (if q < 27877739 then (q == 27851059) else (if q < 27890380 then (q == 27877739) else (q == 27890380)))) else (if q < 27928468 then (if q < 27917268 then (q == 27909731) else (q == 27917268)) else (if q < 27944400 then (q == 27928468) else (if q < 28007198 then (q == 27944400) else (q == 28007198))))) else (if q < 28133842 then (if q < 28112391 then (if q < 28061179 then (q == 28028911) else (q == 28061179)) else (if q < 28114498 then (q == 28112391) else (if q < 28115001 then (q == 28114498) else (q == 28115001)))) else (if q < 28183042 then (if q < 28143170 then (q == 28133842) else (q == 28143170)) else (if q < 28210880 then (q == 28183042) else (if q < 28226141 then (q == 28210880) else (q == 28226141))))))) else (if q < 28664803 then (if q < 28448473 then (if q < 28377244 then (if q < 28336830 then (if q < 28283686 then (q == 28261609) else (q == 28283686)) else (if q < 28353841 then (q == 28336830) else (if q < 28359442 then (q == 28353841) else (q == 28359442)))) else (if q < 28428805 then (if q < 28380789 then (q == 28377244) else (q == 28380789)) else (if q < 28439341 then (q == 28428805) else (if q < 28445532 then (q == 28439341) else (q == 28445532))))) else (if q < 28547342 then (if q < 28490070 then (if q < 28458078 then (q == 28448473) else (q == 28458078)) else (if q < 28497607 then (q == 28490070) else (if q < 28526272 then (q == 28497607) else (q == 28526272)))) else (if q < 28569371 then (if q < 28547985 then (q == 28547342) else (q == 28547985)) else (if q < 28619272 then (q == 28569371) else (if q < 28657266 then (q == 28619272) else (q == 28657266)))))) else (if q < 28831614 then (if q < 28779062 then (if q < 28694236 then (if q < 28691935 then (q == 28664803) else (q == 28691935)) else (if q < 28701773 then (q == 28694236) else (if q < 28712947 then (q == 28701773) else (q == 28712947)))) else (if q < 28791125 then (if q < 28788515 then (q == 28779062) else (q == 28788515)) else (if q < 28808714 then (q == 28791125) else (if q < 28813416 then (q == 28808714) else (q == 28813416))))) else (if q < 29009144 then (if q < 28890705 then (if q < 28862033 then (q == 28831614) else (q == 28862033)) else (if q < 28930234 then (q == 28890705) else (if q < 28958415 then (q == 28930234) else (q == 28958415)))) else (if q < 29126886 then (if q < 29084365 then (q == 29009144) else (if q < 29124779 then (q == 29084365) else (q == 29124779))) else (if q < 29127464 then (q == 29126886) else (if q < 29127681 then (q == 29127464) else (q == 29127681)))))))) else (if q < 30123920 then (if q < 29628018 then (if q < 29449308 then (if q < 29349218 then (if q < 29297487 then (if q < 29294877 then (q == 29223846) else (q == 29294877)) else (if q < 29298976 then (q == 29297487) else (if q < 29325656 then (q == 29298976) else (q == 29325656)))) else (if q < 29376385 then (if q < 29366807 then (q == 29349218) else (q == 29366807)) else (if q < 29383922 then (q == 29376385) else (if q < 29441771 then (q == 29383922) else (q == 29441771))))) else (if q < 29559730 then (if q < 29466172 then (if q < 29457920 then (q == 29449308) else (q == 29457920)) else (if q < 29519316 then (q == 29466172) else (if q < 29538660 then (q == 29519316) else (q == 29538660)))) else (if q < 29578250 then (if q < 29560308 then (q == 29559730) else (q == 29560308)) else (if q < 29579149 then (q == 29578250) else (if q < 29581759 then (q == 29579149) else (q == 29581759)))))) else (if q < 29905995 then (if q < 29794352 then (if q < 29711551 then (if q < 29630959 then (q == 29628018) else (q == 29630959)) else (if q < 29714161 then (q == 29711551) else (if q < 29791450 then (q == 29714161) else (q == 29791450)))) else (if q < 29874421 then (if q < 29801758 then (q == 29794352) else (q == 29801758)) else (if q < 29876722 then (q == 29874421) else (if q < 29884259 then (q == 29876722) else (q == 29884259))))) else (if q < 30012277 then (if q < 29961548 then (if q < 29911391 then (q == 29905995) else (q == 29911391)) else (if q < 29974189 then (q == 29961548) else (if q < 29995902 then (q == 29974189) else (q == 29995902)))) else (if q < 30073191 then (if q < 30046511 then (q == 30012277) else (q == 30046511)) else (if q < 30096753 then (q == 30073191) else (if q < 30112720 then (q == 30096753) else (q == 30112720))))))) else (if q < 30572696 then (if q < 30396310 then (if q < 30236432 then (if q < 30139852 then (if q < 30131457 then (q == 30123920) else (q == 30131457)) else (if q < 30140069 then (q == 30139852) else (if q < 30226979 then (q == 30140069) else (q == 30226979)))) else (if q < 30307265 then (if q < 30266851 then (q == 30236432) else (q == 30266851)) else (if q < 30309950 then (q == 30307265) else (if q < 30344235 then (q == 30309950) else (q == 30344235))))) else (if q < 30464598 then (if q < 30457061 then (if q < 30406332 then (q == 30396310) else (q == 30406332)) else (if q < 30461053 then (q == 30457061) else (if q < 30461696 then (q == 30461053) else (q == 30461696)))) else (if q < 30532282 then (if q < 30531704 then (q == 30464598) else (q == 30531704)) else (if q < 30541887 then (q == 30532282) else (if q < 30549293 then (q == 30541887) else (q == 30549293)))))) else (if q < 30894037 then (if q < 30658926 then (if q < 30624257 then (if q < 30593540 then (q == 30572696) else (q == 30593540)) else (if q < 30631794 then (q == 30624257) else (if q < 30640406 then (q == 30631794) else (q == 30640406)))) else (if q < 30742794 then (if q < 30726841 then (q == 30658926) else (q == 30726841)) else (if q < 30760736 then (q == 30742794) else (if q < 30806740 then (q == 30760736) else (q == 30806740))))) else (if q < 30983068 then (if q < 30897225 then (if q < 30896647 then (q == 30894037) else (q == 30896647)) else (if q < 30973936 then (q == 30897225) else (if q < 30974514 then (q == 30973936) else (q == 30974514)))) else (if q < 31024665 then (if q < 30983967 then (q == 30983068) else (if q < 30986577 then (q == 30983967) else (q == 30986577))) else (if q < 31026167 then (q == 31024665) else (if q < 31091770 then (q == 31026167) else (q == 31091770))))))))))) else (if q < 42297955 then (if q < 35805982 then (if q < 33289329 then (if q < 32341954 then (if q < 31714768 then (if q < 31460194 then (if q < 31279239 then (if q < 31159468 then (if q < 31143845 then (q == 31093877) else (q == 31143845)) else (if q < 31208588 then (q == 31159468) else (if q < 31239367 then (q == 31208588) else (q == 31239367)))) else (if q < 31322338 then (if q < 31316209 then (q == 31279239) else (q == 31316209)) else (if q < 31341075 then (q == 31322338) else (if q < 31409465 then (q == 31341075) else (q == 31409465))))) else (if q < 31554275 then (if q < 31476986 then (if q < 31474376 then (q == 31460194) else (q == 31474376)) else (if q < 31526721 then (q == 31476986) else (if q < 31544670 then (q == 31526721) else (q == 31544670)))) else (if q < 31643539 then (if q < 31579374 then (q == 31554275) else (q == 31579374)) else (if q < 31644182 then (q == 31643539) else (if q < 31662059 then (q == 31644182) else (q == 31662059)))))) else (if q < 32063744 then (if q < 31907003 then (if q < 31758441 then (if q < 31755182 then (q == 31714768) else (q == 31755182)) else (if q < 31773702 then (q == 31758441) else (if q < 31841412 then (q == 31773702) else (q == 31841412)))) else (if q < 31986902 then (if q < 31909613 then (q == 31907003) else (q == 31909613)) else (if q < 31989804 then (q == 31986902) else (if q < 31998358 then (q == 31989804) else (q == 31998358))))) else (if q < 32165554 then (if q < 32106843 then (if q < 32079711 then (q == 32063744) else (q == 32079711)) else (if q < 32107060 then (q == 32106843) else (if q < 32157000 then (q == 32107060) else (q == 32157000)))) else (if q < 32208653 then (if q < 32207729 then (q == 32165554) else (q == 32207729)) else (if q < 32223878 then (q == 32208653) else (if q < 32274256 then (q == 32223878) else (q == 32274256))))))) else (if q < 32916692 then (if q < 32539687 then (if q < 32430985 then (if q < 32391074 then (if q < 32363301 then (q == 32341954) else (q == 32363301)) else (if q < 32421853 then (q == 32391074) else (if q < 32428044 then (q == 32421853) else (q == 32428044)))) else (if q < 32472582 then (if q < 32440590 then (q == 32430985) else (q == 32440590)) else (if q < 32480119 then (q == 32472582) else (if q < 32498695 then (q == 32480119) else (q == 32498695))))) else (if q < 32727156 then (if q < 32656505 then (if q < 32591762 then (q == 32539687) else (q == 32591762)) else (if q < 32674447 then (q == 32656505) else (if q < 32677349 then (q == 32674447) else (q == 32677349)))) else (if q < 32773731 then (if q < 32745893 then (q == 32727156) else (q == 32745893)) else (if q < 32788992 then (q == 32773731) else (if q < 32844545 then (q == 32788992) else (q == 32844545)))))) else (if q < 33109976 then (if q < 32991656 then (if q < 32922293 then (if q < 32921394 then (q == 32916692) else (q == 32921394)) else (if q < 32940927 then (q == 32922293) else (if q < 32956188 then (q == 32940927) else (q == 32956188)))) else (if q < 33066877 then (if q < 33002192 then (q == 32991656) else (q == 33002192)) else (if q < 33089489 then (q == 33066877) else (if q < 33092099 then (q == 33089489) else (q == 33092099))))) else (if q < 33178520 then (if q < 33110836 then (if q < 33110193 then (q == 33109976) else (q == 33110193)) else (if q < 33169388 then (q == 33110836) else (if q < 33175579 then (q == 33169388) else (q == 33175579)))) else (if q < 33220117 then (if q < 33206358 then (q == 33178520) else (q == 33206358)) else (if q < 33227654 then (q == 33220117) else (if q < 33246230 then (q == 33227654) else (q == 33246230)))))))) else (if q < 34531805 then (if q < 34079265 then (if q < 33689737 then (if q < 33521266 then (if q < 33424884 then (if q < 33349319 then (q == 33289329) else (q == 33349319)) else (if q < 33440432 then (q == 33424884) else (if q < 33511661 then (q == 33440432) else (q == 33511661)))) else (if q < 33610530 then (if q < 33549749 then (q == 33521266) else (q == 33549749)) else (if q < 33613471 then (q == 33610530) else (if q < 33668929 then (q == 33613471) else (q == 33668929))))) else (if q < 33857728 then (if q < 33838991 then (if q < 33722173 then (q == 33689737) else (q == 33722173)) else (if q < 33856933 then (q == 33838991) else (if q < 33857511 then (q == 33856933) else (q == 33857511)))) else (if q < 33888507 then (if q < 33860338 then (q == 33857728) else (q == 33860338)) else (if q < 33953893 then (q == 33888507) else (if q < 34029023 then (q == 33953893) else (q == 34029023)))))) else (if q < 34358065 then (if q < 34187967 then (if q < 34103880 then (if q < 34082167 then (q == 34079265) else (q == 34082167)) else (if q < 34122364 then (q == 34103880) else (if q < 34122581 then (q == 34122364) else (q == 34122581)))) else (if q < 34193810 then (if q < 34190869 then (q == 34187967) else (q == 34190869)) else (if q < 34249363 then (q == 34193810) else (if q < 34292462 then (q == 34249363) else (q == 34292462))))) else (if q < 34437272 then (if q < 34364609 then (if q < 34361006 then (q == 34358065) else (q == 34361006)) else (if q < 34388844 then (q == 34364609) else (if q < 34418431 then (q == 34388844) else (q == 34418431)))) else (if q < 34447110 then (if q < 34439573 then (q == 34437272) else (q == 34439573)) else (if q < 34514794 then (q == 34447110) else (if q < 34524399 then (q == 34514794) else (q == 34524399))))))) else (if q < 35116846 then (if q < 34851415 then (if q < 34641438 then (if q < 34622918 then (if q < 34558753 then (q == 34531805) else (q == 34558753)) else (if q < 34623496 then (q == 34622918) else (if q < 34636042 then (q == 34623496) else (q == 34636042)))) else (if q < 34694147 then (if q < 34675571 then (q == 34641438) else (q == 34675571)) else (if q < 34732235 then (q == 34694147) else (if q < 34829702 then (q == 34732235) else (q == 34829702))))) else (if q < 34997666 then (if q < 34870116 then (if q < 34869899 then (q == 34851415) else (q == 34869899)) else (if q < 34872801 then (q == 34870116) else (if q < 34969183 then (q == 34872801) else (q == 34969183)))) else (if q < 35039997 then (if q < 35005203 then (q == 34997666) else (q == 35005203)) else (if q < 35094555 then (q == 35039997) else (if q < 35112144 then (q == 35094555) else (q == 35112144)))))) else (if q < 35370453 then (if q < 35261751 then (if q < 35187108 then (if q < 35136379 then (q == 35116846) else (q == 35136379)) else (if q < 35194645 then (q == 35187108) else (if q < 35203257 then (q == 35194645) else (q == 35203257)))) else (if q < 35304850 then (if q < 35262329 then (q == 35261751) else (q == 35262329)) else (if q < 35305645 then (q == 35304850) else (if q < 35323587 then (q == 35305645) else (q == 35323587))))) else (if q < 35600917 then (if q < 35459498 then (if q < 35456888 then (q == 35370453) else (q == 35456888)) else (if q < 35527182 then (q == 35459498) else (if q < 35536787 then (q == 35527182) else (q == 35536787)))) else (if q < 35697280 then (if q < 35635884 then (q == 35600917) else (if q < 35656728 then (q == 35635884) else (q == 35656728))) else (if q < 35745201 then (q == 35697280) else (if q < 35752738 then (q == 35745201) else (q == 35752738))))))))) else (if q < 38923857 then (if q < 37271841 then (if q < 36444815 then (if q < 36180152 then (if q < 36017591 then (if q < 35842090 then (if q < 35823924 then (q == 35805982) else (q == 35823924)) else (if q < 35885189 then (q == 35842090) else (if q < 35972316 then (q == 35885189) else (q == 35972316)))) else (if q < 36052385 then (if q < 36046256 then (q == 36017591) else (q == 36046256)) else (if q < 36089355 then (q == 36052385) else (if q < 36089572 then (q == 36089355) else (q == 36089572))))) else (if q < 36277619 then (if q < 36206390 then (if q < 36187689 then (q == 36180152) else (q == 36187689)) else (if q < 36207033 then (q == 36206390) else (if q < 36274717 then (q == 36207033) else (q == 36274717)))) else (if q < 36318033 then (if q < 36299332 then (q == 36277619) else (q == 36299332)) else (if q < 36385422 then (q == 36318033) else (if q < 36404263 then (q == 36385422) else (q == 36404263)))))) else (if q < 36837107 then (if q < 36728405 then (if q < 36647665 then (if q < 36642562 then (q == 36444815) else (q == 36642562)) else (if q < 36709668 then (q == 36647665) else (if q < 36719851 then (q == 36709668) else (q == 36719851)))) else (if q < 36771504 then (if q < 36765126 then (q == 36728405) else (q == 36765126)) else (if q < 36818370 then (q == 36771504) else (if q < 36836890 then (q == 36818370) else (q == 36836890))))) else (if q < 36984704 then (if q < 36927687 then (if q < 36904805 then (q == 36837107) else (q == 36904805)) else (if q < 36935224 then (q == 36927687) else (if q < 36953925 then (q == 36935224) else (q == 36953925)))) else (if q < 37200077 then (if q < 37061546 then (q == 36984704) else (q == 37061546)) else (if q < 37200655 then (q == 37200077) else (if q < 37228742 then (q == 37200655) else (q == 37228742))))))) else (if q < 38061871 then (if q < 37651441 then (if q < 37457203 then (if q < 37395200 then (if q < 37290007 then (q == 37271841) else (q == 37290007)) else (if q < 37397810 then (q == 37395200) else (if q < 37407396 then (q == 37397810) else (q == 37407396)))) else (if q < 37503778 then (if q < 37494173 then (q == 37457203) else (q == 37494173)) else (if q < 37519039 then (q == 37503778) else (if q < 37567908 then (q == 37519039) else (q == 37567908))))) else (if q < 37830151 then (if q < 37654950 then (if q < 37652340 then (q == 37651441) else (q == 37652340)) else (if q < 37732239 then (q == 37654950) else (if q < 37809081 then (q == 37732239) else (q == 37809081)))) else (if q < 37947612 then (if q < 37852180 then (q == 37830151) else (q == 37852180)) else (if q < 37984582 then (q == 37947612) else (if q < 38019376 then (q == 37984582) else (q == 38019376)))))) else (if q < 38577686 then (if q < 38285024 then (if q < 38176322 then (if q < 38173381 then (q == 38061871) else (q == 38173381)) else (if q < 38213043 then (q == 38176322) else (if q < 38241708 then (q == 38213043) else (q == 38241708)))) else (if q < 38400943 then (if q < 38383141 then (q == 38285024) else (q == 38383141)) else (if q < 38401842 then (q == 38400943) else (if q < 38419784 then (q == 38401842) else (q == 38419784))))) else (if q < 38732117 then (if q < 38666731 then (if q < 38580296 then (q == 38577686) else (q == 38580296)) else (if q < 38676659 then (q == 38666731) else (if q < 38731474 then (q == 38676659) else (q == 38731474)))) else (if q < 38843117 then (if q < 38812214 then (q == 38732117) else (if q < 38833927 then (q == 38812214) else (q == 38833927))) else (if q < 38855313 then (q == 38843117) else (if q < 38920916 then (q == 38855313) else (q == 38920916)))))))) else (if q < 40615236 then (if q < 39735250 then (if q < 39395529 then (if q < 39167068 then (if q < 39094656 then (if q < 38951695 then (q == 38923857) else (q == 38951695)) else (if q < 39099358 then (q == 39094656) else (if q < 39148478 then (q == 39099358) else (q == 39148478)))) else (if q < 39244357 then (if q < 39185769 then (q == 39167068) else (q == 39185769)) else (if q < 39256998 then (q == 39244357) else (if q < 39295086 then (q == 39256998) else (q == 39295086))))) else (if q < 39509788 then (if q < 39424194 then (if q < 39414266 then (q == 39395529) else (q == 39414266)) else (if q < 39479009 then (q == 39424194) else (if q < 39481619 then (q == 39479009) else (q == 39481619)))) else (if q < 39602848 then (if q < 39583429 then (q == 39509788) else (q == 39583429)) else (if q < 39699230 then (q == 39602848) else (if q < 39727713 then (q == 39699230) else (q == 39727713)))))) else (if q < 40180034 then (if q < 39913960 then (if q < 39824602 then (if q < 39743862 then (q == 39735250) else (q == 39743862)) else (if q < 39846893 then (q == 39824602) else (if q < 39867701 then (q == 39846893) else (q == 39867701)))) else (if q < 39933304 then (if q < 39914603 then (q == 39913960) else (q == 39914603)) else (if q < 40025603 then (q == 39933304) else (if q < 40163768 then (q == 40025603) else (q == 40163768))))) else (if q < 40367934 then (if q < 40260131 then (if q < 40257323 then (q == 40180034) else (q == 40257323)) else (if q < 40281844 then (q == 40260131) else (if q < 40330964 then (q == 40281844) else (q == 40330964)))) else (if q < 40386775 then (if q < 40368833 then (q == 40367934) else (q == 40368833)) else (if q < 40491397 then (q == 40386775) else (if q < 40596395 then (q == 40491397) else (q == 40596395))))))) else (if q < 41380322 then (if q < 40926348 then (if q < 40747638 then (if q < 40664105 then (if q < 40661495 then (q == 40615236) else (q == 40661495)) else (if q < 40692274 then (q == 40664105) else (if q < 40743003 then (q == 40692274) else (q == 40743003)))) else (if q < 40862183 then (if q < 40750540 then (q == 40747638) else (q == 40750540)) else (if q < 40910199 then (q == 40862183) else (if q < 40917736 then (q == 40910199) else (q == 40917736))))) else (if q < 41115469 then (if q < 40944868 then (if q < 40926926 then (q == 40926348) else (q == 40926926)) else (if q < 41007666 then (q == 40944868) else (if q < 41029379 then (q == 41007666) else (q == 41029379)))) else (if q < 41272519 then (if q < 41183167 then (q == 41115469) else (q == 41183167)) else (if q < 41362520 then (q == 41272519) else (if q < 41377712 then (q == 41362520) else (q == 41377712)))))) else (if q < 41791593 then (if q < 41550420 then (if q < 41439809 then (if q < 41381221 then (q == 41380322) else (q == 41381221)) else (if q < 41490538 then (q == 41439809) else (if q < 41498075 then (q == 41490538) else (q == 41498075)))) else (if q < 41710853 then (if q < 41673883 then (q == 41550420) else (q == 41673883)) else (if q < 41762928 then (q == 41710853) else (if q < 41778881 then (q == 41762928) else (q == 41778881))))) else (if q < 42020054 then (if q < 41930124 then (if q < 41834692 then (q == 41791593) else (q == 41834692)) else (if q < 41930702 then (q == 41930124) else (if q < 41939314 then (q == 41930702) else (q == 41939314)))) else (if q < 42127857 then (if q < 42109412 then (q == 42020054) else (if q < 42127354 then (q == 42109412) else (q == 42127354))) else (if q < 42130759 then (q == 42127857) else (if q < 42195555 then (q == 42130759) else (q == 42195555)))))))))) else (if q < 51846195 then (if q < 46113271 then (if q < 44008115 then (if q < 43143147 then (if q < 42582227 then (if q < 42458388 then (if q < 42365653 then (if q < 42349686 then (q == 42297955) else (q == 42349686)) else (if q < 42392785 then (q == 42365653) else (if q < 42393002 then (q == 42392785) else (q == 42393002)))) else (if q < 42560198 then (if q < 42510463 then (q == 42458388) else (q == 42510463)) else (if q < 42562808 then (q == 42560198) else (if q < 42563386 then (q == 42562808) else (q == 42563386))))) else (if q < 42945992 then (if q < 42825629 then (if q < 42714629 then (q == 42582227) else (q == 42714629)) else (if q < 42893339 then (q == 42825629) else (if q < 42943090 then (q == 42893339) else (q == 42943090)))) else (if q < 43121800 then (if q < 43113188 then (q == 42945992) else (q == 43113188)) else (if q < 43140320 then (q == 43121800) else (if q < 43140537 then (q == 43140320) else (q == 43140537)))))) else (if q < 43575774 then (if q < 43461521 then (if q < 43310343 then (if q < 43239510 then (q == 43143147) else (q == 43239510)) else (if q < 43378041 then (q == 43310343) else (if q < 43396778 then (q == 43378041) else (q == 43396778)))) else (if q < 43532172 then (if q < 43464131 then (q == 43461521) else (q == 43464131)) else (if q < 43573164 then (q == 43532172) else (if q < 43575271 then (q == 43573164) else (q == 43575271))))) else (if q < 43807208 then (if q < 43729919 then (if q < 43640874 then (q == 43575774) else (q == 43640874)) else (if q < 43745872 then (q == 43729919) else (if q < 43797603 then (q == 43745872) else (q == 43797603)))) else (if q < 43906305 then (if q < 43897115 then (q == 43807208) else (q == 43897115)) else (if q < 43958380 then (q == 43906305) else (if q < 43987045 then (q == 43958380) else (q == 43987045))))))) else (if q < 44980089 then (if q < 44545138 then (if q < 44239835 then (if q < 44146280 then (if q < 44125576 then (q == 44008115) else (q == 44125576)) else (if q < 44162546 then (q == 44146280) else (if q < 44211666 then (q == 44162546) else (q == 44211666)))) else (if q < 44473909 then (if q < 44322806 then (q == 44239835) else (q == 44322806)) else (if q < 44476811 then (q == 44473909) else (if q < 44477454 then (q == 44476811) else (q == 44477454))))) else (if q < 44758260 then (if q < 44644007 then (if q < 44588454 then (q == 44545138) else (q == 44588454)) else (if q < 44646617 then (q == 44644007) else (if q < 44755650 then (q == 44646617) else (q == 44755650)))) else (if q < 44893815 then (if q < 44844695 then (q == 44758260) else (q == 44844695)) else (if q < 44909438 then (q == 44893815) else (if q < 44910081 then (q == 44909438) else (q == 44910081)))))) else (if q < 45489199 then (if q < 45345032 then (if q < 45224346 then (if q < 45088791 then (q == 44980089) else (q == 45088791)) else (if q < 45226956 then (q == 45224346) else (if q < 45255125 then (q == 45226956) else (q == 45255125)))) else (if q < 45422321 then (if q < 45394152 then (q == 45345032) else (q == 45394152)) else (if q < 45473050 then (q == 45422321) else (if q < 45480587 then (q == 45473050) else (q == 45480587))))) else (if q < 45727624 then (if q < 45656395 then (if q < 45592230 then (q == 45489199) else (q == 45592230)) else (if q < 45656973 then (q == 45656395) else (if q < 45659583 then (q == 45656973) else (q == 45659583)))) else (if q < 46002660 then (if q < 45921826 then (q == 45727624) else (if q < 45925371 then (q == 45921826) else (q == 45925371))) else (if q < 46091924 then (q == 46002660) else (if q < 46092567 then (q == 46091924) else (q == 46092567)))))))) else (if q < 48866238 then (if q < 47676039 then (if q < 46842069 then (if q < 46669361 then (if q < 46341732 then (if q < 46236734 then (q == 46113271) else (q == 46236734)) else (if q < 46440900 then (q == 46341732) else (if q < 46492975 then (q == 46440900) else (q == 46492975)))) else (if q < 46672263 then (if q < 46671364 then (q == 46669361) else (q == 46671364)) else (if q < 46690205 then (q == 46672263) else (if q < 46839459 then (q == 46690205) else (q == 46839459))))) else (if q < 47123049 then (if q < 46928504 then (if q < 46860806 then (q == 46842069) else (q == 46860806)) else (if q < 47104312 then (q == 46928504) else (if q < 47122832 then (q == 47104312) else (q == 47122832)))) else (if q < 47418899 then (if q < 47125659 then (q == 47123049) else (q == 47125659)) else (if q < 47456190 then (q == 47418899) else (if q < 47623386 then (q == 47456190) else (q == 47623386)))))) else (if q < 48203725 then (if q < 47873194 then (if q < 47684651 then (if q < 47683752 then (q == 47676039) else (q == 47683752)) else (if q < 47851847 then (q == 47684651) else (if q < 47853850 then (q == 47851847) else (q == 47853850)))) else (if q < 47940892 then (if q < 47888817 then (q == 47873194) else (q == 47888817)) else (if q < 48095023 then (q == 47940892) else (if q < 48138122 then (q == 48095023) else (q == 48138122))))) else (if q < 48527650 then (if q < 48308723 then (if q < 48305318 then (q == 48203725) else (q == 48305318)) else (if q < 48431287 then (q == 48308723) else (if q < 48459966 then (q == 48431287) else (q == 48459966)))) else (if q < 48601385 then (if q < 48570966 then (q == 48527650) else (q == 48570966)) else (if q < 48636352 then (q == 48601385) else (if q < 48688427 then (q == 48636352) else (q == 48688427))))))) else (if q < 50049302 then (if q < 49613773 then (if q < 49206858 then (if q < 48885657 then (if q < 48866816 then (q == 48866238) else (q == 48866816)) else (if q < 49018059 then (q == 48885657) else (if q < 49071303 then (q == 49018059) else (q == 49071303)))) else (if q < 49318501 then (if q < 49209468 then (q == 49206858) else (q == 49209468)) else (if q < 49321111 then (q == 49318501) else (if q < 49542940 then (q == 49321111) else (q == 49542940))))) else (if q < 49818838 then (if q < 49651642 then (if q < 49650743 then (q == 49613773) else (q == 49650743)) else (if q < 49710136 then (q == 49651642) else (if q < 49767561 then (q == 49710136) else (q == 49767561)))) else (if q < 49907883 then (if q < 49879204 then (q == 49818838) else (q == 49879204)) else (if q < 49957003 then (q == 49907883) else (if q < 49985172 then (q == 49957003) else (q == 49985172)))))) else (if q < 50950047 then (if q < 50465976 then (if q < 50219246 then (if q < 50200545 then (q == 50049302) else (q == 50200545)) else (if q < 50290475 then (q == 50219246) else (if q < 50398278 then (q == 50290475) else (q == 50398278)))) else (if q < 50654775 then (if q < 50515096 then (q == 50465976) else (q == 50515096)) else (if q < 50655418 then (q == 50654775) else (if q < 50833229 then (q == 50655418) else (q == 50833229))))) else (if q < 51404920 then (if q < 51213511 then (if q < 51061690 then (q == 50950047) else (q == 51061690)) else (if q < 51401411 then (q == 51213511) else (if q < 51402310 then (q == 51401411) else (q == 51402310)))) else (if q < 51667163 then (if q < 51580764 then (q == 51404920) else (if q < 51648462 then (q == 51580764) else (q == 51648462))) else (if q < 51697582 then (q == 51667163) else (if q < 51734552 then (q == 51697582) else (q == 51734552))))))))) else (if q < 58922294 then (if q < 54942392 then (if q < 53596863 then (if q < 52746940 then (if q < 52414698 then (if q < 52186237 then (if q < 51963013 then (q == 51846195) else (q == 51963013)) else (if q < 52395997 then (q == 52186237) else (if q < 52413799 then (q == 52395997) else (q == 52413799)))) else (if q < 52482087 then (if q < 52416701 then (q == 52414698) else (q == 52416701)) else (if q < 52583897 then (q == 52482087) else (if q < 52744330 then (q == 52583897) else (q == 52744330))))) else (if q < 53145499 then (if q < 52868169 then (if q < 52849328 then (q == 52746940) else (q == 52849328)) else (if q < 52917038 then (q == 52868169) else (if q < 53028681 then (q == 52917038) else (q == 53028681)))) else (if q < 53429089 then (if q < 53164236 then (q == 53145499) else (q == 53164236)) else (if q < 53494475 then (q == 53429089) else (if q < 53596285 then (q == 53494475) else (q == 53596285)))))) else (if q < 54272987 then (if q < 53929426 then (if q < 53664573 then (if q < 53634154 then (q == 53596863) else (q == 53634154)) else (if q < 53861716 then (q == 53664573) else (if q < 53926816 then (q == 53861716) else (q == 53926816)))) else (if q < 54031814 then (if q < 53930004 then (q == 53929426) else (q == 53930004)) else (if q < 54176624 then (q == 54031814) else (if q < 54192247 then (q == 54176624) else (q == 54192247))))) else (if q < 54612153 then (if q < 54381689 then (if q < 54380790 then (q == 54272987) else (q == 54380790)) else (if q < 54497608 then (q == 54381689) else (if q < 54609251 then (q == 54497608) else (q == 54609251)))) else (if q < 54763396 then (if q < 54676961 then (q == 54612153) else (q == 54676961)) else (if q < 54779349 then (q == 54763396) else (if q < 54939782 then (q == 54779349) else (q == 54939782))))))) else (if q < 56576242 then (if q < 55791737 then (if q < 55396080 then (if q < 55112490 then (if q < 55044202 then (q == 54942392) else (q == 55044202)) else (if q < 55196023 then (q == 55112490) else (if q < 55374733 then (q == 55196023) else (q == 55374733)))) else (if q < 55563276 then (if q < 55512898 then (q == 55396080) else (q == 55512898)) else (if q < 55624541 then (q == 55563276) else (if q < 55680094 then (q == 55624541) else (q == 55680094))))) else (if q < 56143615 then (if q < 55945525 then (if q < 55828707 then (q == 55791737) else (q == 55828707)) else (if q < 56122268 then (q == 55945525) else (if q < 56124878 then (q == 56122268) else (q == 56124878)))) else (if q < 56260433 then (if q < 56211313 then (q == 56143615) else (q == 56211313)) else (if q < 56378509 then (q == 56260433) else (if q < 56464599 then (q == 56378509) else (q == 56464599)))))) else (if q < 57708350 then (if q < 57146748 then (if q < 56958848 then (if q < 56693060 then (q == 56576242) else (q == 56693060)) else (if q < 57011193 then (q == 56958848) else (if q < 57128011 then (q == 57011193) else (q == 57128011)))) else (if q < 57479889 then (if q < 57476987 then (q == 57146748) else (q == 57476987)) else (if q < 57591532 then (q == 57479889) else (if q < 57647085 then (q == 57591532) else (q == 57647085))))) else (if q < 58227424 then (if q < 57875546 then (if q < 57758728 then (q == 57708350) else (q == 57758728)) else (if q < 57912516 then (q == 57875546) else (if q < 58159136 then (q == 57912516) else (q == 58159136)))) else (if q < 58594665 then (if q < 58489667 then (q == 58227424) else (if q < 58492277 then (q == 58489667) else (q == 58492277))) else (if q < 58659473 then (q == 58594665) else (if q < 58660051 then (q == 58659473) else (q == 58660051)))))))) else (if q < 64963481 then (if q < 61574044 then (if q < 60104780 then (if q < 59607053 then (if q < 59095002 then (if q < 58924904 then (q == 58922294) else (q == 58924904)) else (if q < 59239812 then (q == 59095002) else (if q < 59342200 then (q == 59239812) else (q == 59342200)))) else (if q < 59675341 then (if q < 59672439 then (q == 59607053) else (q == 59672439)) else (if q < 59842537 then (q == 59675341) else (if q < 59937584 then (q == 59842537) else (q == 59937584))))) else (if q < 60684220 then (if q < 60126127 then (if q < 60107390 then (q == 60104780) else (q == 60107390)) else (if q < 60242945 then (q == 60126127) else (if q < 60354588 then (q == 60242945) else (q == 60354588)))) else (if q < 60687729 then (if q < 60685119 then (q == 60684220) else (q == 60685119)) else (if q < 60854925 then (q == 60687729) else (if q < 60941360 then (q == 60854925) else (q == 60941360)))))) else (if q < 63314623 then (if q < 62321579 then (if q < 61866706 then (if q < 61690862 then (q == 61574044) else (q == 61690862)) else (if q < 62132137 then (q == 61866706) else (if q < 62209936 then (q == 62132137) else (q == 62209936)))) else (if q < 62768029 then (if q < 62438397 then (q == 62321579) else (q == 62438397)) else (if q < 62879672 then (q == 62768029) else (if q < 63222324 then (q == 62879672) else (q == 63222324))))) else (if q < 64215946 then (if q < 63780417 then (if q < 63657853 then (q == 63314623) else (q == 63657853)) else (if q < 63950515 then (q == 63780417) else (if q < 64062158 then (q == 63950515) else (q == 64062158)))) else (if q < 64667631 then (if q < 64405388 then (q == 64215946) else (q == 64405388)) else (if q < 64670241 then (q == 64667631) else (if q < 64962903 then (q == 64670241) else (q == 64962903))))))) else (if q < 69125346 then (if q < 66929894 then (if q < 65975869 then (if q < 65398432 then (if q < 65228334 then (q == 64963481) else (q == 65228334)) else (if q < 65417776 then (q == 65398432) else (if q < 65747408 then (q == 65417776) else (q == 65747408)))) else (if q < 66410820 then (if q < 66145967 then (q == 65975869) else (q == 66145967)) else (if q < 66429557 then (q == 66410820) else (if q < 66862184 then (q == 66429557) else (q == 66862184))))) else (if q < 68044670 then (if q < 67195325 then (if q < 67158355 then (q == 66929894) else (q == 67158355)) else (if q < 67877474 then (q == 67195325) else (if q < 67942860 then (q == 67877474) else (q == 67942860)))) else (if q < 68513366 then (if q < 68377811 then (q == 68044670) else (q == 68377811)) else (if q < 68625009 then (q == 68513366) else (if q < 68945993 then (q == 68625009) else (q == 68945993)))))) else (if q < 71925372 then (if q < 70708818 then (if q < 69958381 then (if q < 69525754 then (q == 69125346) else (q == 69525754)) else (if q < 69961283 then (q == 69958381) else (if q < 70128479 then (q == 69961283) else (q == 70128479)))) else (if q < 71140867 then (if q < 70973671 then (q == 70708818) else (q == 70973671)) else (if q < 71492745 then (q == 71140867) else (if q < 71721206 then (q == 71492745) else (q == 71721206))))) else (if q < 74691330 then (if q < 72940662 then (if q < 72607521 then (q == 71925372) else (q == 72607521)) else (if q < 73107858 then (q == 72940662) else (if q < 73688197 then (q == 73107858) else (q == 73688197)))) else (if q < 78228802 then (if q < 75703718 then (q == 74691330) else (if q < 77670709 then (q == 75703718) else (q == 77670709))) else (if q < 79411288 then (q == 78228802) else (if q < 83974139 then (q == 79411288) else (q == 83974139))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk0 : scan (rejectedDemand queries 244996695 17295624 hit4) (upCost.drop 1) 4 84729164 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk1 : scan (rejectedDemand queries 244996695 17295624 hit4) (upCost.drop 1) 3 82671835 2057329 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 244996695 17295624 hit4) (upCost.drop 0) 4 84729164 0 = false := by
  change scan (rejectedDemand queries 244996695 17295624 hit4) (2057329 :: upCost.drop 1) 4 84729164 0 = false
  exact scan_reassemble (rejectedDemand queries 244996695 17295624 hit4) 2057329 (upCost.drop 1) 4 84729164 0
    (by decide) (by decide) up4Chunk0 up4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 16) 2 83974139 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 16) 1 64442186 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 15) 2 83974139 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 83974139 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 83974139 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 15) 1 64741705 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 14) 2 83974139 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 83974139 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 83974139 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 14) 1 65233158 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 13) 2 83974139 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 83974139 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 83974139 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 13) 1 65778494 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 12) 2 83974139 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 83974139 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 83974139 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 12) 1 65972900 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 11) 2 83974139 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 83974139 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 83974139 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 11) 1 67046151 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 10) 2 83974139 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 83974139 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 83974139 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 10) 1 67282087 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 9) 2 83974139 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 83974139 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 83974139 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 9) 1 67776464 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 8) 2 83974139 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 83974139 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 83974139 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 8) 1 68035217 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 7) 2 83974139 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 83974139 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 83974139 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 7) 1 69759718 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 6) 2 83974139 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 83974139 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 83974139 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 6) 1 71804943 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 5) 2 83974139 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 83974139 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 83974139 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 5) 1 72564378 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 4) 2 83974139 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 83974139 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 83974139 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 4) 1 72959464 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 3) 2 83974139 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 83974139 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 83974139 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 3) 1 73781285 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 2) 2 83974139 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 2 83974139 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 2 83974139 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 2) 1 75095923 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 1) 2 83974139 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 2) 2 83974139 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 2) 2 83974139 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 1) 1 75556731 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 83974139 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 1) 2 83974139 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 1) 2 83974139 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244996695 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244996695 102024788 2 4 17295624 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := SparseExchangePoints.answer
