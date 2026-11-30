import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 244013869+103007614 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 25278030 then (if q < 18914075 then (if q < 16540856 then (if q < 15409938 then (if q < 14805799 then (if q < 14556494 then (if q < 14447792 then (if q < 14383107 then (if q < 14361371 then (if q < 14358761 then (q == 14353834) else (q == 14358761)) else (if q < 14372571 then (q == 14361371) else (q == 14372571))) else (if q < 14388503 then (if q < 14385893 then (q == 14383107) else (q == 14385893)) else (if q < 14438660 then (q == 14388503) else (q == 14438660)))) else (if q < 14473014 then (if q < 14451301 then (if q < 14448691 then (q == 14447792) else (q == 14448691)) else (if q < 14470404 then (q == 14451301) else (q == 14470404))) else (if q < 14490891 then (if q < 14489389 then (q == 14473014) else (q == 14489389)) else (if q < 14523623 then (q == 14490891) else (if q < 14550303 then (q == 14523623) else (q == 14550303)))))) else (if q < 14704091 then (if q < 14608569 then (if q < 14587273 then (if q < 14558601 then (q == 14556494) else (q == 14558601)) else (if q < 14601032 then (q == 14587273) else (q == 14601032))) else (if q < 14627145 then (if q < 14624192 then (q == 14608569) else (q == 14624192)) else (if q < 14670244 then (q == 14627145) else (if q < 14694843 then (q == 14670244) else (q == 14694843))))) else (if q < 14743963 then (if q < 14727789 then (if q < 14713544 then (q == 14704091) else (q == 14713544)) else (if q < 14730234 then (q == 14727789) else (q == 14730234))) else (if q < 14787062 then (if q < 14780933 then (q == 14743963) else (q == 14780933)) else (if q < 14797944 then (q == 14787062) else (if q < 14803545 then (q == 14797944) else (q == 14803545))))))) else (if q < 15101369 then (if q < 14939100 then (if q < 14892576 then (if q < 14880834 then (if q < 14821347 then (q == 14805799) else (q == 14821347)) else (if q < 14883444 then (q == 14880834) else (q == 14883444))) else (if q < 14930664 then (if q < 14902181 then (q == 14892576) else (q == 14902181)) else (if q < 14931563 then (q == 14930664) else (if q < 14934173 then (q == 14931563) else (q == 14934173))))) else (if q < 15009394 then (if q < 14969879 then (if q < 14941710 then (q == 14939100) else (q == 14941710)) else (if q < 14991445 then (q == 14969879) else (q == 14991445))) else (if q < 15026405 then (if q < 15018999 then (q == 15009394) else (q == 15018999)) else (if q < 15063375 then (q == 15026405) else (if q < 15070652 then (q == 15063375) else (q == 15070652)))))) else (if q < 15232618 then (if q < 15157050 then (if q < 15136038 then (if q < 15108906 then (q == 15101369) else (q == 15108906)) else (if q < 15137075 then (q == 15136038) else (q == 15137075))) else (if q < 15203953 then (if q < 15187804 then (q == 15157050) else (q == 15187804)) else (if q < 15219906 then (q == 15203953) else (if q < 15223165 then (q == 15219906) else (q == 15223165))))) else (if q < 15306136 then (if q < 15238426 then (if q < 15237848 then (q == 15232618) else (q == 15237848)) else (if q < 15275717 then (q == 15238426) else (q == 15275717))) else (if q < 15371149 then (if q < 15334808 then (q == 15306136) else (q == 15334808)) else (if q < 15371727 then (q == 15371149) else (if q < 15374337 then (q == 15371727) else (q == 15374337)))))))) else (if q < 15914550 then (if q < 15717414 then (if q < 15568379 then (if q < 15461079 then (if q < 15451626 then (if q < 15442378 then (q == 15409938) else (q == 15442378)) else (if q < 15460180 then (q == 15451626) else (q == 15460180))) else (if q < 15503279 then (if q < 15463082 then (q == 15461079) else (q == 15463082)) else (if q < 15528468 then (q == 15503279) else (q == 15528468)))) else (if q < 15571784 then (if q < 15570989 then (if q < 15568882 then (q == 15568379) else (q == 15568882)) else (if q < 15571567 then (q == 15570989) else (q == 15571567))) else (if q < 15636580 then (if q < 15630278 then (q == 15571784) else (q == 15630278)) else (if q < 15673377 then (q == 15636580) else (if q < 15715143 then (q == 15673377) else (q == 15715143)))))) else (if q < 15818187 then (if q < 15769759 then (if q < 15743079 then (if q < 15738980 then (q == 15717414) else (q == 15738980)) else (if q < 15745524 then (q == 15743079) else (q == 15745524))) else (if q < 15793321 then (if q < 15790711 then (q == 15769759) else (q == 15790711)) else (if q < 15806678 then (q == 15793321) else (if q < 15810910 then (q == 15806678) else (q == 15810910))))) else (if q < 15886577 then (if q < 15828025 then (if q < 15820488 then (q == 15818187) else (q == 15820488)) else (if q < 15833810 then (q == 15828025) else (q == 15833810))) else (if q < 15905314 then (if q < 15895709 then (q == 15886577) else (q == 15895709)) else (if q < 15910275 then (q == 15905314) else (if q < 15912720 then (q == 15910275) else (q == 15912720))))))) else (if q < 16250814 then (if q < 16075062 then (if q < 16003833 then (if q < 15951488 then (if q < 15937306 then (q == 15914550) else (q == 15937306)) else (if q < 15963419 then (q == 15951488) else (q == 15963419))) else (if q < 16022353 then (if q < 16004411 then (q == 16003833) else (q == 16004411)) else (if q < 16023252 then (q == 16022353) else (if q < 16056486 then (q == 16023252) else (q == 16056486))))) else (if q < 16191880 then (if q < 16139171 then (if q < 16113150 then (q == 16075062) else (q == 16113150)) else (if q < 16155654 then (q == 16139171) else (q == 16155654))) else (if q < 16235553 then (if q < 16210617 then (q == 16191880) else (q == 16210617)) else (if q < 16238455 then (q == 16235553) else (if q < 16245861 then (q == 16238455) else (q == 16245861)))))) else (if q < 16404959 then (if q < 16378581 then (if q < 16318524 then (if q < 16253716 then (q == 16250814) else (q == 16253716)) else (if q < 16350098 then (q == 16318524) else (q == 16350098))) else (if q < 16384115 then (if q < 16381416 then (q == 16378581) else (q == 16381416)) else (if q < 16386118 then (q == 16384115) else (if q < 16387017 then (q == 16386118) else (q == 16387017))))) else (if q < 16466916 then (if q < 16420912 then (if q < 16405651 then (q == 16404959) else (q == 16405651)) else (if q < 16456380 then (q == 16420912) else (q == 16456380))) else (if q < 16490614 then (if q < 16475470 then (q == 16466916) else (q == 16475470)) else (if q < 16493059 then (q == 16490614) else (if q < 16517294 then (q == 16493059) else (q == 16517294))))))))) else (if q < 17655632 then (if q < 17037643 then (if q < 16754053 then (if q < 16634112 then (if q < 16575560 then (if q < 16556823 then (if q < 16554213 then (q == 16540856) else (q == 16554213)) else (if q < 16568023 then (q == 16556823) else (q == 16568023))) else (if q < 16583955 then (if q < 16581345 then (q == 16575560) else (q == 16581345)) else (if q < 16584172 then (q == 16583955) else (q == 16584172)))) else (if q < 16680535 then (if q < 16643244 then (if q < 16642666 then (q == 16634112) else (q == 16642666)) else (if q < 16671082 then (q == 16643244) else (q == 16671082))) else (if q < 16685765 then (if q < 16684841 then (q == 16680535) else (q == 16684841)) else (if q < 16710954 then (q == 16685765) else (if q < 16751368 then (q == 16710954) else (q == 16751368)))))) else (if q < 16917702 then (if q < 16837803 then (if q < 16819066 then (if q < 16814043 then (q == 16754053) else (q == 16814043)) else (if q < 16837586 then (q == 16819066) else (q == 16837586))) else (if q < 16897629 then (if q < 16840413 then (q == 16837803) else (q == 16840413)) else (if q < 16905156 then (q == 16897629) else (if q < 16908097 then (q == 16905156) else (q == 16908097))))) else (if q < 16985990 then (if q < 16975807 then (if q < 16973197 then (q == 16917702) else (q == 16973197)) else (if q < 16976385 then (q == 16975807) else (q == 16976385))) else (if q < 17014473 then (if q < 16993396 then (q == 16985990) else (q == 16993396)) else (if q < 17016296 then (q == 17014473) else (if q < 17016799 then (q == 17016296) else (q == 17016799))))))) else (if q < 17399405 then (if q < 17238628 then (if q < 17154461 then (if q < 17126116 then (if q < 17078195 then (q == 17037643) else (q == 17078195)) else (if q < 17133653 then (q == 17126116) else (q == 17133653))) else (if q < 17186897 then (if q < 17170944 then (q == 17154461) else (q == 17170944)) else (if q < 17204839 then (q == 17186897) else (if q < 17223005 then (q == 17204839) else (q == 17223005))))) else (if q < 17321657 then (if q < 17250843 then (if q < 17248233 then (q == 17238628) else (q == 17248233)) else (if q < 17266104 then (q == 17250843) else (q == 17266104))) else (if q < 17353231 then (if q < 17338140 then (q == 17321657) else (q == 17338140)) else (if q < 17393804 then (q == 17353231) else (if q < 17398506 then (q == 17393804) else (q == 17398506)))))) else (if q < 17543989 then (if q < 17428070 then (if q < 17418617 then (if q < 17418039 then (q == 17399405) else (q == 17418039)) else (if q < 17427171 then (q == 17418617) else (q == 17427171))) else (if q < 17468768 then (if q < 17433300 then (q == 17428070) else (q == 17433300)) else (if q < 17470270 then (q == 17468768) else (if q < 17493747 then (q == 17470270) else (q == 17493747))))) else (if q < 17587088 then (if q < 17566601 then (if q < 17561067 then (q == 17543989) else (q == 17561067)) else (if q < 17568604 then (q == 17566601) else (q == 17568604))) else (if q < 17587948 then (if q < 17587305 then (q == 17587088) else (q == 17587305)) else (if q < 17603571 then (q == 17587948) else (if q < 17652691 then (q == 17603571) else (q == 17652691)))))))) else (if q < 18285720 then (if q < 17918479 then (if q < 17785178 then (if q < 17723342 then (if q < 17680860 then (if q < 17658534 then (q == 17655632) else (q == 17658534)) else (if q < 17683470 then (q == 17680860) else (q == 17683470))) else (if q < 17766441 then (if q < 17763831 then (q == 17723342) else (q == 17763831)) else (if q < 17773289 then (q == 17766441) else (q == 17773289)))) else (if q < 17829333 then (if q < 17825730 then (if q < 17809777 then (q == 17785178) else (q == 17809777)) else (if q < 17826431 then (q == 17825730) else (q == 17826431))) else (if q < 17853568 then (if q < 17852876 then (q == 17829333) else (q == 17852876)) else (if q < 17901996 then (q == 17853568) else (if q < 17904297 then (q == 17901996) else (q == 17904297)))))) else (if q < 18090583 then (if q < 17998378 then (if q < 17988773 then (if q < 17986163 then (q == 17918479) else (q == 17986163)) else (if q < 17996529 then (q == 17988773) else (q == 17996529))) else (if q < 18023477 then (if q < 18020072 then (q == 17998378) else (q == 18020072)) else (if q < 18026861 then (q == 18023477) else (if q < 18087642 then (q == 18026861) else (q == 18087642))))) else (if q < 18158871 then (if q < 18106162 then (if q < 18100766 then (q == 18090583) else (q == 18100766)) else (if q < 18146041 then (q == 18106162) else (q == 18146041))) else (if q < 18199285 then (if q < 18196959 then (q == 18158871) else (q == 18196959)) else (if q < 18217805 then (q == 18199285) else (if q < 18242404 then (q == 18217805) else (q == 18242404))))))) else (if q < 18601103 then (if q < 18433907 then (if q < 18334840 then (if q < 18316139 then (if q < 18308602 then (q == 18285720) else (q == 18308602)) else (if q < 18334623 then (q == 18316139) else (q == 18334623))) else (if q < 18365619 then (if q < 18351106 then (q == 18334840) else (q == 18351106)) else (if q < 18421114 then (q == 18365619) else (if q < 18431005 then (q == 18421114) else (q == 18431005))))) else (if q < 18559279 then (if q < 18462390 then (if q < 18442461 then (q == 18433907) else (q == 18442461)) else (if q < 18506135 then (q == 18462390) else (q == 18506135))) else (if q < 18580992 then (if q < 18576868 then (q == 18559279) else (q == 18576868)) else (if q < 18581570 then (q == 18580992) else (if q < 18600411 then (q == 18581570) else (q == 18600411)))))) else (if q < 18786057 then (if q < 18667981 then (if q < 18651832 then (if q < 18609657 then (q == 18601103) else (q == 18609657)) else (if q < 18652756 then (q == 18651832) else (q == 18652756))) else (if q < 18696150 then (if q < 18670922 then (q == 18667981) else (q == 18670922)) else (if q < 18726475 then (q == 18696150) else (if q < 18769574 then (q == 18726475) else (q == 18769574))))) else (if q < 18841721 then (if q < 18835177 then (if q < 18788311 then (q == 18786057) else (q == 18788311)) else (if q < 18838118 then (q == 18835177) else (q == 18838118))) else (if q < 18865956 then (if q < 18863346 then (q == 18841721) else (q == 18863346)) else (if q < 18875088 then (q == 18865956) else (if q < 18884693 then (q == 18875088) else (q == 18884693)))))))))) else (if q < 21884508 then (if q < 20369529 then (if q < 19517109 then (if q < 19209925 then (if q < 19035865 then (if q < 18991906 then (if q < 18921612 then (if q < 18916685 then (q == 18914075) else (q == 18916685)) else (if q < 18924222 then (q == 18921612) else (q == 18924222))) else (if q < 19008917 then (if q < 19001511 then (q == 18991906) else (q == 19001511)) else (if q < 19033255 then (q == 19008917) else (q == 19033255)))) else (if q < 19121452 then (if q < 19113154 then (if q < 19100608 then (q == 19035865) else (q == 19100608)) else (if q < 19118550 then (q == 19113154) else (q == 19118550))) else (if q < 19171259 then (if q < 19168649 then (q == 19121452) else (q == 19168649)) else (if q < 19189996 then (q == 19171259) else (if q < 19209347 then (q == 19189996) else (q == 19209347)))))) else (if q < 19366396 then (if q < 19306814 then (if q < 19257694 then (if q < 19233095 then (q == 19209925) else (q == 19233095)) else (if q < 19288648 then (q == 19257694) else (q == 19288648))) else (if q < 19349913 then (if q < 19328527 then (q == 19306814) else (q == 19328527)) else (if q < 19360795 then (q == 19349913) else (if q < 19365497 then (q == 19360795) else (q == 19365497))))) else (if q < 19443685 then (if q < 19424890 then (if q < 19400291 then (q == 19366396) else (q == 19400291)) else (if q < 19442786 then (q == 19424890) else (q == 19442786))) else (if q < 19474778 then (if q < 19446295 then (q == 19443685) else (q == 19446295)) else (if q < 19482315 then (q == 19474778) else (if q < 19510980 then (q == 19482315) else (q == 19510980))))))) else (if q < 19934000 then (if q < 19664220 then (if q < 19589256 then (if q < 19554079 then (if q < 19533592 then (q == 19517109) else (q == 19533592)) else (if q < 19554296 then (q == 19554079) else (q == 19554296))) else (if q < 19613491 then (if q < 19593958 then (q == 19589256) else (q == 19593958)) else (if q < 19622623 then (q == 19613491) else (if q < 19644876 then (q == 19622623) else (q == 19644876))))) else (if q < 19764056 then (if q < 19699926 then (if q < 19671757 then (q == 19664220) else (q == 19671757)) else (if q < 19739441 then (q == 19699926) else (q == 19739441))) else (if q < 19793422 then (if q < 19782757 then (q == 19764056) else (q == 19782757)) else (if q < 19800699 then (q == 19793422) else (if q < 19868987 then (q == 19800699) else (q == 19868987)))))) else (if q < 20193129 then (if q < 20112389 then (if q < 20005229 then (if q < 19993852 then (q == 19934000) else (q == 19993852)) else (if q < 20057574 then (q == 20005229) else (q == 20057574))) else (if q < 20131230 then (if q < 20113032 then (q == 20112389) else (q == 20113032)) else (if q < 20133840 then (q == 20131230) else (if q < 20174392 then (q == 20133840) else (q == 20174392))))) else (if q < 20283094 then (if q < 20229850 then (if q < 20222313 then (q == 20193129) else (q == 20222313)) else (if q < 20236228 then (q == 20229850) else (q == 20236228))) else (if q < 20301614 then (if q < 20301036 then (q == 20283094) else (q == 20301036)) else (if q < 20301831 then (q == 20301614) else (if q < 20332610 then (q == 20301831) else (q == 20332610)))))))) else (if q < 21117064 then (if q < 20736565 then (if q < 20563857 then (if q < 20475571 then (if q < 20449428 then (if q < 20392411 then (q == 20369529) else (q == 20392411)) else (if q < 20473126 then (q == 20449428) else (q == 20473126))) else (if q < 20526270 then (if q < 20523368 then (q == 20475571) else (q == 20523368)) else (if q < 20547983 then (q == 20526270) else (q == 20547983)))) else (if q < 20637913 then (if q < 20566684 then (if q < 20566467 then (q == 20563857) else (q == 20566467)) else (if q < 20625272 then (q == 20566684) else (q == 20625272))) else (if q < 20664801 then (if q < 20657264 then (q == 20637913) else (q == 20657264)) else (if q < 20676001 then (q == 20664801) else (if q < 20693466 then (q == 20676001) else (q == 20693466)))))) else (if q < 20921927 then (if q < 20808712 then (if q < 20776444 then (if q < 20754731 then (q == 20736565) else (q == 20754731)) else (if q < 20805109 then (q == 20776444) else (q == 20805109))) else (if q < 20862534 then (if q < 20859924 then (q == 20808712) else (q == 20859924)) else (if q < 20881375 then (q == 20862534) else (if q < 20890703 then (q == 20881375) else (q == 20890703))))) else (if q < 20983763 then (if q < 20968502 then (if q < 20958897 then (q == 20921927) else (q == 20958897)) else (if q < 20975908 then (q == 20968502) else (q == 20975908))) else (if q < 21080145 then (if q < 21031219 then (q == 20983763) else (q == 21031219)) else (if q < 21108628 then (q == 21080145) else (if q < 21116165 then (q == 21108628) else (q == 21116165))))))) else (if q < 21460480 then (if q < 21295518 then (if q < 21196963 then (if q < 21124777 then (if q < 21119674 then (q == 21117064) else (q == 21119674)) else (if q < 21176338 then (q == 21124777) else (q == 21176338))) else (if q < 21248616 then (if q < 21205517 then (q == 21196963) else (q == 21205517)) else (if q < 21273805 then (q == 21248616) else (if q < 21294875 then (q == 21273805) else (q == 21294875))))) else (if q < 21381917 then (if q < 21314219 then (if q < 21314002 then (q == 21295518) else (q == 21314002)) else (if q < 21316904 then (q == 21314219) else (q == 21316904))) else (if q < 21412336 then (if q < 21404799 then (q == 21381917) else (q == 21404799)) else (if q < 21441769 then (q == 21412336) else (if q < 21449306 then (q == 21441769) else (q == 21449306)))))) else (if q < 21641046 then (if q < 21538658 then (if q < 21526595 then (if q < 21484100 then (q == 21460480) else (q == 21484100)) else (if q < 21536048 then (q == 21526595) else (q == 21536048))) else (if q < 21560949 then (if q < 21556247 then (q == 21538658) else (q == 21556247)) else (if q < 21579147 then (q == 21560949) else (if q < 21638238 then (q == 21579147) else (q == 21638238))))) else (if q < 21746343 then (if q < 21705854 then (if q < 21677767 then (q == 21641046) else (q == 21677767)) else (if q < 21706432 then (q == 21705854) else (q == 21706432))) else (if q < 21749748 then (if q < 21748953 then (q == 21746343) else (q == 21748953)) else (if q < 21767690 then (q == 21749748) else (if q < 21872312 then (q == 21767690) else (q == 21872312))))))))) else (if q < 23400969 then (if q < 22631792 then (if q < 22286193 then (if q < 22073189 then (if q < 21980890 then (if q < 21968675 then (if q < 21900991 then (q == 21884508) else (q == 21900991)) else (if q < 21971285 then (q == 21968675) else (q == 21971285))) else (if q < 22042410 then (if q < 21996151 then (q == 21980890) else (q == 21996151)) else (if q < 22045020 then (q == 22042410) else (q == 22045020)))) else (if q < 22131455 then (if q < 22128553 then (if q < 22123918 then (q == 22073189) else (q == 22123918)) else (if q < 22129452 then (q == 22128553) else (q == 22129452))) else (if q < 22189304 then (if q < 22141383 then (q == 22131455) else (q == 22141383)) else (if q < 22196841 then (q == 22189304) else (if q < 22213705 then (q == 22196841) else (q == 22213705)))))) else (if q < 22416419 then (if q < 22307841 then (if q < 22298651 then (if q < 22291114 then (q == 22286193) else (q == 22291114)) else (if q < 22307263 then (q == 22298651) else (q == 22307263))) else (if q < 22326682 then (if q < 22325783 then (q == 22307841) else (q == 22325783)) else (if q < 22329292 then (q == 22326682) else (if q < 22388581 then (q == 22329292) else (q == 22388581))))) else (if q < 22538983 then (if q < 22461694 then (if q < 22459084 then (q == 22416419) else (q == 22459084)) else (if q < 22496488 then (q == 22461694) else (q == 22496488))) else (if q < 22564082 then (if q < 22559380 then (q == 22538983) else (q == 22559380)) else (if q < 22582923 then (q == 22564082) else (if q < 22624255 then (q == 22582923) else (q == 22624255))))))) else (if q < 23143843 then (if q < 22820724 then (if q < 22718820 then (if q < 22653434 then (if q < 22650493 then (q == 22631792) else (q == 22650493)) else (if q < 22709081 then (q == 22653434) else (q == 22709081))) else (if q < 22743435 then (if q < 22721722 then (q == 22718820) else (q == 22721722)) else (if q < 22759810 then (q == 22743435) else (if q < 22762136 then (q == 22759810) else (q == 22762136))))) else (if q < 22888918 then (if q < 22871453 then (if q < 22860253 then (q == 22820724) else (q == 22860253)) else (if q < 22878990 then (q == 22871453) else (q == 22878990))) else (if q < 22983965 then (if q < 22974512 then (q == 22888918) else (q == 22974512)) else (if q < 23054798 then (q == 22983965) else (if q < 23091768 then (q == 23054798) else (q == 23091768)))))) else (if q < 23289326 then (if q < 23172508 then (if q < 23153771 then (if q < 23151161 then (q == 23143843) else (q == 23151161)) else (if q < 23163954 then (q == 23153771) else (q == 23163954))) else (if q < 23208586 then (if q < 23192437 then (q == 23172508) else (q == 23192437)) else (if q < 23209229 then (q == 23208586) else (if q < 23215607 then (q == 23209229) else (q == 23215607))))) else (if q < 23332425 then (if q < 23311617 then (if q < 23311039 then (q == 23289326) else (q == 23311039)) else (if q < 23320229 then (q == 23311617) else (q == 23320229))) else (if q < 23371790 then (if q < 23348908 then (q == 23332425) else (q == 23348908)) else (if q < 23379327 then (q == 23371790) else (if q < 23398028 then (q == 23379327) else (q == 23398028)))))))) else (if q < 24324005 then (if q < 23839303 then (if q < 23644758 then (if q < 23508269 then (if q < 23428807 then (if q < 23426197 then (q == 23400969) else (q == 23426197)) else (if q < 23490327 then (q == 23428807) else (q == 23490327))) else (if q < 23576470 then (if q < 23571768 then (q == 23508269) else (q == 23571768)) else (if q < 23641570 then (q == 23576470) else (if q < 23644180 then (q == 23641570) else (q == 23644180))))) else (if q < 23731500 then (if q < 23722047 then (if q < 23721469 then (q == 23644758) else (q == 23721469)) else (if q < 23730601 then (q == 23722047) else (q == 23730601))) else (if q < 23746568 then (if q < 23734110 then (q == 23731500) else (q == 23734110)) else (if q < 23772198 then (q == 23746568) else (if q < 23773700 then (q == 23772198) else (q == 23773700)))))) else (if q < 24079960 then (if q < 23907001 then (if q < 23891378 then (if q < 23851499 then (q == 23839303) else (q == 23851499)) else (if q < 23901306 then (q == 23891378) else (q == 23901306))) else (if q < 23963142 then (if q < 23956121 then (q == 23907001) else (q == 23956121)) else (if q < 23986900 then (q == 23963142) else (if q < 23987741 then (q == 23986900) else (q == 23987741))))) else (if q < 24176342 then (if q < 24096443 then (if q < 24095544 then (q == 24079960) else (q == 24095544)) else (if q < 24156998 then (q == 24096443) else (q == 24156998))) else (if q < 24207727 then (if q < 24204825 then (q == 24176342) else (q == 24204825)) else (if q < 24212362 then (q == 24207727) else (if q < 24274254 then (q == 24212362) else (q == 24274254))))))) else (if q < 24845046 then (if q < 24521235 then (if q < 24391715 then (if q < 24374923 then (if q < 24326907 then (q == 24324005) else (q == 24326907)) else (if q < 24391072 then (q == 24374923) else (q == 24391072))) else (if q < 24494103 then (if q < 24409592 then (q == 24391715) else (q == 24409592)) else (if q < 24502715 then (q == 24494103) else (if q < 24505974 then (q == 24502715) else (q == 24505974))))) else (if q < 24734435 then (if q < 24654536 then (if q < 24620425 then (q == 24521235) else (q == 24620425)) else (if q < 24657146 then (q == 24654536) else (q == 24657146))) else (if q < 24758956 then (if q < 24737243 then (q == 24734435) else (q == 24737243)) else (if q < 24827244 then (q == 24758956) else (if q < 24842436 then (q == 24827244) else (q == 24842436)))))) else (if q < 25110834 then (if q < 24913087 then (if q < 24863887 then (if q < 24845945 then (q == 24845046) else (q == 24845945)) else (if q < 24904533 then (q == 24863887) else (q == 24904533))) else (if q < 24956186 then (if q < 24955262 then (q == 24913087) else (q == 24955262)) else (if q < 25021789 then (q == 24956186) else (if q < 25089487 then (q == 25021789) else (q == 25089487))))) else (if q < 25178518 then (if q < 25169386 then (if q < 25138607 then (q == 25110834) else (q == 25138607)) else (if q < 25175577 then (q == 25169386) else (q == 25175577))) else (if q < 25220115 then (if q < 25188123 then (q == 25178518) else (q == 25188123)) else (if q < 25227652 then (q == 25220115) else (if q < 25256317 then (q == 25227652) else (q == 25256317))))))))))) else (if q < 34127855 then (if q < 28937774 then (if q < 27039995 then (if q < 26046951 then (if q < 25688460 then (if q < 25421980 then (if q < 25367960 then (if q < 25299416 then (if q < 25287220 then (q == 25278030) else (q == 25287220)) else (if q < 25339295 then (q == 25299416) else (q == 25339295))) else (if q < 25394848 then (if q < 25387311 then (q == 25367960) else (q == 25387311)) else (if q < 25404038 then (q == 25394848) else (q == 25404038)))) else (if q < 25543461 then (if q < 25506491 then (if q < 25484778 then (q == 25421980) else (q == 25484778)) else (if q < 25538759 then (q == 25506491) else (q == 25538759))) else (if q < 25592581 then (if q < 25592078 then (q == 25543461) else (q == 25592078)) else (if q < 25620750 then (q == 25592581) else (if q < 25660279 then (q == 25620750) else (q == 25660279)))))) else (if q < 25858369 then (if q < 25837022 then (if q < 25739189 then (if q < 25703721 then (q == 25688460) else (q == 25703721)) else (if q < 25814410 then (q == 25739189) else (q == 25814410))) else (if q < 25854824 then (if q < 25839632 then (q == 25837022) else (q == 25839632)) else (if q < 25857509 then (q == 25854824) else (if q < 25857726 then (q == 25857509) else (q == 25857726))))) else (if q < 25953891 then (if q < 25923112 then (if q < 25916921 then (q == 25858369) else (q == 25916921)) else (if q < 25926053 then (q == 25923112) else (q == 25926053))) else (if q < 25975187 then (if q < 25967650 then (q == 25953891) else (q == 25967650)) else (if q < 26024922 then (q == 25975187) else (if q < 26027532 then (q == 26024922) else (q == 26027532))))))) else (if q < 26607871 then (if q < 26311804 then (if q < 26187965 then (if q < 26171816 then (if q < 26096852 then (q == 26046951) else (q == 26096852)) else (if q < 26179353 then (q == 26171816) else (q == 26179353))) else (if q < 26290353 then (if q < 26268705 then (q == 26187965) else (q == 26268705)) else (if q < 26290996 then (q == 26290353) else (if q < 26309194 then (q == 26290996) else (q == 26309194))))) else (if q < 26469706 then (if q < 26361004 then (if q < 26358063 then (q == 26311804) else (q == 26358063)) else (if q < 26407814 then (q == 26361004) else (q == 26407814))) else (if q < 26604466 then (if q < 26586524 then (q == 26469706) else (q == 26586524)) else (if q < 26605044 then (q == 26604466) else (if q < 26605261 then (q == 26605044) else (q == 26605261)))))) else (if q < 26842765 then (if q < 26725947 then (if q < 26701426 then (if q < 26636040 then (q == 26607871) else (q == 26636040)) else (if q < 26704234 then (q == 26701426) else (q == 26704234))) else (if q < 26776556 then (if q < 26775067 then (q == 26725947) else (q == 26775067)) else (if q < 26803236 then (q == 26776556) else (if q < 26826798 then (q == 26803236) else (q == 26826798))))) else (if q < 26870114 then (if q < 26861502 then (if q < 26853965 then (q == 26842765) else (q == 26853965)) else (if q < 26869897 then (q == 26861502) else (q == 26869897))) else (if q < 26996896 then (if q < 26935500 then (q == 26870114) else (q == 26935500)) else (if q < 27037310 then (q == 26996896) else (if q < 27037888 then (q == 27037310) else (q == 27037888)))))))) else (if q < 27934641 then (if q < 27371029 then (if q < 27194643 then (if q < 27108539 then (if q < 27059339 then (if q < 27040498 then (q == 27039995) else (q == 27040498)) else (if q < 27105598 then (q == 27059339) else (q == 27105598))) else (if q < 27187106 then (if q < 27136377 then (q == 27108539) else (q == 27136377)) else (if q < 27191741 then (q == 27187106) else (q == 27191741)))) else (if q < 27302741 then (if q < 27271932 then (if q < 27262327 then (q == 27194643) else (q == 27262327)) else (if q < 27279338 then (q == 27271932) else (q == 27279338))) else (if q < 27354302 then (if q < 27306286 then (q == 27302741) else (q == 27306286)) else (if q < 27361839 then (q == 27354302) else (if q < 27370451 then (q == 27361839) else (q == 27370451)))))) else (if q < 27617649 then (if q < 27451769 then (if q < 27388971 then (if q < 27383575 then (q == 27371029) else (q == 27383575)) else (if q < 27423104 then (q == 27388971) else (q == 27423104))) else (if q < 27473482 then (if q < 27472839 then (q == 27451769) else (q == 27472839)) else (if q < 27590300 then (q == 27473482) else (if q < 27617432 then (q == 27590300) else (q == 27617432))))) else (if q < 27716622 then (if q < 27704559 then (if q < 27627270 then (q == 27617649) else (q == 27627270)) else (if q < 27714012 then (q == 27704559) else (q == 27714012))) else (if q < 27821815 then (if q < 27787530 then (q == 27716622) else (q == 27787530)) else (if q < 27873890 then (q == 27821815) else (if q < 27883912 then (q == 27873890) else (q == 27883912))))))) else (if q < 28374805 then (if q < 28117986 then (if q < 28009862 then (if q < 27942178 then (if q < 27938633 then (q == 27934641) else (q == 27938633)) else (if q < 28009284 then (q == 27942178) else (q == 28009284))) else (if q < 28052383 then (if q < 28050276 then (q == 28009862) else (q == 28050276)) else (if q < 28053178 then (q == 28052383) else (if q < 28071120 then (q == 28053178) else (q == 28071120))))) else (if q < 28222984 then (if q < 28207031 then (if q < 28204421 then (q == 28117986) else (q == 28204421)) else (if q < 28220374 then (q == 28207031) else (q == 28220374))) else (if q < 28284320 then (if q < 28274715 then (q == 28222984) else (q == 28274715)) else (if q < 28309419 then (q == 28284320) else (if q < 28374227 then (q == 28309419) else (q == 28374227)))))) else (if q < 28639658 then (if q < 28485227 then (if q < 28444813 then (if q < 28383417 then (q == 28374805) else (q == 28383417)) else (if q < 28464157 then (q == 28444813) else (q == 28464157))) else (if q < 28553515 then (if q < 28503747 then (q == 28485227) else (q == 28503747)) else (if q < 28571457 then (q == 28553515) else (if q < 28637048 then (q == 28571457) else (q == 28637048))))) else (if q < 28799918 then (if q < 28719849 then (if q < 28716947 then (q == 28639658) else (q == 28716947)) else (if q < 28793789 then (q == 28719849) else (q == 28793789))) else (if q < 28836888 then (if q < 28809756 then (q == 28799918) else (q == 28809756)) else (if q < 28837105 then (q == 28836888) else (if q < 28887045 then (q == 28837105) else (q == 28887045))))))))) else (if q < 31353541 then (if q < 29976275 then (if q < 29475938 then (if q < 29192348 then (if q < 29022250 then (if q < 28954566 then (if q < 28953923 then (q == 28937774) else (q == 28953923)) else (if q < 29004301 then (q == 28954566) else (q == 29004301))) else (if q < 29065566 then (if q < 29056954 then (q == 29022250) else (q == 29056954)) else (if q < 29121119 then (q == 29065566) else (q == 29121119)))) else (if q < 29386550 then (if q < 29269732 then (if q < 29232762 then (q == 29192348) else (q == 29232762)) else (if q < 29321807 then (q == 29269732) else (q == 29321807))) else (if q < 29390095 then (if q < 29387193 then (q == 29386550) else (q == 29387193)) else (if q < 29457201 then (q == 29390095) else (if q < 29467384 then (q == 29457201) else (q == 29467384)))))) else (if q < 29732237 then (if q < 29584423 then (if q < 29557291 then (if q < 29519037 then (q == 29475938) else (q == 29519037)) else (if q < 29565903 then (q == 29557291) else (q == 29565903))) else (if q < 29652338 then (if q < 29584640 then (q == 29584423) else (q == 29584640)) else (if q < 29686233 then (q == 29652338) else (if q < 29701458 then (q == 29686233) else (q == 29701458))))) else (if q < 29899433 then (if q < 29822144 then (if q < 29819534 then (q == 29732237) else (q == 29819534)) else (if q < 29840881 then (q == 29822144) else (q == 29840881))) else (if q < 29908565 then (if q < 29905624 then (q == 29899433) else (q == 29905624)) else (if q < 29950162 then (q == 29908565) else (if q < 29957699 then (q == 29950162) else (q == 29957699))))))) else (if q < 30587773 then (if q < 30266572 then (if q < 30134085 then (if q < 30019374 then (if q < 30017267 then (q == 29976275) else (q == 30017267)) else (if q < 30069342 then (q == 30019374) else (q == 30069342))) else (if q < 30204736 then (if q < 30154929 then (q == 30134085) else (q == 30154929)) else (if q < 30241706 then (q == 30204736) else (if q < 30251311 then (q == 30241706) else (q == 30251311))))) else (if q < 30452218 then (if q < 30399873 then (if q < 30398974 then (q == 30266572) else (q == 30398974)) else (if q < 30402483 then (q == 30399873) else (q == 30402483))) else (if q < 30569036 then (if q < 30479772 then (q == 30452218) else (q == 30479772)) else (if q < 30569679 then (q == 30569036) else (if q < 30587556 then (q == 30569679) else (q == 30587556)))))) else (if q < 31088110 then (if q < 30918012 then (if q < 30683938 then (if q < 30590383 then (q == 30587773) else (q == 30590383)) else (if q < 30766909 then (q == 30683938) else (q == 30766909))) else (if q < 30923855 then (if q < 30920914 then (q == 30918012) else (q == 30920914)) else (if q < 30989241 then (q == 30923855) else (if q < 31032557 then (q == 30989241) else (q == 31032557))))) else (if q < 31167317 then (if q < 31148476 then (if q < 31091051 then (q == 31088110) else (q == 31091051)) else (if q < 31149375 then (q == 31148476) else (q == 31149375))) else (if q < 31288798 then (if q < 31199753 then (q == 31167317) else (q == 31199753)) else (if q < 31316571 then (q == 31288798) else (if q < 31337918 then (q == 31316571) else (q == 31337918)))))))) else (if q < 32615234 then (if q < 31924690 then (if q < 31668449 then (if q < 31559747 then (if q < 31405616 then (if q < 31366087 then (q == 31353541) else (q == 31366087)) else (if q < 31424192 then (q == 31405616) else (q == 31424192))) else (if q < 31599944 then (if q < 31581460 then (q == 31559747) else (q == 31581460)) else (if q < 31600161 then (q == 31599944) else (if q < 31602846 then (q == 31600161) else (q == 31602846))))) else (if q < 31842189 then (if q < 31699228 then (if q < 31671390 then (q == 31668449) else (q == 31671390)) else (if q < 31770042 then (q == 31699228) else (q == 31770042))) else (if q < 31866424 then (if q < 31846891 then (q == 31842189) else (q == 31846891)) else (if q < 31896011 then (q == 31866424) else (if q < 31917153 then (q == 31896011) else (q == 31917153)))))) else (if q < 32330962 then (if q < 32036333 then (if q < 31992374 then (if q < 31933302 then (q == 31924690) else (q == 31933302)) else (if q < 32035690 then (q == 31992374) else (q == 32035690))) else (if q < 32101076 then (if q < 32100498 then (q == 32036333) else (q == 32100498)) else (if q < 32153151 then (q == 32101076) else (if q < 32171727 then (q == 32153151) else (q == 32171727))))) else (if q < 32475246 then (if q < 32365929 then (if q < 32350381 then (q == 32330962) else (q == 32350381)) else (if q < 32446763 then (q == 32365929) else (q == 32446763))) else (if q < 32536027 then (if q < 32482783 then (q == 32475246) else (q == 32482783)) else (if q < 32572135 then (q == 32536027) else (if q < 32594426 then (q == 32572135) else (q == 32594426))))))) else (if q < 33362769 then (if q < 33048078 then (if q < 32785835 then (if q < 32782430 then (if q < 32680837 then (q == 32615234) else (q == 32680837)) else (if q < 32783225 then (q == 32782430) else (q == 32783225))) else (if q < 33004762 then (if q < 32937078 then (q == 32785835) else (q == 32937078)) else (if q < 33007664 then (q == 33004762) else (if q < 33029377 then (q == 33007664) else (q == 33029377))))) else (if q < 33116366 then (if q < 33113464 then (if q < 33078497 then (q == 33048078) else (q == 33078497)) else (if q < 33115467 then (q == 33113464) else (q == 33115467))) else (if q < 33174860 then (if q < 33134308 then (q == 33116366) else (q == 33134308)) else (if q < 33283562 then (q == 33174860) else (if q < 33343928 then (q == 33283562) else (q == 33343928)))))) else (if q < 33683970 then (if q < 33548415 then (if q < 33449896 then (if q < 33372607 then (q == 33362769) else (q == 33372607)) else (if q < 33495171 then (q == 33449896) else (q == 33495171))) else (if q < 33567152 then (if q < 33566935 then (q == 33548415) else (q == 33566935)) else (if q < 33657732 then (q == 33567152) else (if q < 33665269 then (q == 33657732) else (q == 33665269))))) else (if q < 33863002 then (if q < 33776912 then (if q < 33755199 then (q == 33683970) else (q == 33755199)) else (if q < 33795613 then (q == 33776912) else (q == 33795613))) else (if q < 34020052 then (if q < 33930700 then (q == 33863002) else (q == 33930700)) else (if q < 34120142 then (q == 34020052) else (if q < 34125245 then (q == 34120142) else (q == 34125245)))))))))) else (if q < 41954391 then (if q < 37657614 then (if q < 35878523 then (if q < 34943088 then (if q < 34462284 then (if q < 34295950 then (if q < 34187248 then (if q < 34128754 then (q == 34127855) else (q == 34128754)) else (if q < 34249084 then (q == 34187248) else (q == 34249084))) else (if q < 34382385 then (if q < 34297953 then (q == 34295950) else (q == 34297953)) else (if q < 34384995 then (q == 34382385) else (q == 34384995)))) else (if q < 34677657 then (if q < 34539126 then (if q < 34526414 then (q == 34462284) else (q == 34526414)) else (if q < 34582225 then (q == 34539126) else (q == 34582225))) else (if q < 34749421 then (if q < 34678235 then (q == 34677657) else (q == 34678235)) else (if q < 34767587 then (q == 34749421) else (if q < 34875390 then (q == 34767587) else (q == 34875390)))))) else (if q < 35310919 then (if q < 35113186 then (if q < 35015069 then (if q < 34971753 then (q == 34943088) else (q == 34971753)) else (if q < 35045488 then (q == 35015069) else (q == 35045488))) else (if q < 35132530 then (if q < 35131887 then (q == 35113186) else (q == 35131887)) else (if q < 35307731 then (q == 35132530) else (if q < 35310341 then (q == 35307731) else (q == 35310341))))) else (if q < 35650961 then (if q < 35462162 then (if q < 35329760 then (q == 35310919) else (q == 35329760)) else (if q < 35573162 then (q == 35462162) else (q == 35573162))) else (if q < 35690623 then (if q < 35653902 then (q == 35650961) else (q == 35653902)) else (if q < 35762604 then (q == 35690623) else (if q < 35860721 then (q == 35762604) else (q == 35860721))))))) else (if q < 36755648 then (if q < 36320697 then (if q < 36125574 then (if q < 35987043 then (if q < 35879422 then (q == 35878523) else (q == 35879422)) else (if q < 36057876 then (q == 35987043) else (q == 36057876))) else (if q < 36154239 then (if q < 36144311 then (q == 36125574) else (q == 36144311)) else (if q < 36209054 then (q == 36154239) else (if q < 36211664 then (q == 36209054) else (q == 36211664))))) else (if q < 36493405 then (if q < 36332893 then (if q < 36323307 then (q == 36320697) else (q == 36323307)) else (if q < 36429275 then (q == 36332893) else (q == 36429275))) else (if q < 36644648 then (if q < 36576938 then (q == 36493405) else (q == 36576938)) else (if q < 36663349 then (q == 36644648) else (if q < 36734578 then (q == 36663349) else (q == 36734578)))))) else (if q < 37326440 then (if q < 36959199 then (if q < 36893813 then (if q < 36873109 then (q == 36755648) else (q == 36873109)) else (if q < 36910079 then (q == 36893813) else (q == 36910079))) else (if q < 37061009 then (if q < 36987368 then (q == 36959199) else (q == 36987368)) else (if q < 37098878 then (q == 37061009) else (if q < 37221442 then (q == 37098878) else (q == 37221442))))) else (if q < 37503183 then (if q < 37391540 then (if q < 37345281 then (q == 37326440) else (q == 37345281)) else (if q < 37394150 then (q == 37391540) else (q == 37394150))) else (if q < 37592228 then (if q < 37505793 then (q == 37503183) else (q == 37505793)) else (if q < 37641348 then (q == 37592228) else (if q < 37656971 then (q == 37641348) else (q == 37656971)))))))) else (if q < 39608339 then (if q < 38660747 then (if q < 38141685 then (if q < 37846413 then (if q < 37759424 then (if q < 37737711 then (q == 37657614) else (q == 37737711)) else (if q < 37845514 then (q == 37759424) else (q == 37845514))) else (if q < 38092565 then (if q < 38073975 then (q == 37846413) else (q == 38073975)) else (if q < 38111266 then (q == 38092565) else (q == 38111266)))) else (if q < 38339763 then (if q < 38220583 then (if q < 38169854 then (q == 38141685) else (q == 38169854)) else (if q < 38228120 then (q == 38220583) else (q == 38228120))) else (if q < 38404506 then (if q < 38403928 then (q == 38339763) else (q == 38403928)) else (if q < 38407116 then (q == 38404506) else (if q < 38508926 then (q == 38407116) else (q == 38508926)))))) else (if q < 39089265 then (if q < 38840100 then (if q < 38750099 then (if q < 38669359 then (q == 38660747) else (q == 38669359)) else (if q < 38839457 then (q == 38750099) else (q == 38839457))) else (if q < 38858801 then (if q < 38857902 then (q == 38840100) else (q == 38857902)) else (if q < 38860804 then (q == 38858801) else (if q < 39028000 then (q == 38860804) else (q == 39028000))))) else (if q < 39293431 then (if q < 39240508 then (if q < 39188433 then (q == 39089265) else (q == 39188433)) else (if q < 39256461 then (q == 39240508) else (q == 39256461))) else (if q < 39416894 then (if q < 39312272 then (q == 39293431) else (q == 39312272)) else (if q < 39586992 then (q == 39416894) else (if q < 39589602 then (q == 39586992) else (q == 39589602))))))) else (if q < 40688425 then (if q < 40040966 then (if q < 39851845 then (if q < 39676037 then (if q < 39673135 then (q == 39608339) else (q == 39673135)) else (if q < 39843233 then (q == 39676037) else (q == 39843233))) else (if q < 39870582 then (if q < 39870365 then (q == 39851845) else (q == 39870365)) else (if q < 39873192 then (q == 39870582) else (if q < 40040388 then (q == 39873192) else (q == 40040388))))) else (if q < 40423572 then (if q < 40305819 then (if q < 40303209 then (q == 40040966) else (q == 40303209)) else (if q < 40370919 then (q == 40305819) else (q == 40370919))) else (if q < 40599380 then (if q < 40475917 then (q == 40423572) else (q == 40475917)) else (if q < 40620727 then (q == 40599380) else (if q < 40636350 then (q == 40620727) else (q == 40636350)))))) else (if q < 41275183 then (if q < 41052851 then (if q < 40855621 then (if q < 40717090 then (q == 40688425) else (q == 40717090)) else (if q < 40941711 then (q == 40855621) else (q == 40941711))) else (if q < 41056256 then (if q < 41053354 then (q == 41052851) else (q == 41053354)) else (if q < 41207499 then (q == 41056256) else (if q < 41223452 then (q == 41207499) else (q == 41223452))))) else (if q < 41485695 then (if q < 41383885 then (if q < 41318499 then (q == 41275183) else (q == 41318499)) else (if q < 41435960 then (q == 41383885) else (q == 41435960))) else (if q < 41623860 then (if q < 41488305 then (q == 41485695) else (q == 41488305)) else (if q < 41640126 then (q == 41623860) else (if q < 41818836 then (q == 41640126) else (q == 41818836))))))))) else (if q < 49144743 then (if q < 45161332 then (if q < 43137163 then (if q < 42389628 then (if q < 42124197 then (if q < 42066034 then (if q < 41957001 then (q == 41954391) else (q == 41957001)) else (if q < 42068644 then (q == 42066034) else (q == 42068644))) else (if q < 42322275 then (if q < 42235840 then (q == 42124197) else (q == 42235840)) else (if q < 42387018 then (q == 42322275) else (q == 42387018)))) else (if q < 42704536 then (if q < 42566371 then (if q < 42457669 then (q == 42389628) else (q == 42457669)) else (if q < 42655416 then (q == 42566371) else (q == 42655416))) else (if q < 42822612 then (if q < 42732705 then (q == 42704536) else (q == 42732705)) else (if q < 42966779 then (q == 42822612) else (if q < 43071777 then (q == 42966779) else (q == 43071777)))))) else (if q < 44149843 then (if q < 43569504 then (if q < 43402308 then (if q < 43399406 then (q == 43137163) else (q == 43399406)) else (if q < 43402951 then (q == 43402308) else (q == 43402951))) else (if q < 43590851 then (if q < 43572114 then (q == 43569504) else (q == 43572114)) else (if q < 43819312 then (q == 43590851) else (if q < 44148944 then (q == 43819312) else (q == 44148944))))) else (if q < 44414696 then (if q < 44319649 then (if q < 44152453 then (q == 44149843) else (q == 44152453)) else (if q < 44406084 then (q == 44319649) else (q == 44406084))) else (if q < 44603239 then (if q < 44581892 then (q == 44414696) else (q == 44581892)) else (if q < 44933770 then (q == 44603239) else (if q < 45038768 then (q == 44933770) else (q == 45038768))))))) else (if q < 47020520 then (if q < 46051156 then (if q < 45418472 then (if q < 45331430 then (if q < 45162231 then (q == 45161332) else (q == 45162231)) else (if q < 45366397 then (q == 45331430) else (q == 45366397))) else (if q < 45615702 then (if q < 45596861 then (q == 45418472) else (q == 45596861)) else (if q < 45786303 then (q == 45615702) else (if q < 46048546 then (q == 45786303) else (q == 46048546))))) else (if q < 46548883 then (if q < 46344396 then (if q < 46343818 then (q == 46051156) else (q == 46343818)) else (if q < 46381687 then (q == 46344396) else (q == 46381687))) else (if q < 46687048 then (if q < 46609249 then (q == 46548883) else (q == 46609249)) else (if q < 46779347 then (q == 46687048) else (if q < 46798691 then (q == 46779347) else (q == 46798691)))))) else (if q < 48132355 then (if q < 47356784 then (if q < 47129222 then (if q < 47128323 then (q == 47020520) else (q == 47128323)) else (if q < 47245141 then (q == 47129222) else (q == 47245141))) else (if q < 47526882 then (if q < 47385463 then (q == 47356784) else (q == 47385463)) else (if q < 47791735 then (q == 47526882) else (if q < 47943556 then (q == 47791735) else (q == 47943556))))) else (if q < 48539270 then (if q < 48310809 then (if q < 48134965 then (q == 48132355) else (q == 48134965)) else (if q < 48427627 then (q == 48310809) else (q == 48427627))) else (if q < 48693058 then (if q < 48576240 then (q == 48539270) else (q == 48576240)) else (if q < 48882500 then (q == 48693058) else (if q < 49126042 then (q == 48882500) else (q == 49126042)))))))) else (if q < 53688893 then (if q < 51407584 then (if q < 50394618 then (if q < 49758726 then (if q < 49323775 then (if q < 49212132 then (q == 49144743) else (q == 49212132)) else (if q < 49440593 then (q == 49323775) else (q == 49440593))) else (if q < 49894281 then (if q < 49875544 then (q == 49758726) else (q == 49875544)) else (if q < 50224520 then (q == 49894281) else (if q < 50326908 then (q == 50224520) else (q == 50326908))))) else (if q < 50906669 then (if q < 50623079 then (if q < 50506261 then (q == 50394618) else (q == 50506261)) else (if q < 50660049 then (q == 50623079) else (q == 50660049))) else (if q < 51339296 then (if q < 51111734 then (q == 50906669) else (q == 51111734)) else (if q < 51342198 then (q == 51339296) else (if q < 51407006 then (q == 51342198) else (q == 51407006)))))) else (if q < 52590070 then (if q < 51842535 then (if q < 51669827 then (if q < 51509394 then (q == 51407584) else (q == 51509394)) else (if q < 51672437 then (q == 51669827) else (q == 51672437))) else (if q < 52354586 then (if q < 52089733 then (q == 51842535) else (q == 52089733)) else (if q < 52419972 then (q == 52354586) else (if q < 52521782 then (q == 52419972) else (q == 52521782))))) else (if q < 52990478 then (if q < 52854923 then (if q < 52852313 then (q == 52590070) else (q == 52852313)) else (if q < 52873660 then (q == 52854923) else (q == 52873660))) else (if q < 53306287 then (if q < 53102121 then (q == 52990478) else (q == 53102121)) else (if q < 53423105 then (q == 53306287) else (if q < 53602458 then (q == 53423105) else (q == 53602458))))))) else (if q < 57584970 then (if q < 55969857 then (if q < 54605591 then (if q < 54438395 then (if q < 54321577 then (q == 53688893) else (q == 54321577)) else (if q < 54488773 then (q == 54438395) else (q == 54488773))) else (if q < 55069112 then (if q < 54957469 then (q == 54605591) else (q == 54957469)) else (if q < 55185930 then (q == 55069112) else (if q < 55390096 then (q == 55185930) else (q == 55390096))))) else (if q < 56572582 then (if q < 56402484 then (if q < 56072245 then (q == 55969857) else (q == 56072245)) else (if q < 56405386 then (q == 56402484) else (q == 56405386))) else (if q < 57152921 then (if q < 57084633 then (q == 56572582) else (q == 57084633)) else (if q < 57415164 then (q == 57152921) else (if q < 57417774 then (q == 57415164) else (q == 57417774)))))) else (if q < 62705914 then (if q < 59609717 then (if q < 59051624 then (if q < 58165309 then (q == 57584970) else (q == 58165309)) else (if q < 59168442 then (q == 59051624) else (q == 59168442))) else (if q < 61135433 then (if q < 60792203 then (q == 59609717) else (q == 60792203)) else (if q < 61693526 then (q == 61135433) else (if q < 62147821 then (q == 61693526) else (q == 62147821))))) else (if q < 65355054 then (if q < 63888400 then (if q < 62876012 then (q == 62705914) else (q == 62876012)) else (if q < 64672905 then (q == 63888400) else (q == 64672905))) else (if q < 67438863 then (if q < 65855391 then (q == 65355054) else (q == 65855391)) else (if q < 68451251 then (q == 67438863) else (if q < 70418242 then (q == 68451251) else (q == 70418242))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk0 : scan (rejectedDemand queries 244013869 14352635 hit5) (upCost.drop 1) 5 88654979 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk1 : scan (rejectedDemand queries 244013869 14352635 hit5) (upCost.drop 1) 4 86597650 2057329 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 244013869 14352635 hit5) (upCost.drop 0) 5 88654979 0 = false := by
  change scan (rejectedDemand queries 244013869 14352635 hit5) (2057329 :: upCost.drop 1) 5 88654979 0 = false
  exact scan_reassemble (rejectedDemand queries 244013869 14352635 hit5) 2057329 (upCost.drop 1) 5 88654979 0
    (by decide) (by decide) up5Chunk0 up5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 17) 2 70418242 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 17) 1 50886289 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 16) 2 70418242 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 17) 2 70418242 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 17) 2 70418242 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 16) 1 51185808 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 15) 2 70418242 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 16) 2 70418242 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 16) 2 70418242 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 15) 1 51677261 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 14) 2 70418242 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 15) 2 70418242 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 15) 2 70418242 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 14) 1 52222597 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 13) 2 70418242 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 14) 2 70418242 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 14) 2 70418242 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 13) 1 52417003 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 12) 2 70418242 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 13) 2 70418242 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 13) 2 70418242 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 12) 1 53490254 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 11) 2 70418242 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 12) 2 70418242 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 12) 2 70418242 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 11) 1 53726190 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 10) 2 70418242 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 11) 2 70418242 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 11) 2 70418242 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 10) 1 54220567 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 9) 2 70418242 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 10) 2 70418242 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 10) 2 70418242 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 9) 1 54479320 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 8) 2 70418242 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 9) 2 70418242 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 9) 2 70418242 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 8) 1 56203821 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 7) 2 70418242 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 8) 2 70418242 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 8) 2 70418242 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 7) 1 58249046 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 6) 2 70418242 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 7) 2 70418242 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 7) 2 70418242 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 6) 1 59008481 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 5) 2 70418242 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 6) 2 70418242 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 6) 2 70418242 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 5) 1 59403567 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 4) 2 70418242 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 5) 2 70418242 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 5) 2 70418242 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 4) 1 60225388 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 3) 2 70418242 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 2 70418242 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 2 70418242 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 3) 1 61540026 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 2) 2 70418242 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 3) 2 70418242 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 3) 2 70418242 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 2) 1 62000834 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 1) 2 70418242 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 2) 2 70418242 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 2) 2 70418242 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 1) 1 64483015 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 70418242 0 = false := by
  change scan (hit5) (5935227 :: downCost.drop 1) 2 70418242 0 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 1) 2 70418242 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244013869 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244013869 103007614 2 5 14352635 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([5935227,8417408] : List ℕ).toFinset downCost.toFinset 2 8417408 14352635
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
