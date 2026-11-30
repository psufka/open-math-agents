import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def queries : List ℕ := [300826816,301448189,305397408,305724604,308450574,309558226,313874798,317820142,319283240,319721795,320643716,322339319]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+83277851 := by decide +kernel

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
private def hit1 (q : ℕ) : Bool := (if q < 43545258 then (if q < 23828903 then (if q < 13476651 then (if q < 7629654 then (if q < 3313082 then (if q < 2248616 then (if q < 1878061 then (q == 553013) else (if q < 2205430 then (q == 1878061) else (q == 2205430))) else (if q < 2839455 then (q == 2248616) else (if q < 3166651 then (q == 2839455) else (q == 3166651)))) else (if q < 5823405 then (if q < 3584939 then (q == 3313082) else (if q < 4206312 then (q == 3584939) else (q == 4206312))) else (if q < 7000273 then (if q < 5892621 then (q == 5823405) else (q == 5892621)) else (if q < 7286503 then (q == 7000273) else (q == 7286503))))) else (if q < 10342582 then (if q < 8482727 then (if q < 7725058 then (q == 7629654) else (if q < 8155531 then (q == 7725058) else (q == 8155531))) else (if q < 8650572 then (if q < 8646979 then (q == 8482727) else (q == 8646979)) else (if q < 9271945 then (q == 8650572) else (q == 9271945)))) else (if q < 11574998 then (if q < 11208697 then (q == 10342582) else (if q < 11316845 then (q == 11208697) else (q == 11316845))) else (if q < 13038096 then (if q < 12316349 then (q == 11574998) else (q == 12316349)) else (if q < 13221164 then (q == 13038096) else (q == 13221164)))))) else (if q < 19541088 then (if q < 16094175 then (if q < 15028966 then (if q < 13548360 then (q == 13476651) else (if q < 14398572 then (q == 13548360) else (q == 14398572))) else (if q < 15262189 then (q == 15028966) else (if q < 15650339 then (q == 15262189) else (q == 15650339)))) else (if q < 16725287 then (if q < 16274330 then (q == 16094175) else (if q < 16632921 then (q == 16274330) else (q == 16632921))) else (if q < 17381982 then (if q < 17163842 then (q == 16725287) else (q == 17163842)) else (if q < 18085763 then (q == 17381982) else (q == 18085763))))) else (if q < 22041363 then (if q < 19926754 then (if q < 19599558 then (q == 19541088) else (if q < 19781366 then (q == 19599558) else (q == 19781366))) else (if q < 20578265 then (if q < 20162461 then (q == 19926754) else (q == 20162461)) else (if q < 21698554 then (q == 20578265) else (q == 21698554)))) else (if q < 22652724 then (if q < 22424085 then (q == 22041363) else (if q < 22479918 then (q == 22424085) else (q == 22479918))) else (if q < 23401839 then (if q < 23045458 then (q == 22652724) else (q == 23045458)) else (if q < 23760376 then (q == 23401839) else (q == 23760376))))))) else (if q < 34223547 then (if q < 28399495 then (if q < 26994677 then (if q < 24450276 then (if q < 24111680 then (q == 23828903) else (if q < 24438876 then (q == 24111680) else (q == 24438876))) else (if q < 25097442 then (q == 24450276) else (if q < 25643898 then (q == 25097442) else (q == 25643898)))) else (if q < 27321873 then (if q < 27106996 then (q == 26994677) else (if q < 27164846 then (q == 27106996) else (q == 27164846))) else (if q < 28076948 then (if q < 27545551 then (q == 27321873) else (q == 27545551)) else (if q < 28272498 then (q == 28076948) else (q == 28272498))))) else (if q < 31155495 then (if q < 30047843 then (if q < 28467472 then (q == 28399495) else (if q < 28726691 then (q == 28467472) else (q == 28726691))) else (if q < 30497276 then (if q < 30163075 then (q == 30047843) else (q == 30163075)) else (if q < 31118649 then (q == 30497276) else (q == 31118649)))) else (if q < 32560313 then (if q < 31452661 then (q == 31155495) else (if q < 32022292 then (q == 31452661) else (q == 32022292))) else (if q < 33485390 then (if q < 32589070 then (q == 32560313) else (q == 32589070)) else (if q < 33923945 then (q == 33485390) else (q == 33923945)))))) else (if q < 39228686 then (if q < 36541469 then (if q < 35067868 then (if q < 34844920 then (q == 34223547) else (if q < 34845866 then (q == 34844920) else (q == 34845866))) else (if q < 35472067 then (if q < 35395064 then (q == 35067868) else (q == 35395064)) else (if q < 36534414 then (q == 35472067) else (q == 36534414)))) else (if q < 38121034 then (if q < 36876885 then (q == 36541469) else (if q < 37997512 then (q == 36876885) else (q == 37997512))) else (if q < 38794139 then (if q < 38436067 then (q == 38121034) else (q == 38436067)) else (if q < 39121335 then (q == 38794139) else (q == 39121335))))) else (if q < 41847305 then (if q < 40822229 then (if q < 39357988 then (q == 39228686) else (if q < 39417411 then (q == 39357988) else (q == 39417411))) else (if q < 41053591 then (if q < 40880509 then (q == 40822229) else (q == 40880509)) else (if q < 41319064 then (q == 41053591) else (q == 41319064)))) else (if q < 42285327 then (if q < 42163437 then (q == 41847305) else (if q < 42240985 then (q == 42163437) else (q == 42240985))) else (if q < 42784810 then (if q < 42723882 then (q == 42285327) else (q == 42723882)) else (if q < 42954957 then (q == 42784810) else (q == 42954957)))))))) else (if q < 61153813 then (if q < 52124413 then (if q < 47847998 then (if q < 45341406 then (if q < 44247246 then (if q < 43645803 then (q == 43545258) else (if q < 43936588 then (q == 43645803) else (q == 43936588))) else (if q < 44868619 then (q == 44247246) else (if q < 45259634 then (q == 44868619) else (q == 45259634)))) else (if q < 47061225 then (if q < 45881007 then (q == 45341406) else (if q < 46734029 then (q == 45881007) else (q == 46734029))) else (if q < 47271529 then (if q < 47226625 then (q == 47061225) else (q == 47226625)) else (if q < 47490602 then (q == 47271529) else (q == 47490602))))) else (if q < 50157422 then (if q < 49145034 then (if q < 48817838 then (q == 47847998) else (if q < 48953700 then (q == 48817838) else (q == 48953700))) else (if q < 49787195 then (if q < 49392255 then (q == 49145034) else (q == 49392255)) else (if q < 49830226 then (q == 49787195) else (q == 49830226)))) else (if q < 51216873 then (if q < 50314176 then (q == 50157422) else (if q < 50894847 then (q == 50314176) else (q == 50894847))) else (if q < 51871004 then (if q < 51797217 then (q == 51216873) else (q == 51797217)) else (if q < 52009779 then (q == 51871004) else (q == 52009779)))))) else (if q < 57295228 then (if q < 53991044 then (if q < 52978656 then (if q < 52679971 then (q == 52124413) else (if q < 52883392 then (q == 52679971) else (q == 52883392))) else (if q < 53118526 then (q == 52978656) else (if q < 53530055 then (q == 53118526) else (q == 53530055)))) else (if q < 54850383 then (if q < 54040447 then (q == 53991044) else (if q < 54151428 then (q == 54040447) else (q == 54151428))) else (if q < 55736050 then (if q < 55211419 then (q == 54850383) else (q == 55211419)) else (if q < 55958035 then (q == 55736050) else (q == 55958035))))) else (if q < 58881475 then (if q < 58133940 then (if q < 57512567 then (q == 57295228) else (if q < 58100647 then (q == 57512567) else (q == 58100647))) else (if q < 58307616 then (if q < 58260102 then (q == 58133940) else (q == 58260102)) else (if q < 58427843 then (q == 58307616) else (q == 58427843)))) else (if q < 60274607 then (if q < 59156763 then (q == 58881475) else (if q < 59708019 then (q == 59156763) else (q == 59708019))) else (if q < 60619861 then (if q < 60329392 then (q == 60274607) else (q == 60329392)) else (if q < 61058416 then (q == 60619861) else (q == 61058416))))))) else (if q < 66991512 then (if q < 64064146 then (if q < 62410355 then (if q < 62083159 then (if q < 61240572 then (q == 61153813) else (if q < 61980337 then (q == 61240572) else (q == 61980337))) else (if q < 62252960 then (q == 62083159) else (if q < 62261465 then (q == 62252960) else (q == 62261465)))) else (if q < 63142225 then (if q < 62703670 then (q == 62410355) else (if q < 62830694 then (q == 62703670) else (q == 62830694))) else (if q < 63675940 then (if q < 63157890 then (q == 63142225) else (q == 63157890)) else (if q < 63716058 then (q == 63675940) else (q == 63716058))))) else (if q < 65683049 then (if q < 64278611 then (if q < 64154613 then (q == 64064146) else (if q < 64219951 then (q == 64154613) else (q == 64219951))) else (if q < 65076534 then (if q < 64605807 then (q == 64278611) else (q == 64605807)) else (if q < 65136325 then (q == 65076534) else (q == 65136325)))) else (if q < 66121604 then (if q < 65759749 then (q == 65683049) else (if q < 65883860 then (q == 65759749) else (q == 65883860))) else (if q < 66578037 then (if q < 66243977 then (q == 66121604) else (q == 66243977)) else (if q < 66772137 then (q == 66578037) else (q == 66772137)))))) else (if q < 75253428 then (if q < 71308084 then (if q < 68439429 then (if q < 67043525 then (q == 66991512) else (if q < 67331777 then (q == 67043525) else (q == 67331777))) else (if q < 70523381 then (if q < 68739128 then (q == 68439429) else (q == 68739128)) else (if q < 70560549 then (q == 70523381) else (q == 70560549)))) else (if q < 72756001 then (if q < 71986479 then (q == 71308084) else (if q < 72425034 then (q == 71986479) else (q == 72425034))) else (if q < 74505893 then (if q < 73346955 then (q == 72756001) else (q == 73346955)) else (if q < 75042558 then (q == 74505893) else (q == 75042558))))) else (if q < 78077002 then (if q < 76701345 then (if q < 75968991 then (q == 75253428) else (if q < 76407546 then (q == 75968991) else (q == 76407546))) else (if q < 77155081 then (if q < 76716526 then (q == 76701345) else (q == 76716526)) else (if q < 77329467 then (q == 77155081) else (q == 77329467)))) else (if q < 79025070 then (if q < 78164443 then (q == 78077002) else (if q < 78602998 then (q == 78164443) else (q == 78602998))) else (if q < 79772605 then (if q < 79524919 then (q == 79025070) else (q == 79524919)) else (if q < 81220522 then (q == 79772605) else (q == 81220522)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up1 : scan (rejectedDemand queries 239061468 0 hit1) (upCost.drop 0) 1 83277851 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down1 : scan (hit1) (downCost.drop 0) 1 81220522 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 83277851 1 1 0 2057329 downCost upCost queries hit1 downOrder upOrder qBound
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
private def hit2 (q : ℕ) : Bool := (if q < 26027156 then (if q < 12958402 then (if q < 6932174 then (if q < 3835292 then (if q < 2408652 then (if q < 1480966 then (if q < 976354 then (if q < 754220 then (if q < 723466 then (if q < 701066 then (q == 658128) else (q == 701066)) else (if q < 730697 then (q == 723466) else (q == 730697))) else (if q < 857694 then (if q < 782126 then (q == 754220) else (q == 782126)) else (if q < 876268 then (q == 857694) else (if q < 925671 then (q == 876268) else (q == 925671))))) else (if q < 1184890 then (if q < 1109322 then (if q < 1036652 then (q == 976354) else (q == 1036652)) else (if q < 1111616 then (q == 1109322) else (q == 1111616))) else (if q < 1292241 then (if q < 1255753 then (q == 1184890) else (q == 1255753)) else (if q < 1320998 then (q == 1292241) else (if q < 1421543 then (q == 1320998) else (q == 1421543)))))) else (if q < 2081456 then (if q < 1580049 then (if q < 1555452 then (if q < 1527610 then (q == 1480966) else (q == 1527610)) else (if q < 1570624 then (q == 1555452) else (q == 1570624))) else (if q < 1712328 then (if q < 1639840 then (q == 1580049) else (q == 1639840)) else (if q < 1735607 then (q == 1712328) else (if q < 2022986 then (q == 1735607) else (q == 2022986))))) else (if q < 2186564 then (if q < 2096643 then (if q < 2094198 then (q == 2081456) else (q == 2094198)) else (if q < 2107289 then (q == 2096643) else (if q < 2148983 then (q == 2107289) else (q == 2148983)))) else (if q < 2263264 then (if q < 2217318 then (q == 2186564) else (q == 2217318)) else (if q < 2318159 then (q == 2263264) else (if q < 2387375 then (q == 2318159) else (q == 2387375))))))) else (if q < 3081552 then (if q < 2843259 then (if q < 2625119 then (if q < 2506042 then (if q < 2439452 then (q == 2408652) else (q == 2439452)) else (if q < 2621274 then (q == 2506042) else (q == 2621274))) else (if q < 2655873 then (if q < 2644359 then (q == 2625119) else (q == 2644359)) else (if q < 2747492 then (q == 2655873) else (if q < 2822174 then (q == 2747492) else (q == 2822174))))) else (if q < 2973404 then (if q < 2944064 then (if q < 2878007 then (q == 2843259) else (q == 2878007)) else (if q < 2955475 then (q == 2944064) else (q == 2955475))) else (if q < 3035374 then (if q < 3033722 then (q == 2973404) else (q == 3033722)) else (if q < 3050813 then (q == 3035374) else (if q < 3060163 then (q == 3050813) else (q == 3060163)))))) else (if q < 3472277 then (if q < 3339705 then (if q < 3117146 then (if q < 3093844 then (q == 3081552) else (q == 3093844)) else (if q < 3275652 then (q == 3117146) else (q == 3275652))) else (if q < 3382619 then (if q < 3376873 then (q == 3339705) else (q == 3376873)) else (if q < 3421040 then (q == 3382619) else (if q < 3443547 then (q == 3421040) else (q == 3443547))))) else (if q < 3613694 then (if q < 3547040 then (if q < 3495027 then (q == 3472277) else (q == 3495027)) else (if q < 3576848 then (q == 3547040) else (if q < 3577794 then (q == 3576848) else (q == 3577794)))) else (if q < 3766076 then (if q < 3656747 then (q == 3613694) else (q == 3656747)) else (if q < 3781257 then (q == 3766076) else (if q < 3799928 then (q == 3781257) else (q == 3799928)))))))) else (if q < 5241358 then (if q < 4650285 then (if q < 4219812 then (if q < 4081056 then (if q < 3910860 then (if q < 3902750 then (q == 3835292) else (q == 3902750)) else (if q < 4072551 then (q == 3910860) else (q == 4072551))) else (if q < 4158465 then (if q < 4124408 then (q == 4081056) else (q == 4124408)) else (if q < 4180452 then (q == 4158465) else (if q < 4203995 then (q == 4180452) else (q == 4203995))))) else (if q < 4394198 then (if q < 4229946 then (if q < 4226992 then (q == 4219812) else (q == 4226992)) else (if q < 4304540 then (q == 4229946) else (q == 4304540))) else (if q < 4480491 then (if q < 4397791 then (q == 4394198) else (q == 4397791)) else (if q < 4509769 then (q == 4480491) else (if q < 4523261 then (q == 4509769) else (q == 4523261)))))) else (if q < 5002365 then (if q < 4905983 then (if q < 4836965 then (if q < 4802803 then (q == 4650285) else (q == 4802803)) else (if q < 4848365 then (q == 4836965) else (q == 4848365))) else (if q < 4961816 then (if q < 4942944 then (q == 4905983) else (q == 4942944)) else (if q < 4977481 then (q == 4961816) else (if q < 4985871 then (q == 4977481) else (q == 4985871))))) else (if q < 5134622 then (if q < 5019164 then (if q < 5018512 then (q == 5002365) else (q == 5018512)) else (if q < 5047269 then (q == 5019164) else (if q < 5060835 then (q == 5047269) else (q == 5060835)))) else (if q < 5145326 then (if q < 5141733 then (q == 5134622) else (q == 5141733)) else (if q < 5192840 then (q == 5145326) else (if q < 5229174 then (q == 5192840) else (q == 5229174))))))) else (if q < 6039542 then (if q < 5572325 then (if q < 5313067 then (if q < 5266342 then (if q < 5242643 then (q == 5241358) else (q == 5242643)) else (if q < 5273397 then (q == 5266342) else (q == 5273397))) else (if q < 5495531 then (if q < 5388031 then (q == 5313067) else (q == 5388031)) else (if q < 5527356 then (q == 5495531) else (if q < 5535649 then (q == 5527356) else (q == 5535649))))) else (if q < 5883737 then (if q < 5623738 then (if q < 5608813 then (q == 5572325) else (q == 5608813)) else (if q < 5667729 then (q == 5623738) else (if q < 5766699 then (q == 5667729) else (q == 5766699)))) else (if q < 5943589 then (if q < 5918371 then (q == 5883737) else (q == 5918371)) else (if q < 5974204 then (q == 5943589) else (if q < 6000143 then (q == 5974204) else (q == 6000143)))))) else (if q < 6425398 then (if q < 6147010 then (if q < 6089801 then (if q < 6041987 then (q == 6039542) else (q == 6041987)) else (if q < 6098202 then (q == 6089801) else (q == 6098202))) else (if q < 6242274 then (if q < 6163279 then (q == 6147010) else (q == 6163279)) else (if q < 6310801 then (q == 6242274) else (if q < 6382144 then (q == 6310801) else (q == 6382144))))) else (if q < 6729440 then (if q < 6589650 then (if q < 6539744 then (q == 6425398) else (q == 6539744)) else (if q < 6593243 then (q == 6589650) else (if q < 6593578 then (q == 6593243) else (q == 6593578)))) else (if q < 6837336 then (if q < 6793673 then (q == 6729440) else (q == 6793673)) else (if q < 6896125 then (q == 6837336) else (if q < 6920774 then (q == 6896125) else (q == 6920774))))))))) else (if q < 9850470 then (if q < 8285253 then (if q < 7605966 then (if q < 7322217 then (if q < 7159831 then (if q < 7026896 then (if q < 6955916 then (q == 6932174) else (q == 6955916)) else (if q < 7064064 then (q == 7026896) else (q == 7064064))) else (if q < 7214616 then (if q < 7167995 then (q == 7159831) else (q == 7167995)) else (if q < 7254662 then (q == 7214616) else (if q < 7304065 then (q == 7254662) else (q == 7304065))))) else (if q < 7502640 then (if q < 7392766 then (if q < 7323189 then (q == 7322217) else (q == 7323189)) else (if q < 7415046 then (q == 7392766) else (q == 7415046))) else (if q < 7526067 then (if q < 7505085 then (q == 7502640) else (q == 7505085)) else (if q < 7562935 then (q == 7526067) else (if q < 7579340 then (q == 7562935) else (q == 7579340)))))) else (if q < 7941195 then (if q < 7853263 then (if q < 7719962 then (if q < 7703451 then (q == 7605966) else (q == 7703451)) else (if q < 7811599 then (q == 7719962) else (q == 7811599))) else (if q < 7885362 then (if q < 7858882 then (q == 7853263) else (q == 7858882)) else (if q < 7930266 then (q == 7885362) else (if q < 7933162 then (q == 7930266) else (q == 7933162))))) else (if q < 8069752 then (if q < 7944562 then (if q < 7943640 then (q == 7941195) else (q == 7943640)) else (if q < 8039037 then (q == 7944562) else (if q < 8063568 then (q == 8039037) else (q == 8063568)))) else (if q < 8114001 then (if q < 8089916 then (q == 8069752) else (q == 8089916)) else (if q < 8125796 then (q == 8114001) else (if q < 8149339 then (q == 8125796) else (q == 8149339))))))) else (if q < 9146689 then (if q < 8811103 then (if q < 8506735 then (if q < 8475037 then (if q < 8397628 then (q == 8285253) else (q == 8397628)) else (if q < 8489994 then (q == 8475037) else (q == 8489994))) else (if q < 8670587 then (if q < 8591728 then (q == 8506735) else (q == 8591728)) else (if q < 8785315 then (q == 8670587) else (if q < 8797584 then (q == 8785315) else (q == 8797584))))) else (if q < 8968383 then (if q < 8865561 then (if q < 8863116 then (q == 8811103) else (q == 8863116)) else (if q < 8928549 then (q == 8865561) else (q == 8928549))) else (if q < 8999668 then (if q < 8992613 then (q == 8968383) else (q == 8992613)) else (if q < 9124780 then (q == 8999668) else (if q < 9138184 then (q == 9124780) else (q == 9138184)))))) else (if q < 9517669 then (if q < 9259516 then (if q < 9221653 then (if q < 9151368 then (q == 9146689) else (q == 9151368)) else (if q < 9223870 then (q == 9221653) else (q == 9223870))) else (if q < 9295579 then (if q < 9290180 then (q == 9259516) else (q == 9290180)) else (if q < 9335084 then (q == 9295579) else (if q < 9476575 then (q == 9335084) else (q == 9476575))))) else (if q < 9612437 then (if q < 9554157 then (if q < 9532850 then (q == 9517669) else (q == 9532850)) else (if q < 9572957 then (q == 9554157) else (if q < 9588894 then (q == 9572957) else (q == 9588894)))) else (if q < 9715918 then (if q < 9646744 then (q == 9612437) else (q == 9646744)) else (if q < 9785519 then (q == 9715918) else (if q < 9803771 then (q == 9785519) else (q == 9803771)))))))) else (if q < 11419322 then (if q < 10754396 then (if q < 10445932 then (if q < 10027449 then (if q < 9911553 then (if q < 9900153 then (q == 9850470) else (q == 9900153)) else (if q < 9971405 then (q == 9911553) else (q == 9971405))) else (if q < 10050992 then (if q < 10043114 then (q == 10027449) else (q == 10043114)) else (if q < 10145791 then (q == 10050992) else (if q < 10259020 then (q == 10145791) else (q == 10259020))))) else (if q < 10558846 then (if q < 10488963 then (if q < 10455711 then (q == 10445932) else (q == 10455711)) else (if q < 10558719 then (q == 10488963) else (q == 10558719))) else (if q < 10579233 then (if q < 10561164 then (q == 10558846) else (q == 10561164)) else (if q < 10601282 then (q == 10579233) else (if q < 10659132 then (q == 10601282) else (q == 10659132)))))) else (if q < 10980767 then (if q < 10893326 then (if q < 10816159 then (if q < 10776185 then (q == 10754396) else (q == 10776185)) else (if q < 10881393 then (q == 10816159) else (q == 10881393))) else (if q < 10895365 then (if q < 10894266 then (q == 10893326) else (q == 10894266)) else (if q < 10949370 then (q == 10895365) else (if q < 10972913 then (q == 10949370) else (q == 10972913))))) else (if q < 11163835 then (if q < 11017255 then (if q < 11009408 then (q == 10980767) else (q == 11009408)) else (if q < 11039837 then (q == 11017255) else (if q < 11105175 then (q == 11039837) else (q == 11105175)))) else (if q < 11305795 then (if q < 11208589 then (q == 11163835) else (q == 11208589)) else (if q < 11364265 then (q == 11305795) else (if q < 11397558 then (q == 11364265) else (q == 11397558))))))) else (if q < 12021549 then (if q < 11691461 then (if q < 11523720 then (if q < 11491031 then (if q < 11455810 then (q == 11419322) else (q == 11455810)) else (if q < 11516738 then (q == 11491031) else (q == 11516738))) else (if q < 11553584 then (if q < 11546073 then (q == 11523720) else (q == 11546073)) else (if q < 11571234 then (q == 11553584) else (if q < 11686885 then (q == 11571234) else (q == 11686885))))) else (if q < 11850750 then (if q < 11766784 then (if q < 11756943 then (q == 11691461) else (q == 11756943)) else (if q < 11816187 then (q == 11766784) else (if q < 11841394 then (q == 11816187) else (q == 11841394)))) else (if q < 11893781 then (if q < 11875610 then (q == 11850750) else (q == 11875610)) else (if q < 11927168 then (q == 11893781) else (if q < 11961758 then (q == 11927168) else (q == 11961758)))))) else (if q < 12472506 then (if q < 12342972 then (if q < 12220977 then (if q < 12145093 then (q == 12021549) else (q == 12145093)) else (if q < 12341243 then (q == 12220977) else (q == 12341243))) else (if q < 12380140 then (if q < 12377731 then (q == 12342972) else (q == 12377731)) else (if q < 12420381 then (q == 12380140) else (if q < 12455954 then (q == 12420381) else (q == 12455954))))) else (if q < 12644973 then (if q < 12568273 then (if q < 12529741 then (q == 12472506) else (q == 12529741)) else (if q < 12588929 then (q == 12568273) else (if q < 12626123 then (q == 12588929) else (q == 12626123)))) else (if q < 12769084 then (if q < 12668516 then (q == 12644973) else (q == 12668516)) else (if q < 12783150 then (q == 12769084) else (if q < 12911061 then (q == 12783150) else (q == 12911061)))))))))) else (if q < 19540212 then (if q < 16028434 then (if q < 14417431 then (if q < 13657361 then (if q < 13280428 then (if q < 13006828 then (if q < 12979174 then (if q < 12971637 then (q == 12958402) else (q == 12971637)) else (if q < 12987159 then (q == 12979174) else (q == 12987159))) else (if q < 13129201 then (if q < 13127675 then (q == 13006828) else (q == 13127675)) else (if q < 13204860 then (q == 13129201) else (if q < 13220041 then (q == 13204860) else (q == 13220041))))) else (if q < 13538225 then (if q < 13463261 then (if q < 13338708 then (q == 13280428) else (q == 13338708)) else (if q < 13511790 then (q == 13463261) else (q == 13511790))) else (if q < 13593010 then (if q < 13542129 then (q == 13538225) else (q == 13542129)) else (if q < 13600547 then (q == 13593010) else (if q < 13637393 then (q == 13600547) else (q == 13637393)))))) else (if q < 13928749 then (if q < 13806070 then (if q < 13733775 then (if q < 13658596 then (q == 13657361) else (q == 13658596)) else (if q < 13777263 then (q == 13733775) else (q == 13777263))) else (if q < 13860772 then (if q < 13832982 then (q == 13806070) else (q == 13832982)) else (if q < 13876736 then (q == 13860772) else (if q < 13883479 then (q == 13876736) else (q == 13883479))))) else (if q < 14187968 then (if q < 13991562 then (if q < 13934559 then (q == 13928749) else (q == 13934559)) else (if q < 14036846 then (q == 13991562) else (if q < 14073334 then (q == 14036846) else (q == 14073334)))) else (if q < 14217001 then (if q < 14188792 then (q == 14187968) else (q == 14188792)) else (if q < 14244625 then (q == 14217001) else (if q < 14322034 then (q == 14244625) else (q == 14322034))))))) else (if q < 15243955 then (if q < 14743526 then (if q < 14612935 then (if q < 14575592 then (if q < 14504190 then (q == 14417431) else (q == 14504190)) else (if q < 14580517 then (q == 14575592) else (q == 14580517))) else (if q < 14649781 then (if q < 14621636 then (q == 14612935) else (q == 14621636)) else (if q < 14667958 then (q == 14649781) else (if q < 14699184 then (q == 14667958) else (q == 14699184))))) else (if q < 15070968 then (if q < 14946947 then (if q < 14810165 then (q == 14743526) else (q == 14810165)) else (if q < 15042211 then (q == 14946947) else (q == 15042211))) else (if q < 15166546 then (if q < 15106513 then (q == 15070968) else (q == 15106513)) else (if q < 15182081 then (q == 15166546) else (if q < 15243009 then (q == 15182081) else (q == 15243009)))))) else (if q < 15593610 then (if q < 15465957 then (if q < 15324653 then (if q < 15288307 then (q == 15243955) else (q == 15288307)) else (if q < 15346777 then (q == 15324653) else (q == 15346777))) else (if q < 15516578 then (if q < 15509120 then (q == 15465957) else (q == 15509120)) else (if q < 15525083 then (q == 15516578) else (if q < 15528585 then (q == 15525083) else (q == 15528585))))) else (if q < 15876387 then (if q < 15673973 then (if q < 15624352 then (q == 15593610) else (q == 15624352)) else (if q < 15793153 then (q == 15673973) else (if q < 15870156 then (q == 15793153) else (q == 15870156)))) else (if q < 15958553 then (if q < 15909680 then (q == 15876387) else (q == 15909680)) else (if q < 15967288 then (q == 15958553) else (if q < 16003457 then (q == 15967288) else (q == 16003457)))))))) else (if q < 17869425 then (if q < 16913938 then (if q < 16325484 then (if q < 16094312 then (if q < 16054599 then (if q < 16035842 then (q == 16028434) else (q == 16035842)) else (if q < 16083356 then (q == 16054599) else (q == 16083356))) else (if q < 16203583 then (if q < 16104002 then (q == 16094312) else (q == 16104002)) else (if q < 16214983 then (q == 16203583) else (if q < 16276120 then (q == 16214983) else (q == 16276120))))) else (if q < 16579926 then (if q < 16405843 then (if q < 16394787 then (q == 16325484) else (q == 16394787)) else (if q < 16421508 then (q == 16405843) else (q == 16421508))) else (if q < 16657215 then (if q < 16616772 then (q == 16579926) else (q == 16616772)) else (if q < 16705445 then (q == 16657215) else (if q < 16862149 then (q == 16705445) else (q == 16862149)))))) else (if q < 17418231 then (if q < 17073019 then (if q < 16939558 then (if q < 16932503 then (q == 16913938) else (q == 16932503)) else (if q < 16979676 then (q == 16939558) else (q == 16979676))) else (if q < 17326818 then (if q < 17274974 then (q == 17073019) else (q == 17274974)) else (if q < 17327764 then (q == 17326818) else (if q < 17408605 then (q == 17327764) else (q == 17408605))))) else (if q < 17549766 then (if q < 17483569 then (if q < 17445773 then (q == 17418231) else (q == 17445773)) else (if q < 17483759 then (q == 17483569) else (if q < 17542229 then (q == 17483759) else (q == 17542229)))) else (if q < 17724037 then (if q < 17717833 then (q == 17549766) else (q == 17717833)) else (if q < 17788582 then (q == 17724037) else (if q < 17799605 then (q == 17788582) else (q == 17799605))))))) else (if q < 18834156 then (if q < 18339206 then (if q < 18050347 then (if q < 17953965 then (if q < 17876962 then (q == 17869425) else (q == 17876962)) else (if q < 18021590 then (q == 17953965) else (q == 18021590))) else (if q < 18171304 then (if q < 18105132 then (q == 18050347) else (q == 18105132)) else (if q < 18193308 then (q == 18171304) else (if q < 18227137 then (q == 18193308) else (q == 18227137))))) else (if q < 18520936 then (if q < 18395601 then (if q < 18340152 then (q == 18339206) else (q == 18340152)) else (if q < 18399943 then (q == 18395601) else (if q < 18519123 then (q == 18399943) else (q == 18519123)))) else (if q < 18562154 then (if q < 18536117 then (q == 18520936) else (q == 18536117)) else (if q < 18759384 then (q == 18562154) else (if q < 18792677 then (q == 18759384) else (q == 18792677)))))) else (if q < 19023367 then (if q < 18929553 then (if q < 18889350 then (if q < 18871703 then (q == 18834156) else (q == 18871703)) else (if q < 18918839 then (q == 18889350) else (q == 18918839))) else (if q < 18966353 then (if q < 18946667 then (q == 18929553) else (q == 18946667)) else (if q < 18974672 then (q == 18966353) else (if q < 19016312 then (q == 18974672) else (q == 19016312))))) else (if q < 19310258 then (if q < 19147478 then (if q < 19086580 then (q == 19023367) else (q == 19086580)) else (if q < 19149058 then (q == 19147478) else (if q < 19192228 then (q == 19149058) else (q == 19192228)))) else (if q < 19385222 then (if q < 19358783 then (q == 19310258) else (q == 19358783)) else (if q < 19507595 then (q == 19385222) else (if q < 19519424 then (q == 19507595) else (q == 19519424))))))))) else (if q < 22772375 then (if q < 20945030 then (if q < 20232179 then (if q < 19896593 then (if q < 19684824 then (if q < 19626775 then (if q < 19576122 then (q == 19540212) else (q == 19576122)) else (if q < 19641225 then (q == 19626775) else (q == 19641225))) else (if q < 19815500 then (if q < 19756077 then (q == 19684824) else (q == 19756077)) else (if q < 19841655 then (q == 19815500) else (if q < 19858899 then (q == 19841655) else (q == 19858899))))) else (if q < 20035755 then (if q < 19984034 then (if q < 19948801 then (q == 19896593) else (q == 19948801)) else (if q < 20028700 then (q == 19984034) else (q == 20028700))) else (if q < 20164202 then (if q < 20037205 then (q == 20035755) else (q == 20037205)) else (if q < 20186095 then (q == 20164202) else (if q < 20197495 then (q == 20186095) else (q == 20197495)))))) else (if q < 20491398 then (if q < 20323657 then (if q < 20306197 then (if q < 20255130 then (q == 20232179) else (q == 20255130)) else (if q < 20307143 then (q == 20306197) else (q == 20307143))) else (if q < 20371171 then (if q < 20366756 then (q == 20323657) else (q == 20366756)) else (if q < 20422589 then (q == 20371171) else (if q < 20479410 then (q == 20422589) else (q == 20479410))))) else (if q < 20844661 then (if q < 20595395 then (if q < 20529145 then (q == 20491398) else (q == 20529145)) else (if q < 20602932 then (q == 20595395) else (if q < 20606434 then (q == 20602932) else (q == 20606434)))) else (if q < 20917965 then (if q < 20856341 then (q == 20844661) else (q == 20856341)) else (if q < 20933344 then (q == 20917965) else (if q < 20933630 then (q == 20933344) else (q == 20933630))))))) else (if q < 21850454 then (if q < 21491798 then (if q < 21278598 then (if q < 21220318 then (if q < 20988129 then (q == 20945030) else (q == 20988129)) else (if q < 21276037 then (q == 21220318) else (q == 21276037))) else (if q < 21391117 then (if q < 21344510 then (q == 21278598) else (q == 21344510)) else (if q < 21411899 then (q == 21391117) else (if q < 21451680 then (q == 21411899) else (q == 21451680))))) else (if q < 21710584 then (if q < 21603233 then (if q < 21592196 then (q == 21491798) else (q == 21592196)) else (if q < 21615320 then (q == 21603233) else (if q < 21703047 then (q == 21615320) else (q == 21703047)))) else (if q < 21771574 then (if q < 21717153 then (q == 21710584) else (q == 21717153)) else (if q < 21812550 then (q == 21771574) else (if q < 21839886 then (q == 21812550) else (q == 21839886)))))) else (if q < 22261983 then (if q < 21995691 then (if q < 21927782 then (if q < 21899309 then (q == 21850454) else (q == 21899309)) else (if q < 21930353 then (q == 21927782) else (q == 21930353))) else (if q < 22054351 then (if q < 22002746 then (q == 21995691) else (q == 22002746)) else (if q < 22138652 then (q == 22054351) else (if q < 22245394 then (q == 22138652) else (q == 22245394))))) else (if q < 22615621 then (if q < 22338162 then (if q < 22288425 then (q == 22261983) else (q == 22288425)) else (if q < 22381547 then (q == 22338162) else (if q < 22392947 then (q == 22381547) else (q == 22392947)))) else (if q < 22683416 then (if q < 22639074 then (q == 22615621) else (q == 22639074)) else (if q < 22722972 then (q == 22683416) else (if q < 22741896 then (q == 22722972) else (q == 22741896)))))))) else (if q < 24334677 then (if q < 23582311 then (if q < 23121971 then (if q < 22911697 then (if q < 22854215 then (if q < 22852274 then (q == 22772375) else (q == 22852274)) else (if q < 22883356 then (q == 22854215) else (q == 22883356))) else (if q < 22920202 then (if q < 22912065 then (q == 22911697) else (q == 22912065)) else (if q < 23040113 then (q == 22920202) else (if q < 23069092 then (q == 23040113) else (q == 23069092))))) else (if q < 23353046 then (if q < 23292770 then (if q < 23217368 then (q == 23121971) else (q == 23217368)) else (if q < 23304127 then (q == 23292770) else (q == 23304127))) else (if q < 23458789 then (if q < 23362407 then (q == 23353046) else (q == 23362407)) else (if q < 23489431 then (q == 23458789) else (if q < 23535489 then (q == 23489431) else (q == 23535489)))))) else (if q < 23943347 then (if q < 23786999 then (if q < 23601750 then (if q < 23586569 then (q == 23582311) else (q == 23586569)) else (if q < 23659600 then (q == 23601750) else (q == 23659600))) else (if q < 23816627 then (if q < 23800962 then (q == 23786999) else (q == 23800962)) else (if q < 23824167 then (q == 23816627) else (if q < 23897344 then (q == 23824167) else (q == 23897344))))) else (if q < 24214691 then (if q < 24040305 then (if q < 24019717 then (q == 23943347) else (q == 24019717)) else (if q < 24043892 then (q == 24040305) else (if q < 24146714 then (q == 24043892) else (q == 24146714)))) else (if q < 24316515 then (if q < 24255416 then (q == 24214691) else (q == 24255416)) else (if q < 24325020 then (q == 24316515) else (if q < 24329203 then (q == 24325020) else (q == 24329203))))))) else (if q < 25049667 then (if q < 24689963 then (if q < 24473910 then (if q < 24374795 then (if q < 24353777 then (q == 24334677) else (q == 24353777)) else (if q < 24467978 then (q == 24374795) else (q == 24467978))) else (if q < 24571702 then (if q < 24547877 then (q == 24473910) else (q == 24547877)) else (if q < 24582612 then (q == 24571702) else (if q < 24645335 then (q == 24582612) else (q == 24645335))))) else (if q < 24819265 then (if q < 24767225 then (if q < 24722883 then (q == 24689963) else (q == 24722883)) else (if q < 24767252 then (q == 24767225) else (if q < 24813350 then (q == 24767252) else (q == 24813350)))) else (if q < 24894249 then (if q < 24878688 then (q == 24819265) else (q == 24878688)) else (if q < 24937348 then (q == 24894249) else (if q < 24962226 then (q == 24937348) else (q == 24962226)))))) else (if q < 25488222 then (if q < 25250097 then (if q < 25205780 then (if q < 25107517 then (q == 25049667) else (q == 25107517)) else (if q < 25221445 then (q == 25205780) else (q == 25221445))) else (if q < 25266708 then (if q < 25264544 then (q == 25250097) else (q == 25264544)) else (if q < 25341591 then (q == 25266708) else (if q < 25436855 then (q == 25341591) else (q == 25436855))))) else (if q < 25779613 then (if q < 25688652 then (if q < 25657723 then (q == 25488222) else (q == 25657723)) else (if q < 25735271 then (q == 25688652) else (if q < 25739495 then (q == 25735271) else (q == 25739495)))) else (if q < 25910294 then (if q < 25795062 then (q == 25779613) else (q == 25795062)) else (if q < 25988254 then (q == 25910294) else (if q < 26019619 then (q == 25988254) else (q == 26019619))))))))))) else (if q < 42973844 then (if q < 34050034 then (if q < 29970766 then (if q < 27769511 then (if q < 26780341 then (if q < 26410143 then (if q < 26244495 then (if q < 26215169 then (if q < 26127701 then (q == 26027156) else (q == 26127701)) else (if q < 26218168 then (q == 26215169) else (q == 26218168))) else (if q < 26283506 then (if q < 26279096 then (q == 26244495) else (q == 26279096)) else (if q < 26341786 then (q == 26283506) else (if q < 26342166 then (q == 26341786) else (q == 26342166))))) else (if q < 26542597 then (if q < 26449243 then (if q < 26418486 then (q == 26410143) else (q == 26418486)) else (if q < 26514868 then (q == 26449243) else (q == 26514868))) else (if q < 26610573 then (if q < 26609627 then (q == 26542597) else (q == 26609627)) else (if q < 26657829 then (q == 26610573) else (if q < 26669362 then (q == 26657829) else (q == 26669362)))))) else (if q < 27236774 then (if q < 26992030 then (if q < 26865868 then (if q < 26832575 then (q == 26780341) else (q == 26832575)) else (if q < 26902714 then (q == 26865868) else (q == 26902714))) else (if q < 27140089 then (if q < 27039544 then (q == 26992030) else (q == 27039544)) else (if q < 27159771 then (q == 27140089) else (if q < 27199880 then (q == 27159771) else (q == 27199880))))) else (if q < 27650249 then (if q < 27430874 then (if q < 27308582 then (q == 27236774) else (q == 27308582)) else (if q < 27613403 then (q == 27430874) else (if q < 27624714 then (q == 27613403) else (q == 27624714)))) else (if q < 27702262 then (if q < 27669618 then (q == 27650249) else (q == 27669618)) else (if q < 27741532 then (q == 27702262) else (if q < 27746604 then (q == 27741532) else (q == 27746604))))))) else (if q < 29006535 then (if q < 28306176 then (if q < 27990514 then (if q < 27888691 then (if q < 27823304 then (q == 27769511) else (q == 27823304)) else (if q < 27947415 then (q == 27888691) else (q == 27947415))) else (if q < 28185159 then (if q < 28105746 then (q == 27990514) else (q == 28105746)) else (if q < 28246087 then (q == 28185159) else (if q < 28299121 then (q == 28246087) else (q == 28299121))))) else (if q < 28416234 then (if q < 28336289 then (if q < 28307532 then (q == 28306176) else (q == 28307532)) else (if q < 28362905 then (q == 28336289) else (q == 28362905))) else (if q < 28517046 then (if q < 28439947 then (q == 28416234) else (q == 28439947)) else (if q < 28641592 then (q == 28517046) else (if q < 28835692 then (q == 28641592) else (q == 28835692)))))) else (if q < 29395332 then (if q < 29098166 then (if q < 29061320 then (if q < 29055067 then (q == 29006535) else (q == 29055067)) else (if q < 29083824 then (q == 29061320) else (q == 29083824))) else (if q < 29215927 then (if q < 29107080 then (q == 29098166) else (q == 29107080)) else (if q < 29232609 then (q == 29215927) else (if q < 29351789 then (q == 29232609) else (q == 29351789))))) else (if q < 29753427 then (if q < 29543123 then (if q < 29397865 then (q == 29395332) else (q == 29397865)) else (if q < 29671164 then (q == 29543123) else (if q < 29708523 then (q == 29671164) else (q == 29708523)))) else (if q < 29790344 then (if q < 29762219 then (q == 29753427) else (q == 29762219)) else (if q < 29885741 then (q == 29790344) else (if q < 29964963 then (q == 29885741) else (q == 29964963)))))))) else (if q < 32166218 then (if q < 30815087 then (if q < 30555511 then (if q < 30228315 then (if q < 29980144 then (if q < 29972500 then (q == 29970766) else (q == 29972500)) else (if q < 30200774 then (q == 29980144) else (q == 30200774))) else (if q < 30418699 then (if q < 30329896 then (q == 30228315) else (q == 30329896)) else (if q < 30502984 then (q == 30418699) else (if q < 30531741 then (q == 30502984) else (q == 30531741))))) else (if q < 30712265 then (if q < 30592139 then (if q < 30558846 then (q == 30555511) else (q == 30558846)) else (if q < 30593085 then (q == 30592139) else (q == 30593085))) else (if q < 30720911 then (if q < 30718301 then (q == 30712265) else (q == 30718301)) else (if q < 30765815 then (q == 30720911) else (if q < 30802683 then (q == 30765815) else (q == 30802683)))))) else (if q < 31340620 then (if q < 31122695 then (if q < 30984888 then (if q < 30886042 then (q == 30815087) else (q == 30886042)) else (if q < 30993393 then (q == 30984888) else (q == 30993393))) else (if q < 31182118 then (if q < 31142283 then (q == 31122695) else (q == 31142283)) else (if q < 31219286 then (q == 31182118) else (if q < 31339674 then (q == 31219286) else (q == 31339674))))) else (if q < 31614962 then (if q < 31428061 then (if q < 31342284 then (q == 31340620) else (q == 31342284)) else (if q < 31435598 then (q == 31428061) else (if q < 31562622 then (q == 31435598) else (q == 31562622)))) else (if q < 31874153 then (if q < 31866616 then (q == 31614962) else (q == 31866616)) else (if q < 31889818 then (q == 31874153) else (if q < 31966821 then (q == 31889818) else (q == 31966821))))))) else (if q < 32951879 then (if q < 32586936 then (if q < 32288688 then (if q < 32269093 then (if q < 32195306 then (q == 32166218) else (q == 32195306)) else (if q < 32281633 then (q == 32269093) else (q == 32281633))) else (if q < 32407868 then (if q < 32312124 then (q == 32288688) else (q == 32312124)) else (if q < 32447986 then (q == 32407868) else (if q < 32522502 then (q == 32447986) else (q == 32522502))))) else (if q < 32787591 then (if q < 32639320 then (if q < 32624104 then (q == 32586936) else (q == 32624104)) else (if q < 32645216 then (q == 32639320) else (if q < 32732806 then (q == 32645216) else (q == 32732806)))) else (if q < 32796074 then (if q < 32788537 then (q == 32787591) else (q == 32788537)) else (if q < 32818298 then (q == 32796074) else (if q < 32886541 then (q == 32818298) else (q == 32886541)))))) else (if q < 33376745 then (if q < 33078060 then (if q < 33029168 then (if q < 33010539 then (q == 32951879) else (q == 33010539)) else (if q < 33036223 then (q == 33029168) else (q == 33036223))) else (if q < 33281481 then (if q < 33083771 then (q == 33078060) else (q == 33083771)) else (if q < 33337735 then (q == 33281481) else (if q < 33371639 then (q == 33337735) else (q == 33371639))))) else (if q < 33744731 then (if q < 33516615 then (if q < 33414738 then (q == 33376745) else (q == 33414738)) else (if q < 33612012 then (q == 33516615) else (if q < 33698771 then (q == 33612012) else (q == 33698771)))) else (if q < 33868253 then (if q < 33808462 then (q == 33744731) else (q == 33808462)) else (if q < 33928144 then (q == 33868253) else (if q < 34005692 then (q == 33928144) else (q == 34005692))))))))) else (if q < 38032546 then (if q < 35775453 then (if q < 34853532 then (if q < 34491677 then (if q < 34414977 then (if q < 34279115 then (if q < 34183286 then (q == 34050034) else (q == 34183286)) else (if q < 34389133 then (q == 34279115) else (q == 34389133))) else (if q < 34477085 then (if q < 34438536 then (q == 34414977) else (q == 34438536)) else (if q < 34484140 then (q == 34477085) else (if q < 34488589 then (q == 34484140) else (q == 34488589))))) else (if q < 34606311 then (if q < 34541358 then (if q < 34492266 then (q == 34491677) else (q == 34492266)) else (if q < 34549517 then (q == 34541358) else (q == 34549517))) else (if q < 34711159 then (if q < 34615788 then (q == 34606311) else (q == 34615788)) else (if q < 34719664 then (q == 34711159) else (if q < 34819556 then (q == 34719664) else (q == 34819556)))))) else (if q < 35291503 then (if q < 35105207 then (if q < 34930821 then (if q < 34868554 then (q == 34853532) else (q == 34868554)) else (if q < 34975905 then (q == 34930821) else (q == 34975905))) else (if q < 35164630 then (if q < 35161869 then (q == 35105207) else (q == 35161869)) else (if q < 35248472 then (q == 35164630) else (if q < 35288893 then (q == 35248472) else (q == 35288893))))) else (if q < 35600424 then (if q < 35365290 then (if q < 35309965 then (q == 35291503) else (q == 35309965)) else (if q < 35410510 then (q == 35365290) else (if q < 35504065 then (q == 35410510) else (q == 35504065)))) else (if q < 35618699 then (if q < 35616089 then (q == 35600424) else (q == 35616089)) else (if q < 35701295 then (q == 35618699) else (if q < 35723440 then (q == 35701295) else (q == 35723440))))))) else (if q < 37024341 then (if q < 36378738 then (if q < 36011953 then (if q < 35912165 then (if q < 35852742 then (q == 35775453) else (q == 35852742)) else (if q < 35940183 then (q == 35912165) else (q == 35940183))) else (if q < 36134139 then (if q < 36063705 then (q == 36011953) else (q == 36063705)) else (if q < 36174257 then (q == 36134139) else (if q < 36356124 then (q == 36174257) else (q == 36356124))))) else (if q < 36627728 then (if q < 36522345 then (if q < 36472942 then (q == 36378738) else (q == 36472942)) else (if q < 36569448 then (q == 36522345) else (if q < 36612812 then (q == 36569448) else (q == 36612812)))) else (if q < 36678150 then (if q < 36633326 then (q == 36627728) else (q == 36633326)) else (if q < 36736810 then (q == 36678150) else (if q < 36800810 then (q == 36736810) else (q == 36800810)))))) else (if q < 37375263 then (if q < 37171357 then (if q < 37066283 then (if q < 37064006 then (q == 37024341) else (q == 37064006)) else (if q < 37106113 then (q == 37066283) else (q == 37106113))) else (if q < 37316983 then (if q < 37300659 then (q == 37171357) else (q == 37300659)) else (if q < 37332281 then (q == 37316983) else (if q < 37360082 then (q == 37332281) else (q == 37360082))))) else (if q < 37645714 then (if q < 37534733 then (if q < 37471056 then (q == 37375263) else (q == 37471056)) else (if q < 37548345 then (q == 37534733) else (if q < 37594524 then (q == 37548345) else (q == 37594524)))) else (if q < 37813818 then (if q < 37693317 then (q == 37645714) else (q == 37693317)) else (if q < 37910656 then (q == 37813818) else (if q < 37988204 then (q == 37910656) else (q == 37988204)))))))) else (if q < 40140557 then (if q < 38991332 then (if q < 38579803 then (if q < 38344669 then (if q < 38217948 then (if q < 38141248 then (q == 38032546) else (q == 38141248)) else (if q < 38342059 then (q == 38217948) else (q == 38342059))) else (if q < 38471101 then (if q < 38439933 then (q == 38344669) else (q == 38439933)) else (if q < 38498736 then (q == 38471101) else (if q < 38532029 then (q == 38498736) else (q == 38532029))))) else (if q < 38735739 then (if q < 38702176 then (if q < 38658191 then (q == 38579803) else (q == 38658191)) else (if q < 38705705 then (q == 38702176) else (q == 38705705))) else (if q < 38780081 then (if q < 38764900 then (q == 38735739) else (q == 38764900)) else (if q < 38823180 then (q == 38780081) else (if q < 38825932 then (q == 38823180) else (q == 38825932)))))) else (if q < 39393022 then (if q < 39230336 then (if q < 39036236 then (if q < 38996262 then (q == 38991332) else (q == 38996262)) else (if q < 39218636 then (q == 39036236) else (q == 39218636))) else (if q < 39261735 then (if q < 39255309 then (q == 39230336) else (q == 39255309)) else (if q < 39279564 then (q == 39261735) else (if q < 39292477 then (q == 39279564) else (q == 39292477))))) else (if q < 39683807 then (if q < 39452321 then (if q < 39449711 then (q == 39393022) else (q == 39449711)) else (if q < 39501724 then (q == 39452321) else (if q < 39612705 then (q == 39501724) else (q == 39612705)))) else (if q < 39994465 then (if q < 39789976 then (q == 39683807) else (q == 39789976)) else (if q < 40040012 then (q == 39994465) else (if q < 40106108 then (q == 40040012) else (q == 40106108))))))) else (if q < 41487929 then (if q < 40727481 then (if q < 40582545 then (if q < 40227998 then (if q < 40183656 then (q == 40140557) else (q == 40183656)) else (if q < 40431342 then (q == 40227998) else (q == 40431342))) else (if q < 40666553 then (if q < 40615838 then (q == 40582545) else (q == 40615838)) else (if q < 40672696 then (q == 40666553) else (if q < 40718407 then (q == 40672696) else (q == 40718407))))) else (if q < 41006853 then (if q < 40789514 then (if q < 40742000 then (q == 40727481) else (q == 40742000)) else (if q < 40897628 then (q == 40789514) else (if q < 40909741 then (q == 40897628) else (q == 40909741)))) else (if q < 41156962 then (if q < 41088625 then (q == 41006853) else (q == 41088625)) else (if q < 41197327 then (q == 41156962) else (if q < 41363373 then (q == 41197327) else (q == 41363373)))))) else (if q < 41922129 then (if q < 41628226 then (if q < 41588474 then (if q < 41551902 then (q == 41487929) else (q == 41551902)) else (if q < 41594933 then (q == 41588474) else (q == 41594933))) else (if q < 41754388 then (if q < 41638661 then (q == 41628226) else (q == 41638661)) else (if q < 41836160 then (q == 41754388) else (if q < 41879259 then (q == 41836160) else (q == 41879259))))) else (if q < 42651049 then (if q < 42189917 then (if q < 42078883 then (q == 41922129) else (q == 42078883)) else (if q < 42375761 then (q == 42189917) else (if q < 42481248 then (q == 42375761) else (q == 42481248)))) else (if q < 42756505 then (if q < 42659554 then (q == 42651049) else (q == 42659554)) else (if q < 42808444 then (q == 42756505) else (if q < 42811290 then (q == 42808444) else (q == 42811290)))))))))) else (if q < 53789982 then (if q < 47558432 then (if q < 45214200 then (if q < 43889120 then (if q < 43555979 then (if q < 43202305 then (if q < 43018748 then (if q < 42981580 then (q == 42973844) else (q == 42981580)) else (if q < 43101759 then (q == 43018748) else (q == 43101759))) else (if q < 43237821 then (if q < 43228783 then (q == 43202305) else (q == 43228783)) else (if q < 43284077 then (q == 43237821) else (if q < 43540314 then (q == 43284077) else (q == 43540314))))) else (if q < 43721379 then (if q < 43595217 then (if q < 43561924 then (q == 43555979) else (q == 43561924)) else (if q < 43635711 then (q == 43595217) else (q == 43635711))) else (if q < 43768893 then (if q < 43766283 then (q == 43721379) else (q == 43766283)) else (if q < 43774486 then (q == 43768893) else (if q < 43823678 then (q == 43774486) else (q == 43823678)))))) else (if q < 44648099 then (if q < 44444678 then (if q < 44114147 then (if q < 43985356 then (q == 43889120) else (q == 43985356)) else (if q < 44342752 then (q == 44114147) else (q == 44342752))) else (if q < 44552702 then (if q < 44462235 then (q == 44444678) else (q == 44462235)) else (if q < 44565057 then (q == 44552702) else (if q < 44618040 then (q == 44565057) else (q == 44618040))))) else (if q < 44883233 then (if q < 44700919 then (if q < 44676700 then (q == 44648099) else (q == 44676700)) else (if q < 44734858 then (q == 44700919) else (if q < 44743363 then (q == 44734858) else (q == 44743363)))) else (if q < 45003896 then (if q < 44892253 then (q == 44883233) else (q == 44892253)) else (if q < 45139474 then (q == 45003896) else (if q < 45169296 then (q == 45139474) else (q == 45169296))))))) else (if q < 46324980 then (if q < 45790669 then (if q < 45474623 then (if q < 45433273 then (if q < 45312592 then (q == 45214200) else (q == 45312592)) else (if q < 45448454 then (q == 45433273) else (q == 45448454))) else (if q < 45577445 then (if q < 45534414 then (q == 45474623) else (q == 45534414)) else (if q < 45639788 then (q == 45577445) else (if q < 45755751 then (q == 45639788) else (q == 45755751))))) else (if q < 46061395 then (if q < 45887009 then (if q < 45805154 then (q == 45790669) else (q == 45805154)) else (if q < 45904641 then (q == 45887009) else (q == 45904641))) else (if q < 46157838 then (if q < 46081138 then (q == 46061395) else (q == 46081138)) else (if q < 46197956 then (q == 46157838) else (if q < 46281949 then (q == 46197956) else (q == 46281949)))))) else (if q < 46896371 then (if q < 46642066 then (if q < 46615090 then (if q < 46519693 then (q == 46324980) else (q == 46519693)) else (if q < 46636511 then (q == 46615090) else (q == 46636511))) else (if q < 46701849 then (if q < 46652176 then (q == 46642066) else (q == 46652176)) else (if q < 46760509 then (q == 46701849) else (if q < 46808930 then (q == 46760509) else (q == 46808930))))) else (if q < 47334926 then (if q < 46976126 then (if q < 46964092 then (q == 46896371) else (q == 46964092)) else (if q < 47087705 then (q == 46976126) else (if q < 47170226 then (q == 47087705) else (q == 47170226)))) else (if q < 47441614 then (if q < 47389601 then (q == 47334926) else (q == 47389601)) else (if q < 47500757 then (q == 47441614) else (if q < 47544436 then (q == 47500757) else (q == 47544436)))))))) else (if q < 49813675 then (if q < 48630611 then (if q < 48100093 then (if q < 47722742 then (if q < 47711627 then (if q < 47618223 then (q == 47558432) else (q == 47618223)) else (if q < 47714237 then (q == 47711627) else (q == 47714237))) else (if q < 47756998 then (if q < 47729866 then (q == 47722742) else (q == 47729866)) else (if q < 47772897 then (q == 47756998) else (if q < 47871632 then (q == 47772897) else (q == 47871632))))) else (if q < 48365758 then (if q < 48256847 then (if q < 48164947 then (q == 48100093) else (q == 48164947)) else (if q < 48291971 then (q == 48256847) else (q == 48291971))) else (if q < 48504533 then (if q < 48427190 then (q == 48365758) else (q == 48427190)) else (if q < 48603502 then (q == 48504533) else (if q < 48619167 then (q == 48603502) else (q == 48619167)))))) else (if q < 49254035 then (if q < 49059935 then (if q < 48837518 then (if q < 48725875 then (q == 48630611) else (q == 48725875)) else (if q < 48865745 then (q == 48837518) else (q == 48865745))) else (if q < 49159544 then (if q < 49137217 then (q == 49059935) else (q == 49137217)) else (if q < 49174725 then (q == 49159544) else (if q < 49177335 then (q == 49174725) else (q == 49177335))))) else (if q < 49613280 then (if q < 49378146 then (if q < 49277274 then (q == 49254035) else (q == 49277274)) else (if q < 49473410 then (q == 49378146) else (if q < 49525423 then (q == 49473410) else (q == 49525423)))) else (if q < 49738263 then (if q < 49615890 then (q == 49613280) else (q == 49615890)) else (if q < 49739888 then (q == 49738263) else (if q < 49787666 then (q == 49739888) else (q == 49787666))))))) else (if q < 51472726 then (if q < 50597602 then (if q < 50067084 then (if q < 49952450 then (if q < 49898647 then (q == 49813675) else (q == 49898647)) else (if q < 50024809 then (q == 49952450) else (q == 50024809))) else (if q < 50485798 then (if q < 50072323 then (q == 50067084) else (q == 50072323)) else (if q < 50535201 then (q == 50485798) else (if q < 50537811 then (q == 50535201) else (q == 50537811))))) else (if q < 50921470 then (if q < 50646182 then (if q < 50622642 then (q == 50597602) else (q == 50622642)) else (if q < 50826063 then (q == 50646182) else (if q < 50921327 then (q == 50826063) else (q == 50921327)))) else (if q < 51061197 then (if q < 50958638 then (q == 50921470) else (q == 50958638)) else (if q < 51221026 then (q == 51061197) else (if q < 51345137 then (q == 51221026) else (q == 51345137)))))) else (if q < 52233414 then (if q < 51933715 then (if q < 51705254 then (if q < 51483269 then (q == 51472726) else (q == 51483269)) else (if q < 51706173 then (q == 51705254) else (q == 51706173))) else (if q < 52039314 then (if q < 51983118 then (q == 51933715) else (q == 51983118)) else (if q < 52094099 then (q == 52039314) else (if q < 52230804 then (q == 52094099) else (q == 52230804))))) else (if q < 53005279 then (if q < 52452789 then (if q < 52384568 then (q == 52233414) else (q == 52384568)) else (if q < 52793054 then (q == 52452789) else (if q < 52823123 then (q == 52793054) else (q == 52823123)))) else (if q < 53154090 then (if q < 53042447 then (q == 53005279) else (q == 53042447)) else (if q < 53678721 then (q == 53154090) else (if q < 53745044 then (q == 53678721) else (q == 53745044))))))))) else (if q < 60558900 then (if q < 57447756 then (if q < 55651517 then (if q < 54628694 then (if q < 54017667 then (if q < 53900706 then (if q < 53847866 then (q == 53789982) else (q == 53847866)) else (if q < 54007321 then (q == 53900706) else (q == 54007321))) else (if q < 54175062 then (if q < 54054835 then (q == 54017667) else (q == 54054835)) else (if q < 54468377 then (q == 54175062) else (if q < 54595401 then (q == 54468377) else (q == 54595401))))) else (if q < 54922597 then (if q < 54903982 then (if q < 54802370 then (q == 54628694) else (q == 54802370)) else (if q < 54906932 then (q == 54903982) else (q == 54906932))) else (if q < 55440647 then (if q < 55237899 then (q == 54922597) else (q == 55237899)) else (if q < 55455238 then (q == 55440647) else (if q < 55480765 then (q == 55455238) else (q == 55480765)))))) else (if q < 56367080 then (if q < 56021826 then (if q < 55919320 then (if q < 55828853 then (q == 55651517) else (q == 55828853)) else (if q < 55984658 then (q == 55919320) else (q == 55984658))) else (if q < 56076611 then (if q < 56043318 then (q == 56021826) else (q == 56043318)) else (if q < 56202773 then (q == 56076611) else (if q < 56250287 then (q == 56202773) else (q == 56250287))))) else (if q < 56841241 then (if q < 56769361 then (if q < 56370514 then (q == 56367080) else (q == 56370514)) else (if q < 56805635 then (q == 56769361) else (if q < 56824146 then (q == 56805635) else (q == 56824146)))) else (if q < 56987791 then (if q < 56901032 then (q == 56841241) else (q == 56901032)) else (if q < 57099434 then (q == 56987791) else (if q < 57114615 then (q == 57099434) else (q == 57114615))))))) else (if q < 58905109 then (if q < 58217278 then (if q < 57727556 then (if q < 57553170 then (if q < 57524456 then (q == 57447756) else (q == 57524456)) else (if q < 57648567 then (q == 57553170) else (q == 57648567))) else (if q < 57886311 then (if q < 57735326 then (q == 57727556) else (q == 57735326)) else (if q < 58000179 then (q == 57886311) else (if q < 58008684 then (q == 58000179) else (q == 58008684))))) else (if q < 58577913 then (if q < 58475091 then (if q < 58450889 then (q == 58217278) else (q == 58450889)) else (if q < 58536844 then (q == 58475091) else (if q < 58562532 then (q == 58536844) else (q == 58562532)))) else (if q < 58756219 then (if q < 58747714 then (q == 58577913) else (q == 58747714)) else (if q < 58808232 then (q == 58756219) else (if q < 58889444 then (q == 58808232) else (q == 58889444)))))) else (if q < 59901832 then (if q < 59198424 then (if q < 59096484 then (if q < 59001087 then (q == 58905109) else (q == 59001087)) else (if q < 59183243 then (q == 59096484) else (q == 59183243))) else (if q < 59463277 then (if q < 59423159 then (q == 59198424) else (q == 59423159)) else (if q < 59636979 then (q == 59463277) else (if q < 59811365 then (q == 59636979) else (q == 59811365))))) else (if q < 60195631 then (if q < 59967170 then (if q < 59923008 then (q == 59901832) else (q == 59923008)) else (if q < 60025830 then (q == 59967170) else (if q < 60170694 then (q == 60025830) else (q == 60170694)))) else (if q < 60210812 then (if q < 60204136 then (q == 60195631) else (q == 60204136)) else (if q < 60353026 then (q == 60210812) else (if q < 60503835 then (q == 60353026) else (q == 60503835)))))))) else (if q < 64714808 then (if q < 62177803 then (if q < 61506968 then (if q < 60773365 then (if q < 60649367 then (if q < 60646341 then (q == 60558900) else (q == 60646341)) else (if q < 60714705 then (q == 60649367) else (q == 60714705))) else (if q < 61084896 then (if q < 60823753 then (q == 60773365) else (q == 60823753)) else (if q < 61100561 then (q == 61084896) else (if q < 61430268 then (q == 61100561) else (q == 61430268))))) else (if q < 61658729 then (if q < 61618611 then (if q < 61571288 then (q == 61506968) else (q == 61571288)) else (if q < 61631079 then (q == 61618611) else (q == 61631079))) else (if q < 62006817 then (if q < 61868823 then (q == 61658729) else (q == 61868823)) else (if q < 62097284 then (q == 62006817) else (if q < 62162622 then (q == 62097284) else (q == 62162622)))))) else (if q < 63078996 then (if q < 62616358 then (if q < 62325256 then (if q < 62254503 then (q == 62177803) else (q == 62254503)) else (if q < 62519356 then (q == 62325256) else (q == 62519356))) else (if q < 62790744 then (if q < 62738731 then (q == 62616358) else (q == 62738731)) else (if q < 63019205 then (q == 62790744) else (if q < 63072791 then (q == 63019205) else (q == 63072791))))) else (if q < 63826531 then (if q < 63538279 then (if q < 63266891 then (q == 63078996) else (q == 63266891)) else (if q < 63625720 then (q == 63538279) else (if q < 63702420 then (q == 63625720) else (q == 63702420)))) else (if q < 64186648 then (if q < 64064275 then (q == 63826531) else (q == 64064275)) else (if q < 64486347 then (q == 64186648) else (if q < 64520708 then (q == 64486347) else (q == 64520708))))))) else (if q < 70789777 then (if q < 68172253 then (if q < 66270600 then (if q < 64986196 then (if q < 64934183 then (q == 64714808) else (q == 64934183)) else (if q < 65233882 then (q == 64986196) else (q == 65233882))) else (if q < 67018135 then (if q < 66681799 then (q == 66270600) else (q == 66681799)) else (if q < 67055303 then (q == 67018135) else (if q < 67733698 then (q == 67055303) else (q == 67733698))))) else (if q < 69094174 then (if q < 68481233 then (if q < 68466052 then (q == 68172253) else (q == 68466052)) else (if q < 68503220 then (q == 68481233) else (if q < 68919788 then (q == 68503220) else (q == 68919788)))) else (if q < 69841709 then (if q < 69250755 then (q == 69094174) else (q == 69250755)) else (if q < 69929150 then (q == 69841709) else (if q < 70367705 then (q == 69929150) else (q == 70367705)))))) else (if q < 73824221 then (if q < 72448564 then (if q < 71289626 then (if q < 71000647 then (q == 70789777) else (q == 71000647)) else (if q < 71537312 then (q == 71289626) else (q == 71537312))) else (if q < 72902300 then (if q < 72463745 then (q == 72448564) else (q == 72463745)) else (if q < 72985229 then (q == 72902300) else (if q < 73196099 then (q == 72985229) else (q == 73196099))))) else (if q < 75272138 then (if q < 74350217 then (if q < 73911662 then (q == 73824221) else (q == 73911662)) else (if q < 74659197 then (q == 74350217) else (if q < 75097752 then (q == 74659197) else (q == 75097752)))) else (if q < 76019673 then (if q < 75519824 then (q == 75272138) else (q == 75519824)) else (if q < 76967741 then (q == 76019673) else (if q < 77715276 then (q == 76967741) else (q == 77715276))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up2 : scan (rejectedDemand queries 239061468 656109 hit2) (upCost.drop 0) 2 82621742 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk0 : scan (hit2) (downCost.drop 21) 2 77715276 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk1 : scan (hit2) (downCost.drop 21) 1 58183323 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk2 : scan (hit2) (downCost.drop 20) 2 77715276 0 = false := by
  change scan (hit2) (19531953 :: downCost.drop 21) 2 77715276 0 = false
  exact scan_reassemble (hit2) 19531953 (downCost.drop 21) 2 77715276 0
    (by decide) (by decide) down2Chunk0 down2Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk3 : scan (hit2) (downCost.drop 20) 1 58482842 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk4 : scan (hit2) (downCost.drop 19) 2 77715276 0 = false := by
  change scan (hit2) (19232434 :: downCost.drop 20) 2 77715276 0 = false
  exact scan_reassemble (hit2) 19232434 (downCost.drop 20) 2 77715276 0
    (by decide) (by decide) down2Chunk2 down2Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk5 : scan (hit2) (downCost.drop 19) 1 58974295 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk6 : scan (hit2) (downCost.drop 18) 2 77715276 0 = false := by
  change scan (hit2) (18740981 :: downCost.drop 19) 2 77715276 0 = false
  exact scan_reassemble (hit2) 18740981 (downCost.drop 19) 2 77715276 0
    (by decide) (by decide) down2Chunk4 down2Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk7 : scan (hit2) (downCost.drop 18) 1 59519631 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk8 : scan (hit2) (downCost.drop 17) 2 77715276 0 = false := by
  change scan (hit2) (18195645 :: downCost.drop 18) 2 77715276 0 = false
  exact scan_reassemble (hit2) 18195645 (downCost.drop 18) 2 77715276 0
    (by decide) (by decide) down2Chunk6 down2Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk9 : scan (hit2) (downCost.drop 17) 1 59714037 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk10 : scan (hit2) (downCost.drop 16) 2 77715276 0 = false := by
  change scan (hit2) (18001239 :: downCost.drop 17) 2 77715276 0 = false
  exact scan_reassemble (hit2) 18001239 (downCost.drop 17) 2 77715276 0
    (by decide) (by decide) down2Chunk8 down2Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk11 : scan (hit2) (downCost.drop 16) 1 60787288 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk12 : scan (hit2) (downCost.drop 15) 2 77715276 0 = false := by
  change scan (hit2) (16927988 :: downCost.drop 16) 2 77715276 0 = false
  exact scan_reassemble (hit2) 16927988 (downCost.drop 16) 2 77715276 0
    (by decide) (by decide) down2Chunk10 down2Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk13 : scan (hit2) (downCost.drop 15) 1 61023224 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk14 : scan (hit2) (downCost.drop 14) 2 77715276 0 = false := by
  change scan (hit2) (16692052 :: downCost.drop 15) 2 77715276 0 = false
  exact scan_reassemble (hit2) 16692052 (downCost.drop 15) 2 77715276 0
    (by decide) (by decide) down2Chunk12 down2Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk15 : scan (hit2) (downCost.drop 14) 1 61517601 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk16 : scan (hit2) (downCost.drop 13) 2 77715276 0 = false := by
  change scan (hit2) (16197675 :: downCost.drop 14) 2 77715276 0 = false
  exact scan_reassemble (hit2) 16197675 (downCost.drop 14) 2 77715276 0
    (by decide) (by decide) down2Chunk14 down2Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk17 : scan (hit2) (downCost.drop 13) 1 61776354 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk18 : scan (hit2) (downCost.drop 12) 2 77715276 0 = false := by
  change scan (hit2) (15938922 :: downCost.drop 13) 2 77715276 0 = false
  exact scan_reassemble (hit2) 15938922 (downCost.drop 13) 2 77715276 0
    (by decide) (by decide) down2Chunk16 down2Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk19 : scan (hit2) (downCost.drop 12) 1 63500855 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk20 : scan (hit2) (downCost.drop 11) 2 77715276 0 = false := by
  change scan (hit2) (14214421 :: downCost.drop 12) 2 77715276 0 = false
  exact scan_reassemble (hit2) 14214421 (downCost.drop 12) 2 77715276 0
    (by decide) (by decide) down2Chunk18 down2Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk21 : scan (hit2) (downCost.drop 11) 1 65546080 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk22 : scan (hit2) (downCost.drop 10) 2 77715276 0 = false := by
  change scan (hit2) (12169196 :: downCost.drop 11) 2 77715276 0 = false
  exact scan_reassemble (hit2) 12169196 (downCost.drop 11) 2 77715276 0
    (by decide) (by decide) down2Chunk20 down2Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk23 : scan (hit2) (downCost.drop 10) 1 66305515 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk24 : scan (hit2) (downCost.drop 9) 2 77715276 0 = false := by
  change scan (hit2) (11409761 :: downCost.drop 10) 2 77715276 0 = false
  exact scan_reassemble (hit2) 11409761 (downCost.drop 10) 2 77715276 0
    (by decide) (by decide) down2Chunk22 down2Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk25 : scan (hit2) (downCost.drop 9) 1 66700601 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk26 : scan (hit2) (downCost.drop 8) 2 77715276 0 = false := by
  change scan (hit2) (11014675 :: downCost.drop 9) 2 77715276 0 = false
  exact scan_reassemble (hit2) 11014675 (downCost.drop 9) 2 77715276 0
    (by decide) (by decide) down2Chunk24 down2Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk27 : scan (hit2) (downCost.drop 8) 1 67522422 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk28 : scan (hit2) (downCost.drop 7) 2 77715276 0 = false := by
  change scan (hit2) (10192854 :: downCost.drop 8) 2 77715276 0 = false
  exact scan_reassemble (hit2) 10192854 (downCost.drop 8) 2 77715276 0
    (by decide) (by decide) down2Chunk26 down2Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk29 : scan (hit2) (downCost.drop 7) 1 68837060 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk30 : scan (hit2) (downCost.drop 6) 2 77715276 0 = false := by
  change scan (hit2) (8878216 :: downCost.drop 7) 2 77715276 0 = false
  exact scan_reassemble (hit2) 8878216 (downCost.drop 7) 2 77715276 0
    (by decide) (by decide) down2Chunk28 down2Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk31 : scan (hit2) (downCost.drop 6) 1 69297868 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk32 : scan (hit2) (downCost.drop 5) 2 77715276 0 = false := by
  change scan (hit2) (8417408 :: downCost.drop 6) 2 77715276 0 = false
  exact scan_reassemble (hit2) 8417408 (downCost.drop 6) 2 77715276 0
    (by decide) (by decide) down2Chunk30 down2Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk33 : scan (hit2) (downCost.drop 5) 1 71780049 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk34 : scan (hit2) (downCost.drop 4) 2 77715276 0 = false := by
  change scan (hit2) (5935227 :: downCost.drop 5) 2 77715276 0 = false
  exact scan_reassemble (hit2) 5935227 (downCost.drop 5) 2 77715276 0
    (by decide) (by decide) down2Chunk32 down2Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk35 : scan (hit2) (downCost.drop 4) 1 73418984 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk36 : scan (hit2) (downCost.drop 3) 2 77715276 0 = false := by
  change scan (hit2) (4296292 :: downCost.drop 4) 2 77715276 0 = false
  exact scan_reassemble (hit2) 4296292 (downCost.drop 4) 2 77715276 0
    (by decide) (by decide) down2Chunk34 down2Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk37 : scan (hit2) (downCost.drop 3) 1 75176818 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk38 : scan (hit2) (downCost.drop 2) 2 77715276 0 = false := by
  change scan (hit2) (2538458 :: downCost.drop 3) 2 77715276 0 = false
  exact scan_reassemble (hit2) 2538458 (downCost.drop 3) 2 77715276 0
    (by decide) (by decide) down2Chunk36 down2Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk39 : scan (hit2) (downCost.drop 2) 1 77059167 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk40 : scan (hit2) (downCost.drop 1) 2 77715276 0 = false := by
  change scan (hit2) (656109 :: downCost.drop 2) 2 77715276 0 = false
  exact scan_reassemble (hit2) 656109 (downCost.drop 2) 2 77715276 0
    (by decide) (by decide) down2Chunk38 down2Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk41 : scan (hit2) (downCost.drop 1) 1 77715276 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2 : scan (hit2) (downCost.drop 0) 2 77715276 0 = false := by
  change scan (hit2) (0 :: downCost.drop 1) 2 77715276 0 = false
  exact scan_reassemble (hit2) 0 (downCost.drop 1) 2 77715276 0
    (by decide) (by decide) down2Chunk40 down2Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 83277851 2 2 656109 5562575 downCost upCost queries hit2 downOrder upOrder qBound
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
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x y hx hy same lower upper q hq
  have ranks : y.card=1 ∨ y.card=2 := by omega
  rcases ranks with rank1 | rank2
  · exact row1 x y hx hy (by omega) rank1 hq
  · exact row2 x y hx hy (by omega) rank2 hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := SparseExchangePoints.answer
