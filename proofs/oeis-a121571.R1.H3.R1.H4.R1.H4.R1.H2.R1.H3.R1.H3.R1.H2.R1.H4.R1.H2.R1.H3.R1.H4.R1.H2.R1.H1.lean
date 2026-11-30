import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 253414103+93607380 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 30826949 then (if q < 24122279 then (if q < 21544140 then (if q < 20284365 then (if q < 19793472 then (if q < 19499860 then (if q < 19361329 then (if q < 19262139 then (if q < 19227470 then (q == 19126801) else (if q < 19243619 then (q == 19227470) else (q == 19243619))) else (if q < 19293135 then (q == 19262139) else (if q < 19358521 then (q == 19293135) else (q == 19358521)))) else (if q < 19460331 then (if q < 19383042 then (q == 19361329) else (if q < 19433651 then (q == 19383042) else (q == 19433651))) else (if q < 19472972 then (q == 19460331) else (if q < 19492323 then (q == 19472972) else (q == 19492323))))) else (if q < 19694983 then (if q < 19589790 then (if q < 19511060 then (q == 19499860) else (if q < 19526992 then (q == 19511060) else (q == 19526992))) else (if q < 19611503 then (q == 19589790) else (if q < 19643771 then (q == 19611503) else (q == 19643771)))) else (if q < 19716434 then (if q < 19697090 then (q == 19694983) else (if q < 19697593 then (q == 19697090) else (q == 19697593))) else (if q < 19725762 then (q == 19716434) else (if q < 19765634 then (q == 19725762) else (q == 19765634)))))) else (if q < 20031065 then (if q < 19942034 then (if q < 19866278 then (if q < 19808733 then (q == 19793472) else (if q < 19844201 then (q == 19808733) else (q == 19844201))) else (if q < 19919422 then (q == 19866278) else (if q < 19936433 then (q == 19919422) else (q == 19936433)))) else (if q < 20011397 then (if q < 19959836 then (q == 19942034) else (if q < 19963381 then (q == 19959836) else (q == 19963381))) else (if q < 20021933 then (q == 20011397) else (if q < 20028124 then (q == 20021933) else (q == 20028124))))) else (if q < 20130577 then (if q < 20080199 then (if q < 20040670 then (q == 20031065) else (if q < 20072662 then (q == 20040670) else (q == 20072662))) else (if q < 20108864 then (q == 20080199) else (if q < 20129934 then (q == 20108864) else (q == 20129934)))) else (if q < 20239858 then (if q < 20151963 then (q == 20130577) else (if q < 20201864 then (q == 20151963) else (q == 20201864))) else (if q < 20274527 then (if q < 20247395 then (q == 20239858) else (q == 20247395)) else (if q < 20276828 then (q == 20274527) else (q == 20276828))))))) else (if q < 20958977 then (if q < 20591736 then (if q < 20396008 then (if q < 20371107 then (if q < 20295539 then (q == 20284365) else (if q < 20361654 then (q == 20295539) else (q == 20361654))) else (if q < 20373717 then (q == 20371107) else (if q < 20391306 then (q == 20373717) else (q == 20391306)))) else (if q < 20473297 then (if q < 20414206 then (q == 20396008) else (if q < 20444625 then (q == 20414206) else (q == 20444625))) else (if q < 20512826 then (q == 20473297) else (if q < 20541007 then (q == 20512826) else (q == 20541007))))) else (if q < 20806438 then (if q < 20709478 then (if q < 20666957 then (q == 20591736) else (if q < 20707371 then (q == 20666957) else (q == 20707371))) else (if q < 20710056 then (q == 20709478) else (if q < 20710273 then (q == 20710056) else (q == 20710273)))) else (if q < 20881568 then (if q < 20877469 then (q == 20806438) else (if q < 20880079 then (q == 20877469) else (q == 20880079))) else (if q < 20931810 then (if q < 20908248 then (q == 20881568) else (q == 20908248)) else (if q < 20949399 then (q == 20931810) else (q == 20949399)))))) else (if q < 21164351 then (if q < 21101908 then (if q < 21031900 then (if q < 20966514 then (q == 20958977) else (if q < 21024363 then (q == 20966514) else (q == 21024363))) else (if q < 21040512 then (q == 21031900) else (if q < 21048764 then (q == 21040512) else (q == 21048764)))) else (if q < 21142900 then (if q < 21121252 then (q == 21101908) else (if q < 21142322 then (q == 21121252) else (q == 21142322))) else (if q < 21160842 then (q == 21142900) else (if q < 21161741 then (q == 21160842) else (q == 21161741))))) else (if q < 21376944 then (if q < 21294143 then (if q < 21210610 then (q == 21164351) else (if q < 21213551 then (q == 21210610) else (q == 21213551))) else (if q < 21296753 then (q == 21294143) else (if q < 21374042 then (q == 21296753) else (q == 21374042)))) else (if q < 21459314 then (if q < 21384350 then (q == 21376944) else (if q < 21457013 then (q == 21384350) else (q == 21457013))) else (if q < 21488587 then (if q < 21466851 then (q == 21459314) else (q == 21466851)) else (if q < 21493983 then (q == 21488587) else (q == 21493983)))))))) else (if q < 22676469 then (if q < 22114296 then (if q < 21809571 then (if q < 21679345 then (if q < 21594869 then (if q < 21556781 then (q == 21544140) else (if q < 21578494 then (q == 21556781) else (q == 21578494))) else (if q < 21629103 then (q == 21594869) else (if q < 21655783 then (q == 21629103) else (q == 21655783)))) else (if q < 21714049 then (if q < 21695312 then (q == 21679345) else (if q < 21706512 then (q == 21695312) else (q == 21706512))) else (if q < 21722444 then (q == 21714049) else (if q < 21722661 then (q == 21722444) else (q == 21722661))))) else (if q < 21978902 then (if q < 21889857 then (if q < 21819024 then (q == 21809571) else (if q < 21849443 then (q == 21819024) else (q == 21849443))) else (if q < 21892542 then (q == 21889857) else (if q < 21926827 then (q == 21892542) else (q == 21926827)))) else (if q < 22043645 then (if q < 21988924 then (q == 21978902) else (if q < 22039653 then (q == 21988924) else (q == 22039653))) else (if q < 22044288 then (q == 22043645) else (if q < 22047190 then (q == 22044288) else (q == 22047190)))))) else (if q < 22343328 then (if q < 22206849 then (if q < 22131885 then (if q < 22114874 then (q == 22114296) else (if q < 22124479 then (q == 22114874) else (q == 22124479))) else (if q < 22155288 then (q == 22131885) else (if q < 22176132 then (q == 22155288) else (q == 22176132)))) else (if q < 22241518 then (if q < 22214386 then (q == 22206849) else (if q < 22222998 then (q == 22214386) else (q == 22222998))) else (if q < 22309433 then (q == 22241518) else (if q < 22325386 then (q == 22309433) else (q == 22325386))))) else (if q < 22557106 then (if q < 22479239 then (if q < 22389332 then (q == 22343328) else (if q < 22476629 then (q == 22389332) else (q == 22476629))) else (if q < 22479817 then (q == 22479239) else (if q < 22556528 then (q == 22479817) else (q == 22556528)))) else (if q < 22569169 then (if q < 22565660 then (q == 22557106) else (if q < 22566559 then (q == 22565660) else (q == 22566559))) else (if q < 22608759 then (if q < 22607257 then (q == 22569169) else (q == 22607257)) else (if q < 22674362 then (q == 22608759) else (q == 22674362))))))) else (if q < 23489595 then (if q < 23059578 then (if q < 22898801 then (if q < 22791180 then (if q < 22726437 then (q == 22676469) else (if q < 22742060 then (q == 22726437) else (q == 22742060))) else (if q < 22821959 then (q == 22791180) else (if q < 22861831 then (q == 22821959) else (q == 22861831)))) else (if q < 22992057 then (if q < 22904930 then (q == 22898801) else (if q < 22923667 then (q == 22904930) else (q == 22923667))) else (if q < 23042786 then (q == 22992057) else (if q < 23056968 then (q == 23042786) else (q == 23056968))))) else (if q < 23226774 then (if q < 23136867 then (if q < 23109313 then (q == 23059578) else (if q < 23127262 then (q == 23109313) else (q == 23127262))) else (if q < 23161966 then (q == 23136867) else (if q < 23226131 then (q == 23161966) else (q == 23226131)))) else (if q < 23337774 then (if q < 23244651 then (q == 23226774) else (if q < 23297360 then (q == 23244651) else (q == 23297360))) else (if q < 23356294 then (if q < 23341033 then (q == 23337774) else (q == 23341033)) else (if q < 23424004 then (q == 23356294) else (q == 23424004)))))) else (if q < 23791245 then (if q < 23662303 then (if q < 23572396 then (if q < 23492205 then (q == 23489595) else (if q < 23569494 then (q == 23492205) else (q == 23569494))) else (if q < 23580950 then (q == 23572396) else (if q < 23646336 then (q == 23580950) else (q == 23646336)))) else (if q < 23739592 then (if q < 23689435 then (q == 23662303) else (if q < 23689652 then (q == 23689435) else (q == 23689652))) else (if q < 23748146 then (q == 23739592) else (if q < 23790321 then (q == 23748146) else (q == 23790321))))) else (if q < 24004445 then (if q < 23924546 then (if q < 23806470 then (q == 23791245) else (if q < 23856848 then (q == 23806470) else (q == 23856848))) else (if q < 23945893 then (q == 23924546) else (if q < 23973666 then (q == 23945893) else (q == 23973666)))) else (if q < 24023182 then (if q < 24010636 then (q == 24004445) else (if q < 24013577 then (q == 24010636) else (q == 24013577))) else (if q < 24062711 then (if q < 24055174 then (q == 24023182) else (q == 24055174)) else (if q < 24081287 then (q == 24062711) else (q == 24081287))))))))) else (if q < 26906179 then (if q < 25611615 then (if q < 24758171 then (if q < 24504885 then (if q < 24328485 then (if q < 24257039 then (if q < 24174354 then (q == 24122279) else (if q < 24239097 then (q == 24174354) else (q == 24239097))) else (if q < 24259941 then (q == 24257039) else (if q < 24309748 then (q == 24259941) else (q == 24309748)))) else (if q < 24427137 then (if q < 24356323 then (q == 24328485) else (if q < 24371584 then (q == 24356323) else (q == 24371584))) else (if q < 24499284 then (q == 24427137) else (if q < 24503986 then (q == 24499284) else (q == 24503986))))) else (if q < 24672081 then (if q < 24574248 then (if q < 24523519 then (q == 24504885) else (if q < 24538780 then (q == 24523519) else (q == 24538780))) else (if q < 24584784 then (q == 24574248) else (if q < 24649469 then (q == 24584784) else (q == 24649469)))) else (if q < 24692785 then (if q < 24674691 then (q == 24672081) else (if q < 24692568 then (q == 24674691) else (q == 24692568))) else (if q < 24693428 then (q == 24692785) else (if q < 24751980 then (q == 24693428) else (q == 24751980)))))) else (if q < 25132341 then (if q < 24871921 then (if q < 24802709 then (if q < 24761112 then (q == 24758171) else (if q < 24788950 then (q == 24761112) else (q == 24788950))) else (if q < 24810246 then (q == 24802709) else (if q < 24828822 then (q == 24810246) else (q == 24828822)))) else (if q < 25023024 then (if q < 24931911 then (q == 24871921) else (if q < 25007476 then (q == 24931911) else (q == 25007476))) else (if q < 25094253 then (q == 25023024) else (if q < 25103858 then (q == 25094253) else (q == 25103858))))) else (if q < 25421583 then (if q < 25251521 then (if q < 25193122 then (q == 25132341) else (if q < 25196063 then (q == 25193122) else (q == 25196063))) else (if q < 25272329 then (q == 25251521) else (if q < 25304765 then (q == 25272329) else (q == 25304765)))) else (if q < 25440320 then (if q < 25439525 then (q == 25421583) else (if q < 25440103 then (q == 25439525) else (q == 25440103))) else (if q < 25471099 then (if q < 25442930 then (q == 25440320) else (q == 25442930)) else (if q < 25536485 then (q == 25471099) else (q == 25536485))))))) else (if q < 26218634 then (if q < 25943598 then (if q < 25770559 then (if q < 25686472 then (if q < 25661857 then (q == 25611615) else (if q < 25664759 then (q == 25661857) else (q == 25664759))) else (if q < 25704956 then (q == 25686472) else (if q < 25705173 then (q == 25704956) else (q == 25705173)))) else (if q < 25831955 then (if q < 25773461 then (q == 25770559) else (if q < 25776402 then (q == 25773461) else (q == 25776402))) else (if q < 25875054 then (q == 25831955) else (if q < 25940657 then (q == 25875054) else (q == 25940657))))) else (if q < 26029702 then (if q < 26001023 then (if q < 25947201 then (q == 25943598) else (if q < 25971436 then (q == 25947201) else (q == 25971436))) else (if q < 26019864 then (q == 26001023) else (if q < 26022165 then (q == 26019864) else (q == 26022165)))) else (if q < 26114397 then (if q < 26097386 then (q == 26029702) else (if q < 26106991 then (q == 26097386) else (q == 26106991))) else (if q < 26205510 then (if q < 26141345 then (q == 26114397) else (q == 26141345)) else (if q < 26206088 then (q == 26205510) else (q == 26206088)))))) else (if q < 26587795 then (if q < 26434007 then (if q < 26276739 then (if q < 26224030 then (q == 26218634) else (if q < 26258163 then (q == 26224030) else (q == 26258163))) else (if q < 26314827 then (q == 26276739) else (if q < 26412294 then (q == 26314827) else (q == 26412294)))) else (if q < 26455393 then (if q < 26452491 then (q == 26434007) else (if q < 26452708 then (q == 26452491) else (q == 26452708))) else (if q < 26551775 then (q == 26455393) else (if q < 26580258 then (q == 26551775) else (q == 26580258))))) else (if q < 26769700 then (if q < 26694736 then (if q < 26622589 then (q == 26587795) else (if q < 26677147 then (q == 26622589) else (q == 26677147))) else (if q < 26699438 then (q == 26694736) else (if q < 26718971 then (q == 26699438) else (q == 26718971)))) else (if q < 26844343 then (if q < 26777237 then (q == 26769700) else (if q < 26785849 then (q == 26777237) else (q == 26785849))) else (if q < 26887442 then (if q < 26844921 then (q == 26844343) else (q == 26844921)) else (if q < 26888237 then (q == 26887442) else (q == 26888237)))))))) else (if q < 28783247 then (if q < 27789625 then (if q < 27388574 then (if q < 27183509 then (if q < 27042090 then (if q < 26953045 then (q == 26906179) else (if q < 27039480 then (q == 26953045) else (q == 27039480))) else (if q < 27109774 then (q == 27042090) else (if q < 27119379 then (q == 27109774) else (q == 27119379)))) else (if q < 27279872 then (if q < 27218476 then (q == 27183509) else (if q < 27239320 then (q == 27218476) else (q == 27239320))) else (if q < 27327793 then (q == 27279872) else (if q < 27335330 then (q == 27327793) else (q == 27335330))))) else (if q < 27628848 then (if q < 27467781 then (if q < 27406516 then (q == 27388574) else (if q < 27424682 then (q == 27406516) else (q == 27424682))) else (if q < 27554908 then (q == 27467781) else (if q < 27600183 then (q == 27554908) else (q == 27600183)))) else (if q < 27672164 then (if q < 27634977 then (q == 27628848) else (if q < 27671947 then (q == 27634977) else (q == 27671947))) else (if q < 27770281 then (if q < 27762744 then (q == 27672164) else (q == 27762744)) else (if q < 27788982 then (q == 27770281) else (q == 27788982)))))) else (if q < 28310997 then (if q < 27986855 then (if q < 27881924 then (if q < 27857309 then (q == 27789625) else (if q < 27860211 then (q == 27857309) else (q == 27860211))) else (if q < 27900625 then (q == 27881924) else (if q < 27968014 then (q == 27900625) else (q == 27968014)))) else (if q < 28230257 then (if q < 28027407 then (q == 27986855) else (if q < 28225154 then (q == 28027407) else (q == 28225154))) else (if q < 28292260 then (q == 28230257) else (if q < 28302443 then (q == 28292260) else (q == 28302443))))) else (if q < 28487397 then (if q < 28400962 then (if q < 28347718 then (q == 28310997) else (if q < 28354096 then (q == 28347718) else (q == 28354096))) else (if q < 28419482 then (q == 28400962) else (if q < 28419699 then (q == 28419482) else (q == 28419699)))) else (if q < 28536517 then (if q < 28510279 then (q == 28487397) else (if q < 28517816 then (q == 28510279) else (q == 28517816))) else (if q < 28644138 then (if q < 28567296 then (q == 28536517) else (q == 28567296)) else (if q < 28782669 then (q == 28644138) else (q == 28782669))))))) else (if q < 29795635 then (if q < 29234033 then (if q < 28989988 then (if q < 28872599 then (if q < 28811334 then (q == 28783247) else (if q < 28854433 then (q == 28811334) else (q == 28854433))) else (if q < 28977792 then (q == 28872599) else (if q < 28980402 then (q == 28977792) else (q == 28980402)))) else (if q < 29086370 then (if q < 29039795 then (q == 28989988) else (if q < 29076765 then (q == 29039795) else (q == 29076765))) else (if q < 29101631 then (q == 29086370) else (if q < 29150500 then (q == 29101631) else (q == 29150500))))) else (if q < 29434772 then (if q < 29314831 then (if q < 29234932 then (q == 29234033) else (if q < 29237542 then (q == 29234932) else (q == 29237542))) else (if q < 29391673 then (q == 29314831) else (if q < 29412743 then (q == 29391673) else (q == 29412743)))) else (if q < 29601968 then (if q < 29530204 then (q == 29434772) else (if q < 29567174 then (q == 29530204) else (q == 29567174))) else (if q < 29755973 then (if q < 29644463 then (q == 29601968) else (q == 29644463)) else (if q < 29758914 then (q == 29755973) else (q == 29758914)))))) else (if q < 30314709 then (if q < 30002376 then (if q < 29965733 then (if q < 29824300 then (q == 29795635) else (if q < 29867616 then (q == 29824300) else (q == 29867616))) else (if q < 29983535 then (q == 29965733) else (if q < 29984434 then (q == 29983535) else (q == 29984434)))) else (if q < 30249323 then (if q < 30160278 then (q == 30002376) else (if q < 30162888 then (q == 30160278) else (q == 30162888))) else (if q < 30259251 then (q == 30249323) else (if q < 30314066 then (q == 30259251) else (q == 30314066))))) else (if q < 30506449 then (if q < 30425709 then (if q < 30394806 then (q == 30314709) else (if q < 30416519 then (q == 30394806) else (q == 30416519))) else (if q < 30437905 then (q == 30425709) else (if q < 30503508 then (q == 30437905) else (q == 30503508)))) else (if q < 30681950 then (if q < 30534287 then (q == 30506449) else (if q < 30677248 then (q == 30534287) else (q == 30677248))) else (if q < 30749660 then (if q < 30731070 then (q == 30681950) else (q == 30731070)) else (if q < 30768361 then (q == 30749660) else (q == 30768361)))))))))) else (if q < 40653895 then (if q < 35044113 then (if q < 32765759 then (if q < 31839915 then (if q < 31310305 then (if q < 31061601 then (if q < 30978121 then (if q < 30839590 then (q == 30826949) else (if q < 30877678 then (q == 30839590) else (q == 30877678))) else (if q < 30996858 then (q == 30978121) else (if q < 31006786 then (q == 30996858) else (q == 31006786)))) else (if q < 31166021 then (if q < 31064211 then (q == 31061601) else (if q < 31092380 then (q == 31064211) else (q == 31092380))) else (if q < 31185440 then (q == 31166021) else (if q < 31281822 then (q == 31185440) else (q == 31281822))))) else (if q < 31496552 then (if q < 31407194 then (if q < 31317842 then (q == 31310305) else (if q < 31326454 then (q == 31317842) else (q == 31326454))) else (if q < 31429485 then (q == 31407194) else (if q < 31450293 then (q == 31429485) else (q == 31450293)))) else (if q < 31608195 then (if q < 31497195 then (q == 31496552) else (if q < 31515896 then (q == 31497195) else (q == 31515896))) else (if q < 31746360 then (q == 31608195) else (if q < 31762626 then (q == 31746360) else (q == 31762626)))))) else (if q < 32274866 then (if q < 31969367 then (if q < 31913556 then (if q < 31842723 then (q == 31839915) else (if q < 31864436 then (q == 31842723) else (q == 31864436))) else (if q < 31950526 then (q == 31913556) else (if q < 31951425 then (q == 31950526) else (q == 31951425)))) else (if q < 32197828 then (if q < 32073989 then (q == 31969367) else (if q < 32178987 then (q == 32073989) else (q == 32178987))) else (if q < 32244087 then (q == 32197828) else (if q < 32246697 then (q == 32244087) else (q == 32246697))))) else (if q < 32500328 then (if q < 32333132 then (if q < 32325595 then (q == 32274866) else (if q < 32330230 then (q == 32325595) else (q == 32330230))) else (if q < 32444775 then (q == 32333132) else (if q < 32492791 then (q == 32444775) else (q == 32492791)))) else (if q < 32527460 then (if q < 32508940 then (q == 32500328) else (if q < 32509518 then (q == 32508940) else (q == 32509518))) else (if q < 32611971 then (if q < 32590258 then (q == 32527460) else (q == 32590258)) else (if q < 32698061 then (q == 32611971) else (q == 32698061))))))) else (if q < 33880547 then (if q < 33345520 then (if q < 33022401 then (if q < 32960304 then (if q < 32855111 then (q == 32765759) else (if q < 32945112 then (q == 32855111) else (q == 32945112))) else (if q < 32962914 then (q == 32960304) else (if q < 32963813 then (q == 32962914) else (q == 32963813)))) else (if q < 33133012 then (if q < 33073130 then (q == 33022401) else (if q < 33080667 then (q == 33073130) else (q == 33080667))) else (if q < 33256475 then (q == 33133012) else (if q < 33293445 then (q == 33256475) else (q == 33293445))))) else (if q < 33521906 then (if q < 33417284 then (if q < 33361473 then (q == 33345520) else (if q < 33374185 then (q == 33361473) else (q == 33374185))) else (if q < 33512716 then (q == 33417284) else (if q < 33513294 then (q == 33512716) else (q == 33513294)))) else (if q < 33709946 then (if q < 33602646 then (q == 33521906) else (if q < 33692004 then (q == 33602646) else (q == 33692004))) else (if q < 33713351 then (if q < 33710449 then (q == 33709946) else (q == 33710449)) else (if q < 33778147 then (q == 33713351) else (q == 33778147)))))) else (if q < 34408221 then (if q < 34093055 then (if q < 33975377 then (if q < 33932278 then (q == 33880547) else (if q < 33948245 then (q == 33932278) else (q == 33948245))) else (if q < 33975594 then (q == 33975377) else (if q < 34040980 then (q == 33975594) else (q == 34040980)))) else (if q < 34145978 then (if q < 34142790 then (q == 34093055) else (if q < 34145400 then (q == 34142790) else (q == 34145400))) else (if q < 34164819 then (q == 34145978) else (if q < 34297221 then (q == 34164819) else (q == 34297221))))) else (if q < 34722912 then (if q < 34528584 then (if q < 34475931 then (q == 34408221) else (if q < 34525682 then (q == 34475931) else (q == 34525682))) else (if q < 34695780 then (q == 34528584) else (if q < 34704392 then (q == 34695780) else (q == 34704392)))) else (if q < 34822102 then (if q < 34723129 then (q == 34722912) else (if q < 34725739 then (q == 34723129) else (q == 34725739))) else (if q < 34960633 then (if q < 34892935 then (q == 34822102) else (q == 34892935)) else (if q < 34979370 then (q == 34960633) else (q == 34979370)))))))) else (if q < 37310216 then (if q < 36127730 then (if q < 35488897 then (if q < 35223466 then (if q < 35155756 then (if q < 35046723 then (q == 35044113) else (if q < 35114764 then (q == 35046723) else (q == 35114764))) else (if q < 35157863 then (q == 35155756) else (if q < 35158366 then (q == 35157863) else (q == 35158366)))) else (if q < 35380195 then (if q < 35312511 then (q == 35223466) else (if q < 35328464 then (q == 35312511) else (q == 35328464))) else (if q < 35389800 then (q == 35380195) else (if q < 35479707 then (q == 35389800) else (q == 35479707))))) else (if q < 35745138 then (if q < 35590707 then (if q < 35540972 then (q == 35488897) else (if q < 35569637 then (q == 35540972) else (q == 35569637))) else (if q < 35708168 then (q == 35590707) else (if q < 35728872 then (q == 35708168) else (q == 35728872)))) else (if q < 35905398 then (if q < 35794258 then (q == 35745138) else (if q < 35822427 then (q == 35794258) else (q == 35822427))) else (if q < 36059403 then (if q < 36056501 then (q == 35905398) else (q == 36056501)) else (if q < 36060046 then (q == 36059403) else (q == 36060046)))))) else (if q < 36806938 then (if q < 36427287 then (if q < 36229209 then (if q < 36171046 then (q == 36127730) else (if q < 36226599 then (q == 36171046) else (q == 36226599))) else (if q < 36338242 then (q == 36229209) else (if q < 36340852 then (q == 36338242) else (q == 36340852)))) else (if q < 36492673 then (if q < 36476407 then (q == 36427287) else (if q < 36492030 then (q == 36476407) else (q == 36492030))) else (if q < 36562681 then (q == 36492673) else (if q < 36671383 then (q == 36562681) else (q == 36671383))))) else (if q < 37055642 then (if q < 36927624 then (if q < 36809548 then (q == 36806938) else (if q < 36837717 then (q == 36809548) else (q == 36837717))) else (if q < 36976744 then (q == 36927624) else (if q < 37004913 then (q == 36976744) else (q == 37004913)))) else (if q < 37174822 then (if q < 37063179 then (q == 37055642) else (if q < 37071791 then (q == 37063179) else (q == 37071791))) else (if q < 37239565 then (if q < 37238987 then (q == 37174822) else (q == 37238987)) else (if q < 37242175 then (q == 37239565) else (q == 37242175))))))) else (if q < 39205978 then (if q < 38253956 then (if q < 37695863 then (if q < 37585252 then (if q < 37504418 then (q == 37310216) else (if q < 37507963 then (q == 37504418) else (q == 37507963))) else (if q < 37674516 then (q == 37585252) else (if q < 37675159 then (q == 37674516) else (q == 37675159)))) else (if q < 38023492 then (if q < 37819326 then (q == 37695863) else (if q < 37924324 then (q == 37819326) else (q == 37924324))) else (if q < 38075567 then (q == 38023492) else (if q < 38251953 then (q == 38075567) else (q == 38251953))))) else (if q < 38511096 then (if q < 38422051 then (if q < 38254855 then (q == 38253956) else (if q < 38272797 then (q == 38254855) else (q == 38272797))) else (if q < 38424661 then (q == 38422051) else (if q < 38443398 then (q == 38424661) else (q == 38443398)))) else (if q < 38705641 then (if q < 38686904 then (q == 38511096) else (if q < 38705424 then (q == 38686904) else (q == 38705424))) else (if q < 39001491 then (if q < 38708251 then (q == 38705641) else (q == 38708251)) else (if q < 39038782 then (q == 39001491) else (q == 39038782)))))) else (if q < 39887910 then (if q < 39455786 then (if q < 39267243 then (if q < 39258631 then (q == 39205978) else (if q < 39266344 then (q == 39258631) else (q == 39266344))) else (if q < 39434439 then (q == 39267243) else (if q < 39436442 then (q == 39434439) else (q == 39436442)))) else (if q < 39677615 then (if q < 39471409 then (q == 39455786) else (if q < 39523484 then (q == 39471409) else (q == 39523484))) else (if q < 39720714 then (q == 39677615) else (if q < 39786317 then (q == 39720714) else (q == 39786317))))) else (if q < 40183977 then (if q < 40042558 then (if q < 39891315 then (q == 39887910) else (if q < 40013879 then (q == 39891315) else (q == 40013879))) else (if q < 40110242 then (q == 40042558) else (if q < 40153558 then (q == 40110242) else (q == 40153558)))) else (if q < 40448830 then (if q < 40218944 then (q == 40183977) else (if q < 40271019 then (q == 40218944) else (q == 40271019))) else (if q < 40468249 then (if q < 40449408 then (q == 40448830) else (q == 40449408)) else (if q < 40600651 then (q == 40468249) else (q == 40600651))))))))) else (if q < 48541440 then (if q < 44450761 then (if q < 42238010 then (if q < 41461796 then (if q < 41196365 then (if q < 40901093 then (if q < 40789450 then (q == 40653895) else (if q < 40792060 then (q == 40789450) else (q == 40792060))) else (if q < 40903703 then (q == 40901093) else (if q < 41125532 then (q == 40903703) else (q == 41125532)))) else (if q < 41292728 then (if q < 41233335 then (q == 41196365) else (if q < 41234234 then (q == 41233335) else (q == 41234234))) else (if q < 41350153 then (q == 41292728) else (if q < 41401430 then (q == 41350153) else (q == 41401430))))) else (if q < 41801838 then (if q < 41567764 then (if q < 41490475 then (q == 41461796) else (if q < 41539595 then (q == 41490475) else (q == 41539595))) else (if q < 41631894 then (q == 41567764) else (if q < 41783137 then (q == 41631894) else (q == 41783137)))) else (if q < 42048568 then (if q < 41873067 then (q == 41801838) else (if q < 41980870 then (q == 41873067) else (q == 41980870))) else (if q < 42097688 then (q == 42048568) else (if q < 42237367 then (q == 42097688) else (q == 42237367)))))) else (if q < 43317144 then (if q < 42984902 then (if q < 42644282 then (if q < 42415821 then (q == 42238010) else (if q < 42532639 then (q == 42415821) else (q == 42532639))) else (if q < 42796103 then (q == 42644282) else (if q < 42984003 then (q == 42796103) else (q == 42984003)))) else (if q < 43231054 then (if q < 42987512 then (q == 42984902) else (if q < 43163356 then (q == 42987512) else (q == 43163356))) else (if q < 43249755 then (q == 43231054) else (if q < 43280174 then (q == 43249755) else (q == 43280174))))) else (if q < 43997290 then (if q < 43768829 then (if q < 43428787 then (q == 43317144) else (if q < 43545605 then (q == 43428787) else (q == 43545605))) else (if q < 43978589 then (q == 43768829) else (if q < 43996391 then (q == 43978589) else (q == 43996391)))) else (if q < 44166489 then (if q < 43999293 then (q == 43997290) else (if q < 44064679 then (q == 43999293) else (q == 44064679))) else (if q < 44329532 then (if q < 44326922 then (q == 44166489) else (q == 44326922)) else (if q < 44431920 then (q == 44329532) else (q == 44431920))))))) else (if q < 46345988 then (if q < 45509408 then (if q < 45077067 then (if q < 44728091 then (if q < 44499630 then (q == 44450761) else (if q < 44611273 then (q == 44499630) else (q == 44611273))) else (if q < 44746828 then (q == 44728091) else (if q < 45011681 then (q == 44746828) else (q == 45011681)))) else (if q < 45216746 then (if q < 45178877 then (q == 45077067) else (if q < 45179455 then (q == 45178877) else (q == 45179455))) else (if q < 45247165 then (q == 45216746) else (if q < 45444308 then (q == 45247165) else (q == 45444308))))) else (if q < 45855579 then (if q < 45614406 then (if q < 45512018 then (q == 45509408) else (if q < 45512596 then (q == 45512018) else (q == 45512596))) else (if q < 45759216 then (q == 45614406) else (if q < 45774839 then (q == 45759216) else (q == 45774839)))) else (if q < 46080200 then (if q < 45963382 then (q == 45855579) else (if q < 45964281 then (q == 45963382) else (q == 45964281))) else (if q < 46194745 then (if q < 46191843 then (q == 46080200) else (q == 46191843)) else (if q < 46259553 then (q == 46194745) else (q == 46259553)))))) else (if q < 47262686 then (if q < 46778615 then (if q < 46524984 then (if q < 46361941 then (q == 46345988) else (if q < 46522374 then (q == 46361941) else (q == 46522374))) else (if q < 46626794 then (q == 46524984) else (if q < 46695082 then (q == 46626794) else (q == 46695082)))) else (if q < 47095490 then (if q < 46957325 then (q == 46778615) else (if q < 46978672 then (q == 46957325) else (q == 46978672))) else (if q < 47145868 then (q == 47095490) else (if q < 47207133 then (q == 47145868) else (q == 47207133))))) else (if q < 47726207 then (if q < 47528117 then (if q < 47374329 then (q == 47262686) else (if q < 47411299 then (q == 47374329) else (q == 47411299))) else (if q < 47704860 then (q == 47528117) else (if q < 47707470 then (q == 47704860) else (q == 47707470)))) else (if q < 47961101 then (if q < 47793905 then (q == 47726207) else (if q < 47843025 then (q == 47793905) else (q == 47843025))) else (if q < 48158834 then (if q < 48047191 then (q == 47961101) else (q == 48047191)) else (if q < 48275652 then (q == 48158834) else (q == 48275652)))))))) else (if q < 55240445 then (if q < 51255031 then (if q < 49741728 then (if q < 49174124 then (if q < 48729340 then (if q < 48593785 then (q == 48541440) else (if q < 48710603 then (q == 48593785) else (q == 48710603))) else (if q < 49059579 then (q == 48729340) else (if q < 49062481 then (q == 49059579) else (q == 49062481)))) else (if q < 49341320 then (if q < 49229677 then (q == 49174124) else (if q < 49290942 then (q == 49229677) else (q == 49290942))) else (if q < 49458138 then (q == 49341320) else (if q < 49495108 then (q == 49458138) else (q == 49495108))))) else (if q < 50242643 then (if q < 50074869 then (if q < 49810016 then (q == 49741728) else (if q < 50072259 then (q == 49810016) else (q == 50072259))) else (if q < 50177257 then (q == 50074869) else (if q < 50242065 then (q == 50177257) else (q == 50242065)))) else (if q < 50677594 then (if q < 50504886 then (q == 50242643) else (if q < 50507496 then (q == 50504886) else (q == 50507496))) else (if q < 50924792 then (if q < 50822404 then (q == 50677594) else (q == 50822404)) else (if q < 51189645 then (q == 50924792) else (q == 51189645)))))) else (if q < 52437517 then (if q < 51708719 then (if q < 51520176 then (if q < 51257933 then (q == 51255031) else (if q < 51425129 then (q == 51257933) else (q == 51425129))) else (if q < 51687372 then (q == 51520176) else (if q < 51689982 then (q == 51687372) else (q == 51689982)))) else (if q < 52266812 then (if q < 51825537 then (q == 51708719) else (if q < 51937180 then (q == 51825537) else (q == 51937180))) else (if q < 52267711 then (q == 52266812) else (if q < 52270321 then (q == 52267711) else (q == 52270321))))) else (if q < 53792528 then (if q < 53273454 then (if q < 52523952 then (q == 52437517) else (if q < 53156636 then (q == 52523952) else (q == 53156636))) else (if q < 53449298 then (q == 53273454) else (if q < 53714729 then (q == 53449298) else (q == 53714729)))) else (if q < 54350621 then (if q < 53904171 then (q == 53792528) else (if q < 54020989 then (q == 53904171) else (q == 54020989))) else (if q < 54804916 then (if q < 54462264 then (q == 54350621) else (q == 54462264)) else (if q < 54897215 then (q == 54804916) else (q == 54897215))))))) else (if q < 59960403 then (if q < 57000368 then (if q < 56250223 then (if q < 55644750 then (if q < 55363009 then (q == 55240445) else (if q < 55533107 then (q == 55363009) else (q == 55533107))) else (if q < 55798538 then (q == 55644750) else (if q < 55987980 then (q == 55798538) else (q == 55987980)))) else (if q < 56546073 then (if q < 56252833 then (q == 56250223) else (if q < 56545495 then (q == 56252833) else (q == 56545495))) else (if q < 56810926 then (q == 56546073) else (if q < 56981024 then (q == 56810926) else (q == 56981024))))) else (if q < 58444776 then (if q < 57728559 then (if q < 57330000 then (q == 57000368) else (if q < 57558461 then (q == 57330000) else (q == 57558461))) else (if q < 57993412 then (q == 57728559) else (if q < 58012149 then (q == 57993412) else (q == 58012149)))) else (if q < 58777917 then (if q < 58512486 then (q == 58444776) else (if q < 58740947 then (q == 58512486) else (q == 58740947))) else (if q < 59525452 then (if q < 59460066 then (q == 58777917) else (q == 59460066)) else (if q < 59627262 then (q == 59525452) else (q == 59627262)))))) else (if q < 63075337 then (if q < 61540973 then (if q < 60528585 then (if q < 60095958 then (q == 59960403) else (if q < 60207601 then (q == 60095958) else (q == 60207601))) else (if q < 60707938 then (q == 60528585) else (if q < 61108346 then (q == 60707938) else (q == 61108346)))) else (if q < 62291410 then (if q < 61543875 then (q == 61540973) else (if q < 61711071 then (q == 61543875) else (q == 61711071))) else (if q < 62556263 then (q == 62291410) else (if q < 62723459 then (q == 62556263) else (q == 62723459))))) else (if q < 65270789 then (if q < 64190113 then (if q < 63303798 then (q == 63075337) else (if q < 63507964 then (q == 63303798) else (q == 63507964))) else (if q < 64523254 then (q == 64190113) else (if q < 64690450 then (q == 64523254) else (q == 64690450)))) else (if q < 69253301 then (if q < 66273922 then (q == 65270789) else (if q < 67286310 then (q == 66273922) else (q == 67286310))) else (if q < 70993880 then (if q < 69811394 then (q == 69253301) else (q == 69811394)) else (if q < 75556731 then (q == 70993880) else (q == 75556731)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 253414103 19071070 hit4) (upCost.drop 0) 4 74536310 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 15) 2 75556731 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 15) 1 56024778 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 14) 2 75556731 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 75556731 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 75556731 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 14) 1 56324297 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 13) 2 75556731 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 75556731 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 75556731 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 1 56815750 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 12) 2 75556731 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 75556731 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 75556731 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 1 57361086 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 2 75556731 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 75556731 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 75556731 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 11) 1 57555492 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 10) 2 75556731 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 75556731 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 75556731 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 10) 1 58628743 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 9) 2 75556731 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 75556731 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 75556731 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 9) 1 58864679 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 8) 2 75556731 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 75556731 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 75556731 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 8) 1 59359056 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 7) 2 75556731 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 75556731 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 75556731 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 7) 1 59617809 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 6) 2 75556731 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 75556731 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 75556731 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 6) 1 61342310 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 5) 2 75556731 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 75556731 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 75556731 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 5) 1 63387535 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 4) 2 75556731 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 75556731 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 75556731 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 4) 1 64146970 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 3) 2 75556731 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 75556731 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 75556731 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 3) 1 64542056 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 2) 2 75556731 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 75556731 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 75556731 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 2) 1 65363877 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 1) 2 75556731 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 75556731 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 75556731 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 1) 1 66678515 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 75556731 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 2 75556731 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 2 75556731 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 253414103 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 253414103 93607380 2 4 19071070 18050649 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := SparseExchangePoints.answer
