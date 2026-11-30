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



private def downCost : List ℕ := [4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 242256035+104765448 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 25969210 then (if q < 21897346 then (if q < 20297608 then (if q < 19377365 then (if q < 19007319 then (if q < 18821957 then (if q < 18800571 then (if q < 18778858 then (q == 18702016) else (q == 18778858)) else (if q < 18819055 then (q == 18800571) else (if q < 18819272 then (q == 18819055) else (q == 18819272)))) else (if q < 18909852 then (if q < 18890501 then (q == 18821957) else (q == 18890501)) else (if q < 18917389 then (q == 18909852) else (if q < 18989153 then (q == 18917389) else (q == 18989153))))) else (if q < 19143291 then (if q < 19061300 then (if q < 19029032 then (q == 19007319) else (q == 19029032)) else (if q < 19066002 then (q == 19061300) else (if q < 19115122 then (q == 19066002) else (q == 19115122)))) else (if q < 19211485 then (if q < 19182820 then (q == 19143291) else (q == 19182820)) else (if q < 19254801 then (q == 19211485) else (if q < 19372262 then (q == 19254801) else (q == 19372262)))))) else (if q < 19813537 then (if q < 19634505 then (if q < 19547463 then (if q < 19501204 then (q == 19377365) else (q == 19501204)) else (if q < 19550073 then (q == 19547463) else (if q < 19569492 then (q == 19550073) else (q == 19569492)))) else (if q < 19701894 then (if q < 19694357 then (q == 19634505) else (q == 19694357)) else (if q < 19791246 then (q == 19701894) else (if q < 19812894 then (q == 19791246) else (q == 19812894))))) else (if q < 20001541 then (if q < 19834345 then (if q < 19831735 then (q == 19813537) else (q == 19831735)) else (if q < 19893634 then (q == 19834345) else (if q < 19930355 then (q == 19893634) else (q == 19930355)))) else (if q < 20226775 then (if q < 20002336 then (q == 20001541) else (if q < 20223873 then (q == 20002336) else (q == 20223873))) else (if q < 20248488 then (q == 20226775) else (if q < 20267189 then (q == 20248488) else (q == 20267189))))))) else (if q < 20996023 then (if q < 20669007 then (if q < 20393971 then (if q < 20365306 then (if q < 20325777 then (q == 20297608) else (q == 20325777)) else (if q < 20376506 then (q == 20365306) else (if q < 20384043 then (q == 20376506) else (q == 20384043)))) else (if q < 20560429 then (if q < 20559851 then (q == 20393971) else (q == 20559851)) else (if q < 20563039 then (q == 20560429) else (if q < 20581880 then (q == 20563039) else (q == 20581880))))) else (if q < 20884380 then (if q < 20816670 then (if q < 20714282 then (q == 20669007) else (q == 20714282)) else (if q < 20825282 then (q == 20816670) else (if q < 20876843 then (q == 20825282) else (q == 20876843)))) else (if q < 20906022 then (if q < 20903081 then (q == 20884380) else (q == 20903081)) else (if q < 20974310 then (q == 20906022) else (if q < 20995380 then (q == 20974310) else (q == 20995380)))))) else (if q < 21461174 then (if q < 21236553 then (if q < 21112841 then (if q < 21014724 then (q == 20996023) else (q == 21014724)) else (if q < 21149811 then (q == 21112841) else (if q < 21227100 then (q == 21149811) else (q == 21227100)))) else (if q < 21344356 then (if q < 21239163 then (q == 21236553) else (q == 21239163)) else (if q < 21396431 then (q == 21344356) else (if q < 21406359 then (q == 21396431) else (q == 21406359))))) else (if q < 21681395 then (if q < 21572817 then (if q < 21468195 then (q == 21461174) else (q == 21468195)) else (if q < 21585013 then (q == 21572817) else (if q < 21601496 then (q == 21585013) else (q == 21601496)))) else (if q < 21829058 then (if q < 21742915 then (q == 21681395) else (if q < 21745525 then (q == 21742915) else (q == 21745525))) else (if q < 21831960 then (q == 21829058) else (if q < 21896768 then (q == 21831960) else (q == 21896768)))))))) else (if q < 23974759 then (if q < 22909734 then (if q < 22409586 then (if q < 22159589 then (if q < 21999156 then (if q < 21986698 then (q == 21897346) else (q == 21986698)) else (if q < 22007768 then (q == 21999156) else (if q < 22026288 then (q == 22007768) else (q == 22026288)))) else (if q < 22239488 then (if q < 22162199 then (q == 22159589) else (q == 22162199)) else (if q < 22332297 then (q == 22239488) else (if q < 22350998 then (q == 22332297) else (q == 22350998))))) else (if q < 22755303 then (if q < 22526842 then (if q < 22460315 then (q == 22409586) else (q == 22460315)) else (if q < 22579495 then (q == 22526842) else (if q < 22643660 then (q == 22579495) else (q == 22643660)))) else (if q < 22844348 then (if q < 22792273 then (q == 22755303) else (q == 22792273)) else (if q < 22873013 then (q == 22844348) else (if q < 22909091 then (q == 22873013) else (q == 22909091)))))) else (if q < 23421974 then (if q < 23098533 then (if q < 23011544 then (if q < 22989831 then (q == 22909734) else (q == 22989831)) else (if q < 23079832 then (q == 23011544) else (if q < 23097634 then (q == 23079832) else (q == 23097634)))) else (if q < 23342075 then (if q < 23208774 then (q == 23098533) else (q == 23208774)) else (if q < 23344685 then (q == 23342075) else (if q < 23363422 then (q == 23344685) else (q == 23363422))))) else (if q < 23539808 then (if q < 23431106 then (if q < 23428165 then (q == 23421974) else (q == 23428165)) else (if q < 23472703 then (q == 23431106) else (if q < 23480240 then (q == 23472703) else (q == 23480240)))) else (if q < 23656626 then (if q < 23552004 then (q == 23539808) else (if q < 23591883 then (q == 23552004) else (q == 23591883))) else (if q < 23796049 then (q == 23656626) else (if q < 23912867 then (q == 23796049) else (q == 23912867))))))) else (if q < 24956822 then (if q < 24545551 then (if q < 24112924 then (if q < 24092220 then (if q < 24091577 then (q == 23974759) else (q == 24091577)) else (if q < 24110097 then (q == 24092220) else (if q < 24110314 then (q == 24110097) else (q == 24110314)))) else (if q < 24280120 then (if q < 24206479 then (q == 24112924) else (q == 24206479)) else (if q < 24440553 then (q == 24280120) else (if q < 24542941 then (q == 24440553) else (q == 24542941))))) else (if q < 24811339 then (if q < 24610651 then (if q < 24564392 then (q == 24545551) else (q == 24564392)) else (if q < 24613592 then (q == 24610651) else (if q < 24722294 then (q == 24613592) else (q == 24722294)))) else (if q < 24876082 then (if q < 24839112 then (q == 24811339) else (if q < 24860459 then (q == 24839112) else (q == 24860459))) else (if q < 24888628 then (q == 24876082) else (if q < 24928157 then (q == 24888628) else (q == 24928157)))))) else (if q < 25514915 then (if q < 25292583 then (if q < 25095353 then (if q < 24978535 then (q == 24956822) else (q == 24978535)) else (if q < 25122485 then (q == 25095353) else (if q < 25122702 then (q == 25122485) else (q == 25122702)))) else (if q < 25388965 then (if q < 25293086 then (q == 25292583) else (q == 25293086)) else (if q < 25439694 then (q == 25388965) else (if q < 25447231 then (q == 25439694) else (q == 25447231))))) else (if q < 25623617 then (if q < 25558231 then (if q < 25555329 then (q == 25514915) else (q == 25555329)) else (if q < 25558874 then (q == 25558231) else (if q < 25623039 then (q == 25558874) else (q == 25623039)))) else (if q < 25728037 then (if q < 25675692 then (q == 25623617) else (if q < 25725427 then (q == 25675692) else (q == 25725427))) else (if q < 25879858 then (q == 25728037) else (if q < 25888470 then (q == 25879858) else (q == 25888470))))))))) else (if q < 32834813 then (if q < 28842971 then (if q < 27089693 then (if q < 26636005 then (if q < 26459619 then (if q < 26304971 then (if q < 26058568 then (q == 25969210) else (q == 26058568)) else (if q < 26305766 then (q == 26304971) else (if q < 26308376 then (q == 26305766) else (q == 26308376)))) else (if q < 26527303 then (if q < 26475572 then (q == 26459619) else (q == 26475572)) else (if q < 26562007 then (q == 26527303) else (if q < 26570619 then (q == 26562007) else (q == 26570619))))) else (if q < 26895148 then (if q < 26737815 then (if q < 26697401 then (q == 26636005) else (q == 26697401)) else (if q < 26806103 then (q == 26737815) else (if q < 26892246 then (q == 26806103) else (q == 26892246)))) else (if q < 27062344 then (if q < 26972437 then (q == 26895148) else (q == 26972437)) else (if q < 27070956 then (q == 27062344) else (if q < 27089476 then (q == 27070956) else (q == 27089476)))))) else (if q < 27904926 then (if q < 27639138 then (if q < 27318154 then (if q < 27206511 then (q == 27089693) else (q == 27206511)) else (if q < 27522320 then (q == 27318154) else (if q < 27574395 then (q == 27522320) else (q == 27574395)))) else (if q < 27709789 then (if q < 27642683 then (q == 27639138) else (q == 27642683)) else (if q < 27771625 then (q == 27709789) else (if q < 27818491 then (q == 27771625) else (q == 27818491))))) else (if q < 28494294 then (if q < 27984825 then (if q < 27907536 then (q == 27904926) else (q == 27907536)) else (if q < 28074732 then (q == 27984825) else (if q < 28271962 then (q == 28074732) else (q == 28271962)))) else (if q < 28655071 then (if q < 28537610 then (q == 28494294) else (if q < 28654428 then (q == 28537610) else (q == 28654428))) else (if q < 28704806 then (q == 28655071) else (if q < 28821624 then (q == 28704806) else (q == 28821624))))))) else (if q < 30848981 then (if q < 29855434 then (if q < 29401963 then (if q < 29176443 then (if q < 29173502 then (q == 28842971) else (q == 29173502)) else (if q < 29285145 then (q == 29176443) else (if q < 29401064 then (q == 29285145) else (q == 29401064)))) else (if q < 29606129 then (if q < 29541386 then (q == 29401963) else (q == 29541386)) else (if q < 29658204 then (q == 29606129) else (if q < 29676780 then (q == 29658204) else (q == 29676780))))) else (if q < 30290888 then (if q < 30099479 then (if q < 29951816 then (q == 29855434) else (q == 29951816)) else (if q < 30185890 then (q == 30099479) else (if q < 30288278 then (q == 30185890) else (q == 30288278)))) else (if q < 30618517 then (if q < 30583550 then (q == 30290888) else (q == 30583550)) else (if q < 30621419 then (q == 30618517) else (if q < 30788615 then (q == 30621419) else (q == 30788615)))))) else (if q < 31633807 then (if q < 31300666 then (if q < 31038423 then (if q < 30867822 then (q == 30848981) else (q == 30867822)) else (if q < 31260252 then (q == 31038423) else (if q < 31281965 then (q == 31260252) else (q == 31281965)))) else (if q < 31368954 then (if q < 31368055 then (q == 31300666) else (q == 31368055)) else (if q < 31596516 then (q == 31368954) else (if q < 31625195 then (q == 31596516) else (q == 31625195))))) else (if q < 32380443 then (if q < 32031467 then (if q < 31801003 then (q == 31633807) else (q == 31801003)) else (if q < 32183288 then (q == 32031467) else (if q < 32272640 then (q == 32183288) else (q == 32272640)))) else (if q < 32637583 then (if q < 32381342 then (q == 32380443) else (if q < 32550541 then (q == 32381342) else (q == 32550541))) else (if q < 32779002 then (q == 32637583) else (if q < 32815972 then (q == 32779002) else (q == 32815972)))))))) else (if q < 38558407 then (if q < 35579028 then (if q < 34239631 then (if q < 33562929 then (if q < 33267657 then (if q < 33195676 then (q == 32834813) else (q == 33195676)) else (if q < 33365774 then (q == 33267657) else (if q < 33384475 then (q == 33365774) else (q == 33384475)))) else (if q < 33825750 then (if q < 33563507 then (q == 33562929) else (q == 33563507)) else (if q < 33828360 then (q == 33825750) else (if q < 33998458 then (q == 33828360) else (q == 33998458))))) else (if q < 35008236 then (if q < 34464252 then (if q < 34378162 then (q == 34239631) else (q == 34378162)) else (if q < 34575895 then (q == 34464252) else (if q < 34745993 then (q == 34575895) else (q == 34745993)))) else (if q < 35146401 then (if q < 35010846 then (q == 35008236) else (q == 35010846)) else (if q < 35162667 then (q == 35146401) else (if q < 35351466 then (q == 35162667) else (q == 35351466)))))) else (if q < 36761514 then (if q < 35912169 then (if q < 35758381 then (if q < 35646738 then (q == 35579028) else (q == 35646738)) else (if q < 35844816 then (q == 35758381) else (if q < 35909559 then (q == 35844816) else (q == 35909559)))) else (if q < 36363854 then (if q < 36345153 then (q == 35912169) else (q == 36345153)) else (if q < 36594318 then (q == 36363854) else (if q < 36659704 then (q == 36594318) else (q == 36659704))))) else (if q < 37341853 then (if q < 37092045 then (if q < 36921947 then (q == 36761514) else (q == 36921947)) else (if q < 37094655 then (q == 37092045) else (if q < 37113392 then (q == 37094655) else (q == 37113392)))) else (if q < 37928625 then (if q < 37546019 then (q == 37341853) else (if q < 37842190 then (q == 37546019) else (q == 37842190))) else (if q < 38104433 then (q == 37928625) else (if q < 38125780 then (q == 38104433) else (q == 38125780))))))) else (if q < 43849449 then (if q < 40209589 then (if q < 39308844 then (if q < 38728505 then (if q < 38561309 then (q == 38558407) else (q == 38561309)) else (if q < 38888938 then (q == 38728505) else (if q < 38941013 then (q == 38888938) else (q == 38941013)))) else (if q < 39573697 then (if q < 39571087 then (q == 39308844) else (q == 39571087)) else (if q < 39740893 then (q == 39573697) else (if q < 40071424 then (q == 39740893) else (q == 40071424))))) else (if q < 41654896 then (if q < 40642216 then (if q < 40321232 then (q == 40209589) else (q == 40321232)) else (if q < 40908004 then (q == 40642216) else (if q < 41324365 then (q == 40908004) else (q == 41324365)))) else (if q < 42405041 then (if q < 41657506 then (q == 41654896) else (if q < 41824702 then (q == 41657506) else (q == 41824702))) else (if q < 42667284 then (q == 42405041) else (if q < 43291356 then (q == 42667284) else (q == 43291356)))))) else (if q < 48128132 then (if q < 46044323 then (if q < 44634275 then (if q < 44303744 then (q == 43849449) else (q == 44303744)) else (if q < 44861837 then (q == 44634275) else (if q < 45031935 then (q == 44861837) else (q == 45031935)))) else (if q < 46828828 then (if q < 46387553 then (q == 46044323) else (q == 46387553)) else (if q < 46945646 then (q == 46828828) else (if q < 48011314 then (q == 46945646) else (q == 48011314))))) else (if q < 50607174 then (if q < 49594786 then (if q < 48912637 then (q == 48128132) else (q == 48912637)) else (if q < 49925025 then (q == 49594786) else (if q < 50095123 then (q == 49925025) else (q == 50095123)))) else (if q < 52690983 then (if q < 51107511 then (q == 50607174) else (if q < 52574165 then (q == 51107511) else (q == 52574165))) else (if q < 54657974 then (q == 52690983) else (if q < 55670362 then (q == 54657974) else (q == 55670362))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 242256035 18648927 hit6) (upCost.drop 0) 6 86116521 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 9) 3 55670362 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 9) 2 41455941 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 8) 3 55670362 0 = false := by
  change scan (hit6) (14214421 :: downCost.drop 9) 3 55670362 0 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 9) 3 55670362 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 8) 2 43501166 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 7) 3 55670362 0 = false := by
  change scan (hit6) (12169196 :: downCost.drop 8) 3 55670362 0 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 8) 3 55670362 0
    (by decide) (by decide) down6Chunk2 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 9) 2 44260601 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 9) 1 30046180 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 8) 2 44260601 11409761 = false := by
  change scan (hit6) (14214421 :: downCost.drop 9) 2 44260601 11409761 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 9) 2 44260601 11409761
    (by decide) (by decide) down6Chunk5 down6Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 8) 1 32091405 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 7) 2 44260601 11409761 = false := by
  change scan (hit6) (12169196 :: downCost.drop 8) 2 44260601 11409761 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 8) 2 44260601 11409761
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 6) 3 55670362 0 = false := by
  change scan (hit6) (11409761 :: downCost.drop 7) 3 55670362 0 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 7) 3 55670362 0
    (by decide) (by decide) down6Chunk4 down6Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 12) 2 44655687 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 12) 1 27963635 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 11) 2 44655687 11014675 = false := by
  change scan (hit6) (16692052 :: downCost.drop 12) 2 44655687 11014675 = false
  exact scan_reassemble (hit6) 16692052 (downCost.drop 12) 2 44655687 11014675
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 11) 1 28458012 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 10) 2 44655687 11014675 = false := by
  change scan (hit6) (16197675 :: downCost.drop 11) 2 44655687 11014675 = false
  exact scan_reassemble (hit6) 16197675 (downCost.drop 11) 2 44655687 11014675
    (by decide) (by decide) down6Chunk13 down6Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 10) 1 28716765 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 9) 2 44655687 11014675 = false := by
  change scan (hit6) (15938922 :: downCost.drop 10) 2 44655687 11014675 = false
  exact scan_reassemble (hit6) 15938922 (downCost.drop 10) 2 44655687 11014675
    (by decide) (by decide) down6Chunk15 down6Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 9) 1 30441266 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 8) 2 44655687 11014675 = false := by
  change scan (hit6) (14214421 :: downCost.drop 9) 2 44655687 11014675 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 9) 2 44655687 11014675
    (by decide) (by decide) down6Chunk17 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 8) 1 32486491 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 7) 2 44655687 11014675 = false := by
  change scan (hit6) (12169196 :: downCost.drop 8) 2 44655687 11014675 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 8) 2 44655687 11014675
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 7) 1 33245926 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 6) 2 44655687 11014675 = false := by
  change scan (hit6) (11409761 :: downCost.drop 7) 2 44655687 11014675 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 7) 2 44655687 11014675
    (by decide) (by decide) down6Chunk21 down6Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 5) 3 55670362 0 = false := by
  change scan (hit6) (11014675 :: downCost.drop 6) 3 55670362 0 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 6) 3 55670362 0
    (by decide) (by decide) down6Chunk10 down6Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 18) 2 45477508 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 18) 1 25945555 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 17) 2 45477508 10192854 = false := by
  change scan (hit6) (19531953 :: downCost.drop 18) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 19531953 (downCost.drop 18) 2 45477508 10192854
    (by decide) (by decide) down6Chunk25 down6Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 17) 1 26245074 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 16) 2 45477508 10192854 = false := by
  change scan (hit6) (19232434 :: downCost.drop 17) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 19232434 (downCost.drop 17) 2 45477508 10192854
    (by decide) (by decide) down6Chunk27 down6Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 16) 1 26736527 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 15) 2 45477508 10192854 = false := by
  change scan (hit6) (18740981 :: downCost.drop 16) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 18740981 (downCost.drop 16) 2 45477508 10192854
    (by decide) (by decide) down6Chunk29 down6Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 15) 1 27281863 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 14) 2 45477508 10192854 = false := by
  change scan (hit6) (18195645 :: downCost.drop 15) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 18195645 (downCost.drop 15) 2 45477508 10192854
    (by decide) (by decide) down6Chunk31 down6Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 14) 1 27476269 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 13) 2 45477508 10192854 = false := by
  change scan (hit6) (18001239 :: downCost.drop 14) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 18001239 (downCost.drop 14) 2 45477508 10192854
    (by decide) (by decide) down6Chunk33 down6Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 13) 1 28549520 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 12) 2 45477508 10192854 = false := by
  change scan (hit6) (16927988 :: downCost.drop 13) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 16927988 (downCost.drop 13) 2 45477508 10192854
    (by decide) (by decide) down6Chunk35 down6Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 12) 1 28785456 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 11) 2 45477508 10192854 = false := by
  change scan (hit6) (16692052 :: downCost.drop 12) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 16692052 (downCost.drop 12) 2 45477508 10192854
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 11) 1 29279833 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 10) 2 45477508 10192854 = false := by
  change scan (hit6) (16197675 :: downCost.drop 11) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 16197675 (downCost.drop 11) 2 45477508 10192854
    (by decide) (by decide) down6Chunk39 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 10) 1 29538586 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 9) 2 45477508 10192854 = false := by
  change scan (hit6) (15938922 :: downCost.drop 10) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 15938922 (downCost.drop 10) 2 45477508 10192854
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 9) 1 31263087 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 8) 2 45477508 10192854 = false := by
  change scan (hit6) (14214421 :: downCost.drop 9) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 9) 2 45477508 10192854
    (by decide) (by decide) down6Chunk43 down6Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 8) 1 33308312 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 7) 2 45477508 10192854 = false := by
  change scan (hit6) (12169196 :: downCost.drop 8) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 8) 2 45477508 10192854
    (by decide) (by decide) down6Chunk45 down6Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 7) 1 34067747 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 6) 2 45477508 10192854 = false := by
  change scan (hit6) (11409761 :: downCost.drop 7) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 7) 2 45477508 10192854
    (by decide) (by decide) down6Chunk47 down6Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 6) 1 34462833 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 5) 2 45477508 10192854 = false := by
  change scan (hit6) (11014675 :: downCost.drop 6) 2 45477508 10192854 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 6) 2 45477508 10192854
    (by decide) (by decide) down6Chunk49 down6Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 4) 3 55670362 0 = false := by
  change scan (hit6) (10192854 :: downCost.drop 5) 3 55670362 0 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 5) 3 55670362 0
    (by decide) (by decide) down6Chunk24 down6Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 18) 2 46792146 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 18) 1 27260193 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 17) 2 46792146 8878216 = false := by
  change scan (hit6) (19531953 :: downCost.drop 18) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 19531953 (downCost.drop 18) 2 46792146 8878216
    (by decide) (by decide) down6Chunk53 down6Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 17) 1 27559712 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 16) 2 46792146 8878216 = false := by
  change scan (hit6) (19232434 :: downCost.drop 17) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 19232434 (downCost.drop 17) 2 46792146 8878216
    (by decide) (by decide) down6Chunk55 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 16) 1 28051165 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 15) 2 46792146 8878216 = false := by
  change scan (hit6) (18740981 :: downCost.drop 16) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 18740981 (downCost.drop 16) 2 46792146 8878216
    (by decide) (by decide) down6Chunk57 down6Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 15) 1 28596501 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 14) 2 46792146 8878216 = false := by
  change scan (hit6) (18195645 :: downCost.drop 15) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 18195645 (downCost.drop 15) 2 46792146 8878216
    (by decide) (by decide) down6Chunk59 down6Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 14) 1 28790907 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 13) 2 46792146 8878216 = false := by
  change scan (hit6) (18001239 :: downCost.drop 14) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 18001239 (downCost.drop 14) 2 46792146 8878216
    (by decide) (by decide) down6Chunk61 down6Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 13) 1 29864158 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 12) 2 46792146 8878216 = false := by
  change scan (hit6) (16927988 :: downCost.drop 13) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 16927988 (downCost.drop 13) 2 46792146 8878216
    (by decide) (by decide) down6Chunk63 down6Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 12) 1 30100094 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 11) 2 46792146 8878216 = false := by
  change scan (hit6) (16692052 :: downCost.drop 12) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 16692052 (downCost.drop 12) 2 46792146 8878216
    (by decide) (by decide) down6Chunk65 down6Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 11) 1 30594471 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 10) 2 46792146 8878216 = false := by
  change scan (hit6) (16197675 :: downCost.drop 11) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 16197675 (downCost.drop 11) 2 46792146 8878216
    (by decide) (by decide) down6Chunk67 down6Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 10) 1 30853224 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 9) 2 46792146 8878216 = false := by
  change scan (hit6) (15938922 :: downCost.drop 10) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 15938922 (downCost.drop 10) 2 46792146 8878216
    (by decide) (by decide) down6Chunk69 down6Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 9) 1 32577725 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 8) 2 46792146 8878216 = false := by
  change scan (hit6) (14214421 :: downCost.drop 9) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 9) 2 46792146 8878216
    (by decide) (by decide) down6Chunk71 down6Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 8) 1 34622950 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 7) 2 46792146 8878216 = false := by
  change scan (hit6) (12169196 :: downCost.drop 8) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 8) 2 46792146 8878216
    (by decide) (by decide) down6Chunk73 down6Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 7) 1 35382385 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 6) 2 46792146 8878216 = false := by
  change scan (hit6) (11409761 :: downCost.drop 7) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 7) 2 46792146 8878216
    (by decide) (by decide) down6Chunk75 down6Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 6) 1 35777471 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 5) 2 46792146 8878216 = false := by
  change scan (hit6) (11014675 :: downCost.drop 6) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 6) 2 46792146 8878216
    (by decide) (by decide) down6Chunk77 down6Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan (hit6) (downCost.drop 5) 1 36599292 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan (hit6) (downCost.drop 4) 2 46792146 8878216 = false := by
  change scan (hit6) (10192854 :: downCost.drop 5) 2 46792146 8878216 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 5) 2 46792146 8878216
    (by decide) (by decide) down6Chunk79 down6Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan (hit6) (downCost.drop 3) 3 55670362 0 = false := by
  change scan (hit6) (8878216 :: downCost.drop 4) 3 55670362 0 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 4) 3 55670362 0
    (by decide) (by decide) down6Chunk52 down6Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan (hit6) (downCost.drop 18) 2 47252954 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan (hit6) (downCost.drop 18) 1 27721001 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan (hit6) (downCost.drop 17) 2 47252954 8417408 = false := by
  change scan (hit6) (19531953 :: downCost.drop 18) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 19531953 (downCost.drop 18) 2 47252954 8417408
    (by decide) (by decide) down6Chunk83 down6Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan (hit6) (downCost.drop 17) 1 28020520 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan (hit6) (downCost.drop 16) 2 47252954 8417408 = false := by
  change scan (hit6) (19232434 :: downCost.drop 17) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 19232434 (downCost.drop 17) 2 47252954 8417408
    (by decide) (by decide) down6Chunk85 down6Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan (hit6) (downCost.drop 16) 1 28511973 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan (hit6) (downCost.drop 15) 2 47252954 8417408 = false := by
  change scan (hit6) (18740981 :: downCost.drop 16) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 18740981 (downCost.drop 16) 2 47252954 8417408
    (by decide) (by decide) down6Chunk87 down6Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan (hit6) (downCost.drop 15) 1 29057309 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan (hit6) (downCost.drop 14) 2 47252954 8417408 = false := by
  change scan (hit6) (18195645 :: downCost.drop 15) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 18195645 (downCost.drop 15) 2 47252954 8417408
    (by decide) (by decide) down6Chunk89 down6Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan (hit6) (downCost.drop 14) 1 29251715 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan (hit6) (downCost.drop 13) 2 47252954 8417408 = false := by
  change scan (hit6) (18001239 :: downCost.drop 14) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 18001239 (downCost.drop 14) 2 47252954 8417408
    (by decide) (by decide) down6Chunk91 down6Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan (hit6) (downCost.drop 13) 1 30324966 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan (hit6) (downCost.drop 12) 2 47252954 8417408 = false := by
  change scan (hit6) (16927988 :: downCost.drop 13) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 16927988 (downCost.drop 13) 2 47252954 8417408
    (by decide) (by decide) down6Chunk93 down6Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan (hit6) (downCost.drop 12) 1 30560902 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan (hit6) (downCost.drop 11) 2 47252954 8417408 = false := by
  change scan (hit6) (16692052 :: downCost.drop 12) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 16692052 (downCost.drop 12) 2 47252954 8417408
    (by decide) (by decide) down6Chunk95 down6Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan (hit6) (downCost.drop 11) 1 31055279 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan (hit6) (downCost.drop 10) 2 47252954 8417408 = false := by
  change scan (hit6) (16197675 :: downCost.drop 11) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 16197675 (downCost.drop 11) 2 47252954 8417408
    (by decide) (by decide) down6Chunk97 down6Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk100 : scan (hit6) (downCost.drop 10) 1 31314032 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk101 : scan (hit6) (downCost.drop 9) 2 47252954 8417408 = false := by
  change scan (hit6) (15938922 :: downCost.drop 10) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 15938922 (downCost.drop 10) 2 47252954 8417408
    (by decide) (by decide) down6Chunk99 down6Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk102 : scan (hit6) (downCost.drop 9) 1 33038533 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk103 : scan (hit6) (downCost.drop 8) 2 47252954 8417408 = false := by
  change scan (hit6) (14214421 :: downCost.drop 9) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 9) 2 47252954 8417408
    (by decide) (by decide) down6Chunk101 down6Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk104 : scan (hit6) (downCost.drop 8) 1 35083758 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk105 : scan (hit6) (downCost.drop 7) 2 47252954 8417408 = false := by
  change scan (hit6) (12169196 :: downCost.drop 8) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 8) 2 47252954 8417408
    (by decide) (by decide) down6Chunk103 down6Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk106 : scan (hit6) (downCost.drop 7) 1 35843193 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk107 : scan (hit6) (downCost.drop 6) 2 47252954 8417408 = false := by
  change scan (hit6) (11409761 :: downCost.drop 7) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 7) 2 47252954 8417408
    (by decide) (by decide) down6Chunk105 down6Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk108 : scan (hit6) (downCost.drop 6) 1 36238279 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk109 : scan (hit6) (downCost.drop 5) 2 47252954 8417408 = false := by
  change scan (hit6) (11014675 :: downCost.drop 6) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 6) 2 47252954 8417408
    (by decide) (by decide) down6Chunk107 down6Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk110 : scan (hit6) (downCost.drop 5) 1 37060100 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk111 : scan (hit6) (downCost.drop 4) 2 47252954 8417408 = false := by
  change scan (hit6) (10192854 :: downCost.drop 5) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 5) 2 47252954 8417408
    (by decide) (by decide) down6Chunk109 down6Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk112 : scan (hit6) (downCost.drop 4) 1 38374738 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk113 : scan (hit6) (downCost.drop 3) 2 47252954 8417408 = false := by
  change scan (hit6) (8878216 :: downCost.drop 4) 2 47252954 8417408 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 4) 2 47252954 8417408
    (by decide) (by decide) down6Chunk111 down6Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk114 : scan (hit6) (downCost.drop 2) 3 55670362 0 = false := by
  change scan (hit6) (8417408 :: downCost.drop 3) 3 55670362 0 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 3) 3 55670362 0
    (by decide) (by decide) down6Chunk82 down6Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk115 : scan (hit6) (downCost.drop 18) 2 49735135 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk116 : scan (hit6) (downCost.drop 18) 1 30203182 25467180 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk117 : scan (hit6) (downCost.drop 17) 2 49735135 5935227 = false := by
  change scan (hit6) (19531953 :: downCost.drop 18) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 19531953 (downCost.drop 18) 2 49735135 5935227
    (by decide) (by decide) down6Chunk115 down6Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk118 : scan (hit6) (downCost.drop 17) 1 30502701 25167661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk119 : scan (hit6) (downCost.drop 16) 2 49735135 5935227 = false := by
  change scan (hit6) (19232434 :: downCost.drop 17) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 19232434 (downCost.drop 17) 2 49735135 5935227
    (by decide) (by decide) down6Chunk117 down6Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk120 : scan (hit6) (downCost.drop 16) 1 30994154 24676208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk121 : scan (hit6) (downCost.drop 15) 2 49735135 5935227 = false := by
  change scan (hit6) (18740981 :: downCost.drop 16) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 18740981 (downCost.drop 16) 2 49735135 5935227
    (by decide) (by decide) down6Chunk119 down6Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk122 : scan (hit6) (downCost.drop 15) 1 31539490 24130872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk123 : scan (hit6) (downCost.drop 14) 2 49735135 5935227 = false := by
  change scan (hit6) (18195645 :: downCost.drop 15) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 18195645 (downCost.drop 15) 2 49735135 5935227
    (by decide) (by decide) down6Chunk121 down6Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk124 : scan (hit6) (downCost.drop 14) 1 31733896 23936466 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk125 : scan (hit6) (downCost.drop 13) 2 49735135 5935227 = false := by
  change scan (hit6) (18001239 :: downCost.drop 14) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 18001239 (downCost.drop 14) 2 49735135 5935227
    (by decide) (by decide) down6Chunk123 down6Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk126 : scan (hit6) (downCost.drop 13) 1 32807147 22863215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk127 : scan (hit6) (downCost.drop 12) 2 49735135 5935227 = false := by
  change scan (hit6) (16927988 :: downCost.drop 13) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 16927988 (downCost.drop 13) 2 49735135 5935227
    (by decide) (by decide) down6Chunk125 down6Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk128 : scan (hit6) (downCost.drop 12) 1 33043083 22627279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk129 : scan (hit6) (downCost.drop 11) 2 49735135 5935227 = false := by
  change scan (hit6) (16692052 :: downCost.drop 12) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 16692052 (downCost.drop 12) 2 49735135 5935227
    (by decide) (by decide) down6Chunk127 down6Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk130 : scan (hit6) (downCost.drop 11) 1 33537460 22132902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk131 : scan (hit6) (downCost.drop 10) 2 49735135 5935227 = false := by
  change scan (hit6) (16197675 :: downCost.drop 11) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 16197675 (downCost.drop 11) 2 49735135 5935227
    (by decide) (by decide) down6Chunk129 down6Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk132 : scan (hit6) (downCost.drop 10) 1 33796213 21874149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk133 : scan (hit6) (downCost.drop 9) 2 49735135 5935227 = false := by
  change scan (hit6) (15938922 :: downCost.drop 10) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 15938922 (downCost.drop 10) 2 49735135 5935227
    (by decide) (by decide) down6Chunk131 down6Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk134 : scan (hit6) (downCost.drop 9) 1 35520714 20149648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk135 : scan (hit6) (downCost.drop 8) 2 49735135 5935227 = false := by
  change scan (hit6) (14214421 :: downCost.drop 9) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 9) 2 49735135 5935227
    (by decide) (by decide) down6Chunk133 down6Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk136 : scan (hit6) (downCost.drop 8) 1 37565939 18104423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk137 : scan (hit6) (downCost.drop 7) 2 49735135 5935227 = false := by
  change scan (hit6) (12169196 :: downCost.drop 8) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 8) 2 49735135 5935227
    (by decide) (by decide) down6Chunk135 down6Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk138 : scan (hit6) (downCost.drop 7) 1 38325374 17344988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk139 : scan (hit6) (downCost.drop 6) 2 49735135 5935227 = false := by
  change scan (hit6) (11409761 :: downCost.drop 7) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 7) 2 49735135 5935227
    (by decide) (by decide) down6Chunk137 down6Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk140 : scan (hit6) (downCost.drop 6) 1 38720460 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk141 : scan (hit6) (downCost.drop 5) 2 49735135 5935227 = false := by
  change scan (hit6) (11014675 :: downCost.drop 6) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 6) 2 49735135 5935227
    (by decide) (by decide) down6Chunk139 down6Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk142 : scan (hit6) (downCost.drop 5) 1 39542281 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk143 : scan (hit6) (downCost.drop 4) 2 49735135 5935227 = false := by
  change scan (hit6) (10192854 :: downCost.drop 5) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 5) 2 49735135 5935227
    (by decide) (by decide) down6Chunk141 down6Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk144 : scan (hit6) (downCost.drop 4) 1 40856919 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk145 : scan (hit6) (downCost.drop 3) 2 49735135 5935227 = false := by
  change scan (hit6) (8878216 :: downCost.drop 4) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 4) 2 49735135 5935227
    (by decide) (by decide) down6Chunk143 down6Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk146 : scan (hit6) (downCost.drop 3) 1 41317727 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk147 : scan (hit6) (downCost.drop 2) 2 49735135 5935227 = false := by
  change scan (hit6) (8417408 :: downCost.drop 3) 2 49735135 5935227 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 3) 2 49735135 5935227
    (by decide) (by decide) down6Chunk145 down6Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk148 : scan (hit6) (downCost.drop 1) 3 55670362 0 = false := by
  change scan (hit6) (5935227 :: downCost.drop 2) 3 55670362 0 = false
  exact scan_reassemble (hit6) 5935227 (downCost.drop 2) 3 55670362 0
    (by decide) (by decide) down6Chunk114 down6Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk149 : scan (hit6) (downCost.drop 18) 2 51374070 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk150 : scan (hit6) (downCost.drop 18) 1 31842117 23828245 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk151 : scan (hit6) (downCost.drop 17) 2 51374070 4296292 = false := by
  change scan (hit6) (19531953 :: downCost.drop 18) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 19531953 (downCost.drop 18) 2 51374070 4296292
    (by decide) (by decide) down6Chunk149 down6Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk152 : scan (hit6) (downCost.drop 17) 1 32141636 23528726 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk153 : scan (hit6) (downCost.drop 16) 2 51374070 4296292 = false := by
  change scan (hit6) (19232434 :: downCost.drop 17) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 19232434 (downCost.drop 17) 2 51374070 4296292
    (by decide) (by decide) down6Chunk151 down6Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk154 : scan (hit6) (downCost.drop 16) 1 32633089 23037273 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk155 : scan (hit6) (downCost.drop 15) 2 51374070 4296292 = false := by
  change scan (hit6) (18740981 :: downCost.drop 16) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 18740981 (downCost.drop 16) 2 51374070 4296292
    (by decide) (by decide) down6Chunk153 down6Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk156 : scan (hit6) (downCost.drop 15) 1 33178425 22491937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk157 : scan (hit6) (downCost.drop 14) 2 51374070 4296292 = false := by
  change scan (hit6) (18195645 :: downCost.drop 15) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 18195645 (downCost.drop 15) 2 51374070 4296292
    (by decide) (by decide) down6Chunk155 down6Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk158 : scan (hit6) (downCost.drop 14) 1 33372831 22297531 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk159 : scan (hit6) (downCost.drop 13) 2 51374070 4296292 = false := by
  change scan (hit6) (18001239 :: downCost.drop 14) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 18001239 (downCost.drop 14) 2 51374070 4296292
    (by decide) (by decide) down6Chunk157 down6Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk160 : scan (hit6) (downCost.drop 13) 1 34446082 21224280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk161 : scan (hit6) (downCost.drop 12) 2 51374070 4296292 = false := by
  change scan (hit6) (16927988 :: downCost.drop 13) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 16927988 (downCost.drop 13) 2 51374070 4296292
    (by decide) (by decide) down6Chunk159 down6Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk162 : scan (hit6) (downCost.drop 12) 1 34682018 20988344 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk163 : scan (hit6) (downCost.drop 11) 2 51374070 4296292 = false := by
  change scan (hit6) (16692052 :: downCost.drop 12) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 16692052 (downCost.drop 12) 2 51374070 4296292
    (by decide) (by decide) down6Chunk161 down6Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk164 : scan (hit6) (downCost.drop 11) 1 35176395 20493967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk165 : scan (hit6) (downCost.drop 10) 2 51374070 4296292 = false := by
  change scan (hit6) (16197675 :: downCost.drop 11) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 16197675 (downCost.drop 11) 2 51374070 4296292
    (by decide) (by decide) down6Chunk163 down6Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk166 : scan (hit6) (downCost.drop 10) 1 35435148 20235214 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk167 : scan (hit6) (downCost.drop 9) 2 51374070 4296292 = false := by
  change scan (hit6) (15938922 :: downCost.drop 10) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 15938922 (downCost.drop 10) 2 51374070 4296292
    (by decide) (by decide) down6Chunk165 down6Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk168 : scan (hit6) (downCost.drop 9) 1 37159649 18510713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk169 : scan (hit6) (downCost.drop 8) 2 51374070 4296292 = false := by
  change scan (hit6) (14214421 :: downCost.drop 9) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 14214421 (downCost.drop 9) 2 51374070 4296292
    (by decide) (by decide) down6Chunk167 down6Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk170 : scan (hit6) (downCost.drop 8) 1 39204874 16465488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk171 : scan (hit6) (downCost.drop 7) 2 51374070 4296292 = false := by
  change scan (hit6) (12169196 :: downCost.drop 8) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 12169196 (downCost.drop 8) 2 51374070 4296292
    (by decide) (by decide) down6Chunk169 down6Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk172 : scan (hit6) (downCost.drop 7) 1 39964309 15706053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk173 : scan (hit6) (downCost.drop 6) 2 51374070 4296292 = false := by
  change scan (hit6) (11409761 :: downCost.drop 7) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 11409761 (downCost.drop 7) 2 51374070 4296292
    (by decide) (by decide) down6Chunk171 down6Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk174 : scan (hit6) (downCost.drop 6) 1 40359395 15310967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk175 : scan (hit6) (downCost.drop 5) 2 51374070 4296292 = false := by
  change scan (hit6) (11014675 :: downCost.drop 6) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 11014675 (downCost.drop 6) 2 51374070 4296292
    (by decide) (by decide) down6Chunk173 down6Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk176 : scan (hit6) (downCost.drop 5) 1 41181216 14489146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk177 : scan (hit6) (downCost.drop 4) 2 51374070 4296292 = false := by
  change scan (hit6) (10192854 :: downCost.drop 5) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 10192854 (downCost.drop 5) 2 51374070 4296292
    (by decide) (by decide) down6Chunk175 down6Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk178 : scan (hit6) (downCost.drop 4) 1 42495854 13174508 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk179 : scan (hit6) (downCost.drop 3) 2 51374070 4296292 = false := by
  change scan (hit6) (8878216 :: downCost.drop 4) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 8878216 (downCost.drop 4) 2 51374070 4296292
    (by decide) (by decide) down6Chunk177 down6Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk180 : scan (hit6) (downCost.drop 3) 1 42956662 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk181 : scan (hit6) (downCost.drop 2) 2 51374070 4296292 = false := by
  change scan (hit6) (8417408 :: downCost.drop 3) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 8417408 (downCost.drop 3) 2 51374070 4296292
    (by decide) (by decide) down6Chunk179 down6Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk182 : scan (hit6) (downCost.drop 2) 1 45438843 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk183 : scan (hit6) (downCost.drop 1) 2 51374070 4296292 = false := by
  change scan (hit6) (5935227 :: downCost.drop 2) 2 51374070 4296292 = false
  exact scan_reassemble (hit6) 5935227 (downCost.drop 2) 2 51374070 4296292
    (by decide) (by decide) down6Chunk181 down6Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 3 55670362 0 = false := by
  change scan (hit6) (4296292 :: downCost.drop 1) 3 55670362 0 = false
  exact scan_reassemble (hit6) 4296292 (downCost.drop 1) 3 55670362 0
    (by decide) (by decide) down6Chunk148 down6Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 242256035 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 242256035 104765448 3 6 18648927 49095086 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([4296292,5935227,8417408] : List ℕ).toFinset downCost.toFinset 3 8417408 18648927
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := SparseExchangePoints.answer
