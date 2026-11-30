import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def hit4 (q : ℕ) : Bool := (if q < 40981950 then (if q < 34746561 then (if q < 32159257 then (if q < 31131290 then (if q < 30609918 then (if q < 30434511 then (if q < 30244975 then (if q < 30192266 then (if q < 30174324 then (q == 30109581) else (q == 30174324)) else (if q < 30195168 then (q == 30192266) else (q == 30195168))) else (if q < 30291550 then (if q < 30263712 then (q == 30244975) else (q == 30263712)) else (if q < 30306811 then (q == 30291550) else (if q < 30362364 then (q == 30306811) else (q == 30362364))))) else (if q < 30474007 then (if q < 30440112 then (if q < 30439213 then (q == 30434511) else (q == 30439213)) else (if q < 30458746 then (q == 30440112) else (q == 30458746))) else (if q < 30520011 then (if q < 30509475 then (q == 30474007) else (q == 30509475)) else (if q < 30584696 then (q == 30520011) else (if q < 30607308 then (q == 30584696) else (q == 30607308)))))) else (if q < 30745473 then (if q < 30687207 then (if q < 30628012 then (if q < 30627795 then (q == 30609918) else (q == 30627795)) else (if q < 30628655 then (q == 30628012) else (q == 30628655))) else (if q < 30696339 then (if q < 30693398 then (q == 30687207) else (q == 30693398)) else (if q < 30724177 then (q == 30696339) else (if q < 30737936 then (q == 30724177) else (q == 30737936))))) else (if q < 30958251 then (if q < 30807148 then (if q < 30764049 then (q == 30745473) else (q == 30764049)) else (if q < 30867138 then (q == 30807148) else (if q < 30942703 then (q == 30867138) else (q == 30942703)))) else (if q < 31039085 then (if q < 31029480 then (q == 30958251) else (q == 31029480)) else (if q < 31067568 then (q == 31039085) else (if q < 31128349 then (q == 31067568) else (q == 31128349))))))) else (if q < 31708688 then (if q < 31406326 then (if q < 31356810 then (if q < 31207556 then (if q < 31186748 then (q == 31131290) else (q == 31186748)) else (if q < 31239992 then (q == 31207556) else (q == 31239992))) else (if q < 31375330 then (if q < 31374752 then (q == 31356810) else (q == 31374752)) else (if q < 31375547 then (q == 31375330) else (if q < 31378157 then (q == 31375547) else (q == 31378157))))) else (if q < 31599986 then (if q < 31546842 then (if q < 31471712 then (q == 31406326) else (q == 31471712)) else (if q < 31597084 then (q == 31546842) else (q == 31597084))) else (if q < 31640183 then (if q < 31621699 then (q == 31599986) else (q == 31621699)) else (if q < 31640400 then (q == 31640183) else (if q < 31705786 then (q == 31640400) else (q == 31705786)))))) else (if q < 31955091 then (if q < 31875884 then (if q < 31767182 then (if q < 31711629 then (q == 31708688) else (q == 31711629)) else (if q < 31810281 then (q == 31767182) else (q == 31810281))) else (if q < 31882428 then (if q < 31878825 then (q == 31875884) else (q == 31878825)) else (if q < 31906663 then (q == 31882428) else (if q < 31936250 then (q == 31906663) else (q == 31936250))))) else (if q < 32049624 then (if q < 31964929 then (if q < 31957392 then (q == 31955091) else (q == 31957392)) else (if q < 32032613 then (q == 31964929) else (if q < 32042218 then (q == 32032613) else (q == 32042218)))) else (if q < 32140737 then (if q < 32076572 then (q == 32049624) else (q == 32076572)) else (if q < 32141315 then (q == 32140737) else (if q < 32153861 then (q == 32141315) else (q == 32153861)))))))) else (if q < 33341743 then (if q < 32712464 then (if q < 32487002 then (if q < 32347521 then (if q < 32211966 then (if q < 32193390 then (q == 32159257) else (q == 32193390)) else (if q < 32250054 then (q == 32211966) else (q == 32250054))) else (if q < 32387718 then (if q < 32369234 then (q == 32347521) else (q == 32369234)) else (if q < 32387935 then (q == 32387718) else (if q < 32390620 then (q == 32387935) else (q == 32390620))))) else (if q < 32612374 then (if q < 32523022 then (if q < 32515485 then (q == 32487002) else (q == 32515485)) else (if q < 32557816 then (q == 32523022) else (q == 32557816))) else (if q < 32634665 then (if q < 32629963 then (q == 32612374) else (q == 32629963)) else (if q < 32654198 then (q == 32634665) else (if q < 32704927 then (q == 32654198) else (q == 32704927)))))) else (if q < 32977317 then (if q < 32822669 then (if q < 32779570 then (if q < 32721076 then (q == 32712464) else (q == 32721076)) else (if q < 32780148 then (q == 32779570) else (q == 32780148))) else (if q < 32841406 then (if q < 32823464 then (q == 32822669) else (q == 32823464)) else (if q < 32888272 then (q == 32841406) else (if q < 32974707 then (q == 32888272) else (q == 32974707))))) else (if q < 33174547 then (if q < 33054606 then (if q < 33045001 then (q == 32977317) else (q == 33045001)) else (if q < 33118736 then (q == 33054606) else (if q < 33153703 then (q == 33118736) else (q == 33153703)))) else (if q < 33263020 then (if q < 33215099 then (q == 33174547) else (q == 33215099)) else (if q < 33270557 then (q == 33263020) else (if q < 33323801 then (q == 33270557) else (q == 33323801))))))) else (if q < 33962634 then (if q < 33697971 then (if q < 33535410 then (if q < 33403008 then (if q < 33359909 then (q == 33341743) else (q == 33359909)) else (if q < 33490135 then (q == 33403008) else (q == 33490135))) else (if q < 33570204 then (if q < 33564075 then (q == 33535410) else (q == 33564075)) else (if q < 33607174 then (q == 33570204) else (if q < 33607391 then (q == 33607174) else (q == 33607391))))) else (if q < 33795438 then (if q < 33724209 then (if q < 33705508 then (q == 33697971) else (q == 33705508)) else (if q < 33724852 then (q == 33724209) else (if q < 33792536 then (q == 33724852) else (q == 33792536)))) else (if q < 33835852 then (if q < 33817151 then (q == 33795438) else (q == 33817151)) else (if q < 33903241 then (q == 33835852) else (if q < 33922082 then (q == 33903241) else (q == 33922082)))))) else (if q < 34354709 then (if q < 34237670 then (if q < 34165484 then (if q < 34160381 then (q == 33962634) else (q == 34160381)) else (if q < 34227487 then (q == 34165484) else (q == 34227487))) else (if q < 34282945 then (if q < 34246224 then (q == 34237670) else (q == 34246224)) else (if q < 34289323 then (q == 34282945) else (if q < 34336189 then (q == 34289323) else (q == 34336189))))) else (if q < 34471744 then (if q < 34422624 then (if q < 34354926 then (q == 34354709) else (q == 34354926)) else (if q < 34445506 then (q == 34422624) else (if q < 34453043 then (q == 34445506) else (q == 34453043)))) else (if q < 34579365 then (if q < 34502523 then (q == 34471744) else (q == 34502523)) else (if q < 34717896 then (q == 34579365) else (if q < 34718474 then (q == 34717896) else (q == 34718474))))))))) else (if q < 37777950 then (if q < 36330033 then (if q < 35465431 then (if q < 35036858 then (if q < 34915629 then (if q < 34807826 then (if q < 34789660 then (q == 34746561) else (q == 34789660)) else (if q < 34913019 then (q == 34807826) else (q == 34913019))) else (if q < 34975022 then (if q < 34925215 then (q == 34915629) else (q == 34925215)) else (if q < 35011992 then (q == 34975022) else (if q < 35021597 then (q == 35011992) else (q == 35021597))))) else (if q < 35172769 then (if q < 35169260 then (if q < 35085727 then (q == 35036858) else (q == 35085727)) else (if q < 35170159 then (q == 35169260) else (q == 35170159))) else (if q < 35326900 then (if q < 35250058 then (q == 35172769) else (q == 35250058)) else (if q < 35347970 then (q == 35326900) else (if q < 35369999 then (q == 35347970) else (q == 35369999)))))) else (if q < 35900960 then (if q < 35691200 then (if q < 35537195 then (if q < 35502401 then (q == 35465431) else (q == 35502401)) else (if q < 35579690 then (q == 35537195) else (q == 35579690))) else (if q < 35730862 then (if q < 35694141 then (q == 35691200) else (q == 35694141)) else (if q < 35759527 then (q == 35730862) else (if q < 35802843 then (q == 35759527) else (q == 35802843))))) else (if q < 36098115 then (if q < 35919661 then (if q < 35918762 then (q == 35900960) else (q == 35918762)) else (if q < 35937603 then (q == 35919661) else (if q < 36095505 then (q == 35937603) else (q == 36095505)))) else (if q < 36194478 then (if q < 36184550 then (q == 36098115) else (q == 36184550)) else (if q < 36249293 then (q == 36194478) else (if q < 36249936 then (q == 36249293) else (q == 36249936))))))) else (if q < 36996828 then (if q < 36666297 then (if q < 36438735 then (if q < 36360936 then (if q < 36351746 then (q == 36330033) else (q == 36351746)) else (if q < 36373132 then (q == 36360936) else (q == 36373132))) else (if q < 36469514 then (if q < 36441676 then (q == 36438735) else (q == 36441676)) else (if q < 36612475 then (q == 36469514) else (if q < 36617177 then (q == 36612475) else (q == 36617177))))) else (if q < 36774817 then (if q < 36703588 then (if q < 36684887 then (q == 36666297) else (q == 36684887)) else (if q < 36762176 then (q == 36703588) else (q == 36762176))) else (if q < 36913348 then (if q < 36812905 then (q == 36774817) else (q == 36812905)) else (if q < 36932085 then (q == 36913348) else (if q < 36942013 then (q == 36932085) else (q == 36942013)))))) else (if q < 37342421 then (if q < 37120667 then (if q < 37027607 then (if q < 36999438 then (q == 36996828) else (q == 36999438)) else (if q < 37101248 then (q == 37027607) else (q == 37101248))) else (if q < 37245532 then (if q < 37217049 then (q == 37120667) else (q == 37217049)) else (if q < 37253069 then (q == 37245532) else (if q < 37261681 then (q == 37253069) else (q == 37261681))))) else (if q < 37451123 then (if q < 37385520 then (if q < 37364712 then (q == 37342421) else (q == 37364712)) else (if q < 37431779 then (q == 37385520) else (if q < 37432422 then (q == 37431779) else (q == 37432422)))) else (if q < 37681587 then (if q < 37543422 then (q == 37451123) else (q == 37543422)) else (if q < 37697853 then (q == 37681587) else (if q < 37775142 then (q == 37697853) else (q == 37775142)))))))) else (if q < 39296700 then (if q < 38444167 then (if q < 38179314 then (if q < 37886652 then (if q < 37848783 then (if q < 37799663 then (q == 37777950) else (q == 37799663)) else (if q < 37885753 then (q == 37848783) else (q == 37885753))) else (if q < 38009216 then (if q < 37904594 then (q == 37886652) else (q == 37904594)) else (if q < 38114214 then (q == 38009216) else (if q < 38133055 then (q == 38114214) else (q == 38133055))))) else (if q < 38265457 then (if q < 38210093 then (if q < 38181924 then (q == 38179314) else (q == 38181924)) else (if q < 38260822 then (q == 38210093) else (q == 38260822))) else (if q < 38380002 then (if q < 38268359 then (q == 38265457) else (q == 38268359)) else (if q < 38428018 then (q == 38380002) else (if q < 38435555 then (q == 38428018) else (q == 38435555)))))) else (if q < 38895531 then (if q < 38547198 then (if q < 38462687 then (if q < 38444745 then (q == 38444167) else (q == 38444745)) else (if q < 38525485 then (q == 38462687) else (q == 38525485))) else (if q < 38700986 then (if q < 38633288 then (q == 38547198) else (q == 38633288)) else (if q < 38790338 then (q == 38700986) else (if q < 38880339 then (q == 38790338) else (q == 38880339))))) else (if q < 39015894 then (if q < 38899040 then (if q < 38898141 then (q == 38895531) else (q == 38898141)) else (if q < 38957628 then (q == 38899040) else (if q < 39008357 then (q == 38957628) else (q == 39008357)))) else (if q < 39191702 then (if q < 39068239 then (q == 39015894) else (q == 39068239)) else (if q < 39228672 then (q == 39191702) else (if q < 39280747 then (q == 39228672) else (q == 39280747))))))) else (if q < 40078017 then (if q < 39645676 then (if q < 39448521 then (if q < 39352511 then (if q < 39309412 then (q == 39296700) else (q == 39309412)) else (if q < 39447943 then (q == 39352511) else (q == 39447943))) else (if q < 39537873 then (if q < 39457133 then (q == 39448521) else (q == 39457133)) else (if q < 39627231 then (q == 39537873) else (if q < 39645173 then (q == 39627231) else (q == 39645173))))) else (if q < 39883472 then (if q < 39713374 then (if q < 39648578 then (q == 39645676) else (q == 39648578)) else (if q < 39815774 then (q == 39713374) else (if q < 39867505 then (q == 39815774) else (q == 39867505)))) else (if q < 39910821 then (if q < 39910604 then (q == 39883472) else (q == 39910604)) else (if q < 39976207 then (q == 39910821) else (if q < 40028282 then (q == 39976207) else (q == 40028282)))))) else (if q < 40631007 then (if q < 40232448 then (if q < 40081205 then (if q < 40080627 then (q == 40078017) else (q == 40080627)) else (if q < 40100046 then (q == 40081205) else (q == 40100046))) else (if q < 40411158 then (if q < 40343448 then (q == 40232448) else (q == 40343448)) else (if q < 40460909 then (q == 40411158) else (if q < 40463811 then (q == 40460909) else (q == 40463811))))) else (if q < 40757329 then (if q < 40658139 then (if q < 40639619 then (q == 40631007) else (q == 40639619)) else (if q < 40658356 then (q == 40658139) else (if q < 40660966 then (q == 40658356) else (q == 40660966)))) else (if q < 40895860 then (if q < 40828162 then (q == 40757329) else (q == 40828162)) else (if q < 40914597 then (q == 40895860) else (if q < 40979340 then (q == 40914597) else (q == 40979340)))))))))) else (if q < 50434857 then (if q < 45141205 then (if q < 42744775 then (if q < 41729485 then (if q < 41325027 then (if q < 41093593 then (if q < 41090983 then (if q < 41049991 then (q == 40981950) else (q == 41049991)) else (if q < 41093090 then (q == 41090983) else (q == 41093090))) else (if q < 41247738 then (if q < 41158693 then (q == 41093593) else (q == 41158693)) else (if q < 41263691 then (q == 41247738) else (if q < 41315422 then (q == 41263691) else (q == 41315422))))) else (if q < 41504864 then (if q < 41424124 then (if q < 41414934 then (q == 41325027) else (q == 41414934)) else (if q < 41476199 then (q == 41424124) else (q == 41476199))) else (if q < 41643395 then (if q < 41525934 then (q == 41504864) else (q == 41525934)) else (if q < 41664099 then (q == 41643395) else (if q < 41680365 then (q == 41664099) else (q == 41680365)))))) else (if q < 42164436 then (if q < 41994630 then (if q < 41840625 then (if q < 41757654 then (q == 41729485) else (q == 41757654)) else (if q < 41991728 then (q == 41840625) else (q == 41991728))) else (if q < 42062957 then (if q < 41995273 then (q == 41994630) else (q == 41995273)) else (if q < 42106273 then (q == 42062957) else (if q < 42161826 then (q == 42106273) else (q == 42161826))))) else (if q < 42427257 then (if q < 42276079 then (if q < 42273469 then (q == 42164436) else (q == 42273469)) else (if q < 42362514 then (q == 42276079) else (if q < 42411634 then (q == 42362514) else (q == 42411634)))) else (if q < 42497908 then (if q < 42427900 then (q == 42427257) else (q == 42427900)) else (if q < 42606610 then (q == 42497908) else (if q < 42742165 then (q == 42606610) else (q == 42742165))))))) else (if q < 43631090 then (if q < 43174214 then (if q < 42940140 then (if q < 42862851 then (if q < 42772944 then (q == 42744775) else (q == 42772944)) else (if q < 42911971 then (q == 42862851) else (q == 42911971))) else (if q < 42998406 then (if q < 42990869 then (q == 42940140) else (q == 42990869)) else (if q < 43007018 then (q == 42998406) else (if q < 43110049 then (q == 43007018) else (q == 43110049))))) else (if q < 43439645 then (if q < 43177402 then (if q < 43174792 then (q == 43174214) else (q == 43174792)) else (if q < 43245443 then (q == 43177402) else (q == 43245443))) else (if q < 43520479 then (if q < 43443190 then (q == 43439645) else (q == 43443190)) else (if q < 43609743 then (q == 43520479) else (if q < 43610386 then (q == 43609743) else (q == 43610386)))))) else (if q < 44357278 then (if q < 44010794 then (if q < 43859551 then (if q < 43754553 then (q == 43631090) else (q == 43754553)) else (if q < 43958719 then (q == 43859551) else (q == 43958719))) else (if q < 44189183 then (if q < 44187180 then (q == 44010794) else (q == 44187180)) else (if q < 44190082 then (q == 44189183) else (if q < 44208024 then (q == 44190082) else (q == 44208024))))) else (if q < 44640651 then (if q < 44378625 then (if q < 44359888 then (q == 44357278) else (q == 44359888)) else (if q < 44446323 then (q == 44378625) else (if q < 44622131 then (q == 44446323) else (q == 44622131)))) else (if q < 44643478 then (if q < 44640868 then (q == 44640651) else (q == 44640868)) else (if q < 44936718 then (q == 44643478) else (if q < 44974009 then (q == 44936718) else (q == 44974009)))))))) else (if q < 47397023 then (if q < 46119204 then (if q < 45612842 then (if q < 45369666 then (if q < 45201571 then (if q < 45193858 then (q == 45141205) else (q == 45193858)) else (if q < 45202470 then (q == 45201571) else (q == 45202470))) else (if q < 45391013 then (if q < 45371669 then (q == 45369666) else (q == 45371669)) else (if q < 45406636 then (q == 45391013) else (if q < 45458711 then (q == 45406636) else (q == 45458711))))) else (if q < 45826542 then (if q < 45721544 then (if q < 45655941 then (q == 45612842) else (q == 45655941)) else (if q < 45823137 then (q == 45721544) else (q == 45823137))) else (if q < 45977785 then (if q < 45949106 then (q == 45826542) else (q == 45949106)) else (if q < 46045469 then (q == 45977785) else (if q < 46088785 then (q == 46045469) else (q == 46088785)))))) else (if q < 46727287 then (if q < 46384635 then (if q < 46206246 then (if q < 46154171 then (q == 46119204) else (q == 46154171)) else (if q < 46384057 then (q == 46206246) else (q == 46384057))) else (if q < 46535878 then (if q < 46403476 then (q == 46384635) else (q == 46403476)) else (if q < 46589122 then (q == 46535878) else (if q < 46724677 then (q == 46589122) else (q == 46724677))))) else (if q < 47168562 then (if q < 46838930 then (if q < 46836320 then (q == 46727287) else (q == 46836320)) else (if q < 47060759 then (q == 46838930) else (if q < 47131592 then (q == 47060759) else (q == 47131592)))) else (if q < 47227955 then (if q < 47169461 then (q == 47168562) else (q == 47169461)) else (if q < 47285380 then (q == 47227955) else (if q < 47336657 then (q == 47285380) else (q == 47336657))))))) else (if q < 48922739 then (if q < 47983795 then (if q < 47567121 then (if q < 47474822 then (if q < 47425702 then (q == 47397023) else (q == 47425702)) else (if q < 47502991 then (q == 47474822) else (q == 47502991))) else (if q < 47737065 then (if q < 47718364 then (q == 47567121) else (q == 47718364)) else (if q < 47808294 then (q == 47737065) else (if q < 47916097 then (q == 47808294) else (q == 47916097))))) else (if q < 48467866 then (if q < 48172594 then (if q < 48032915 then (q == 47983795) else (q == 48032915)) else (if q < 48173237 then (q == 48172594) else (if q < 48351048 then (q == 48173237) else (q == 48351048)))) else (if q < 48731330 then (if q < 48579509 then (q == 48467866) else (q == 48579509)) else (if q < 48919230 then (q == 48731330) else (if q < 48920129 then (q == 48919230) else (q == 48920129)))))) else (if q < 49913816 then (if q < 49215401 then (if q < 49166281 then (if q < 49098583 then (q == 48922739) else (q == 49098583)) else (if q < 49184982 then (q == 49166281) else (q == 49184982))) else (if q < 49364014 then (if q < 49252371 then (q == 49215401) else (q == 49252371)) else (if q < 49480832 then (q == 49364014) else (if q < 49704056 then (q == 49480832) else (q == 49704056))))) else (if q < 50101716 then (if q < 49932517 then (if q < 49931618 then (q == 49913816) else (q == 49931618)) else (if q < 49934520 then (q == 49932517) else (if q < 49999906 then (q == 49934520) else (q == 49999906)))) else (if q < 50264759 then (if q < 50262149 then (q == 50101716) else (q == 50262149)) else (if q < 50367147 then (q == 50264759) else (if q < 50385988 then (q == 50367147) else (q == 50385988))))))))) else (if q < 57190258 then (if q < 53309556 then (if q < 51898609 then (if q < 51182392 then (if q < 50946908 then (if q < 50663318 then (if q < 50546500 then (q == 50434857) else (q == 50546500)) else (if q < 50682055 then (q == 50663318) else (q == 50682055))) else (if q < 51114104 then (if q < 51012294 then (q == 50946908) else (q == 51012294)) else (if q < 51114682 then (q == 51114104) else (if q < 51151973 then (q == 51114682) else (q == 51151973))))) else (if q < 51447823 then (if q < 51444635 then (if q < 51379535 then (q == 51182392) else (q == 51379535)) else (if q < 51447245 then (q == 51444635) else (q == 51447245))) else (if q < 51694443 then (if q < 51549633 then (q == 51447823) else (q == 51549633)) else (if q < 51710066 then (q == 51694443) else (if q < 51790806 then (q == 51710066) else (q == 51790806)))))) else (if q < 52460211 then (if q < 52129972 then (if q < 52015427 then (if q < 51899508 then (q == 51898609) else (q == 51899508)) else (if q < 52127070 then (q == 52015427) else (q == 52127070))) else (if q < 52281215 then (if q < 52194780 then (q == 52129972) else (q == 52194780)) else (if q < 52297168 then (q == 52281215) else (if q < 52457601 then (q == 52297168) else (q == 52457601))))) else (if q < 52913899 then (if q < 52630309 then (if q < 52562021 then (q == 52460211) else (q == 52562021)) else (if q < 52713842 then (q == 52630309) else (if q < 52892552 then (q == 52713842) else (q == 52892552)))) else (if q < 53081095 then (if q < 53030717 then (q == 52913899) else (q == 53030717)) else (if q < 53142360 then (q == 53081095) else (if q < 53197913 then (q == 53142360) else (q == 53197913))))))) else (if q < 55109351 then (if q < 53982418 then (if q < 53642697 then (if q < 53463344 then (if q < 53346526 then (q == 53309556) else (q == 53346526)) else (if q < 53640087 then (q == 53463344) else (q == 53640087))) else (if q < 53729132 then (if q < 53661434 then (q == 53642697) else (q == 53661434)) else (if q < 53778252 then (q == 53729132) else (if q < 53896328 then (q == 53778252) else (q == 53896328))))) else (if q < 54529012 then (if q < 54210879 then (if q < 54094061 then (q == 53982418) else (q == 54094061)) else (if q < 54476667 then (q == 54210879) else (q == 54476667))) else (if q < 54664567 then (if q < 54645830 then (q == 54529012) else (q == 54645830)) else (if q < 54994806 then (q == 54664567) else (if q < 54997708 then (q == 54994806) else (q == 54997708)))))) else (if q < 56010096 then (if q < 55393365 then (if q < 55226169 then (if q < 55164904 then (q == 55109351) else (q == 55164904)) else (if q < 55276547 then (q == 55226169) else (q == 55276547))) else (if q < 55676955 then (if q < 55430335 then (q == 55393365) else (q == 55430335)) else (if q < 55745243 then (q == 55676955) else (if q < 56007486 then (q == 55745243) else (q == 56007486))))) else (if q < 56442723 then (if q < 56177292 then (if q < 56112484 then (q == 56010096) else (q == 56112484)) else (if q < 56177870 then (q == 56177292) else (if q < 56440113 then (q == 56177870) else (q == 56440113)))) else (if q < 56757631 then (if q < 56612821 then (q == 56442723) else (q == 56612821)) else (if q < 56860019 then (q == 56757631) else (if q < 57124872 then (q == 56860019) else (q == 57124872)))))))) else (if q < 62935595 then (if q < 59727755 then (if q < 58202039 then (if q < 57622599 then (if q < 57360356 then (if q < 57193160 then (q == 57190258) else (q == 57193160)) else (if q < 57455403 then (q == 57360356) else (q == 57455403))) else (if q < 57643946 then (if q < 57625209 then (q == 57622599) else (q == 57625209)) else (if q < 57760764 then (q == 57643946) else (if q < 57872407 then (q == 57760764) else (q == 57872407))))) else (if q < 58459179 then (if q < 58205548 then (if q < 58202938 then (q == 58202039) else (q == 58202938)) else (if q < 58372744 then (q == 58205548) else (q == 58372744))) else (if q < 59208681 then (if q < 59091863 then (q == 58459179) else (q == 59091863)) else (if q < 59384525 then (q == 59208681) else (if q < 59649956 then (q == 59384525) else (q == 59649956)))))) else (if q < 61468334 then (if q < 60397491 then (if q < 59956216 then (if q < 59839398 then (q == 59727755) else (q == 59839398)) else (if q < 60285848 then (q == 59956216) else (q == 60285848))) else (if q < 60832442 then (if q < 60740143 then (q == 60397491) else (q == 60740143)) else (if q < 61175672 then (q == 60832442) else (if q < 61298236 then (q == 61175672) else (q == 61298236))))) else (if q < 62188060 then (if q < 61733765 then (if q < 61579977 then (q == 61468334) else (q == 61579977)) else (if q < 61923207 then (q == 61733765) else (if q < 62185450 then (q == 61923207) else (q == 62185450)))) else (if q < 62481300 then (if q < 62480722 then (q == 62188060) else (q == 62480722)) else (if q < 62746153 then (q == 62481300) else (if q < 62916251 then (q == 62746153) else (q == 62916251))))))) else (if q < 67476200 then (if q < 64713144 then (if q < 63928639 then (if q < 63493688 then (if q < 63265227 then (q == 62935595) else (q == 63265227)) else (if q < 63663786 then (q == 63493688) else (q == 63663786))) else (if q < 64380003 then (if q < 63947376 then (q == 63928639) else (q == 63947376)) else (if q < 64447713 then (q == 64380003) else (if q < 64676174 then (q == 64447713) else (q == 64676174))))) else (if q < 66031185 then (if q < 65460679 then (if q < 65395293 then (q == 64713144) else (q == 65395293)) else (if q < 65562489 then (q == 65460679) else (if q < 65895630 then (q == 65562489) else (q == 65895630)))) else (if q < 66463812 then (if q < 66142828 then (q == 66031185) else (q == 66142828)) else (if q < 66643165 then (q == 66463812) else (if q < 67043573 then (q == 66643165) else (q == 67043573)))))) else (if q < 70125340 then (if q < 68491490 then (if q < 67646298 then (if q < 67479102 then (q == 67476200) else (q == 67479102)) else (if q < 68226637 then (q == 67646298) else (q == 68226637))) else (if q < 69010564 then (if q < 68658686 then (q == 68491490) else (q == 68658686)) else (if q < 69239025 then (q == 69010564) else (if q < 69443191 then (q == 69239025) else (q == 69443191))))) else (if q < 73221537 then (if q < 70625677 then (if q < 70458481 then (q == 70125340) else (q == 70458481)) else (if q < 71206016 then (q == 70625677) else (if q < 72209149 then (q == 71206016) else (q == 72209149)))) else (if q < 75746621 then (if q < 75188528 then (q == 73221537) else (q == 75188528)) else (if q < 76929107 then (q == 75746621) else (if q < 81491958 then (q == 76929107) else (q == 81491958)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 247478876 30085745 hit4) (upCost.drop 0) 4 69456862 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 34) 3 81491958 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 34) 2 59102669 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 33) 3 81491958 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 34) 3 81491958 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 34) 3 81491958 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 33) 2 59124588 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 32) 3 81491958 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 33) 3 81491958 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 33) 3 81491958 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 32) 2 59137032 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 31) 3 81491958 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 32) 3 81491958 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 32) 3 81491958 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 31) 2 59180998 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 30) 3 81491958 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 31) 3 81491958 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 31) 3 81491958 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 30) 2 59216449 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 29) 3 81491958 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 30) 3 81491958 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 30) 3 81491958 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 29) 2 59280132 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 28) 3 81491958 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 29) 3 81491958 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 29) 3 81491958 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 28) 2 59387578 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 27) 3 81491958 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 28) 3 81491958 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 28) 3 81491958 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 27) 2 59452291 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 26) 3 81491958 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 27) 3 81491958 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 27) 3 81491958 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 26) 2 59487668 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 25) 3 81491958 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 26) 3 81491958 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 26) 3 81491958 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 25) 2 59564871 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 24) 3 81491958 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 25) 3 81491958 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 25) 3 81491958 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 24) 2 59606865 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 23) 3 81491958 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 24) 3 81491958 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 24) 3 81491958 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 23) 2 59698070 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 22) 3 81491958 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 23) 3 81491958 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 23) 3 81491958 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 22) 2 60102642 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 21) 3 81491958 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 22) 3 81491958 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 22) 3 81491958 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 21) 2 60245789 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 20) 3 81491958 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 21) 3 81491958 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 21) 3 81491958 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 20) 2 60486520 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 19) 3 81491958 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 20) 3 81491958 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 20) 3 81491958 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 19) 2 60574127 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 18) 3 81491958 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 19) 3 81491958 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 19) 3 81491958 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 18) 2 61072391 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 17) 3 81491958 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 18) 3 81491958 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 18) 3 81491958 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 17) 2 61184896 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 16) 3 81491958 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 17) 3 81491958 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 17) 3 81491958 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 16) 2 61550261 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 15) 3 81491958 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 16) 3 81491958 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 16) 3 81491958 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 15) 2 61960005 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 14) 3 81491958 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 3 81491958 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 3 81491958 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 15) 2 62259524 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 15) 1 42727571 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 14) 2 62259524 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 62259524 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 62259524 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 13) 3 81491958 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 3 81491958 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 3 81491958 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 15) 2 62750977 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 15) 1 43219024 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 14) 2 62750977 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 62750977 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 62750977 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 14) 1 43518543 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 13) 2 62750977 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 62750977 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 62750977 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 12) 3 81491958 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 3 81491958 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 3 81491958 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 15) 2 63296313 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 15) 1 43764360 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 14) 2 63296313 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 63296313 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 63296313 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 14) 1 44063879 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 13) 2 63296313 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 63296313 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 63296313 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 13) 1 44555332 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 12) 2 63296313 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 63296313 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 63296313 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 11) 3 81491958 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 3 81491958 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 3 81491958 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 15) 2 63490719 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 15) 1 43958766 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 14) 2 63490719 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 63490719 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 63490719 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 14) 1 44258285 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 13) 2 63490719 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 63490719 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 63490719 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 13) 1 44749738 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 12) 2 63490719 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 63490719 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 63490719 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 12) 1 45295074 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 11) 2 63490719 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 63490719 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 63490719 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 10) 3 81491958 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 3 81491958 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 3 81491958 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 15) 2 64563970 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 15) 1 45032017 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 14) 2 64563970 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 64563970 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 64563970 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 14) 1 45331536 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 13) 2 64563970 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 64563970 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 64563970 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 13) 1 45822989 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 12) 2 64563970 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 64563970 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 64563970 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 12) 1 46368325 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 11) 2 64563970 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 64563970 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 64563970 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 11) 1 46562731 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 10) 2 64563970 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 64563970 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 64563970 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 9) 3 81491958 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 3 81491958 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 3 81491958 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 15) 2 64799906 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 15) 1 45267953 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 14) 2 64799906 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 64799906 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 64799906 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 14) 1 45567472 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 13) 2 64799906 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 64799906 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 64799906 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 13) 1 46058925 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 12) 2 64799906 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 64799906 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 64799906 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 12) 1 46604261 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 11) 2 64799906 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 64799906 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 64799906 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 11) 1 46798667 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 10) 2 64799906 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 64799906 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 64799906 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 10) 1 47871918 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 9) 2 64799906 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 64799906 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 64799906 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 8) 3 81491958 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 3 81491958 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 3 81491958 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 15) 2 65294283 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 15) 1 45762330 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 14) 2 65294283 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 65294283 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 65294283 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 14) 1 46061849 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 13) 2 65294283 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 65294283 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 65294283 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 13) 1 46553302 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 12) 2 65294283 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 65294283 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 65294283 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 12) 1 47098638 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 11) 2 65294283 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 65294283 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 65294283 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 11) 1 47293044 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 10) 2 65294283 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 65294283 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 65294283 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 10) 1 48366295 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 9) 2 65294283 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 65294283 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 65294283 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 9) 1 48602231 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 8) 2 65294283 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 65294283 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 65294283 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 7) 3 81491958 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 3 81491958 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 3 81491958 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 15) 2 65553036 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 15) 1 46021083 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 14) 2 65553036 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 65553036 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 65553036 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 14) 1 46320602 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 13) 2 65553036 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 65553036 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 65553036 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 13) 1 46812055 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 12) 2 65553036 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 65553036 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 65553036 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 12) 1 47357391 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 11) 2 65553036 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 65553036 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 65553036 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 11) 1 47551797 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 10) 2 65553036 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 65553036 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 65553036 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 10) 1 48625048 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 9) 2 65553036 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 65553036 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 65553036 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 9) 1 48860984 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 8) 2 65553036 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 65553036 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 65553036 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 8) 1 49355361 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 7) 2 65553036 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 65553036 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 65553036 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 6) 3 81491958 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 3 81491958 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 3 81491958 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 15) 2 67277537 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 15) 1 47745584 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 14) 2 67277537 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 67277537 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 67277537 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 14) 1 48045103 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 13) 2 67277537 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 67277537 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 67277537 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 13) 1 48536556 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 12) 2 67277537 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 67277537 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 67277537 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 12) 1 49081892 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 11) 2 67277537 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 67277537 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 67277537 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 11) 1 49276298 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 10) 2 67277537 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 67277537 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 67277537 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 10) 1 50349549 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 9) 2 67277537 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 67277537 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 67277537 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 9) 1 50585485 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 8) 2 67277537 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 67277537 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 67277537 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 8) 1 51079862 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 7) 2 67277537 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 67277537 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 67277537 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 7) 1 51338615 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 6) 2 67277537 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 67277537 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 67277537 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 5) 3 81491958 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 3 81491958 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 3 81491958 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 15) 2 69322762 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 15) 1 49790809 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 14) 2 69322762 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 69322762 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 69322762 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 14) 1 50090328 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 13) 2 69322762 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 69322762 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 69322762 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 13) 1 50581781 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 12) 2 69322762 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 69322762 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 69322762 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 12) 1 51127117 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 11) 2 69322762 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 69322762 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 69322762 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 11) 1 51321523 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 10) 2 69322762 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 69322762 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 69322762 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 10) 1 52394774 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 9) 2 69322762 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 69322762 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 69322762 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 9) 1 52630710 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 8) 2 69322762 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 69322762 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 69322762 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 8) 1 53125087 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 7) 2 69322762 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 69322762 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 69322762 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 7) 1 53383840 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 6) 2 69322762 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 69322762 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 69322762 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 6) 1 55108341 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 5) 2 69322762 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 69322762 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 69322762 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 4) 3 81491958 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 3 81491958 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 3 81491958 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 15) 2 70082197 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 15) 1 50550244 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 14) 2 70082197 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 70082197 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 70082197 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 14) 1 50849763 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 13) 2 70082197 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 70082197 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 70082197 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 13) 1 51341216 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 12) 2 70082197 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 70082197 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 70082197 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 12) 1 51886552 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 11) 2 70082197 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 70082197 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 70082197 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 11) 1 52080958 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 10) 2 70082197 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 70082197 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 70082197 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 10) 1 53154209 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 9) 2 70082197 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 70082197 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 70082197 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 9) 1 53390145 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 8) 2 70082197 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 70082197 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 70082197 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 8) 1 53884522 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 7) 2 70082197 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 70082197 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 70082197 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 7) 1 54143275 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 6) 2 70082197 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 70082197 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 70082197 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 6) 1 55867776 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 5) 2 70082197 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 70082197 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 70082197 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 5) 1 57913001 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 4) 2 70082197 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 70082197 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 70082197 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 3) 3 81491958 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 3 81491958 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 3 81491958 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 15) 2 70477283 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 15) 1 50945330 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 14) 2 70477283 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 70477283 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 14) 1 51244849 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 13) 2 70477283 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 70477283 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 13) 1 51736302 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 12) 2 70477283 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 70477283 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 12) 1 52281638 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 11) 2 70477283 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 70477283 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 11) 1 52476044 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 10) 2 70477283 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 70477283 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 10) 1 53549295 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 9) 2 70477283 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 70477283 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 9) 1 53785231 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 8) 2 70477283 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 70477283 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 8) 1 54279608 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 7) 2 70477283 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 70477283 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 7) 1 54538361 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 6) 2 70477283 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 70477283 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 6) 1 56262862 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 5) 2 70477283 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 70477283 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 5) 1 58308087 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 4) 2 70477283 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 70477283 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 4) 1 59067522 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 3) 2 70477283 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 70477283 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 70477283 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 2) 3 81491958 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 3 81491958 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 3 81491958 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 15) 2 71299104 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 15) 1 51767151 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 14) 2 71299104 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 71299104 10192854
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 14) 1 52066670 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 13) 2 71299104 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 71299104 10192854
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 13) 1 52558123 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 12) 2 71299104 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 71299104 10192854
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 12) 1 53103459 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 11) 2 71299104 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 71299104 10192854
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 11) 1 53297865 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 10) 2 71299104 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 71299104 10192854
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 10) 1 54371116 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 9) 2 71299104 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 71299104 10192854
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 9) 1 54607052 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 8) 2 71299104 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 71299104 10192854
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 8) 1 55101429 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 7) 2 71299104 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 71299104 10192854
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 7) 1 55360182 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 6) 2 71299104 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 71299104 10192854
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 6) 1 57084683 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 5) 2 71299104 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 71299104 10192854
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 5) 1 59129908 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 4) 2 71299104 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 71299104 10192854
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 4) 1 59889343 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 3) 2 71299104 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 71299104 10192854
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 3) 1 60284429 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 2) 2 71299104 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 71299104 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 71299104 10192854
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk248 : scan (hit4) (downCost.drop 1) 3 81491958 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 3 81491958 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 3 81491958 0
    (by decide) (by decide) down4Chunk220 down4Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk249 : scan (hit4) (downCost.drop 15) 2 72613742 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk250 : scan (hit4) (downCost.drop 15) 1 53081789 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk251 : scan (hit4) (downCost.drop 14) 2 72613742 8878216 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 72613742 8878216
    (by decide) (by decide) down4Chunk249 down4Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk252 : scan (hit4) (downCost.drop 14) 1 53381308 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk253 : scan (hit4) (downCost.drop 13) 2 72613742 8878216 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 72613742 8878216
    (by decide) (by decide) down4Chunk251 down4Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk254 : scan (hit4) (downCost.drop 13) 1 53872761 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk255 : scan (hit4) (downCost.drop 12) 2 72613742 8878216 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 72613742 8878216
    (by decide) (by decide) down4Chunk253 down4Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk256 : scan (hit4) (downCost.drop 12) 1 54418097 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk257 : scan (hit4) (downCost.drop 11) 2 72613742 8878216 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 72613742 8878216
    (by decide) (by decide) down4Chunk255 down4Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk258 : scan (hit4) (downCost.drop 11) 1 54612503 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk259 : scan (hit4) (downCost.drop 10) 2 72613742 8878216 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 72613742 8878216
    (by decide) (by decide) down4Chunk257 down4Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk260 : scan (hit4) (downCost.drop 10) 1 55685754 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk261 : scan (hit4) (downCost.drop 9) 2 72613742 8878216 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 72613742 8878216
    (by decide) (by decide) down4Chunk259 down4Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk262 : scan (hit4) (downCost.drop 9) 1 55921690 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk263 : scan (hit4) (downCost.drop 8) 2 72613742 8878216 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 72613742 8878216
    (by decide) (by decide) down4Chunk261 down4Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk264 : scan (hit4) (downCost.drop 8) 1 56416067 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk265 : scan (hit4) (downCost.drop 7) 2 72613742 8878216 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 72613742 8878216
    (by decide) (by decide) down4Chunk263 down4Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk266 : scan (hit4) (downCost.drop 7) 1 56674820 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk267 : scan (hit4) (downCost.drop 6) 2 72613742 8878216 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 72613742 8878216
    (by decide) (by decide) down4Chunk265 down4Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk268 : scan (hit4) (downCost.drop 6) 1 58399321 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk269 : scan (hit4) (downCost.drop 5) 2 72613742 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 72613742 8878216
    (by decide) (by decide) down4Chunk267 down4Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk270 : scan (hit4) (downCost.drop 5) 1 60444546 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk271 : scan (hit4) (downCost.drop 4) 2 72613742 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 72613742 8878216
    (by decide) (by decide) down4Chunk269 down4Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk272 : scan (hit4) (downCost.drop 4) 1 61203981 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk273 : scan (hit4) (downCost.drop 3) 2 72613742 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 72613742 8878216
    (by decide) (by decide) down4Chunk271 down4Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk274 : scan (hit4) (downCost.drop 3) 1 61599067 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk275 : scan (hit4) (downCost.drop 2) 2 72613742 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 72613742 8878216
    (by decide) (by decide) down4Chunk273 down4Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk276 : scan (hit4) (downCost.drop 2) 1 62420888 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk277 : scan (hit4) (downCost.drop 1) 2 72613742 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 72613742 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 72613742 8878216
    (by decide) (by decide) down4Chunk275 down4Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 81491958 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 3 81491958 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 3 81491958 0
    (by decide) (by decide) down4Chunk248 down4Chunk277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247478876 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247478876 99542607 3 4 30085745 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := SparseExchangePoints.answer
