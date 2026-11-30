import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 247939684+99081799 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 43059671 then (if q < 37425844 then (if q < 34887162 then (if q < 33776862 then (if q < 33146583 then (if q < 32880935 then (if q < 32754291 then (if q < 32692895 then (q == 32657928) else (if q < 32713739 then (q == 32692895) else (q == 32713739))) else (if q < 32809749 then (if q < 32802212 then (q == 32754291) else (q == 32802212)) else (if q < 32862993 then (q == 32809749) else (q == 32862993)))) else (if q < 33074602 then (if q < 32942200 then (if q < 32899101 then (q == 32880935) else (q == 32899101)) else (if q < 33029327 then (q == 32942200) else (q == 33029327))) else (if q < 33109396 then (if q < 33103267 then (q == 33074602) else (q == 33103267)) else (if q < 33146366 then (q == 33109396) else (q == 33146366))))) else (if q < 33356343 then (if q < 33263401 then (if q < 33237163 then (q == 33146583) else (if q < 33244700 then (q == 33237163) else (q == 33244700))) else (if q < 33331728 then (if q < 33264044 then (q == 33263401) else (q == 33264044)) else (if q < 33334630 then (q == 33331728) else (q == 33334630)))) else (if q < 33501826 then (if q < 33442433 then (if q < 33375044 then (q == 33356343) else (q == 33375044)) else (if q < 33461274 then (q == 33442433) else (q == 33461274))) else (if q < 33704676 then (if q < 33699573 then (q == 33501826) else (q == 33699573)) else (if q < 33766679 then (q == 33704676) else (q == 33766679)))))) else (if q < 34285753 then (if q < 33961816 then (if q < 33828515 then (if q < 33785416 then (q == 33776862) else (if q < 33822137 then (q == 33785416) else (q == 33822137))) else (if q < 33893901 then (if q < 33875381 then (q == 33828515) else (q == 33875381)) else (if q < 33894118 then (q == 33893901) else (q == 33894118)))) else (if q < 34041715 then (if q < 33992235 then (if q < 33984698 then (q == 33961816) else (q == 33984698)) else (if q < 34010936 then (q == 33992235) else (q == 34010936))) else (if q < 34257088 then (if q < 34118557 then (q == 34041715) else (q == 34118557)) else (if q < 34257666 then (q == 34257088) else (q == 34257666))))) else (if q < 34560789 then (if q < 34454821 then (if q < 34347018 then (if q < 34328852 then (q == 34285753) else (q == 34328852)) else (if q < 34452211 then (q == 34347018) else (q == 34452211))) else (if q < 34514214 then (if q < 34464407 then (q == 34454821) else (q == 34464407)) else (if q < 34551184 then (q == 34514214) else (q == 34551184)))) else (if q < 34709351 then (if q < 34624919 then (if q < 34576050 then (q == 34560789) else (q == 34576050)) else (if q < 34708452 then (q == 34624919) else (q == 34708452))) else (if q < 34789250 then (if q < 34711961 then (q == 34709351) else (q == 34711961)) else (if q < 34866092 then (q == 34789250) else (q == 34866092))))))) else (if q < 36224079 then (if q < 35634697 then (if q < 35233333 then (if q < 35041593 then (if q < 34909191 then (q == 34887162) else (if q < 35004623 then (q == 34909191) else (q == 35004623))) else (if q < 35118882 then (if q < 35076387 then (q == 35041593) else (q == 35076387)) else (if q < 35230392 then (q == 35118882) else (q == 35230392)))) else (if q < 35440152 then (if q < 35298719 then (if q < 35270054 then (q == 35233333) else (q == 35270054)) else (if q < 35342035 then (q == 35298719) else (q == 35342035))) else (if q < 35458853 then (if q < 35457954 then (q == 35440152) else (q == 35457954)) else (if q < 35476795 then (q == 35458853) else (q == 35476795))))) else (if q < 35900128 then (if q < 35788485 then (if q < 35723742 then (if q < 35637307 then (q == 35634697) else (q == 35637307)) else (if q < 35733670 then (q == 35723742) else (q == 35733670))) else (if q < 35869225 then (if q < 35789128 then (q == 35788485) else (q == 35789128)) else (if q < 35890938 then (q == 35869225) else (q == 35890938)))) else (if q < 36008706 then (if q < 35977927 then (if q < 35912324 then (q == 35900128) else (q == 35912324)) else (if q < 35980868 then (q == 35977927) else (q == 35980868))) else (if q < 36156369 then (if q < 36151667 then (q == 36008706) else (q == 36151667)) else (if q < 36205489 then (q == 36156369) else (q == 36205489)))))) else (if q < 36792261 then (if q < 36481205 then (if q < 36314009 then (if q < 36242780 then (q == 36224079) else (if q < 36301368 then (q == 36242780) else (q == 36301368))) else (if q < 36452540 then (if q < 36352097 then (q == 36314009) else (q == 36352097)) else (if q < 36471277 then (q == 36452540) else (q == 36471277)))) else (if q < 36640440 then (if q < 36538630 then (if q < 36536020 then (q == 36481205) else (q == 36536020)) else (if q < 36566799 then (q == 36538630) else (q == 36566799))) else (if q < 36756241 then (if q < 36659859 then (q == 36640440) else (q == 36659859)) else (if q < 36784724 then (q == 36756241) else (q == 36784724))))) else (if q < 37082614 then (if q < 36924712 then (if q < 36881613 then (if q < 36800873 then (q == 36792261) else (q == 36800873)) else (if q < 36903904 then (q == 36881613) else (q == 36903904))) else (if q < 36971614 then (if q < 36970971 then (q == 36924712) else (q == 36970971)) else (if q < 36990315 then (q == 36971614) else (q == 36990315)))) else (if q < 37317142 then (if q < 37237045 then (if q < 37220779 then (q == 37082614) else (q == 37220779)) else (if q < 37314334 then (q == 37237045) else (q == 37314334))) else (if q < 37387975 then (if q < 37338855 then (q == 37317142) else (q == 37338855)) else (if q < 37424945 then (q == 37387975) else (q == 37424945)))))))) else (if q < 40170199 then (if q < 38730894 then (if q < 37983937 then (if q < 37749285 then (if q < 37653406 then (if q < 37443786 then (q == 37425844) else (if q < 37548408 then (q == 37443786) else (q == 37548408))) else (if q < 37718506 then (if q < 37672247 then (q == 37653406) else (q == 37672247)) else (if q < 37721116 then (q == 37718506) else (q == 37721116)))) else (if q < 37919194 then (if q < 37804649 then (if q < 37800014 then (q == 37749285) else (q == 37800014)) else (if q < 37807551 then (q == 37804649) else (q == 37807551))) else (if q < 37974747 then (if q < 37967210 then (q == 37919194) else (q == 37967210)) else (if q < 37983359 then (q == 37974747) else (q == 37983359))))) else (if q < 38419531 then (if q < 38086390 then (if q < 38001879 then (q == 37983937) else (if q < 38064677 then (q == 38001879) else (q == 38064677))) else (if q < 38240178 then (if q < 38172480 then (q == 38086390) else (q == 38172480)) else (if q < 38329530 then (q == 38240178) else (q == 38329530)))) else (if q < 38496820 then (if q < 38437333 then (if q < 38434723 then (q == 38419531) else (q == 38434723)) else (if q < 38438232 then (q == 38437333) else (q == 38438232))) else (if q < 38555086 then (if q < 38547549 then (q == 38496820) else (q == 38547549)) else (if q < 38607431 then (q == 38555086) else (q == 38607431)))))) else (if q < 39354966 then (if q < 38987713 then (if q < 38835892 then (if q < 38767864 then (q == 38730894) else (if q < 38819939 then (q == 38767864) else (q == 38819939))) else (if q < 38891703 then (if q < 38848604 then (q == 38835892) else (q == 38848604)) else (if q < 38987135 then (q == 38891703) else (q == 38987135)))) else (if q < 39184365 then (if q < 39077065 then (if q < 38996325 then (q == 38987713) else (q == 38996325)) else (if q < 39166423 then (q == 39077065) else (q == 39166423))) else (if q < 39187770 then (if q < 39184868 then (q == 39184365) else (q == 39184868)) else (if q < 39252566 then (q == 39187770) else (q == 39252566))))) else (if q < 39619819 then (if q < 39450013 then (if q < 39422664 then (if q < 39406697 then (q == 39354966) else (q == 39406697)) else (if q < 39449796 then (q == 39422664) else (q == 39449796))) else (if q < 39567474 then (if q < 39515399 then (q == 39450013) else (q == 39515399)) else (if q < 39617209 then (q == 39567474) else (q == 39617209)))) else (if q < 39882640 then (if q < 39639238 then (if q < 39620397 then (q == 39619819) else (q == 39620397)) else (if q < 39771640 then (q == 39639238) else (q == 39771640))) else (if q < 40000101 then (if q < 39950350 then (q == 39882640) else (q == 39950350)) else (if q < 40003003 then (q == 40000101) else (q == 40003003))))))) else (if q < 41530920 then (if q < 40697885 then (if q < 40435052 then (if q < 40197548 then (if q < 40178811 then (q == 40170199) else (if q < 40197331 then (q == 40178811) else (q == 40197331))) else (if q < 40296521 then (if q < 40200158 then (q == 40197548) else (q == 40200158)) else (if q < 40367354 then (q == 40296521) else (q == 40367354)))) else (if q < 40589183 then (if q < 40518532 then (if q < 40453789 then (q == 40435052) else (q == 40453789)) else (if q < 40521142 then (q == 40518532) else (q == 40521142))) else (if q < 40632282 then (if q < 40630175 then (q == 40589183) else (q == 40630175)) else (if q < 40632785 then (q == 40632282) else (q == 40632785))))) else (if q < 41044056 then (if q < 40864219 then (if q < 40802883 then (if q < 40786930 then (q == 40697885) else (q == 40786930)) else (if q < 40854614 then (q == 40802883) else (q == 40854614))) else (if q < 40963316 then (if q < 40954126 then (q == 40864219) else (q == 40954126)) else (if q < 41015391 then (q == 40963316) else (q == 41015391)))) else (if q < 41219557 then (if q < 41182587 then (if q < 41065126 then (q == 41044056) else (q == 41065126)) else (if q < 41203291 then (q == 41182587) else (q == 41203291))) else (if q < 41296846 then (if q < 41268677 then (q == 41219557) else (q == 41268677)) else (if q < 41379817 then (q == 41296846) else (q == 41379817)))))) else (if q < 42281357 then (if q < 41812661 then (if q < 41602149 then (if q < 41533822 then (q == 41530920) else (if q < 41534465 then (q == 41533822) else (q == 41534465))) else (if q < 41701018 then (if q < 41645465 then (q == 41602149) else (q == 41645465)) else (if q < 41703628 then (q == 41701018) else (q == 41703628)))) else (if q < 41966449 then (if q < 41901706 then (if q < 41815271 then (q == 41812661) else (q == 41815271)) else (if q < 41950826 then (q == 41901706) else (q == 41950826))) else (if q < 42037100 then (if q < 41967092 then (q == 41966449) else (q == 41967092)) else (if q < 42145802 then (q == 42037100) else (q == 42145802))))) else (if q < 42546210 then (if q < 42451163 then (if q < 42312136 then (if q < 42283967 then (q == 42281357) else (q == 42283967)) else (if q < 42402043 then (q == 42312136) else (q == 42402043))) else (if q < 42530061 then (if q < 42479332 then (q == 42451163) else (q == 42479332)) else (if q < 42537598 then (q == 42530061) else (q == 42537598)))) else (if q < 42716594 then (if q < 42713406 then (if q < 42649241 then (q == 42546210) else (q == 42649241)) else (if q < 42713984 then (q == 42713406) else (q == 42713984))) else (if q < 42978837 then (if q < 42784635 then (q == 42716594) else (q == 42784635)) else (if q < 42982382 then (q == 42978837) else (q == 42982382))))))))) else (if q < 51996793 then (if q < 47014014 then (if q < 44997903 then (if q < 43985515 then (if q < 43549986 then (if q < 43170282 then (if q < 43148935 then (q == 43059671) else (if q < 43149578 then (q == 43148935) else (q == 43149578))) else (if q < 43398743 then (if q < 43293745 then (q == 43170282) else (q == 43293745)) else (if q < 43497911 then (q == 43398743) else (q == 43497911)))) else (if q < 43747216 then (if q < 43728375 then (if q < 43726372 then (q == 43549986) else (q == 43726372)) else (if q < 43729274 then (q == 43728375) else (q == 43729274))) else (if q < 43899080 then (if q < 43896470 then (q == 43747216) else (q == 43896470)) else (if q < 43917817 then (q == 43899080) else (q == 43917817))))) else (if q < 44680397 then (if q < 44180060 then (if q < 44161323 then (q == 43985515) else (if q < 44179843 then (q == 44161323) else (q == 44179843))) else (if q < 44475910 then (if q < 44182670 then (q == 44180060) else (q == 44182670)) else (if q < 44513201 then (q == 44475910) else (q == 44513201)))) else (if q < 44908858 then (if q < 44740763 then (if q < 44733050 then (q == 44680397) else (q == 44733050)) else (if q < 44741662 then (q == 44740763) else (q == 44741662))) else (if q < 44930205 then (if q < 44910861 then (q == 44908858) else (q == 44910861)) else (if q < 44945828 then (q == 44930205) else (q == 44945828)))))) else (if q < 45942668 then (if q < 45516977 then (if q < 45260736 then (if q < 45152034 then (q == 44997903) else (if q < 45195133 then (q == 45152034) else (q == 45195133))) else (if q < 45365734 then (if q < 45362329 then (q == 45260736) else (q == 45362329)) else (if q < 45488298 then (q == 45365734) else (q == 45488298)))) else (if q < 45693363 then (if q < 45627977 then (if q < 45584661 then (q == 45516977) else (q == 45584661)) else (if q < 45658396 then (q == 45627977) else (q == 45658396))) else (if q < 45923249 then (if q < 45745438 then (q == 45693363) else (q == 45745438)) else (if q < 45923827 then (q == 45923249) else (q == 45923827))))) else (if q < 46670784 then (if q < 46266479 then (if q < 46128314 then (if q < 46075070 then (q == 45942668) else (q == 46075070)) else (if q < 46263869 then (q == 46128314) else (q == 46263869))) else (if q < 46378122 then (if q < 46375512 then (q == 46266479) else (q == 46375512)) else (if q < 46599951 then (q == 46378122) else (q == 46599951)))) else (if q < 46824572 then (if q < 46708653 then (if q < 46707754 then (q == 46670784) else (q == 46707754)) else (if q < 46767147 then (q == 46708653) else (q == 46767147))) else (if q < 46936215 then (if q < 46875849 then (q == 46824572) else (q == 46875849)) else (if q < 46964894 then (q == 46936215) else (q == 46964894))))))) else (if q < 49640908 then (if q < 48458422 then (if q < 47522987 then (if q < 47257556 then (if q < 47042183 then (q == 47014014) else (if q < 47106313 then (q == 47042183) else (q == 47106313))) else (if q < 47347486 then (if q < 47276257 then (q == 47257556) else (q == 47276257)) else (if q < 47455289 then (q == 47347486) else (q == 47455289)))) else (if q < 47890240 then (if q < 47711786 then (if q < 47572107 then (q == 47522987) else (q == 47572107)) else (if q < 47712429 then (q == 47711786) else (q == 47712429))) else (if q < 48118701 then (if q < 48007058 then (q == 47890240) else (q == 48007058)) else (if q < 48270522 then (q == 48118701) else (q == 48270522))))) else (if q < 48903206 then (if q < 48705473 then (if q < 48461931 then (if q < 48459321 then (q == 48458422) else (q == 48459321)) else (if q < 48637775 then (q == 48461931) else (q == 48637775))) else (if q < 48754593 then (if q < 48724174 then (q == 48705473) else (q == 48724174)) else (if q < 48791563 then (q == 48754593) else (q == 48791563)))) else (if q < 49470810 then (if q < 49243248 then (if q < 49020024 then (q == 48903206) else (q == 49020024)) else (if q < 49453008 then (q == 49243248) else (q == 49453008))) else (if q < 49473712 then (if q < 49471709 then (q == 49470810) else (q == 49471709)) else (if q < 49539098 then (q == 49473712) else (q == 49539098)))))) else (if q < 50918727 then (if q < 50202510 then (if q < 49906339 then (if q < 49801341 then (q == 49640908) else (if q < 49803951 then (q == 49801341) else (q == 49803951))) else (if q < 49974049 then (if q < 49925180 then (q == 49906339) else (q == 49925180)) else (if q < 50085692 then (q == 49974049) else (q == 50085692)))) else (if q < 50653296 then (if q < 50486100 then (if q < 50221247 then (q == 50202510) else (q == 50221247)) else (if q < 50551486 then (q == 50486100) else (q == 50551486))) else (if q < 50691165 then (if q < 50653874 then (q == 50653296) else (q == 50653874)) else (if q < 50721584 then (q == 50691165) else (q == 50721584))))) else (if q < 51437801 then (if q < 51088825 then (if q < 50986437 then (if q < 50983827 then (q == 50918727) else (q == 50983827)) else (if q < 50987015 then (q == 50986437) else (q == 50987015))) else (if q < 51249258 then (if q < 51233635 then (q == 51088825) else (q == 51233635)) else (if q < 51329998 then (q == 51249258) else (q == 51329998)))) else (if q < 51669164 then (if q < 51554619 then (if q < 51438700 then (q == 51437801) else (q == 51438700)) else (if q < 51666262 then (q == 51554619) else (q == 51666262))) else (if q < 51820407 then (if q < 51733972 then (q == 51669164) else (q == 51733972)) else (if q < 51836360 then (q == 51820407) else (q == 51836360)))))))) else (if q < 57998371 then (if q < 54704096 then (if q < 53181889 then (if q < 52569909 then (if q < 52169501 then (if q < 51999403 then (q == 51996793) else (if q < 52101213 then (q == 51999403) else (q == 52101213))) else (if q < 52431744 then (if q < 52253034 then (q == 52169501) else (q == 52253034)) else (if q < 52453091 then (q == 52431744) else (q == 52453091)))) else (if q < 52848748 then (if q < 52681552 then (if q < 52620287 then (q == 52569909) else (q == 52620287)) else (if q < 52737105 then (q == 52681552) else (q == 52737105))) else (if q < 53002536 then (if q < 52885718 then (q == 52848748) else (q == 52885718)) else (if q < 53179279 then (q == 53002536) else (q == 53179279))))) else (if q < 53750071 then (if q < 53317444 then (if q < 53200626 then (q == 53181889) else (if q < 53268324 then (q == 53200626) else (q == 53268324))) else (if q < 53521610 then (if q < 53435520 then (q == 53317444) else (q == 53435520)) else (if q < 53633253 then (q == 53521610) else (q == 53633253)))) else (if q < 54203759 then (if q < 54068204 then (if q < 54015859 then (q == 53750071) else (q == 54015859)) else (if q < 54185022 then (q == 54068204) else (q == 54185022))) else (if q < 54536900 then (if q < 54533998 then (q == 54203759) else (q == 54533998)) else (if q < 54648543 then (q == 54536900) else (q == 54648543)))))) else (if q < 56296823 then (if q < 55546678 then (if q < 54932557 then (if q < 54765361 then (q == 54704096) else (if q < 54815739 then (q == 54765361) else (q == 54815739))) else (if q < 55216147 then (if q < 54969527 then (q == 54932557) else (q == 54969527)) else (if q < 55284435 then (q == 55216147) else (q == 55284435)))) else (if q < 55717062 then (if q < 55651676 then (if q < 55549288 then (q == 55546678) else (q == 55549288)) else (if q < 55716484 then (q == 55651676) else (q == 55716484))) else (if q < 55981915 then (if q < 55979305 then (q == 55717062) else (q == 55979305)) else (if q < 56152013 then (q == 55981915) else (q == 56152013))))) else (if q < 57164401 then (if q < 56732352 then (if q < 56664064 then (if q < 56399211 then (q == 56296823) else (q == 56399211)) else (if q < 56729450 then (q == 56664064) else (q == 56729450))) else (if q < 56994595 then (if q < 56899548 then (q == 56732352) else (q == 56899548)) else (if q < 57161791 then (q == 56994595) else (q == 57161791)))) else (if q < 57741231 then (if q < 57299956 then (if q < 57183138 then (q == 57164401) else (q == 57183138)) else (if q < 57411599 then (q == 57299956) else (q == 57411599))) else (if q < 57744740 then (if q < 57742130 then (q == 57741231) else (q == 57742130)) else (if q < 57911936 then (q == 57744740) else (q == 57911936))))))) else (if q < 63986905 then (if q < 61119169 then (if q < 59495408 then (if q < 58923717 then (if q < 58631055 then (q == 57998371) else (if q < 58747873 then (q == 58631055) else (q == 58747873))) else (if q < 59266947 then (if q < 59189148 then (q == 58923717) else (q == 59189148)) else (if q < 59378590 then (q == 59266947) else (q == 59378590)))) else (if q < 60371634 then (if q < 59936683 then (if q < 59825040 then (q == 59495408) else (q == 59825040)) else (if q < 60279335 then (q == 59936683) else (q == 60279335))) else (if q < 60837428 then (if q < 60714864 then (q == 60371634) else (q == 60714864)) else (if q < 61007526 then (q == 60837428) else (q == 61007526))))) else (if q < 62455443 then (if q < 61727252 then (if q < 61462399 then (if q < 61272957 then (q == 61119169) else (q == 61272957)) else (if q < 61724642 then (q == 61462399) else (q == 61724642))) else (if q < 62020492 then (if q < 62019914 then (q == 61727252) else (q == 62019914)) else (if q < 62285345 then (q == 62020492) else (q == 62285345)))) else (if q < 63202978 then (if q < 62804419 then (if q < 62474787 then (q == 62455443) else (q == 62474787)) else (if q < 63032880 then (q == 62804419) else (q == 63032880))) else (if q < 63486568 then (if q < 63467831 then (q == 63202978) else (q == 63467831)) else (if q < 63919195 then (q == 63486568) else (q == 63919195)))))) else (if q < 67765829 then (if q < 65570377 then (if q < 64934485 then (if q < 64215366 then (q == 63986905) else (if q < 64252336 then (q == 64215366) else (q == 64252336))) else (if q < 65101681 then (if q < 64999871 then (q == 64934485) else (q == 64999871)) else (if q < 65434822 then (q == 65101681) else (q == 65434822)))) else (if q < 66582765 then (if q < 66003004 then (if q < 65682020 then (q == 65570377) else (q == 65682020)) else (if q < 66182357 then (q == 66003004) else (q == 66182357))) else (if q < 67018294 then (if q < 67015392 then (q == 66582765) else (q == 67015392)) else (if q < 67185490 then (q == 67018294) else (q == 67185490))))) else (if q < 70164869 then (if q < 68778217 then (if q < 68197878 then (if q < 68030682 then (q == 67765829) else (q == 68030682)) else (if q < 68549756 then (q == 68197878) else (q == 68549756))) else (if q < 69664532 then (if q < 68982383 then (q == 68778217) else (q == 68982383)) else (if q < 69997673 then (q == 69664532) else (q == 69997673)))) else (if q < 74727720 then (if q < 71748341 then (if q < 70745208 then (q == 70164869) else (q == 70745208)) else (if q < 72760729 then (q == 71748341) else (q == 72760729))) else (if q < 76468299 then (if q < 75285813 then (q == 74727720) else (q == 75285813)) else (if q < 81031150 then (q == 76468299) else (q == 81031150))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 247939684 32617290 hit4) (upCost.drop 0) 4 66464509 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 33) 3 81031150 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 33) 2 58641861 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 32) 3 81031150 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 33) 3 81031150 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 33) 3 81031150 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 32) 2 58663780 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 31) 3 81031150 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 32) 3 81031150 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 32) 3 81031150 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 31) 2 58676224 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 30) 3 81031150 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 31) 3 81031150 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 31) 3 81031150 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 30) 2 58720190 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 29) 3 81031150 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 30) 3 81031150 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 30) 3 81031150 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 29) 2 58755641 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 28) 3 81031150 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 29) 3 81031150 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 29) 3 81031150 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 28) 2 58819324 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 27) 3 81031150 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 28) 3 81031150 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 28) 3 81031150 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 27) 2 58926770 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 26) 3 81031150 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 27) 3 81031150 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 27) 3 81031150 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 26) 2 58991483 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 25) 3 81031150 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 26) 3 81031150 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 26) 3 81031150 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 25) 2 59026860 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 24) 3 81031150 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 25) 3 81031150 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 25) 3 81031150 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 24) 2 59104063 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 23) 3 81031150 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 24) 3 81031150 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 24) 3 81031150 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 23) 2 59146057 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 22) 3 81031150 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 23) 3 81031150 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 23) 3 81031150 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 22) 2 59237262 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 21) 3 81031150 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 22) 3 81031150 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 22) 3 81031150 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 21) 2 59641834 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 20) 3 81031150 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 21) 3 81031150 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 21) 3 81031150 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 20) 2 59784981 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 19) 3 81031150 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 20) 3 81031150 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 20) 3 81031150 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 19) 2 60025712 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 18) 3 81031150 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 19) 3 81031150 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 19) 3 81031150 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 18) 2 60113319 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 17) 3 81031150 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 18) 3 81031150 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 18) 3 81031150 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 17) 2 60611583 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 16) 3 81031150 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 17) 3 81031150 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 17) 3 81031150 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 16) 2 60724088 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 15) 3 81031150 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 16) 3 81031150 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 16) 3 81031150 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 15) 2 61089453 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 14) 3 81031150 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 15) 3 81031150 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 15) 3 81031150 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 14) 2 61499197 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 13) 3 81031150 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 3 81031150 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 3 81031150 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 14) 2 61798716 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 14) 1 42266763 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 13) 2 61798716 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 61798716 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 61798716 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 12) 3 81031150 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 3 81031150 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 3 81031150 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 14) 2 62290169 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 14) 1 42758216 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 13) 2 62290169 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 62290169 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 62290169 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 13) 1 43057735 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 12) 2 62290169 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 62290169 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 62290169 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 11) 3 81031150 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 3 81031150 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 3 81031150 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 14) 2 62835505 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 14) 1 43303552 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 13) 2 62835505 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 62835505 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 62835505 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 13) 1 43603071 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 12) 2 62835505 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 62835505 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 62835505 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 12) 1 44094524 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 11) 2 62835505 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 62835505 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 62835505 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 10) 3 81031150 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 3 81031150 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 3 81031150 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 14) 2 63029911 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 14) 1 43497958 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 13) 2 63029911 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 63029911 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 63029911 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 13) 1 43797477 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 12) 2 63029911 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 63029911 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 63029911 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 12) 1 44288930 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 11) 2 63029911 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 63029911 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 63029911 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 11) 1 44834266 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 10) 2 63029911 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 63029911 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 63029911 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 9) 3 81031150 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 3 81031150 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 3 81031150 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 14) 2 64103162 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 14) 1 44571209 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 13) 2 64103162 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 64103162 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 64103162 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 13) 1 44870728 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 12) 2 64103162 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 64103162 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 64103162 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 12) 1 45362181 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 11) 2 64103162 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 64103162 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 64103162 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 11) 1 45907517 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 10) 2 64103162 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 64103162 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 64103162 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 10) 1 46101923 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 9) 2 64103162 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 64103162 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 64103162 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 8) 3 81031150 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 3 81031150 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 3 81031150 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 14) 2 64339098 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 14) 1 44807145 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 13) 2 64339098 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 64339098 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 64339098 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 13) 1 45106664 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 12) 2 64339098 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 64339098 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 64339098 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 12) 1 45598117 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 11) 2 64339098 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 64339098 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 64339098 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 11) 1 46143453 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 10) 2 64339098 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 64339098 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 64339098 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 10) 1 46337859 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 9) 2 64339098 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 64339098 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 64339098 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 9) 1 47411110 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 8) 2 64339098 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 64339098 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 64339098 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 7) 3 81031150 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 3 81031150 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 3 81031150 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 14) 2 64833475 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 14) 1 45301522 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 13) 2 64833475 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 64833475 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 64833475 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 13) 1 45601041 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 12) 2 64833475 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 64833475 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 64833475 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 12) 1 46092494 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 11) 2 64833475 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 64833475 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 64833475 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 11) 1 46637830 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 10) 2 64833475 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 64833475 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 64833475 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 10) 1 46832236 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 9) 2 64833475 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 64833475 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 64833475 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 9) 1 47905487 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 8) 2 64833475 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 64833475 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 64833475 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 8) 1 48141423 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 7) 2 64833475 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 64833475 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 64833475 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 6) 3 81031150 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 3 81031150 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 3 81031150 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 14) 2 65092228 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 14) 1 45560275 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 13) 2 65092228 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 65092228 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 65092228 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 13) 1 45859794 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 12) 2 65092228 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 65092228 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 65092228 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 12) 1 46351247 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 11) 2 65092228 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 65092228 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 65092228 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 11) 1 46896583 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 10) 2 65092228 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 65092228 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 65092228 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 10) 1 47090989 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 9) 2 65092228 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 65092228 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 65092228 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 9) 1 48164240 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 8) 2 65092228 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 65092228 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 65092228 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 8) 1 48400176 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 7) 2 65092228 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 65092228 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 65092228 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 7) 1 48894553 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 6) 2 65092228 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 65092228 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 65092228 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 5) 3 81031150 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 3 81031150 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 3 81031150 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 14) 2 66816729 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 14) 1 47284776 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 13) 2 66816729 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 66816729 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 66816729 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 13) 1 47584295 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 12) 2 66816729 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 66816729 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 66816729 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 12) 1 48075748 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 11) 2 66816729 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 66816729 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 66816729 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 11) 1 48621084 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 10) 2 66816729 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 66816729 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 66816729 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 10) 1 48815490 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 9) 2 66816729 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 66816729 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 66816729 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 9) 1 49888741 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 8) 2 66816729 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 66816729 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 66816729 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 8) 1 50124677 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 7) 2 66816729 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 66816729 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 66816729 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 7) 1 50619054 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 6) 2 66816729 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 66816729 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 66816729 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 6) 1 50877807 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 5) 2 66816729 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 66816729 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 66816729 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 4) 3 81031150 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 3 81031150 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 3 81031150 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 14) 2 68861954 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 14) 1 49330001 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 13) 2 68861954 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 68861954 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 68861954 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 13) 1 49629520 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 12) 2 68861954 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 68861954 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 68861954 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 12) 1 50120973 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 11) 2 68861954 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 68861954 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 68861954 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 11) 1 50666309 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 10) 2 68861954 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 68861954 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 68861954 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 10) 1 50860715 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 9) 2 68861954 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 68861954 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 68861954 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 9) 1 51933966 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 8) 2 68861954 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 68861954 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 68861954 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 8) 1 52169902 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 7) 2 68861954 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 68861954 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 68861954 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 7) 1 52664279 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 6) 2 68861954 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 68861954 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 68861954 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 6) 1 52923032 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 5) 2 68861954 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 68861954 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 68861954 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 5) 1 54647533 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 4) 2 68861954 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 68861954 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 68861954 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 3) 3 81031150 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 3 81031150 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 3 81031150 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 14) 2 69621389 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 14) 1 50089436 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 13) 2 69621389 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 69621389 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 69621389 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 13) 1 50388955 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 12) 2 69621389 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 69621389 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 69621389 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 12) 1 50880408 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 11) 2 69621389 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 69621389 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 69621389 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 11) 1 51425744 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 10) 2 69621389 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 69621389 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 69621389 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 10) 1 51620150 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 9) 2 69621389 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 69621389 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 69621389 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 9) 1 52693401 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 8) 2 69621389 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 69621389 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 69621389 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 8) 1 52929337 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 7) 2 69621389 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 69621389 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 69621389 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 7) 1 53423714 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 6) 2 69621389 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 69621389 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 69621389 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 6) 1 53682467 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 5) 2 69621389 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 69621389 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 69621389 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 5) 1 55406968 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 4) 2 69621389 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 69621389 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 69621389 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 4) 1 57452193 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 3) 2 69621389 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 69621389 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 69621389 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 2) 3 81031150 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 3 81031150 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 3 81031150 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 14) 2 70016475 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 14) 1 50484522 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 13) 2 70016475 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 70016475 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 13) 1 50784041 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 12) 2 70016475 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 70016475 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 12) 1 51275494 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 11) 2 70016475 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 70016475 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 11) 1 51820830 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 10) 2 70016475 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 70016475 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 10) 1 52015236 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 9) 2 70016475 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 70016475 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 9) 1 53088487 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 8) 2 70016475 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 70016475 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 8) 1 53324423 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 7) 2 70016475 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 70016475 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 7) 1 53818800 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 6) 2 70016475 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 70016475 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 6) 1 54077553 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 5) 2 70016475 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 70016475 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 5) 1 55802054 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 4) 2 70016475 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 70016475 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 4) 1 57847279 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 3) 2 70016475 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 70016475 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 3) 1 58606714 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 2) 2 70016475 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 70016475 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 70016475 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 1) 3 81031150 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 3 81031150 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 3 81031150 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 14) 2 70838296 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 14) 1 51306343 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 13) 2 70838296 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 70838296 10192854
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 13) 1 51605862 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 12) 2 70838296 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 70838296 10192854
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 12) 1 52097315 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 11) 2 70838296 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 70838296 10192854
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 11) 1 52642651 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 10) 2 70838296 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 70838296 10192854
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 10) 1 52837057 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 9) 2 70838296 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 70838296 10192854
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 9) 1 53910308 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 8) 2 70838296 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 70838296 10192854
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 8) 1 54146244 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 7) 2 70838296 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 70838296 10192854
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 7) 1 54640621 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 6) 2 70838296 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 70838296 10192854
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 6) 1 54899374 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 5) 2 70838296 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 70838296 10192854
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 5) 1 56623875 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 4) 2 70838296 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 70838296 10192854
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 4) 1 58669100 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 3) 2 70838296 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 70838296 10192854
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 3) 1 59428535 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 2) 2 70838296 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 70838296 10192854
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 2) 1 59823621 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 1) 2 70838296 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 70838296 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 70838296 10192854
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 81031150 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 3 81031150 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 3 81031150 0
    (by decide) (by decide) down4Chunk220 down4Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247939684 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247939684 99081799 3 4 32617290 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 3 11409761 32617290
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
