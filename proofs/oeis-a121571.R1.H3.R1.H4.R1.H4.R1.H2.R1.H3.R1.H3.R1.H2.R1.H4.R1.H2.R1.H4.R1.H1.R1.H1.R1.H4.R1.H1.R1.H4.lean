import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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



private def downCost : List ℕ := [11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private def hit5 (q : ℕ) : Bool := (if q < 41983953 then (if q < 37875076 then (if q < 36238616 then (if q < 35340481 then (if q < 35004217 then (if q < 34779778 then (if q < 34671076 then (q == 34668135) else (if q < 34707797 then (q == 34671076) else (q == 34707797))) else (if q < 34895697 then (if q < 34877895 then (q == 34779778) else (q == 34877895)) else (if q < 34896596 then (q == 34895697) else (q == 34896596)))) else (if q < 35171413 then (if q < 35142748 then (if q < 35075050 then (q == 35004217) else (q == 35075050)) else (if q < 35161485 then (q == 35142748) else (q == 35161485))) else (if q < 35228838 then (if q < 35226228 then (q == 35171413) else (q == 35226228)) else (if q < 35337871 then (q == 35228838) else (q == 35337871))))) else (if q < 35772822 then (if q < 35594112 then (if q < 35446449 then (if q < 35350067 then (q == 35340481) else (q == 35350067)) else (if q < 35510579 then (q == 35446449) else (q == 35510579))) else (if q < 35680523 then (if q < 35661822 then (q == 35594112) else (q == 35661822)) else (if q < 35751752 then (q == 35680523) else (q == 35751752)))) else (if q < 35976373 then (if q < 35910987 then (if q < 35890283 then (q == 35772822) else (q == 35890283)) else (if q < 35927253 then (q == 35910987) else (q == 35927253))) else (if q < 36078183 then (if q < 36004542 then (q == 35976373) else (q == 36004542)) else (if q < 36116052 then (q == 36078183) else (q == 36116052)))))) else (if q < 37109739 then (if q < 36658522 then (if q < 36411324 then (if q < 36362455 then (if q < 36343614 then (q == 36238616) else (q == 36343614)) else (if q < 36408714 then (q == 36362455) else (q == 36408714))) else (if q < 36522967 then (if q < 36520357 then (q == 36411324) else (q == 36520357)) else (if q < 36609402 then (q == 36522967) else (q == 36609402)))) else (if q < 36776598 then (if q < 36674788 then (if q < 36674145 then (q == 36658522) else (q == 36674145)) else (if q < 36754885 then (q == 36674788) else (q == 36754885))) else (if q < 36863587 then (if q < 36862688 then (q == 36776598) else (q == 36862688)) else (if q < 37091149 then (q == 36863587) else (q == 37091149))))) else (if q < 37421680 then (if q < 37237757 then (if q < 37158859 then (if q < 37128440 then (q == 37109739) else (q == 37128440)) else (if q < 37187028 then (q == 37158859) else (q == 37187028))) else (if q < 37356937 then (if q < 37245294 then (q == 37237757) else (q == 37245294)) else (if q < 37421102 then (q == 37356937) else (q == 37421102)))) else (if q < 37686533 then (if q < 37526100 then (if q < 37424290 then (q == 37421680) else (q == 37424290)) else (if q < 37677921 then (q == 37526100) else (q == 37677921))) else (if q < 37856631 then (if q < 37767273 then (q == 37686533) else (q == 37767273)) else (if q < 37857274 then (q == 37856631) else (q == 37857274))))))) else (if q < 39734264 then (if q < 38860407 then (if q < 38310605 then (if q < 38106439 then (if q < 37877978 then (if q < 37875975 then (q == 37875076) else (q == 37875975)) else (if q < 38045174 then (q == 37877978) else (q == 38045174))) else (if q < 38257682 then (if q < 38205607 then (q == 38106439) else (q == 38205607)) else (if q < 38273635 then (q == 38257682) else (q == 38273635)))) else (if q < 38606776 then (if q < 38434068 then (if q < 38329446 then (q == 38310605) else (q == 38329446)) else (if q < 38604166 then (q == 38434068) else (q == 38604166))) else (if q < 38690309 then (if q < 38625513 then (q == 38606776) else (q == 38625513)) else (if q < 38693211 then (q == 38690309) else (q == 38693211))))) else (if q < 39322993 then (if q < 38890366 then (if q < 38887539 then (if q < 38869019 then (q == 38860407) else (q == 38869019)) else (if q < 38887756 then (q == 38887539) else (q == 38887756))) else (if q < 39058140 then (if q < 39057562 then (q == 38890366) else (q == 39057562)) else (if q < 39320383 then (q == 39058140) else (q == 39320383)))) else (if q < 39616554 then (if q < 39440746 then (if q < 39388093 then (q == 39322993) else (q == 39388093)) else (if q < 39493091 then (q == 39440746) else (q == 39493091))) else (if q < 39653524 then (if q < 39637901 then (q == 39616554) else (q == 39637901)) else (if q < 39705599 then (q == 39653524) else (q == 39705599)))))) else (if q < 40836010 then (if q < 40292357 then (if q < 40070528 then (if q < 39958885 then (if q < 39872795 then (q == 39734264) else (q == 39872795)) else (if q < 40070025 then (q == 39958885) else (q == 40070025))) else (if q < 40224673 then (if q < 40073430 then (q == 40070528) else (q == 40073430)) else (if q < 40240626 then (q == 40224673) else (q == 40240626)))) else (if q < 40502869 then (if q < 40401059 then (if q < 40335673 then (q == 40292357) else (q == 40335673)) else (if q < 40453134 then (q == 40401059) else (q == 40453134))) else (if q < 40641034 then (if q < 40505479 then (q == 40502869) else (q == 40505479)) else (if q < 40657300 then (q == 40641034) else (q == 40657300))))) else (if q < 41404192 then (if q < 41085818 then (if q < 40974175 then (if q < 40971565 then (q == 40836010) else (q == 40971565)) else (if q < 41083208 then (q == 40974175) else (q == 41083208))) else (if q < 41253014 then (if q < 41141371 then (q == 41085818) else (q == 41141371)) else (if q < 41339449 then (q == 41253014) else (q == 41339449)))) else (if q < 41672590 then (if q < 41474843 then (if q < 41406802 then (q == 41404192) else (q == 41406802)) else (if q < 41583545 then (q == 41474843) else (q == 41583545))) else (if q < 41749879 then (if q < 41721710 then (q == 41672590) else (q == 41721710)) else (if q < 41839786 then (q == 41749879) else (q == 41839786)))))))) else (if q < 49344082 then (if q < 45398861 then (if q < 43599066 then (if q < 42608025 then (if q < 42419482 then (if q < 42154337 then (if q < 42088951 then (q == 41983953) else (q == 42088951)) else (if q < 42416580 then (q == 42154337) else (q == 42416580))) else (if q < 42586678 then (if q < 42420125 then (q == 42419482) else (q == 42420125)) else (if q < 42589288 then (q == 42586678) else (q == 42589288)))) else (if q < 43169627 then (if q < 43166118 then (if q < 42836486 then (q == 42608025) else (q == 42836486)) else (if q < 43167017 then (q == 43166118) else (q == 43167017))) else (if q < 43423258 then (if q < 43336823 then (q == 43169627) else (q == 43336823)) else (if q < 43431870 then (q == 43423258) else (q == 43431870))))) else (if q < 44435646 then (if q < 44178506 then (if q < 43950944 then (if q < 43620413 then (q == 43599066) else (q == 43620413)) else (if q < 44055942 then (q == 43950944) else (q == 44055942))) else (if q < 44348604 then (if q < 44179405 then (q == 44178506) else (q == 44179405)) else (if q < 44383571 then (q == 44348604) else (q == 44383571)))) else (if q < 45065720 then (if q < 44632876 then (if q < 44614035 then (q == 44435646) else (q == 44614035)) else (if q < 44803477 then (q == 44632876) else (q == 44803477))) else (if q < 45360992 then (if q < 45068330 then (q == 45065720) else (q == 45068330)) else (if q < 45361570 then (q == 45360992) else (q == 45361570)))))) else (if q < 47152139 then (if q < 46146396 then (if q < 45796521 then (if q < 45626423 then (if q < 45566057 then (q == 45398861) else (q == 45566057)) else (if q < 45704222 then (q == 45626423) else (q == 45704222))) else (if q < 46037694 then (if q < 45815865 then (q == 45796521) else (q == 45815865)) else (if q < 46145497 then (q == 46037694) else (q == 46145497)))) else (if q < 46544056 then (if q < 46373958 then (if q < 46262315 then (q == 46146396) else (q == 46262315)) else (if q < 46402637 then (q == 46373958) else (q == 46402637))) else (if q < 46960730 then (if q < 46808909 then (q == 46544056) else (q == 46808909)) else (if q < 47149529 then (q == 46960730) else (q == 47149529))))) else (if q < 48161917 then (if q < 47593414 then (if q < 47444801 then (if q < 47327983 then (q == 47152139) else (q == 47327983)) else (if q < 47556444 then (q == 47444801) else (q == 47556444))) else (if q < 47899674 then (if q < 47710232 then (q == 47593414) else (q == 47710232)) else (if q < 48143216 then (q == 47899674) else (q == 48143216)))) else (if q < 48775900 then (if q < 48340949 then (if q < 48229306 then (q == 48161917) else (q == 48229306)) else (if q < 48457767 then (q == 48340949) else (q == 48457767))) else (if q < 48911455 then (if q < 48892718 then (q == 48775900) else (q == 48892718)) else (if q < 49241694 then (q == 48911455) else (q == 49241694))))))) else (if q < 53622765 then (if q < 51371760 then (if q < 50359372 then (if q < 49677223 then (if q < 49523435 then (if q < 49411792 then (q == 49344082) else (q == 49411792)) else (if q < 49640253 then (q == 49523435) else (q == 49640253))) else (if q < 50128908 then (if q < 49923843 then (q == 49677223) else (q == 49923843)) else (if q < 50356470 then (q == 50128908) else (q == 50356470)))) else (if q < 50687001 then (if q < 50424758 then (if q < 50424180 then (q == 50359372) else (q == 50424180)) else (if q < 50526568 then (q == 50424758) else (q == 50526568))) else (if q < 50859709 then (if q < 50689611 then (q == 50687001) else (q == 50689611)) else (if q < 51106907 then (q == 50859709) else (q == 51106907))))) else (if q < 52119295 then (if q < 51869487 then (if q < 51538956 then (if q < 51437146 then (q == 51371760) else (q == 51437146)) else (if q < 51607244 then (q == 51538956) else (q == 51607244))) else (if q < 51890834 then (if q < 51872097 then (q == 51869487) else (q == 51872097)) else (if q < 52007652 then (q == 51890834) else (q == 52007652)))) else (if q < 52706067 then (if q < 52440279 then (if q < 52323461 then (q == 52119295) else (q == 52323461)) else (if q < 52619632 then (q == 52440279) else (q == 52619632))) else (if q < 53455569 then (if q < 53338751 then (q == 52706067) else (q == 53338751)) else (if q < 53505947 then (q == 53455569) else (q == 53505947)))))) else (if q < 58068798 then (if q < 55422560 then (if q < 54407270 then (if q < 54086286 then (if q < 53974643 then (q == 53622765) else (q == 53974643)) else (if q < 54203104 then (q == 54086286) else (q == 54203104))) else (if q < 55089419 then (if q < 54987031 then (q == 54407270) else (q == 54987031)) else (if q < 55419658 then (q == 55089419) else (q == 55419658)))) else (if q < 56432338 then (if q < 56101807 then (if q < 55589756 then (q == 55422560) else (q == 55589756)) else (if q < 56170095 then (q == 56101807) else (q == 56170095))) else (if q < 56602144 then (if q < 56434948 then (q == 56432338) else (q == 56434948)) else (if q < 57182483 then (q == 56602144) else (q == 57182483))))) else (if q < 61893186 then (if q < 60152607 then (if q < 58626891 then (if q < 58185616 then (q == 58068798) else (q == 58185616)) else (if q < 59809377 then (q == 58626891) else (q == 59809377))) else (if q < 61164995 then (if q < 60710700 then (q == 60152607) else (q == 60710700)) else (if q < 61723088 then (q == 61164995) else (q == 61723088)))) else (if q < 64872565 then (if q < 63690079 then (if q < 62905574 then (q == 61893186) else (q == 62905574)) else (if q < 64372228 then (q == 63690079) else (q == 64372228))) else (if q < 67468425 then (if q < 66456037 then (q == 64872565) else (q == 66456037)) else (if q < 69435416 then (q == 67468425) else (q == 69435416)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 244996695 34593632 hit5) (upCost.drop 0) 5 67431156 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 32) 3 69435416 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 32) 2 47046127 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 31) 3 69435416 0 = false := by
  change scan (hit5) (22389289 :: downCost.drop 32) 3 69435416 0 = false
  exact scan_reassemble (hit5) 22389289 (downCost.drop 32) 3 69435416 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 31) 2 47068046 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 30) 3 69435416 0 = false := by
  change scan (hit5) (22367370 :: downCost.drop 31) 3 69435416 0 = false
  exact scan_reassemble (hit5) 22367370 (downCost.drop 31) 3 69435416 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 30) 2 47080490 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 29) 3 69435416 0 = false := by
  change scan (hit5) (22354926 :: downCost.drop 30) 3 69435416 0 = false
  exact scan_reassemble (hit5) 22354926 (downCost.drop 30) 3 69435416 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 29) 2 47124456 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 28) 3 69435416 0 = false := by
  change scan (hit5) (22310960 :: downCost.drop 29) 3 69435416 0 = false
  exact scan_reassemble (hit5) 22310960 (downCost.drop 29) 3 69435416 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 28) 2 47159907 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 27) 3 69435416 0 = false := by
  change scan (hit5) (22275509 :: downCost.drop 28) 3 69435416 0 = false
  exact scan_reassemble (hit5) 22275509 (downCost.drop 28) 3 69435416 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 27) 2 47223590 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 26) 3 69435416 0 = false := by
  change scan (hit5) (22211826 :: downCost.drop 27) 3 69435416 0 = false
  exact scan_reassemble (hit5) 22211826 (downCost.drop 27) 3 69435416 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 26) 2 47331036 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 25) 3 69435416 0 = false := by
  change scan (hit5) (22104380 :: downCost.drop 26) 3 69435416 0 = false
  exact scan_reassemble (hit5) 22104380 (downCost.drop 26) 3 69435416 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 25) 2 47395749 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 24) 3 69435416 0 = false := by
  change scan (hit5) (22039667 :: downCost.drop 25) 3 69435416 0 = false
  exact scan_reassemble (hit5) 22039667 (downCost.drop 25) 3 69435416 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 24) 2 47431126 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 23) 3 69435416 0 = false := by
  change scan (hit5) (22004290 :: downCost.drop 24) 3 69435416 0 = false
  exact scan_reassemble (hit5) 22004290 (downCost.drop 24) 3 69435416 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 23) 2 47508329 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 22) 3 69435416 0 = false := by
  change scan (hit5) (21927087 :: downCost.drop 23) 3 69435416 0 = false
  exact scan_reassemble (hit5) 21927087 (downCost.drop 23) 3 69435416 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 22) 2 47550323 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 21) 3 69435416 0 = false := by
  change scan (hit5) (21885093 :: downCost.drop 22) 3 69435416 0 = false
  exact scan_reassemble (hit5) 21885093 (downCost.drop 22) 3 69435416 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 21) 2 47641528 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 20) 3 69435416 0 = false := by
  change scan (hit5) (21793888 :: downCost.drop 21) 3 69435416 0 = false
  exact scan_reassemble (hit5) 21793888 (downCost.drop 21) 3 69435416 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 20) 2 48046100 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 19) 3 69435416 0 = false := by
  change scan (hit5) (21389316 :: downCost.drop 20) 3 69435416 0 = false
  exact scan_reassemble (hit5) 21389316 (downCost.drop 20) 3 69435416 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 19) 2 48189247 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 18) 3 69435416 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 19) 3 69435416 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 19) 3 69435416 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 18) 2 48429978 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 17) 3 69435416 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 18) 3 69435416 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 18) 3 69435416 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 17) 2 48517585 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 16) 3 69435416 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 17) 3 69435416 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 17) 3 69435416 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 16) 2 49015849 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 15) 3 69435416 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 16) 3 69435416 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 16) 3 69435416 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 15) 2 49128354 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 14) 3 69435416 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 15) 3 69435416 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 15) 3 69435416 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 14) 2 49493719 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 13) 3 69435416 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 14) 3 69435416 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 14) 3 69435416 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 13) 2 49903463 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 3 69435416 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 3 69435416 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 3 69435416 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 13) 2 50202982 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 13) 1 30671029 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 12) 2 50202982 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 50202982 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 50202982 19232434
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 11) 3 69435416 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 3 69435416 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 3 69435416 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 13) 2 50694435 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 13) 1 31162482 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 12) 2 50694435 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 50694435 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 50694435 18740981
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 12) 1 31462001 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 11) 2 50694435 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 50694435 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 50694435 18740981
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 10) 3 69435416 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 3 69435416 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 3 69435416 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 13) 2 51239771 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 13) 1 31707818 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 12) 2 51239771 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 51239771 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 51239771 18195645
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 12) 1 32007337 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 11) 2 51239771 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 51239771 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 51239771 18195645
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 11) 1 32498790 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 10) 2 51239771 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 51239771 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 51239771 18195645
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 9) 3 69435416 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 3 69435416 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 3 69435416 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 13) 2 51434177 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 13) 1 31902224 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 12) 2 51434177 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 51434177 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 51434177 18001239
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 12) 1 32201743 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 11) 2 51434177 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 51434177 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 51434177 18001239
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 11) 1 32693196 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 10) 2 51434177 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 51434177 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 51434177 18001239
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 10) 1 33238532 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 9) 2 51434177 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 51434177 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 51434177 18001239
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 3 69435416 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 3 69435416 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 3 69435416 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 13) 2 52507428 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 13) 1 32975475 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 12) 2 52507428 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 52507428 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 52507428 16927988
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 12) 1 33274994 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 11) 2 52507428 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 52507428 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 52507428 16927988
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 11) 1 33766447 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 10) 2 52507428 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 52507428 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 52507428 16927988
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 10) 1 34311783 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 9) 2 52507428 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 52507428 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 52507428 16927988
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 9) 1 34506189 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 8) 2 52507428 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 52507428 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 52507428 16927988
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 7) 3 69435416 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 3 69435416 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 3 69435416 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 13) 2 52743364 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 13) 1 33211411 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 12) 2 52743364 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 52743364 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 52743364 16692052
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 12) 1 33510930 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 11) 2 52743364 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 52743364 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 52743364 16692052
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 11) 1 34002383 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 10) 2 52743364 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 52743364 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 52743364 16692052
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 10) 1 34547719 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 9) 2 52743364 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 52743364 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 52743364 16692052
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 9) 1 34742125 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 8) 2 52743364 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 52743364 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 52743364 16692052
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 8) 1 35815376 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 7) 2 52743364 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 52743364 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 52743364 16692052
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 6) 3 69435416 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 3 69435416 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 3 69435416 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 13) 2 53237741 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 13) 1 33705788 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 12) 2 53237741 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 53237741 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 53237741 16197675
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 12) 1 34005307 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 11) 2 53237741 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 53237741 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 53237741 16197675
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 11) 1 34496760 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 10) 2 53237741 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 53237741 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 53237741 16197675
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 10) 1 35042096 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 9) 2 53237741 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 53237741 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 53237741 16197675
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 9) 1 35236502 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 8) 2 53237741 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 53237741 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 53237741 16197675
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 8) 1 36309753 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 7) 2 53237741 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 53237741 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 53237741 16197675
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 7) 1 36545689 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 6) 2 53237741 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 53237741 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 53237741 16197675
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 5) 3 69435416 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 3 69435416 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 3 69435416 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 13) 2 53496494 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 13) 1 33964541 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 12) 2 53496494 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 53496494 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 53496494 15938922
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 12) 1 34264060 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 11) 2 53496494 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 53496494 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 53496494 15938922
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 11) 1 34755513 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 10) 2 53496494 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 53496494 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 53496494 15938922
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 10) 1 35300849 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 9) 2 53496494 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 53496494 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 53496494 15938922
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 9) 1 35495255 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 8) 2 53496494 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 53496494 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 53496494 15938922
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 8) 1 36568506 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 7) 2 53496494 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 53496494 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 53496494 15938922
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 7) 1 36804442 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 6) 2 53496494 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 53496494 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 53496494 15938922
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 6) 1 37298819 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 5) 2 53496494 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 53496494 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 53496494 15938922
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 4) 3 69435416 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 3 69435416 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 3 69435416 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 13) 2 55220995 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 13) 1 35689042 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 12) 2 55220995 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 55220995 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 55220995 14214421
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 12) 1 35988561 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 11) 2 55220995 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 55220995 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 55220995 14214421
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 11) 1 36480014 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 10) 2 55220995 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 55220995 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 55220995 14214421
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 10) 1 37025350 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 9) 2 55220995 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 55220995 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 55220995 14214421
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 9) 1 37219756 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 8) 2 55220995 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 55220995 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 55220995 14214421
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 8) 1 38293007 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 7) 2 55220995 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 55220995 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 55220995 14214421
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 7) 1 38528943 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 6) 2 55220995 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 55220995 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 55220995 14214421
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 6) 1 39023320 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 5) 2 55220995 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 55220995 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 55220995 14214421
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 5) 1 39282073 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 4) 2 55220995 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 55220995 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 55220995 14214421
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 3) 3 69435416 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 3 69435416 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 3 69435416 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 13) 2 57266220 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 13) 1 37734267 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 12) 2 57266220 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 57266220 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 57266220 12169196
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 12) 1 38033786 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 11) 2 57266220 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 57266220 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 57266220 12169196
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 11) 1 38525239 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 10) 2 57266220 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 57266220 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 57266220 12169196
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 10) 1 39070575 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 9) 2 57266220 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 57266220 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 57266220 12169196
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 9) 1 39264981 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 8) 2 57266220 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 57266220 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 57266220 12169196
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 8) 1 40338232 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 7) 2 57266220 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 57266220 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 57266220 12169196
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 7) 1 40574168 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 6) 2 57266220 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 57266220 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 57266220 12169196
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 6) 1 41068545 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 5) 2 57266220 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 57266220 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 57266220 12169196
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 5) 1 41327298 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 4) 2 57266220 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 57266220 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 57266220 12169196
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 4) 1 43051799 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 3) 2 57266220 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 57266220 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 57266220 12169196
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 2) 3 69435416 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 3 69435416 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 3 69435416 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 13) 2 58025655 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 13) 1 38493702 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 12) 2 58025655 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 58025655 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 58025655 11409761
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 12) 1 38793221 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 11) 2 58025655 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 58025655 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 58025655 11409761
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 11) 1 39284674 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 10) 2 58025655 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 58025655 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 58025655 11409761
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 10) 1 39830010 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 9) 2 58025655 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 58025655 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 58025655 11409761
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 9) 1 40024416 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 8) 2 58025655 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 58025655 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 58025655 11409761
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 8) 1 41097667 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 7) 2 58025655 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 58025655 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 58025655 11409761
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 7) 1 41333603 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 6) 2 58025655 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 58025655 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 58025655 11409761
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 6) 1 41827980 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 5) 2 58025655 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 58025655 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 58025655 11409761
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 5) 1 42086733 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 4) 2 58025655 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 58025655 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 58025655 11409761
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 4) 1 43811234 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 3) 2 58025655 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 58025655 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 58025655 11409761
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 3) 1 45856459 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 2) 2 58025655 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 58025655 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 58025655 11409761
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 1) 3 69435416 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 3 69435416 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 3 69435416 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 13) 2 58420741 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 13) 1 38888788 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 12) 2 58420741 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 58420741 11014675
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 12) 1 39188307 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 11) 2 58420741 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 58420741 11014675
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 11) 1 39679760 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 10) 2 58420741 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 58420741 11014675
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 10) 1 40225096 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 9) 2 58420741 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 58420741 11014675
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 9) 1 40419502 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 8) 2 58420741 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 58420741 11014675
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 8) 1 41492753 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 7) 2 58420741 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 58420741 11014675
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 7) 1 41728689 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 6) 2 58420741 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 58420741 11014675
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 6) 1 42223066 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 5) 2 58420741 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 58420741 11014675
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 5) 1 42481819 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 4) 2 58420741 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 58420741 11014675
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 4) 1 44206320 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 3) 2 58420741 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 58420741 11014675
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 3) 1 46251545 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 2) 2 58420741 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 58420741 11014675
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 2) 1 47010980 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 1) 2 58420741 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 2 58420741 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 2 58420741 11014675
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 69435416 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 1) 3 69435416 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 1) 3 69435416 0
    (by decide) (by decide) down5Chunk194 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244996695 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244996695 102024788 3 5 34593632 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([11014675,11409761,12169196] : List ℕ).toFinset downCost.toFinset 3 12169196 34593632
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := SparseExchangePoints.answer
