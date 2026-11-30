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
private def hit4 (q : ℕ) : Bool := (if q < 45088791 then (if q < 39414266 then (if q < 36765126 then (if q < 35536787 then (if q < 35094555 then (if q < 34851415 then (if q < 34675571 then (if q < 34636042 then (if q < 34623496 then (q == 34622918) else (q == 34623496)) else (if q < 34641438 then (q == 34636042) else (q == 34641438))) else (if q < 34732235 then (if q < 34694147 then (q == 34675571) else (q == 34694147)) else (if q < 34829702 then (q == 34732235) else (q == 34829702)))) else (if q < 34969183 then (if q < 34870116 then (if q < 34869899 then (q == 34851415) else (q == 34869899)) else (if q < 34872801 then (q == 34870116) else (q == 34872801))) else (if q < 35005203 then (if q < 34997666 then (q == 34969183) else (q == 34997666)) else (if q < 35039997 then (q == 35005203) else (q == 35039997))))) else (if q < 35262329 then (if q < 35187108 then (if q < 35116846 then (if q < 35112144 then (q == 35094555) else (q == 35112144)) else (if q < 35136379 then (q == 35116846) else (q == 35136379))) else (if q < 35203257 then (if q < 35194645 then (q == 35187108) else (q == 35194645)) else (if q < 35261751 then (q == 35203257) else (q == 35261751)))) else (if q < 35370453 then (if q < 35305645 then (if q < 35304850 then (q == 35262329) else (q == 35304850)) else (if q < 35323587 then (q == 35305645) else (q == 35323587))) else (if q < 35459498 then (if q < 35456888 then (q == 35370453) else (q == 35456888)) else (if q < 35527182 then (q == 35459498) else (q == 35527182)))))) else (if q < 36089572 then (if q < 35823924 then (if q < 35697280 then (if q < 35635884 then (if q < 35600917 then (q == 35536787) else (q == 35600917)) else (if q < 35656728 then (q == 35635884) else (q == 35656728))) else (if q < 35752738 then (if q < 35745201 then (q == 35697280) else (q == 35745201)) else (if q < 35805982 then (q == 35752738) else (q == 35805982)))) else (if q < 36017591 then (if q < 35885189 then (if q < 35842090 then (q == 35823924) else (q == 35842090)) else (if q < 35972316 then (q == 35885189) else (q == 35972316))) else (if q < 36052385 then (if q < 36046256 then (q == 36017591) else (q == 36046256)) else (if q < 36089355 then (q == 36052385) else (q == 36089355))))) else (if q < 36318033 then (if q < 36207033 then (if q < 36187689 then (if q < 36180152 then (q == 36089572) else (q == 36180152)) else (if q < 36206390 then (q == 36187689) else (q == 36206390))) else (if q < 36277619 then (if q < 36274717 then (q == 36207033) else (q == 36274717)) else (if q < 36299332 then (q == 36277619) else (q == 36299332)))) else (if q < 36642562 then (if q < 36404263 then (if q < 36385422 then (q == 36318033) else (q == 36385422)) else (if q < 36444815 then (q == 36404263) else (q == 36444815))) else (if q < 36709668 then (if q < 36647665 then (q == 36642562) else (q == 36647665)) else (if q < 36719851 then (q == 36709668) else (if q < 36728405 then (q == 36719851) else (q == 36728405)))))))) else (if q < 38019376 then (if q < 37395200 then (if q < 36953925 then (if q < 36837107 then (if q < 36818370 then (if q < 36771504 then (q == 36765126) else (q == 36771504)) else (if q < 36836890 then (q == 36818370) else (q == 36836890))) else (if q < 36927687 then (if q < 36904805 then (q == 36837107) else (q == 36904805)) else (if q < 36935224 then (q == 36927687) else (q == 36935224)))) else (if q < 37200655 then (if q < 37061546 then (if q < 36984704 then (q == 36953925) else (q == 36984704)) else (if q < 37200077 then (q == 37061546) else (q == 37200077))) else (if q < 37271841 then (if q < 37228742 then (q == 37200655) else (q == 37228742)) else (if q < 37290007 then (q == 37271841) else (q == 37290007))))) else (if q < 37651441 then (if q < 37494173 then (if q < 37407396 then (if q < 37397810 then (q == 37395200) else (q == 37397810)) else (if q < 37457203 then (q == 37407396) else (q == 37457203))) else (if q < 37519039 then (if q < 37503778 then (q == 37494173) else (q == 37503778)) else (if q < 37567908 then (q == 37519039) else (q == 37567908)))) else (if q < 37809081 then (if q < 37654950 then (if q < 37652340 then (q == 37651441) else (q == 37652340)) else (if q < 37732239 then (q == 37654950) else (q == 37732239))) else (if q < 37852180 then (if q < 37830151 then (q == 37809081) else (q == 37830151)) else (if q < 37947612 then (q == 37852180) else (if q < 37984582 then (q == 37947612) else (q == 37984582))))))) else (if q < 38732117 then (if q < 38400943 then (if q < 38213043 then (if q < 38173381 then (if q < 38061871 then (q == 38019376) else (q == 38061871)) else (if q < 38176322 then (q == 38173381) else (q == 38176322))) else (if q < 38285024 then (if q < 38241708 then (q == 38213043) else (q == 38241708)) else (if q < 38383141 then (q == 38285024) else (q == 38383141)))) else (if q < 38580296 then (if q < 38419784 then (if q < 38401842 then (q == 38400943) else (q == 38401842)) else (if q < 38577686 then (q == 38419784) else (q == 38577686))) else (if q < 38676659 then (if q < 38666731 then (q == 38580296) else (q == 38666731)) else (if q < 38731474 then (q == 38676659) else (q == 38731474))))) else (if q < 39094656 then (if q < 38855313 then (if q < 38833927 then (if q < 38812214 then (q == 38732117) else (q == 38812214)) else (if q < 38843117 then (q == 38833927) else (q == 38843117))) else (if q < 38923857 then (if q < 38920916 then (q == 38855313) else (q == 38920916)) else (if q < 38951695 then (q == 38923857) else (q == 38951695)))) else (if q < 39185769 then (if q < 39148478 then (if q < 39099358 then (q == 39094656) else (q == 39099358)) else (if q < 39167068 then (q == 39148478) else (q == 39167068))) else (if q < 39256998 then (if q < 39244357 then (q == 39185769) else (q == 39244357)) else (if q < 39295086 then (q == 39256998) else (if q < 39395529 then (q == 39295086) else (q == 39395529))))))))) else (if q < 42109412 then (if q < 40692274 then (if q < 39933304 then (if q < 39727713 then (if q < 39509788 then (if q < 39479009 then (if q < 39424194 then (q == 39414266) else (q == 39424194)) else (if q < 39481619 then (q == 39479009) else (q == 39481619))) else (if q < 39602848 then (if q < 39583429 then (q == 39509788) else (q == 39583429)) else (if q < 39699230 then (q == 39602848) else (q == 39699230)))) else (if q < 39846893 then (if q < 39743862 then (if q < 39735250 then (q == 39727713) else (q == 39735250)) else (if q < 39824602 then (q == 39743862) else (q == 39824602))) else (if q < 39913960 then (if q < 39867701 then (q == 39846893) else (q == 39867701)) else (if q < 39914603 then (q == 39913960) else (q == 39914603))))) else (if q < 40367934 then (if q < 40257323 then (if q < 40163768 then (if q < 40025603 then (q == 39933304) else (q == 40025603)) else (if q < 40180034 then (q == 40163768) else (q == 40180034))) else (if q < 40281844 then (if q < 40260131 then (q == 40257323) else (q == 40260131)) else (if q < 40330964 then (q == 40281844) else (q == 40330964)))) else (if q < 40596395 then (if q < 40386775 then (if q < 40368833 then (q == 40367934) else (q == 40368833)) else (if q < 40491397 then (q == 40386775) else (q == 40491397))) else (if q < 40661495 then (if q < 40615236 then (q == 40596395) else (q == 40615236)) else (if q < 40664105 then (q == 40661495) else (q == 40664105)))))) else (if q < 41377712 then (if q < 40926926 then (if q < 40862183 then (if q < 40747638 then (if q < 40743003 then (q == 40692274) else (q == 40743003)) else (if q < 40750540 then (q == 40747638) else (q == 40750540))) else (if q < 40917736 then (if q < 40910199 then (q == 40862183) else (q == 40910199)) else (if q < 40926348 then (q == 40917736) else (q == 40926348)))) else (if q < 41115469 then (if q < 41007666 then (if q < 40944868 then (q == 40926926) else (q == 40944868)) else (if q < 41029379 then (q == 41007666) else (q == 41029379))) else (if q < 41272519 then (if q < 41183167 then (q == 41115469) else (q == 41183167)) else (if q < 41362520 then (q == 41272519) else (q == 41362520))))) else (if q < 41710853 then (if q < 41490538 then (if q < 41381221 then (if q < 41380322 then (q == 41377712) else (q == 41380322)) else (if q < 41439809 then (q == 41381221) else (q == 41439809))) else (if q < 41550420 then (if q < 41498075 then (q == 41490538) else (q == 41498075)) else (if q < 41673883 then (q == 41550420) else (q == 41673883)))) else (if q < 41834692 then (if q < 41778881 then (if q < 41762928 then (q == 41710853) else (q == 41762928)) else (if q < 41791593 then (q == 41778881) else (q == 41791593))) else (if q < 41930702 then (if q < 41930124 then (q == 41834692) else (q == 41930124)) else (if q < 41939314 then (q == 41930702) else (if q < 42020054 then (q == 41939314) else (q == 42020054)))))))) else (if q < 43573164 then (if q < 42714629 then (if q < 42392785 then (if q < 42195555 then (if q < 42127857 then (if q < 42127354 then (q == 42109412) else (q == 42127354)) else (if q < 42130759 then (q == 42127857) else (q == 42130759))) else (if q < 42349686 then (if q < 42297955 then (q == 42195555) else (q == 42297955)) else (if q < 42365653 then (q == 42349686) else (q == 42365653)))) else (if q < 42560198 then (if q < 42458388 then (if q < 42393002 then (q == 42392785) else (q == 42393002)) else (if q < 42510463 then (q == 42458388) else (q == 42510463))) else (if q < 42563386 then (if q < 42562808 then (q == 42560198) else (q == 42562808)) else (if q < 42582227 then (q == 42563386) else (q == 42582227))))) else (if q < 43140537 then (if q < 42945992 then (if q < 42893339 then (if q < 42825629 then (q == 42714629) else (q == 42825629)) else (if q < 42943090 then (q == 42893339) else (q == 42943090))) else (if q < 43121800 then (if q < 43113188 then (q == 42945992) else (q == 43113188)) else (if q < 43140320 then (q == 43121800) else (q == 43140320)))) else (if q < 43378041 then (if q < 43239510 then (if q < 43143147 then (q == 43140537) else (q == 43143147)) else (if q < 43310343 then (q == 43239510) else (q == 43310343))) else (if q < 43461521 then (if q < 43396778 then (q == 43378041) else (q == 43396778)) else (if q < 43464131 then (q == 43461521) else (if q < 43532172 then (q == 43464131) else (q == 43532172))))))) else (if q < 44211666 then (if q < 43897115 then (if q < 43729919 then (if q < 43575774 then (if q < 43575271 then (q == 43573164) else (q == 43575271)) else (if q < 43640874 then (q == 43575774) else (q == 43640874))) else (if q < 43797603 then (if q < 43745872 then (q == 43729919) else (q == 43745872)) else (if q < 43807208 then (q == 43797603) else (q == 43807208)))) else (if q < 44008115 then (if q < 43958380 then (if q < 43906305 then (q == 43897115) else (q == 43906305)) else (if q < 43987045 then (q == 43958380) else (q == 43987045))) else (if q < 44146280 then (if q < 44125576 then (q == 44008115) else (q == 44125576)) else (if q < 44162546 then (q == 44146280) else (q == 44162546))))) else (if q < 44644007 then (if q < 44476811 then (if q < 44322806 then (if q < 44239835 then (q == 44211666) else (q == 44239835)) else (if q < 44473909 then (q == 44322806) else (q == 44473909))) else (if q < 44545138 then (if q < 44477454 then (q == 44476811) else (q == 44477454)) else (if q < 44588454 then (q == 44545138) else (q == 44588454)))) else (if q < 44844695 then (if q < 44755650 then (if q < 44646617 then (q == 44644007) else (q == 44646617)) else (if q < 44758260 then (q == 44755650) else (q == 44758260))) else (if q < 44909438 then (if q < 44893815 then (q == 44844695) else (q == 44893815)) else (if q < 44910081 then (q == 44909438) else (if q < 44980089 then (q == 44910081) else (q == 44980089)))))))))) else (if q < 54272987 then (if q < 49206858 then (if q < 46928504 then (if q < 45925371 then (if q < 45480587 then (if q < 45345032 then (if q < 45226956 then (if q < 45224346 then (q == 45088791) else (q == 45224346)) else (if q < 45255125 then (q == 45226956) else (q == 45255125))) else (if q < 45422321 then (if q < 45394152 then (q == 45345032) else (q == 45394152)) else (if q < 45473050 then (q == 45422321) else (q == 45473050)))) else (if q < 45656973 then (if q < 45592230 then (if q < 45489199 then (q == 45480587) else (q == 45489199)) else (if q < 45656395 then (q == 45592230) else (q == 45656395))) else (if q < 45727624 then (if q < 45659583 then (q == 45656973) else (q == 45659583)) else (if q < 45921826 then (q == 45727624) else (q == 45921826))))) else (if q < 46492975 then (if q < 46113271 then (if q < 46091924 then (if q < 46002660 then (q == 45925371) else (q == 46002660)) else (if q < 46092567 then (q == 46091924) else (q == 46092567))) else (if q < 46341732 then (if q < 46236734 then (q == 46113271) else (q == 46236734)) else (if q < 46440900 then (q == 46341732) else (q == 46440900)))) else (if q < 46690205 then (if q < 46671364 then (if q < 46669361 then (q == 46492975) else (q == 46669361)) else (if q < 46672263 then (q == 46671364) else (q == 46672263))) else (if q < 46842069 then (if q < 46839459 then (q == 46690205) else (q == 46839459)) else (if q < 46860806 then (q == 46842069) else (q == 46860806)))))) else (if q < 48095023 then (if q < 47676039 then (if q < 47125659 then (if q < 47122832 then (if q < 47104312 then (q == 46928504) else (q == 47104312)) else (if q < 47123049 then (q == 47122832) else (q == 47123049))) else (if q < 47456190 then (if q < 47418899 then (q == 47125659) else (q == 47418899)) else (if q < 47623386 then (q == 47456190) else (q == 47623386)))) else (if q < 47853850 then (if q < 47684651 then (if q < 47683752 then (q == 47676039) else (q == 47683752)) else (if q < 47851847 then (q == 47684651) else (q == 47851847))) else (if q < 47888817 then (if q < 47873194 then (q == 47853850) else (q == 47873194)) else (if q < 47940892 then (q == 47888817) else (q == 47940892))))) else (if q < 48570966 then (if q < 48308723 then (if q < 48203725 then (if q < 48138122 then (q == 48095023) else (q == 48138122)) else (if q < 48305318 then (q == 48203725) else (q == 48305318))) else (if q < 48459966 then (if q < 48431287 then (q == 48308723) else (q == 48431287)) else (if q < 48527650 then (q == 48459966) else (q == 48527650)))) else (if q < 48866238 then (if q < 48636352 then (if q < 48601385 then (q == 48570966) else (q == 48601385)) else (if q < 48688427 then (q == 48636352) else (q == 48688427))) else (if q < 48885657 then (if q < 48866816 then (q == 48866238) else (q == 48866816)) else (if q < 49018059 then (q == 48885657) else (if q < 49071303 then (q == 49018059) else (q == 49071303)))))))) else (if q < 51667163 then (if q < 50200545 then (if q < 49710136 then (if q < 49542940 then (if q < 49318501 then (if q < 49209468 then (q == 49206858) else (q == 49209468)) else (if q < 49321111 then (q == 49318501) else (q == 49321111))) else (if q < 49650743 then (if q < 49613773 then (q == 49542940) else (q == 49613773)) else (if q < 49651642 then (q == 49650743) else (q == 49651642)))) else (if q < 49907883 then (if q < 49818838 then (if q < 49767561 then (q == 49710136) else (q == 49767561)) else (if q < 49879204 then (q == 49818838) else (q == 49879204))) else (if q < 49985172 then (if q < 49957003 then (q == 49907883) else (q == 49957003)) else (if q < 50049302 then (q == 49985172) else (q == 50049302))))) else (if q < 50833229 then (if q < 50465976 then (if q < 50290475 then (if q < 50219246 then (q == 50200545) else (q == 50219246)) else (if q < 50398278 then (q == 50290475) else (q == 50398278))) else (if q < 50654775 then (if q < 50515096 then (q == 50465976) else (q == 50515096)) else (if q < 50655418 then (q == 50654775) else (q == 50655418)))) else (if q < 51401411 then (if q < 51061690 then (if q < 50950047 then (q == 50833229) else (q == 50950047)) else (if q < 51213511 then (q == 51061690) else (q == 51213511))) else (if q < 51404920 then (if q < 51402310 then (q == 51401411) else (q == 51402310)) else (if q < 51580764 then (q == 51404920) else (if q < 51648462 then (q == 51580764) else (q == 51648462))))))) else (if q < 52917038 then (if q < 52414698 then (if q < 51963013 then (if q < 51734552 then (if q < 51697582 then (q == 51667163) else (q == 51697582)) else (if q < 51846195 then (q == 51734552) else (q == 51846195))) else (if q < 52395997 then (if q < 52186237 then (q == 51963013) else (q == 52186237)) else (if q < 52413799 then (q == 52395997) else (q == 52413799)))) else (if q < 52744330 then (if q < 52482087 then (if q < 52416701 then (q == 52414698) else (q == 52416701)) else (if q < 52583897 then (q == 52482087) else (q == 52583897))) else (if q < 52849328 then (if q < 52746940 then (q == 52744330) else (q == 52746940)) else (if q < 52868169 then (q == 52849328) else (q == 52868169))))) else (if q < 53634154 then (if q < 53429089 then (if q < 53145499 then (if q < 53028681 then (q == 52917038) else (q == 53028681)) else (if q < 53164236 then (q == 53145499) else (q == 53164236))) else (if q < 53596285 then (if q < 53494475 then (q == 53429089) else (q == 53494475)) else (if q < 53596863 then (q == 53596285) else (q == 53596863)))) else (if q < 53929426 then (if q < 53861716 then (if q < 53664573 then (q == 53634154) else (q == 53664573)) else (if q < 53926816 then (q == 53861716) else (q == 53926816))) else (if q < 54031814 then (if q < 53930004 then (q == 53929426) else (q == 53930004)) else (if q < 54176624 then (q == 54031814) else (if q < 54192247 then (q == 54176624) else (q == 54192247))))))))) else (if q < 60684220 then (if q < 57011193 then (if q < 55512898 then (if q < 54779349 then (if q < 54609251 then (if q < 54381689 then (if q < 54380790 then (q == 54272987) else (q == 54380790)) else (if q < 54497608 then (q == 54381689) else (q == 54497608))) else (if q < 54676961 then (if q < 54612153 then (q == 54609251) else (q == 54612153)) else (if q < 54763396 then (q == 54676961) else (q == 54763396)))) else (if q < 55112490 then (if q < 54942392 then (if q < 54939782 then (q == 54779349) else (q == 54939782)) else (if q < 55044202 then (q == 54942392) else (q == 55044202))) else (if q < 55374733 then (if q < 55196023 then (q == 55112490) else (q == 55196023)) else (if q < 55396080 then (q == 55374733) else (q == 55396080))))) else (if q < 56124878 then (if q < 55791737 then (if q < 55624541 then (if q < 55563276 then (q == 55512898) else (q == 55563276)) else (if q < 55680094 then (q == 55624541) else (q == 55680094))) else (if q < 55945525 then (if q < 55828707 then (q == 55791737) else (q == 55828707)) else (if q < 56122268 then (q == 55945525) else (q == 56122268)))) else (if q < 56378509 then (if q < 56211313 then (if q < 56143615 then (q == 56124878) else (q == 56143615)) else (if q < 56260433 then (q == 56211313) else (q == 56260433))) else (if q < 56576242 then (if q < 56464599 then (q == 56378509) else (q == 56464599)) else (if q < 56693060 then (q == 56576242) else (if q < 56958848 then (q == 56693060) else (q == 56958848))))))) else (if q < 58659473 then (if q < 57758728 then (if q < 57479889 then (if q < 57146748 then (if q < 57128011 then (q == 57011193) else (q == 57128011)) else (if q < 57476987 then (q == 57146748) else (q == 57476987))) else (if q < 57647085 then (if q < 57591532 then (q == 57479889) else (q == 57591532)) else (if q < 57708350 then (q == 57647085) else (q == 57708350)))) else (if q < 58227424 then (if q < 57912516 then (if q < 57875546 then (q == 57758728) else (q == 57875546)) else (if q < 58159136 then (q == 57912516) else (q == 58159136))) else (if q < 58492277 then (if q < 58489667 then (q == 58227424) else (q == 58489667)) else (if q < 58594665 then (q == 58492277) else (q == 58594665))))) else (if q < 59672439 then (if q < 59095002 then (if q < 58922294 then (if q < 58660051 then (q == 58659473) else (q == 58660051)) else (if q < 58924904 then (q == 58922294) else (q == 58924904))) else (if q < 59342200 then (if q < 59239812 then (q == 59095002) else (q == 59239812)) else (if q < 59607053 then (q == 59342200) else (q == 59607053)))) else (if q < 60104780 then (if q < 59842537 then (if q < 59675341 then (q == 59672439) else (q == 59675341)) else (if q < 59937584 then (q == 59842537) else (q == 59937584))) else (if q < 60126127 then (if q < 60107390 then (q == 60104780) else (q == 60107390)) else (if q < 60242945 then (q == 60126127) else (if q < 60354588 then (q == 60242945) else (q == 60354588)))))))) else (if q < 66429557 then (if q < 63657853 then (if q < 62132137 then (if q < 60941360 then (if q < 60687729 then (if q < 60685119 then (q == 60684220) else (q == 60685119)) else (if q < 60854925 then (q == 60687729) else (q == 60854925))) else (if q < 61690862 then (if q < 61574044 then (q == 60941360) else (q == 61574044)) else (if q < 61866706 then (q == 61690862) else (q == 61866706)))) else (if q < 62768029 then (if q < 62321579 then (if q < 62209936 then (q == 62132137) else (q == 62209936)) else (if q < 62438397 then (q == 62321579) else (q == 62438397))) else (if q < 63222324 then (if q < 62879672 then (q == 62768029) else (q == 62879672)) else (if q < 63314623 then (q == 63222324) else (q == 63314623))))) else (if q < 64962903 then (if q < 64215946 then (if q < 63950515 then (if q < 63780417 then (q == 63657853) else (q == 63780417)) else (if q < 64062158 then (q == 63950515) else (q == 64062158))) else (if q < 64667631 then (if q < 64405388 then (q == 64215946) else (q == 64405388)) else (if q < 64670241 then (q == 64667631) else (q == 64670241)))) else (if q < 65417776 then (if q < 65228334 then (if q < 64963481 then (q == 64962903) else (q == 64963481)) else (if q < 65398432 then (q == 65228334) else (q == 65398432))) else (if q < 65975869 then (if q < 65747408 then (q == 65417776) else (q == 65747408)) else (if q < 66145967 then (q == 65975869) else (if q < 66410820 then (q == 66145967) else (q == 66410820))))))) else (if q < 70128479 then (if q < 68377811 then (if q < 67195325 then (if q < 66929894 then (if q < 66862184 then (q == 66429557) else (q == 66862184)) else (if q < 67158355 then (q == 66929894) else (q == 67158355))) else (if q < 67942860 then (if q < 67877474 then (q == 67195325) else (q == 67877474)) else (if q < 68044670 then (q == 67942860) else (q == 68044670)))) else (if q < 69125346 then (if q < 68625009 then (if q < 68513366 then (q == 68377811) else (q == 68513366)) else (if q < 68945993 then (q == 68625009) else (q == 68945993))) else (if q < 69958381 then (if q < 69525754 then (q == 69125346) else (q == 69525754)) else (if q < 69961283 then (q == 69958381) else (q == 69961283))))) else (if q < 72940662 then (if q < 71492745 then (if q < 70973671 then (if q < 70708818 then (q == 70128479) else (q == 70708818)) else (if q < 71140867 then (q == 70973671) else (q == 71140867))) else (if q < 71925372 then (if q < 71721206 then (q == 71492745) else (q == 71721206)) else (if q < 72607521 then (q == 71925372) else (q == 72607521)))) else (if q < 75703718 then (if q < 73688197 then (if q < 73107858 then (q == 72940662) else (q == 73107858)) else (if q < 74691330 then (q == 73688197) else (q == 74691330))) else (if q < 78228802 then (if q < 77670709 then (q == 75703718) else (q == 77670709)) else (if q < 79411288 then (q == 78228802) else (if q < 83974139 then (q == 79411288) else (q == 83974139)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 244996695 34593632 hit4) (upCost.drop 0) 4 67431156 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 32) 3 83974139 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 32) 2 61584850 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 31) 3 83974139 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 32) 3 83974139 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 32) 3 83974139 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 31) 2 61606769 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 30) 3 83974139 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 31) 3 83974139 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 31) 3 83974139 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 30) 2 61619213 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 29) 3 83974139 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 30) 3 83974139 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 30) 3 83974139 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 29) 2 61663179 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 28) 3 83974139 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 29) 3 83974139 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 29) 3 83974139 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 28) 2 61698630 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 27) 3 83974139 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 28) 3 83974139 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 28) 3 83974139 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 27) 2 61762313 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 26) 3 83974139 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 27) 3 83974139 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 27) 3 83974139 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 26) 2 61869759 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 25) 3 83974139 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 26) 3 83974139 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 26) 3 83974139 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 25) 2 61934472 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 24) 3 83974139 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 25) 3 83974139 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 25) 3 83974139 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 24) 2 61969849 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 23) 3 83974139 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 24) 3 83974139 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 24) 3 83974139 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 23) 2 62047052 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 22) 3 83974139 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 23) 3 83974139 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 23) 3 83974139 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 22) 2 62089046 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 21) 3 83974139 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 22) 3 83974139 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 22) 3 83974139 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 21) 2 62180251 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 20) 3 83974139 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 21) 3 83974139 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 21) 3 83974139 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 20) 2 62584823 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 19) 3 83974139 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 20) 3 83974139 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 20) 3 83974139 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 19) 2 62727970 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 18) 3 83974139 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 19) 3 83974139 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 19) 3 83974139 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 18) 2 62968701 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 17) 3 83974139 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 18) 3 83974139 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 18) 3 83974139 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 17) 2 63056308 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 16) 3 83974139 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 17) 3 83974139 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 17) 3 83974139 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 16) 2 63554572 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 15) 3 83974139 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 16) 3 83974139 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 16) 3 83974139 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 15) 2 63667077 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 14) 3 83974139 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 15) 3 83974139 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 15) 3 83974139 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 14) 2 64032442 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 13) 3 83974139 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 14) 3 83974139 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 14) 3 83974139 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 13) 2 64442186 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 12) 3 83974139 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 3 83974139 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 3 83974139 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 13) 2 64741705 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 13) 1 45209752 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 12) 2 64741705 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 64741705 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 64741705 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 11) 3 83974139 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 3 83974139 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 3 83974139 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 13) 2 65233158 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 13) 1 45701205 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 12) 2 65233158 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 65233158 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 65233158 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 12) 1 46000724 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 11) 2 65233158 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 65233158 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 65233158 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 10) 3 83974139 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 3 83974139 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 3 83974139 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 13) 2 65778494 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 13) 1 46246541 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 12) 2 65778494 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 65778494 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 65778494 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 12) 1 46546060 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 11) 2 65778494 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 65778494 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 65778494 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 11) 1 47037513 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 10) 2 65778494 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 65778494 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 65778494 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 9) 3 83974139 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 3 83974139 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 3 83974139 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 13) 2 65972900 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 13) 1 46440947 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 12) 2 65972900 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 65972900 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 65972900 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 12) 1 46740466 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 11) 2 65972900 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 65972900 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 65972900 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 11) 1 47231919 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 10) 2 65972900 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 65972900 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 65972900 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 10) 1 47777255 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 9) 2 65972900 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 65972900 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 65972900 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 8) 3 83974139 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 3 83974139 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 3 83974139 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 13) 2 67046151 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 13) 1 47514198 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 12) 2 67046151 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 67046151 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 67046151 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 12) 1 47813717 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 11) 2 67046151 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 67046151 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 67046151 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 11) 1 48305170 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 10) 2 67046151 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 67046151 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 67046151 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 10) 1 48850506 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 9) 2 67046151 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 67046151 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 67046151 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 9) 1 49044912 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 8) 2 67046151 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 67046151 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 67046151 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 7) 3 83974139 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 3 83974139 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 3 83974139 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 13) 2 67282087 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 13) 1 47750134 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 12) 2 67282087 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 67282087 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 67282087 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 12) 1 48049653 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 11) 2 67282087 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 67282087 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 67282087 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 11) 1 48541106 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 10) 2 67282087 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 67282087 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 67282087 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 10) 1 49086442 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 9) 2 67282087 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 67282087 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 67282087 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 9) 1 49280848 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 8) 2 67282087 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 67282087 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 67282087 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 8) 1 50354099 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 7) 2 67282087 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 67282087 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 67282087 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 6) 3 83974139 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 3 83974139 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 3 83974139 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 13) 2 67776464 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 13) 1 48244511 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 12) 2 67776464 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 67776464 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 67776464 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 12) 1 48544030 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 11) 2 67776464 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 67776464 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 67776464 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 11) 1 49035483 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 10) 2 67776464 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 67776464 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 67776464 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 10) 1 49580819 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 9) 2 67776464 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 67776464 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 67776464 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 9) 1 49775225 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 8) 2 67776464 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 67776464 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 67776464 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 8) 1 50848476 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 7) 2 67776464 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 67776464 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 67776464 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 7) 1 51084412 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 6) 2 67776464 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 67776464 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 67776464 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 5) 3 83974139 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 3 83974139 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 3 83974139 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 13) 2 68035217 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 13) 1 48503264 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 12) 2 68035217 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 68035217 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 68035217 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 12) 1 48802783 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 11) 2 68035217 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 68035217 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 68035217 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 11) 1 49294236 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 10) 2 68035217 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 68035217 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 68035217 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 10) 1 49839572 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 9) 2 68035217 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 68035217 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 68035217 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 9) 1 50033978 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 8) 2 68035217 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 68035217 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 68035217 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 8) 1 51107229 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 7) 2 68035217 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 68035217 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 68035217 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 7) 1 51343165 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 6) 2 68035217 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 68035217 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 68035217 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 6) 1 51837542 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 5) 2 68035217 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 68035217 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 68035217 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 4) 3 83974139 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 3 83974139 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 3 83974139 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 13) 2 69759718 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 13) 1 50227765 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 12) 2 69759718 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 69759718 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 69759718 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 12) 1 50527284 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 11) 2 69759718 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 69759718 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 69759718 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 11) 1 51018737 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 10) 2 69759718 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 69759718 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 69759718 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 10) 1 51564073 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 9) 2 69759718 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 69759718 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 69759718 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 9) 1 51758479 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 8) 2 69759718 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 69759718 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 69759718 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 8) 1 52831730 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 7) 2 69759718 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 69759718 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 69759718 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 7) 1 53067666 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 6) 2 69759718 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 69759718 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 69759718 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 6) 1 53562043 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 5) 2 69759718 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 69759718 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 69759718 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 5) 1 53820796 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 4) 2 69759718 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 69759718 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 69759718 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 3) 3 83974139 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 3 83974139 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 3 83974139 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 13) 2 71804943 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 13) 1 52272990 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 12) 2 71804943 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 71804943 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 71804943 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 12) 1 52572509 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 11) 2 71804943 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 71804943 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 71804943 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 11) 1 53063962 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 10) 2 71804943 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 71804943 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 71804943 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 10) 1 53609298 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 9) 2 71804943 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 71804943 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 71804943 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 9) 1 53803704 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 8) 2 71804943 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 71804943 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 71804943 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 8) 1 54876955 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 7) 2 71804943 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 71804943 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 71804943 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 7) 1 55112891 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 6) 2 71804943 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 71804943 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 71804943 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 6) 1 55607268 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 5) 2 71804943 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 71804943 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 71804943 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 5) 1 55866021 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 4) 2 71804943 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 71804943 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 71804943 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 4) 1 57590522 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 3) 2 71804943 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 71804943 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 71804943 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 2) 3 83974139 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 3 83974139 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 3 83974139 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 13) 2 72564378 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 13) 1 53032425 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 12) 2 72564378 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 72564378 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 72564378 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 12) 1 53331944 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 11) 2 72564378 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 72564378 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 72564378 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 11) 1 53823397 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 10) 2 72564378 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 72564378 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 72564378 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 10) 1 54368733 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 9) 2 72564378 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 72564378 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 72564378 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 9) 1 54563139 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 8) 2 72564378 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 72564378 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 72564378 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 8) 1 55636390 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 7) 2 72564378 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 72564378 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 72564378 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 7) 1 55872326 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 6) 2 72564378 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 72564378 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 72564378 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 6) 1 56366703 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 5) 2 72564378 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 72564378 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 72564378 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 5) 1 56625456 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 4) 2 72564378 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 72564378 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 72564378 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 4) 1 58349957 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 3) 2 72564378 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 72564378 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 72564378 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 3) 1 60395182 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 2) 2 72564378 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 72564378 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 72564378 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 1) 3 83974139 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 3 83974139 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 3 83974139 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 13) 2 72959464 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 13) 1 53427511 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 12) 2 72959464 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 72959464 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 12) 1 53727030 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 11) 2 72959464 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 72959464 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 11) 1 54218483 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 10) 2 72959464 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 72959464 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 10) 1 54763819 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 9) 2 72959464 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 72959464 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 9) 1 54958225 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 8) 2 72959464 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 72959464 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 8) 1 56031476 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 7) 2 72959464 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 72959464 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 7) 1 56267412 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 6) 2 72959464 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 72959464 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 6) 1 56761789 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 5) 2 72959464 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 72959464 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 5) 1 57020542 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 4) 2 72959464 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 72959464 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 4) 1 58745043 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 3) 2 72959464 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 72959464 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 3) 1 60790268 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 2) 2 72959464 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 72959464 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 2) 1 61549703 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 1) 2 72959464 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 2 72959464 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 2 72959464 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 83974139 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 1) 3 83974139 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 1) 3 83974139 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244996695 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244996695 102024788 3 4 34593632 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11014675,11409761,12169196] : List ℕ).toFinset downCost.toFinset 3 12169196 34593632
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H4 := SparseExchangePoints.answer
