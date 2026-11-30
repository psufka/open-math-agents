import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 247535153+99486330 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 35772147 then (if q < 31005130 then (if q < 29073142 then (if q < 28248758 then (if q < 27844803 then (if q < 27646033 then (if q < 27569767 then (if q < 27566826 then (q == 27511273) else (q == 27566826)) else (if q < 27627192 then (q == 27569767) else (if q < 27628091 then (q == 27627192) else (q == 27628091)))) else (if q < 27795287 then (if q < 27678469 then (q == 27646033) else (if q < 27767514 then (q == 27678469) else (q == 27767514))) else (if q < 27816634 then (q == 27795287) else (if q < 27832257 then (q == 27816634) else (q == 27832257))))) else (if q < 28078660 then (if q < 27902908 then (if q < 27884332 then (q == 27844803) else (q == 27884332)) else (if q < 28038463 then (q == 27902908) else (if q < 28060176 then (q == 28038463) else (q == 28060176)))) else (if q < 28147165 then (if q < 28078877 then (q == 28078660) else (if q < 28081562 then (q == 28078877) else (q == 28081562))) else (if q < 28150106 then (q == 28147165) else (if q < 28177944 then (q == 28150106) else (q == 28177944)))))) else (if q < 28579214 then (if q < 28395869 then (if q < 28325607 then (if q < 28320905 then (q == 28248758) else (q == 28320905)) else (if q < 28345140 then (q == 28325607) else (if q < 28374727 then (q == 28345140) else (q == 28374727)))) else (if q < 28471090 then (if q < 28403406 then (q == 28395869) else (if q < 28412018 then (q == 28403406) else (q == 28412018))) else (if q < 28514406 then (q == 28471090) else (if q < 28515049 then (q == 28514406) else (q == 28515049))))) else (if q < 28844645 then (if q < 28650443 then (if q < 28579792 then (q == 28579214) else (if q < 28631867 then (q == 28579792) else (q == 28631867))) else (if q < 28809678 then (q == 28650443) else (if q < 28829097 then (q == 28809678) else (q == 28829097)))) else (if q < 28961499 then (if q < 28925479 then (q == 28844645) else (if q < 28953962 then (q == 28925479) else (q == 28953962))) else (if q < 29014743 then (q == 28961499) else (if q < 29050851 then (q == 29014743) else (q == 29050851))))))) else (if q < 30027131 then (if q < 29557213 then (if q < 29264551 then (if q < 29159553 then (if q < 29093950 then (q == 29073142) else (q == 29093950)) else (if q < 29261146 then (q == 29159553) else (if q < 29261941 then (q == 29261146) else (q == 29261941)))) else (if q < 29486380 then (if q < 29415794 then (q == 29264551) else (if q < 29483478 then (q == 29415794) else (q == 29483478))) else (if q < 29508093 then (q == 29486380) else (if q < 29526794 then (q == 29508093) else (q == 29526794))))) else (if q < 29762278 then (if q < 29595082 then (if q < 29592180 then (q == 29557213) else (if q < 29594183 then (q == 29592180) else (q == 29594183))) else (if q < 29613024 then (q == 29595082) else (if q < 29653576 then (q == 29613024) else (q == 29653576)))) else (if q < 29851323 then (if q < 29822644 then (q == 29762278) else (if q < 29841485 then (q == 29822644) else (q == 29841485))) else (if q < 29928612 then (q == 29851323) else (if q < 29973887 then (q == 29928612) else (q == 29973887)))))) else (if q < 30498768 then (if q < 30162686 then (if q < 30045868 then (if q < 30045651 then (q == 30027131) else (q == 30045651)) else (if q < 30136448 then (q == 30045868) else (if q < 30143985 then (q == 30136448) else (q == 30143985)))) else (if q < 30274329 then (if q < 30233915 then (q == 30162686) else (if q < 30255628 then (q == 30233915) else (q == 30255628))) else (if q < 30341718 then (q == 30274329) else (if q < 30409416 then (q == 30341718) else (q == 30409416))))) else (if q < 30727800 then (if q < 30606571 then (if q < 30598858 then (q == 30498768) else (if q < 30603961 then (q == 30598858) else (q == 30603961))) else (if q < 30607470 then (q == 30606571) else (if q < 30665964 then (q == 30607470) else (q == 30665964)))) else (if q < 30861101 then (if q < 30774666 then (q == 30727800) else (if q < 30776669 then (q == 30774666) else (q == 30776669))) else (if q < 30863711 then (q == 30861101) else (if q < 30941000 then (q == 30863711) else (q == 30941000)))))))) else (if q < 33372529 then (if q < 32169339 then (if q < 31524204 then (if q < 31228137 then (if q < 31060941 then (if q < 31017842 then (q == 31005130) else (q == 31017842)) else (if q < 31156373 then (q == 31060941) else (if q < 31156951 then (q == 31156373) else (q == 31156951)))) else (if q < 31421804 then (if q < 31246303 then (q == 31228137) else (if q < 31354106 then (q == 31246303) else (q == 31354106))) else (if q < 31450469 then (q == 31421804) else (if q < 31493785 then (q == 31450469) else (q == 31493785))))) else (if q < 31789635 then (if q < 31611246 then (if q < 31591902 then (q == 31524204) else (if q < 31610603 then (q == 31591902) else (q == 31610603))) else (if q < 31786447 then (q == 31611246) else (if q < 31789057 then (q == 31786447) else (q == 31789057)))) else (if q < 32051878 then (if q < 31808476 then (q == 31789635) else (if q < 31940878 then (q == 31808476) else (q == 31940878))) else (if q < 32129677 then (q == 32051878) else (if q < 32132618 then (q == 32129677) else (q == 32132618)))))) else (if q < 32690380 then (if q < 32465759 then (if q < 32339437 then (if q < 32241320 then (q == 32169339) else (q == 32241320)) else (if q < 32357239 then (q == 32339437) else (if q < 32358138 then (q == 32357239) else (q == 32358138)))) else (if q < 32623027 then (if q < 32536592 then (q == 32465759) else (if q < 32604290 then (q == 32536592) else (q == 32604290))) else (if q < 32632955 then (q == 32623027) else (if q < 32687770 then (q == 32632955) else (q == 32687770))))) else (if q < 33055654 then (if q < 32811609 then (if q < 32799413 then (q == 32690380) else (if q < 32802023 then (q == 32799413) else (q == 32802023))) else (if q < 32907991 then (q == 32811609) else (if q < 32972121 then (q == 32907991) else (q == 32972121)))) else (if q < 33213294 then (if q < 33123364 then (q == 33055654) else (if q < 33142065 then (q == 33123364) else (q == 33142065))) else (if q < 33234364 then (q == 33213294) else (if q < 33351825 then (q == 33234364) else (q == 33351825))))))) else (if q < 34589982 then (if q < 33981899 then (if q < 33577594 then (if q < 33437915 then (if q < 33388795 then (q == 33372529) else (q == 33388795)) else (if q < 33466084 then (q == 33437915) else (if q < 33539725 then (q == 33466084) else (q == 33539725)))) else (if q < 33823997 then (if q < 33700158 then (q == 33577594) else (if q < 33805156 then (q == 33700158) else (q == 33805156))) else (if q < 33870256 then (q == 33823997) else (if q < 33872866 then (q == 33870256) else (q == 33872866))))) else (if q < 34216427 then (if q < 34120064 then (if q < 33984509 then (q == 33981899) else (if q < 34070944 then (q == 33984509) else (q == 34070944))) else (if q < 34135687 then (q == 34120064) else (if q < 34136330 then (q == 34135687) else (q == 34136330)))) else (if q < 34325129 then (if q < 34238140 then (q == 34216427) else (if q < 34324230 then (q == 34238140) else (q == 34324230))) else (if q < 34552691 then (q == 34325129) else (if q < 34571281 then (q == 34552691) else (q == 34571281)))))) else (if q < 35148075 then (if q < 34818479 then (if q < 34648570 then (if q < 34620401 then (q == 34589982) else (q == 34620401)) else (if q < 34699299 then (q == 34648570) else (if q < 34706836 then (q == 34699299) else (q == 34706836)))) else (if q < 34885832 then (if q < 34882644 then (q == 34818479) else (if q < 34883222 then (q == 34882644) else (q == 34883222))) else (if q < 34987642 then (q == 34885832) else (if q < 35139463 then (q == 34987642) else (q == 35139463))))) else (if q < 35339520 then (if q < 35318816 then (if q < 35228815 then (q == 35148075) else (if q < 35318173 then (q == 35228815) else (q == 35318173))) else (if q < 35336618 then (q == 35318816) else (if q < 35337517 then (q == 35336618) else (q == 35337517)))) else (if q < 35667149 then (if q < 35506716 then (q == 35339520) else (if q < 35567981 then (q == 35506716) else (q == 35567981))) else (if q < 35719224 then (q == 35667149) else (if q < 35735177 then (q == 35719224) else (q == 35735177))))))))) else (if q < 43258063 then (if q < 38714556 then (if q < 37167141 then (if q < 36349298 then (if q < 36087055 then (if q < 35895610 then (if q < 35790988 then (q == 35772147) else (q == 35790988)) else (if q < 36065708 then (q == 35895610) else (if q < 36068318 then (q == 36065708) else (q == 36068318)))) else (if q < 36321949 then (if q < 36151851 then (q == 36087055) else (if q < 36154753 then (q == 36151851) else (q == 36154753))) else (if q < 36330561 then (q == 36321949) else (if q < 36349081 then (q == 36330561) else (q == 36349081))))) else (if q < 36849635 then (if q < 36519682 then (if q < 36351908 then (q == 36349298) else (if q < 36519104 then (q == 36351908) else (q == 36519104))) else (if q < 36781925 then (q == 36519682) else (if q < 36784535 then (q == 36781925) else (q == 36784535)))) else (if q < 37078096 then (if q < 36902288 then (q == 36849635) else (if q < 36954633 then (q == 36902288) else (q == 36954633))) else (if q < 37099443 then (q == 37078096) else (if q < 37115066 then (q == 37099443) else (q == 37115066)))))) else (if q < 37862601 then (if q < 37532070 then (if q < 37334337 then (if q < 37195806 then (q == 37167141) else (q == 37195806)) else (if q < 37420427 then (q == 37334337) else (if q < 37531567 then (q == 37420427) else (q == 37531567)))) else (if q < 37702168 then (if q < 37534972 then (q == 37532070) else (if q < 37686215 then (q == 37534972) else (q == 37686215))) else (if q < 37753899 then (q == 37702168) else (if q < 37797215 then (q == 37753899) else (q == 37797215))))) else (if q < 38297552 then (if q < 37967021 then (if q < 37914676 then (q == 37862601) else (if q < 37964411 then (q == 37914676) else (q == 37964411))) else (if q < 38102576 then (q == 37967021) else (if q < 38118842 then (q == 38102576) else (q == 38118842)))) else (if q < 38544750 then (if q < 38433107 then (q == 38297552) else (if q < 38435717 then (q == 38433107) else (q == 38435717))) else (if q < 38547360 then (q == 38544750) else (if q < 38602913 then (q == 38547360) else (q == 38602913))))))) else (if q < 40798365 then (if q < 39550493 then (if q < 39045087 then (if q < 38865734 then (if q < 38800991 then (q == 38714556) else (q == 38800991)) else (if q < 38868344 then (q == 38865734) else (if q < 38936385 then (q == 38868344) else (q == 38936385)))) else (if q < 39211421 then (if q < 39134132 then (q == 39045087) else (if q < 39183252 then (q == 39134132) else (q == 39183252))) else (if q < 39301328 then (q == 39211421) else (if q < 39445495 then (q == 39301328) else (q == 39445495))))) else (if q < 40050830 then (if q < 39881024 then (if q < 39615879 then (q == 39550493) else (if q < 39878122 then (q == 39615879) else (q == 39878122))) else (if q < 39881667 then (q == 39881024) else (if q < 40048220 then (q == 39881667) else (q == 40048220)))) else (if q < 40627660 then (if q < 40069567 then (q == 40050830) else (if q < 40298028 then (q == 40069567) else (q == 40298028))) else (if q < 40628559 then (q == 40627660) else (if q < 40631169 then (q == 40628559) else (q == 40631169)))))) else (if q < 41897188 then (if q < 41412486 then (if q < 40893412 then (if q < 40884800 then (q == 40798365) else (q == 40884800)) else (if q < 41060608 then (q == 40893412) else (if q < 41081955 then (q == 41060608) else (q == 41081955)))) else (if q < 41640947 then (if q < 41517484 then (q == 41412486) else (if q < 41640048 then (q == 41517484) else (q == 41640048))) else (if q < 41810146 then (q == 41640947) else (if q < 41845113 then (q == 41810146) else (q == 41845113))))) else (if q < 42822534 then (if q < 42265019 then (if q < 42075577 then (q == 41897188) else (if q < 42094418 then (q == 42075577) else (q == 42094418))) else (if q < 42527262 then (q == 42265019) else (if q < 42529872 then (q == 42527262) else (q == 42529872)))) else (if q < 43027599 then (if q < 42823112 then (q == 42822534) else (if q < 42860403 then (q == 42823112) else (q == 42860403))) else (if q < 43087965 then (q == 43027599) else (if q < 43165764 then (q == 43087965) else (q == 43165764)))))))) else (if q < 49000498 then (if q < 45919309 then (if q < 44611071 then (if q < 43723857 then (if q < 43499236 then (if q < 43277407 then (q == 43258063) else (q == 43277407)) else (if q < 43607039 then (q == 43499236) else (if q < 43607938 then (q == 43607039) else (q == 43607938)))) else (if q < 44005598 then (if q < 43835500 then (q == 43723857) else (if q < 43864179 then (q == 43835500) else (q == 43864179))) else (if q < 44270451 then (q == 44005598) else (if q < 44422272 then (q == 44270451) else (q == 44422272))))) else (if q < 45171774 then (if q < 44906343 then (if q < 44613681 then (q == 44611071) else (if q < 44789525 then (q == 44613681) else (q == 44789525))) else (if q < 45017986 then (q == 44906343) else (if q < 45054956 then (q == 45017986) else (q == 45054956)))) else (if q < 45623459 then (if q < 45361216 then (q == 45171774) else (if q < 45604758 then (q == 45361216) else (q == 45604758))) else (if q < 45690848 then (q == 45623459) else (if q < 45802491 then (q == 45690848) else (q == 45802491)))))) else (if q < 47590450 then (if q < 46805624 then (if q < 46354260 then (if q < 46237442 then (q == 45919309) else (q == 46237442)) else (if q < 46372997 then (q == 46354260) else (if q < 46703236 then (q == 46372997) else (q == 46703236)))) else (if q < 47101795 then (if q < 46873334 then (q == 46805624) else (if q < 46984977 then (q == 46873334) else (q == 46984977))) else (if q < 47138765 then (q == 47101795) else (if q < 47385385 then (q == 47138765) else (q == 47385385))))) else (if q < 48148543 then (if q < 47885722 then (if q < 47818012 then (q == 47590450) else (if q < 47820914 then (q == 47818012) else (q == 47820914))) else (if q < 47886300 then (q == 47885722) else (if q < 47988110 then (q == 47886300) else (q == 47988110)))) else (if q < 48568449 then (if q < 48151153 then (q == 48148543) else (if q < 48321251 then (q == 48151153) else (q == 48321251))) else (if q < 48833302 then (q == 48568449) else (if q < 48898688 then (q == 48833302) else (q == 48898688))))))) else (if q < 53051298 then (if q < 50800293 then (if q < 49469194 then (if q < 49331029 then (if q < 49068786 then (q == 49000498) else (q == 49068786)) else (if q < 49333639 then (q == 49331029) else (if q < 49352376 then (q == 49333639) else (q == 49352376)))) else (if q < 49901821 then (if q < 49580837 then (q == 49469194) else (if q < 49785003 then (q == 49580837) else (q == 49785003))) else (if q < 50081174 then (q == 49901821) else (if q < 50167609 then (q == 50081174) else (q == 50167609))))) else (if q < 51664646 then (if q < 51084307 then (if q < 50917111 then (q == 50800293) else (if q < 50967489 then (q == 50917111) else (q == 50967489))) else (if q < 51436185 then (q == 51084307) else (if q < 51547828 then (q == 51436185) else (q == 51547828)))) else (if q < 52550961 then (if q < 51868812 then (q == 51664646) else (if q < 52448573 then (q == 51868812) else (q == 52448573))) else (if q < 52881200 then (q == 52550961) else (if q < 52884102 then (q == 52881200) else (q == 52884102)))))) else (if q < 57614149 then (if q < 54063686 then (if q < 53631637 then (if q < 53563349 then (q == 53051298) else (q == 53563349)) else (if q < 53893880 then (q == 53631637) else (if q < 53896490 then (q == 53893880) else (q == 53896490)))) else (if q < 55647158 then (if q < 54644025 then (q == 54063686) else (if q < 55530340 then (q == 54644025) else (q == 55530340))) else (if q < 56088433 then (q == 55647158) else (if q < 57270919 then (q == 56088433) else (q == 57270919))))) else (if q < 61151621 then (if q < 59184630 then (if q < 58172242 then (q == 57614149) else (if q < 58626537 then (q == 58172242) else (q == 58626537))) else (if q < 59354728 then (q == 59184630) else (if q < 60367116 then (q == 59354728) else (q == 60367116)))) else (if q < 63917579 then (if q < 61833770 then (q == 61151621) else (if q < 62334107 then (q == 61833770) else (q == 62334107))) else (if q < 64929967 then (q == 63917579) else (if q < 66896958 then (q == 64929967) else (q == 66896958))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 247535153 27488478 hit5) (upCost.drop 0) 5 71997852 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 26) 3 66896958 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 26) 2 44969871 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 25) 3 66896958 0 = false := by
  change scan (hit5) (21927087 :: downCost.drop 26) 3 66896958 0 = false
  exact scan_reassemble (hit5) 21927087 (downCost.drop 26) 3 66896958 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 25) 2 45011865 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 24) 3 66896958 0 = false := by
  change scan (hit5) (21885093 :: downCost.drop 25) 3 66896958 0 = false
  exact scan_reassemble (hit5) 21885093 (downCost.drop 25) 3 66896958 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 24) 2 45103070 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 23) 3 66896958 0 = false := by
  change scan (hit5) (21793888 :: downCost.drop 24) 3 66896958 0 = false
  exact scan_reassemble (hit5) 21793888 (downCost.drop 24) 3 66896958 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 23) 2 45507642 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 22) 3 66896958 0 = false := by
  change scan (hit5) (21389316 :: downCost.drop 23) 3 66896958 0 = false
  exact scan_reassemble (hit5) 21389316 (downCost.drop 23) 3 66896958 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 22) 2 45650789 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 21) 3 66896958 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 22) 3 66896958 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 22) 3 66896958 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 21) 2 45891520 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 20) 3 66896958 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 21) 3 66896958 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 21) 3 66896958 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 20) 2 45979127 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 19) 3 66896958 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 20) 3 66896958 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 20) 3 66896958 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 19) 2 46477391 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 18) 3 66896958 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 19) 3 66896958 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 19) 3 66896958 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 18) 2 46589896 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 17) 3 66896958 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 18) 3 66896958 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 18) 3 66896958 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 17) 2 46955261 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 16) 3 66896958 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 17) 3 66896958 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 17) 3 66896958 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 16) 2 47365005 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 15) 3 66896958 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 3 66896958 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 3 66896958 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 16) 2 47664524 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 16) 1 28132571 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 15) 2 47664524 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 47664524 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 47664524 19232434
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 14) 3 66896958 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 3 66896958 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 3 66896958 0
    (by decide) (by decide) down5Chunk22 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 16) 2 48155977 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 16) 1 28624024 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 15) 2 48155977 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 48155977 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 48155977 18740981
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 15) 1 28923543 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 14) 2 48155977 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 48155977 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 48155977 18740981
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 13) 3 66896958 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 3 66896958 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 3 66896958 0
    (by decide) (by decide) down5Chunk26 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 16) 2 48701313 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 16) 1 29169360 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 15) 2 48701313 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 48701313 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 48701313 18195645
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 15) 1 29468879 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 14) 2 48701313 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 48701313 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 48701313 18195645
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 14) 1 29960332 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 13) 2 48701313 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 48701313 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 48701313 18195645
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 3 66896958 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 3 66896958 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 3 66896958 0
    (by decide) (by decide) down5Chunk32 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 16) 2 48895719 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 16) 1 29363766 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 15) 2 48895719 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 48895719 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 48895719 18001239
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 15) 1 29663285 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 14) 2 48895719 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 48895719 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 48895719 18001239
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 14) 1 30154738 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 13) 2 48895719 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 48895719 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 48895719 18001239
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 13) 1 30700074 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 12) 2 48895719 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 48895719 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 48895719 18001239
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 11) 3 66896958 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 3 66896958 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 3 66896958 0
    (by decide) (by decide) down5Chunk40 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 16) 2 49968970 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 16) 1 30437017 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 15) 2 49968970 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 49968970 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 49968970 16927988
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 15) 1 30736536 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 14) 2 49968970 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 49968970 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 49968970 16927988
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 14) 1 31227989 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 13) 2 49968970 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 49968970 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 49968970 16927988
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 13) 1 31773325 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 12) 2 49968970 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 49968970 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 49968970 16927988
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 12) 1 31967731 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 11) 2 49968970 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 49968970 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 49968970 16927988
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 10) 3 66896958 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 3 66896958 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 3 66896958 0
    (by decide) (by decide) down5Chunk50 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 16) 2 50204906 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 16) 1 30672953 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 15) 2 50204906 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 50204906 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 50204906 16692052
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 15) 1 30972472 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 14) 2 50204906 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 50204906 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 50204906 16692052
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 14) 1 31463925 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 13) 2 50204906 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 50204906 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 50204906 16692052
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 13) 1 32009261 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 12) 2 50204906 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 50204906 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 50204906 16692052
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 12) 1 32203667 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 11) 2 50204906 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 50204906 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 50204906 16692052
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 11) 1 33276918 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 10) 2 50204906 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 50204906 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 50204906 16692052
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 9) 3 66896958 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 3 66896958 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 3 66896958 0
    (by decide) (by decide) down5Chunk62 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 16) 2 50699283 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 16) 1 31167330 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 15) 2 50699283 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 50699283 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 50699283 16197675
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 15) 1 31466849 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 14) 2 50699283 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 50699283 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 50699283 16197675
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 14) 1 31958302 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 13) 2 50699283 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 50699283 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 50699283 16197675
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 13) 1 32503638 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 12) 2 50699283 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 50699283 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 50699283 16197675
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 12) 1 32698044 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 11) 2 50699283 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 50699283 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 50699283 16197675
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 11) 1 33771295 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 10) 2 50699283 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 50699283 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 50699283 16197675
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 10) 1 34007231 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 9) 2 50699283 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 50699283 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 50699283 16197675
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 8) 3 66896958 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 3 66896958 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 3 66896958 0
    (by decide) (by decide) down5Chunk76 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 16) 2 50958036 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 16) 1 31426083 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 15) 2 50958036 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 50958036 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 50958036 15938922
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 15) 1 31725602 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 14) 2 50958036 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 50958036 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 50958036 15938922
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 14) 1 32217055 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 13) 2 50958036 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 50958036 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 50958036 15938922
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 13) 1 32762391 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 12) 2 50958036 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 50958036 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 50958036 15938922
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 12) 1 32956797 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 11) 2 50958036 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 50958036 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 50958036 15938922
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 11) 1 34030048 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 10) 2 50958036 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 50958036 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 50958036 15938922
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 10) 1 34265984 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 9) 2 50958036 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 50958036 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 50958036 15938922
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 9) 1 34760361 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 8) 2 50958036 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 50958036 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 50958036 15938922
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 7) 3 66896958 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 3 66896958 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 3 66896958 0
    (by decide) (by decide) down5Chunk92 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 16) 2 52682537 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 16) 1 33150584 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 15) 2 52682537 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 52682537 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 52682537 14214421
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 15) 1 33450103 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 14) 2 52682537 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 52682537 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 52682537 14214421
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 14) 1 33941556 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 13) 2 52682537 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 52682537 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 52682537 14214421
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 13) 1 34486892 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 12) 2 52682537 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 52682537 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 52682537 14214421
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 12) 1 34681298 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 11) 2 52682537 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 52682537 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 52682537 14214421
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 11) 1 35754549 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 10) 2 52682537 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 52682537 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 52682537 14214421
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 10) 1 35990485 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 9) 2 52682537 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 52682537 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 52682537 14214421
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 9) 1 36484862 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 8) 2 52682537 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 52682537 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 52682537 14214421
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 8) 1 36743615 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 7) 2 52682537 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 52682537 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 52682537 14214421
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 6) 3 66896958 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 3 66896958 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 3 66896958 0
    (by decide) (by decide) down5Chunk110 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 16) 2 54727762 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 16) 1 35195809 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 15) 2 54727762 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 54727762 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 54727762 12169196
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 15) 1 35495328 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 14) 2 54727762 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 54727762 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 54727762 12169196
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 14) 1 35986781 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 13) 2 54727762 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 54727762 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 54727762 12169196
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 13) 1 36532117 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 12) 2 54727762 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 54727762 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 54727762 12169196
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 12) 1 36726523 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 11) 2 54727762 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 54727762 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 54727762 12169196
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 11) 1 37799774 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 10) 2 54727762 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 54727762 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 54727762 12169196
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 10) 1 38035710 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 9) 2 54727762 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 54727762 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 54727762 12169196
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 9) 1 38530087 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 8) 2 54727762 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 54727762 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 54727762 12169196
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 8) 1 38788840 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 7) 2 54727762 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 54727762 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 54727762 12169196
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 7) 1 40513341 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 6) 2 54727762 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 54727762 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 54727762 12169196
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 5) 3 66896958 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 3 66896958 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 3 66896958 0
    (by decide) (by decide) down5Chunk130 down5Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 16) 2 55487197 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 16) 1 35955244 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 15) 2 55487197 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 55487197 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 55487197 11409761
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 15) 1 36254763 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 14) 2 55487197 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 55487197 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 55487197 11409761
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 14) 1 36746216 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 13) 2 55487197 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 55487197 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 55487197 11409761
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 13) 1 37291552 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 12) 2 55487197 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 55487197 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 55487197 11409761
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 12) 1 37485958 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 11) 2 55487197 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 55487197 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 55487197 11409761
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 11) 1 38559209 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 10) 2 55487197 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 55487197 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 55487197 11409761
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 10) 1 38795145 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 9) 2 55487197 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 55487197 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 55487197 11409761
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 9) 1 39289522 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 8) 2 55487197 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 55487197 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 55487197 11409761
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 8) 1 39548275 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 7) 2 55487197 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 55487197 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 55487197 11409761
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 7) 1 41272776 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 6) 2 55487197 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 55487197 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 55487197 11409761
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 6) 1 43318001 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 5) 2 55487197 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 55487197 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 55487197 11409761
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 4) 3 66896958 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 3 66896958 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 3 66896958 0
    (by decide) (by decide) down5Chunk152 down5Chunk175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 16) 2 55882283 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 16) 1 36350330 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 15) 2 55882283 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 55882283 11014675
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 15) 1 36649849 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 14) 2 55882283 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 55882283 11014675
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 14) 1 37141302 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 13) 2 55882283 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 55882283 11014675
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 13) 1 37686638 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 12) 2 55882283 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 55882283 11014675
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 12) 1 37881044 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 11) 2 55882283 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 55882283 11014675
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 11) 1 38954295 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 10) 2 55882283 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 55882283 11014675
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 10) 1 39190231 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 9) 2 55882283 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 55882283 11014675
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 9) 1 39684608 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 8) 2 55882283 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 55882283 11014675
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 8) 1 39943361 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 7) 2 55882283 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 55882283 11014675
    (by decide) (by decide) down5Chunk193 down5Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 7) 1 41667862 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 6) 2 55882283 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 55882283 11014675
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 6) 1 43713087 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 5) 2 55882283 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 55882283 11014675
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 5) 1 44472522 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 4) 2 55882283 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 55882283 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 55882283 11014675
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 3) 3 66896958 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 3 66896958 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 3 66896958 0
    (by decide) (by decide) down5Chunk176 down5Chunk201

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 16) 2 56704104 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 16) 1 37172151 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 15) 2 56704104 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 56704104 10192854
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 15) 1 37471670 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 14) 2 56704104 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 56704104 10192854
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 14) 1 37963123 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 13) 2 56704104 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 56704104 10192854
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 13) 1 38508459 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 12) 2 56704104 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 56704104 10192854
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 12) 1 38702865 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 11) 2 56704104 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 56704104 10192854
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 11) 1 39776116 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 10) 2 56704104 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 56704104 10192854
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 10) 1 40012052 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 9) 2 56704104 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 56704104 10192854
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 9) 1 40506429 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 8) 2 56704104 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 56704104 10192854
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 8) 1 40765182 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 7) 2 56704104 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 56704104 10192854
    (by decide) (by decide) down5Chunk219 down5Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 7) 1 42489683 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 6) 2 56704104 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 56704104 10192854
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 6) 1 44534908 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 5) 2 56704104 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 56704104 10192854
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 5) 1 45294343 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 4) 2 56704104 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 56704104 10192854
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 4) 1 45689429 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 3) 2 56704104 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 56704104 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 56704104 10192854
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 2) 3 66896958 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 3 66896958 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 3 66896958 0
    (by decide) (by decide) down5Chunk202 down5Chunk229

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 16) 2 58018742 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 16) 1 38486789 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 15) 2 58018742 8878216 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 58018742 8878216
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 15) 1 38786308 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 14) 2 58018742 8878216 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 58018742 8878216
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 14) 1 39277761 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 13) 2 58018742 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 58018742 8878216
    (by decide) (by decide) down5Chunk235 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 13) 1 39823097 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 12) 2 58018742 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 58018742 8878216
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 12) 1 40017503 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 11) 2 58018742 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 58018742 8878216
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 11) 1 41090754 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 10) 2 58018742 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 58018742 8878216
    (by decide) (by decide) down5Chunk241 down5Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 10) 1 41326690 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 9) 2 58018742 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 58018742 8878216
    (by decide) (by decide) down5Chunk243 down5Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 9) 1 41821067 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 8) 2 58018742 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 58018742 8878216
    (by decide) (by decide) down5Chunk245 down5Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk248 : scan (hit5) (downCost.drop 8) 1 42079820 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk249 : scan (hit5) (downCost.drop 7) 2 58018742 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 58018742 8878216
    (by decide) (by decide) down5Chunk247 down5Chunk248

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk250 : scan (hit5) (downCost.drop 7) 1 43804321 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk251 : scan (hit5) (downCost.drop 6) 2 58018742 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 58018742 8878216
    (by decide) (by decide) down5Chunk249 down5Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk252 : scan (hit5) (downCost.drop 6) 1 45849546 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk253 : scan (hit5) (downCost.drop 5) 2 58018742 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 58018742 8878216
    (by decide) (by decide) down5Chunk251 down5Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk254 : scan (hit5) (downCost.drop 5) 1 46608981 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk255 : scan (hit5) (downCost.drop 4) 2 58018742 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 58018742 8878216
    (by decide) (by decide) down5Chunk253 down5Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk256 : scan (hit5) (downCost.drop 4) 1 47004067 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk257 : scan (hit5) (downCost.drop 3) 2 58018742 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 58018742 8878216
    (by decide) (by decide) down5Chunk255 down5Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk258 : scan (hit5) (downCost.drop 3) 1 47825888 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk259 : scan (hit5) (downCost.drop 2) 2 58018742 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 2 58018742 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 2 58018742 8878216
    (by decide) (by decide) down5Chunk257 down5Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk260 : scan (hit5) (downCost.drop 1) 3 66896958 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 2) 3 66896958 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 2) 3 66896958 0
    (by decide) (by decide) down5Chunk230 down5Chunk259

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk261 : scan (hit5) (downCost.drop 16) 2 58479550 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk262 : scan (hit5) (downCost.drop 16) 1 38947597 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk263 : scan (hit5) (downCost.drop 15) 2 58479550 8417408 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 58479550 8417408
    (by decide) (by decide) down5Chunk261 down5Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk264 : scan (hit5) (downCost.drop 15) 1 39247116 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk265 : scan (hit5) (downCost.drop 14) 2 58479550 8417408 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 58479550 8417408
    (by decide) (by decide) down5Chunk263 down5Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk266 : scan (hit5) (downCost.drop 14) 1 39738569 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk267 : scan (hit5) (downCost.drop 13) 2 58479550 8417408 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 58479550 8417408
    (by decide) (by decide) down5Chunk265 down5Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk268 : scan (hit5) (downCost.drop 13) 1 40283905 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk269 : scan (hit5) (downCost.drop 12) 2 58479550 8417408 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 58479550 8417408
    (by decide) (by decide) down5Chunk267 down5Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk270 : scan (hit5) (downCost.drop 12) 1 40478311 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk271 : scan (hit5) (downCost.drop 11) 2 58479550 8417408 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 58479550 8417408
    (by decide) (by decide) down5Chunk269 down5Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk272 : scan (hit5) (downCost.drop 11) 1 41551562 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk273 : scan (hit5) (downCost.drop 10) 2 58479550 8417408 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 58479550 8417408
    (by decide) (by decide) down5Chunk271 down5Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk274 : scan (hit5) (downCost.drop 10) 1 41787498 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk275 : scan (hit5) (downCost.drop 9) 2 58479550 8417408 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 58479550 8417408
    (by decide) (by decide) down5Chunk273 down5Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk276 : scan (hit5) (downCost.drop 9) 1 42281875 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk277 : scan (hit5) (downCost.drop 8) 2 58479550 8417408 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 58479550 8417408
    (by decide) (by decide) down5Chunk275 down5Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk278 : scan (hit5) (downCost.drop 8) 1 42540628 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk279 : scan (hit5) (downCost.drop 7) 2 58479550 8417408 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 58479550 8417408
    (by decide) (by decide) down5Chunk277 down5Chunk278

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk280 : scan (hit5) (downCost.drop 7) 1 44265129 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk281 : scan (hit5) (downCost.drop 6) 2 58479550 8417408 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 58479550 8417408
    (by decide) (by decide) down5Chunk279 down5Chunk280

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk282 : scan (hit5) (downCost.drop 6) 1 46310354 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk283 : scan (hit5) (downCost.drop 5) 2 58479550 8417408 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 58479550 8417408
    (by decide) (by decide) down5Chunk281 down5Chunk282

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk284 : scan (hit5) (downCost.drop 5) 1 47069789 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk285 : scan (hit5) (downCost.drop 4) 2 58479550 8417408 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 58479550 8417408
    (by decide) (by decide) down5Chunk283 down5Chunk284

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk286 : scan (hit5) (downCost.drop 4) 1 47464875 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk287 : scan (hit5) (downCost.drop 3) 2 58479550 8417408 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 58479550 8417408
    (by decide) (by decide) down5Chunk285 down5Chunk286

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk288 : scan (hit5) (downCost.drop 3) 1 48286696 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk289 : scan (hit5) (downCost.drop 2) 2 58479550 8417408 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 2 58479550 8417408
    (by decide) (by decide) down5Chunk287 down5Chunk288

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk290 : scan (hit5) (downCost.drop 2) 1 49601334 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk291 : scan (hit5) (downCost.drop 1) 2 58479550 8417408 = false := by
  change scan (hit5) (8878216 :: downCost.drop 2) 2 58479550 8417408 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 2) 2 58479550 8417408
    (by decide) (by decide) down5Chunk289 down5Chunk290

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 66896958 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 1) 3 66896958 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 1) 3 66896958 0
    (by decide) (by decide) down5Chunk260 down5Chunk291

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247535153 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247535153 99486330 3 5 27488478 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8417408,8878216,10192854] : List ℕ).toFinset downCost.toFinset 3 10192854 27488478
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := SparseExchangePoints.answer
