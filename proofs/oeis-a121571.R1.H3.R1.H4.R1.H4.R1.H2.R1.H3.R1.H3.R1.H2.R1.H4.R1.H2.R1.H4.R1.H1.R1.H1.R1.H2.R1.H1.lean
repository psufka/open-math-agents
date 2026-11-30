import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 245896218+101125265 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 24944449 then (if q < 18922760 then (if q < 16403371 then (if q < 15322490 then (if q < 14760895 then (if q < 14574031 then (if q < 14496232 then (if q < 14368465 then (if q < 14356106 then (q == 14353204) else (if q < 14363512 then (q == 14356106) else (q == 14363512))) else (if q < 14436175 then (if q < 14371367 then (q == 14368465) else (q == 14371367)) else (if q < 14467749 then (q == 14436175) else (q == 14467749)))) else (if q < 14504668 then (if q < 14501766 then (if q < 14499067 then (q == 14496232) else (q == 14499067)) else (if q < 14503769 then (q == 14501766) else (q == 14503769))) else (if q < 14523302 then (if q < 14522610 then (q == 14504668) else (q == 14522610)) else (if q < 14538563 then (q == 14523302) else (q == 14538563))))) else (if q < 14674474 then (if q < 14610710 then (if q < 14593121 then (if q < 14584567 then (q == 14574031) else (q == 14584567)) else (if q < 14608265 then (q == 14593121) else (q == 14608265))) else (if q < 14658507 then (if q < 14634945 then (q == 14610710) else (q == 14634945)) else (if q < 14671864 then (q == 14658507) else (q == 14671864)))) else (if q < 14701606 then (if q < 14693211 then (if q < 14685674 then (q == 14674474) else (q == 14685674)) else (if q < 14698996 then (q == 14693211) else (q == 14698996))) else (if q < 14751763 then (if q < 14701823 then (q == 14701606) else (q == 14701823)) else (if q < 14760317 then (q == 14751763) else (q == 14760317)))))) else (if q < 15035353 then (if q < 14931694 then (if q < 14803416 then (if q < 14798186 then (if q < 14788733 then (q == 14760895) else (q == 14788733)) else (if q < 14802492 then (q == 14798186) else (q == 14802492))) else (if q < 14869019 then (if q < 14828605 then (q == 14803416) else (q == 14828605)) else (if q < 14871704 then (q == 14869019) else (q == 14871704)))) else (if q < 14958064 then (if q < 14955237 then (if q < 14936717 then (q == 14931694) else (q == 14936717)) else (if q < 14955454 then (q == 14955237) else (q == 14955454))) else (if q < 15022807 then (if q < 15015280 then (q == 14958064) else (q == 15015280)) else (if q < 15025748 then (q == 15022807) else (q == 15025748))))) else (if q < 15134450 then (if q < 15103641 then (if q < 15093458 then (if q < 15090848 then (q == 15035353) else (q == 15090848)) else (if q < 15094036 then (q == 15093458) else (q == 15094036))) else (if q < 15132124 then (if q < 15111047 then (q == 15103641) else (q == 15111047)) else (if q < 15133947 then (q == 15132124) else (q == 15133947)))) else (if q < 15251304 then (if q < 15195846 then (if q < 15155294 then (q == 15134450) else (q == 15155294)) else (if q < 15243767 then (q == 15195846) else (q == 15243767))) else (if q < 15288595 then (if q < 15272112 then (q == 15251304) else (q == 15272112)) else (if q < 15304548 then (q == 15288595) else (q == 15304548))))))) else (if q < 15801121 then (if q < 15550951 then (if q < 15470882 then (if q < 15368494 then (if q < 15356279 then (if q < 15340656 then (q == 15322490) else (q == 15340656)) else (if q < 15365884 then (q == 15356279) else (q == 15365884))) else (if q < 15439308 then (if q < 15383755 then (q == 15368494) else (q == 15383755)) else (if q < 15455791 then (q == 15439308) else (q == 15455791)))) else (if q < 15535690 then (if q < 15516157 then (if q < 15511455 then (q == 15470882) else (q == 15511455)) else (if q < 15517056 then (q == 15516157) else (q == 15517056))) else (if q < 15544822 then (if q < 15536268 then (q == 15535690) else (q == 15536268)) else (if q < 15545721 then (q == 15544822) else (q == 15545721))))) else (if q < 15704739 then (if q < 15661640 then (if q < 15587921 then (if q < 15586419 then (q == 15550951) else (q == 15586419)) else (if q < 15611398 then (q == 15587921) else (q == 15611398))) else (if q < 15684252 then (if q < 15678718 then (q == 15661640) else (q == 15678718)) else (if q < 15686255 then (q == 15684252) else (q == 15686255)))) else (if q < 15770342 then (if q < 15705599 then (if q < 15704956 then (q == 15704739) else (q == 15704956)) else (if q < 15721222 then (q == 15705599) else (q == 15721222))) else (if q < 15776185 then (if q < 15773283 then (q == 15770342) else (q == 15773283)) else (if q < 15798511 then (q == 15776185) else (q == 15798511)))))) else (if q < 16106424 then (if q < 15944082 then (if q < 15890940 then (if q < 15881482 then (if q < 15840993 then (q == 15801121) else (q == 15840993)) else (if q < 15884092 then (q == 15881482) else (q == 15884092))) else (if q < 15927428 then (if q < 15902829 then (q == 15890940) else (q == 15902829)) else (if q < 15943381 then (q == 15927428) else (q == 15943381)))) else (if q < 16019647 then (if q < 15970527 then (if q < 15946984 then (q == 15944082) else (q == 15946984)) else (if q < 15971219 then (q == 15970527) else (q == 15971219))) else (if q < 16036130 then (if q < 16021948 then (q == 16019647) else (q == 16021948)) else (if q < 16103814 then (q == 16036130) else (q == 16103814))))) else (if q < 16218417 then (if q < 16141128 then (if q < 16116029 then (if q < 16114180 then (q == 16106424) else (q == 16114180)) else (if q < 16137723 then (q == 16116029) else (q == 16137723))) else (if q < 16205293 then (if q < 16144512 then (q == 16141128) else (q == 16144512)) else (if q < 16208234 then (q == 16205293) else (q == 16208234)))) else (if q < 16314610 then (if q < 16263692 then (if q < 16223813 then (q == 16218417) else (q == 16223813)) else (if q < 16276522 then (q == 16263692) else (q == 16276522))) else (if q < 16335456 then (if q < 16316936 then (q == 16314610) else (q == 16316936)) else (if q < 16360055 then (q == 16335456) else (q == 16360055)))))))) else (if q < 17517942 then (if q < 16959372 then (if q < 16698643 then (if q < 16538765 then (if q < 16452274 then (if q < 16426253 then (q == 16403371) else (if q < 16433790 then (q == 16426253) else (q == 16433790))) else (if q < 16468757 then (if q < 16452491 then (q == 16452274) else (q == 16452491)) else (if q < 16483270 then (q == 16468757) else (q == 16483270)))) else (if q < 16580041 then (if q < 16551558 then (if q < 16548656 then (q == 16538765) else (q == 16548656)) else (if q < 16560112 then (q == 16551558) else (q == 16560112))) else (if q < 16676930 then (if q < 16623786 then (q == 16580041) else (q == 16623786)) else (if q < 16694519 then (q == 16676930) else (q == 16694519))))) else (if q < 16788573 then (if q < 16727308 then (if q < 16718062 then (if q < 16699221 then (q == 16698643) else (q == 16699221)) else (if q < 16718754 then (q == 16718062) else (q == 16718754))) else (if q < 16770407 then (if q < 16769483 then (q == 16727308) else (q == 16769483)) else (if q < 16785632 then (q == 16770407) else (q == 16785632)))) else (if q < 16903708 then (if q < 16844126 then (if q < 16813801 then (q == 16788573) else (q == 16813801)) else (if q < 16887225 then (q == 16844126) else (q == 16887225))) else (if q < 16952828 then (if q < 16905962 then (q == 16903708) else (q == 16905962)) else (if q < 16955769 then (q == 16952828) else (q == 16955769)))))) else (if q < 17236201 then (if q < 17041873 then (if q < 17002344 then (if q < 16983607 then (if q < 16980997 then (q == 16959372) else (q == 16980997)) else (if q < 16992739 then (q == 16983607) else (q == 16992739))) else (if q < 17034336 then (if q < 17031726 then (q == 17002344) else (q == 17031726)) else (if q < 17039263 then (q == 17034336) else (q == 17039263)))) else (if q < 17150906 then (if q < 17119162 then (if q < 17109557 then (q == 17041873) else (q == 17109557)) else (if q < 17126568 then (q == 17119162) else (q == 17126568))) else (if q < 17218259 then (if q < 17153516 then (q == 17150906) else (q == 17153516)) else (if q < 17230805 then (q == 17218259) else (q == 17230805))))) else (if q < 17375345 then (if q < 17307647 then (if q < 17286300 then (if q < 17239103 then (q == 17236201) else (q == 17239103)) else (if q < 17288910 then (q == 17286300) else (q == 17288910))) else (if q < 17327576 then (if q < 17326998 then (q == 17307647) else (q == 17326998)) else (if q < 17350746 then (q == 17327576) else (q == 17350746)))) else (if q < 17467564 then (if q < 17424465 then (if q < 17406299 then (q == 17375345) else (q == 17406299)) else (if q < 17446178 then (q == 17424465) else (q == 17446178))) else (if q < 17483148 then (if q < 17478446 then (q == 17467564) else (q == 17478446)) else (if q < 17484047 then (q == 17483148) else (q == 17484047))))))) else (if q < 18248881 then (if q < 17762527 then (if q < 17634760 then (if q < 17563946 then (if q < 17560437 then (if q < 17542541 then (q == 17517942) else (q == 17542541)) else (if q < 17561336 then (q == 17560437) else (q == 17561336))) else (if q < 17599966 then (if q < 17592429 then (q == 17563946) else (q == 17592429)) else (if q < 17628631 then (q == 17599966) else (q == 17628631)))) else (if q < 17706907 then (if q < 17671730 then (if q < 17651243 then (q == 17634760) else (q == 17651243)) else (if q < 17671947 then (q == 17671730) else (q == 17671947))) else (if q < 17731142 then (if q < 17711609 then (q == 17706907) else (q == 17711609)) else (if q < 17740274 then (q == 17731142) else (q == 17740274))))) else (if q < 17918350 then (if q < 17857092 then (if q < 17789408 then (if q < 17781871 then (q == 17762527) else (q == 17781871)) else (if q < 17817577 then (q == 17789408) else (q == 17817577))) else (if q < 17900408 then (if q < 17881707 then (q == 17857092) else (q == 17881707)) else (if q < 17911073 then (q == 17900408) else (q == 17911073)))) else (if q < 18122880 then (if q < 18051651 then (if q < 17986638 then (q == 17918350) else (q == 17986638)) else (if q < 18111503 then (q == 18051651) else (q == 18111503))) else (if q < 18230040 then (if q < 18175225 then (q == 18122880) else (q == 18175225)) else (if q < 18230683 then (q == 18230040) else (q == 18230683)))))) else (if q < 18593222 then (if q < 18418687 then (if q < 18339964 then (if q < 18292043 then (if q < 18251491 then (q == 18248881) else (q == 18251491)) else (if q < 18310780 then (q == 18292043) else (q == 18310780))) else (if q < 18353879 then (if q < 18347501 then (q == 18339964) else (q == 18347501)) else (if q < 18400745 then (q == 18353879) else (q == 18400745)))) else (if q < 18487180 then (if q < 18419482 then (if q < 18419265 then (q == 18418687) else (q == 18419265)) else (if q < 18450261 then (q == 18419482) else (q == 18450261))) else (if q < 18567079 then (if q < 18510062 then (q == 18487180) else (q == 18510062)) else (if q < 18590777 then (q == 18567079) else (q == 18590777))))) else (if q < 18755564 then (if q < 18681508 then (if q < 18643921 then (if q < 18641019 then (q == 18593222) else (q == 18641019)) else (if q < 18665634 then (q == 18643921) else (q == 18665634))) else (if q < 18684335 then (if q < 18684118 then (q == 18681508) else (q == 18684118)) else (if q < 18742923 then (q == 18684335) else (q == 18742923)))) else (if q < 18811117 then (if q < 18782452 then (if q < 18774915 then (q == 18755564) else (q == 18774915)) else (if q < 18793652 then (q == 18782452) else (q == 18793652))) else (if q < 18872382 then (if q < 18854216 then (q == 18811117) else (q == 18854216)) else (if q < 18894095 then (q == 18872382) else (q == 18894095))))))))) else (if q < 21689419 then (if q < 20249106 then (if q < 19559420 then (if q < 19234715 then (if q < 19076548 then (if q < 18980185 then (if q < 18926363 then (q == 18922760) else (if q < 18977575 then (q == 18926363) else (q == 18977575))) else (if q < 19008354 then (if q < 18999026 then (q == 18980185) else (q == 18999026)) else (if q < 19039578 then (q == 19008354) else (q == 19039578)))) else (if q < 19148870 then (if q < 19093559 then (if q < 19086153 then (q == 19076548) else (q == 19086153)) else (if q < 19101414 then (q == 19093559) else (q == 19101414))) else (if q < 19226279 then (if q < 19197796 then (q == 19148870) else (q == 19197796)) else (if q < 19233816 then (q == 19226279) else (q == 19233816))))) else (if q < 19412526 then (if q < 19314614 then (if q < 19242428 then (if q < 19237325 then (q == 19234715) else (q == 19237325)) else (if q < 19293989 then (q == 19242428) else (q == 19293989))) else (if q < 19366267 then (if q < 19323168 then (q == 19314614) else (q == 19323168)) else (if q < 19391456 then (q == 19366267) else (q == 19391456)))) else (if q < 19434555 then (if q < 19431653 then (if q < 19413169 then (q == 19412526) else (q == 19413169)) else (if q < 19431870 then (q == 19431653) else (q == 19431870))) else (if q < 19522450 then (if q < 19499568 then (q == 19434555) else (q == 19499568)) else (if q < 19529987 then (q == 19522450) else (q == 19529987)))))) else (if q < 19866604 then (if q < 19678600 then (if q < 19644246 then (if q < 19578131 then (if q < 19566957 then (q == 19559420) else (q == 19566957)) else (if q < 19601751 then (q == 19578131) else (q == 19601751))) else (if q < 19656309 then (if q < 19653699 then (q == 19644246) else (q == 19653699)) else (if q < 19673898 then (q == 19656309) else (q == 19673898)))) else (if q < 19795418 then (if q < 19755889 then (if q < 19696798 then (q == 19678600) else (q == 19696798)) else (if q < 19758697 then (q == 19755889) else (q == 19758697))) else (if q < 19824083 then (if q < 19823505 then (q == 19795418) else (q == 19823505)) else (if q < 19863994 then (q == 19824083) else (q == 19863994))))) else (if q < 20098541 then (if q < 20002159 then (if q < 19885341 then (if q < 19867399 then (q == 19866604) else (q == 19867399)) else (if q < 19989963 then (q == 19885341) else (q == 19989963))) else (if q < 20086326 then (if q < 20018642 then (q == 20002159) else (q == 20018642)) else (if q < 20088936 then (q == 20086326) else (q == 20088936)))) else (if q < 20190840 then (if q < 20160061 then (if q < 20113802 then (q == 20098541) else (q == 20113802)) else (if q < 20162671 then (q == 20160061) else (q == 20162671))) else (if q < 20246204 then (if q < 20241569 then (q == 20190840) else (q == 20241569)) else (if q < 20247103 then (q == 20246204) else (q == 20247103))))))) else (if q < 20938375 then (if q < 20579345 then (if q < 20424914 then (if q < 20331356 then (if q < 20306955 then (if q < 20259034 then (q == 20249106) else (q == 20259034)) else (if q < 20314492 then (q == 20306955) else (q == 20314492))) else (if q < 20408765 then (if q < 20403844 then (q == 20331356) else (q == 20403844)) else (if q < 20416302 then (q == 20408765) else (q == 20416302)))) else (if q < 20446943 then (if q < 20443434 then (if q < 20425492 then (q == 20424914) else (q == 20425492)) else (if q < 20444333 then (q == 20443434) else (q == 20444333))) else (if q < 20534070 then (if q < 20506232 then (q == 20446943) else (q == 20506232)) else (if q < 20576735 then (q == 20534070) else (q == 20576735))))) else (if q < 20768144 then (if q < 20681733 then (if q < 20656634 then (if q < 20614139 then (q == 20579345) else (q == 20614139)) else (if q < 20677031 then (q == 20656634) else (q == 20677031))) else (if q < 20741906 then (if q < 20700574 then (q == 20681733) else (q == 20700574)) else (if q < 20749443 then (q == 20741906) else (q == 20749443)))) else (if q < 20839373 then (if q < 20826732 then (if q < 20771085 then (q == 20768144) else (q == 20771085)) else (if q < 20836471 then (q == 20826732) else (q == 20836471))) else (if q < 20877461 then (if q < 20861086 then (q == 20839373) else (q == 20861086)) else (if q < 20879787 then (q == 20877461) else (q == 20879787)))))) else (if q < 21326880 then (if q < 21209419 then (if q < 21006569 then (if q < 20989104 then (if q < 20977904 then (q == 20938375) else (q == 20977904)) else (if q < 20996641 then (q == 20989104) else (q == 20996641))) else (if q < 21101616 then (if q < 21092163 then (q == 21006569) else (q == 21092163)) else (if q < 21172449 then (q == 21101616) else (q == 21172449)))) else (if q < 21281605 then (if q < 21268812 then (if q < 21261494 then (q == 21209419) else (q == 21261494)) else (if q < 21271422 then (q == 21268812) else (q == 21271422))) else (if q < 21310088 then (if q < 21290159 then (q == 21281605) else (q == 21290159)) else (if q < 21326237 then (q == 21310088) else (q == 21326237))))) else (if q < 21489441 then (if q < 21429268 then (if q < 21406977 then (if q < 21333258 then (q == 21326880) else (q == 21333258)) else (if q < 21428690 then (q == 21406977) else (q == 21428690))) else (if q < 21450076 then (if q < 21437880 then (q == 21429268) else (q == 21437880)) else (if q < 21466559 then (q == 21450076) else (q == 21466559)))) else (if q < 21543848 then (if q < 21515679 then (if q < 21496978 then (q == 21489441) else (q == 21496978)) else (if q < 21518620 then (q == 21515679) else (q == 21518620))) else (if q < 21607978 then (if q < 21546458 then (q == 21543848) else (q == 21546458)) else (if q < 21625920 then (q == 21607978) else (q == 21625920)))))))) else (if q < 23337766 then (if q < 22444558 then (if q < 22018957 then (if q < 21849151 then (if q < 21762409 then (if q < 21759221 then (if q < 21694121 then (q == 21689419) else (q == 21694121)) else (if q < 21761831 then (q == 21759221) else (q == 21761831))) else (if q < 21839698 then (if q < 21839120 then (q == 21762409) else (q == 21839120)) else (if q < 21848252 then (q == 21839698) else (q == 21848252)))) else (if q < 21891351 then (if q < 21864219 then (if q < 21851761 then (q == 21849151) else (q == 21851761)) else (if q < 21889849 then (q == 21864219) else (q == 21889849))) else (if q < 21969150 then (if q < 21956954 then (q == 21891351) else (q == 21956954)) else (if q < 22009029 then (q == 21969150) else (q == 22009029))))) else (if q < 22214094 then (if q < 22104551 then (if q < 22073772 then (if q < 22024652 then (q == 22018957) else (q == 22024652)) else (if q < 22080793 then (q == 22073772) else (q == 22080793))) else (if q < 22197611 then (if q < 22105392 then (q == 22104551) else (q == 22105392)) else (if q < 22213195 then (q == 22197611) else (q == 22213195)))) else (if q < 22325378 then (if q < 22293993 then (if q < 22274649 then (q == 22214094) else (q == 22274649)) else (if q < 22322476 then (q == 22293993) else (q == 22322476))) else (if q < 22391905 then (if q < 22330013 then (q == 22325378) else (q == 22330013)) else (if q < 22441656 then (q == 22391905) else (q == 22441656)))))) else (if q < 22960087 then (if q < 22638886 then (if q < 22527243 then (if q < 22508723 then (if q < 22492574 then (q == 22444558) else (q == 22492574)) else (if q < 22509366 then (q == 22508723) else (q == 22509366))) else (if q < 22620366 then (if q < 22611754 then (q == 22527243) else (q == 22611754)) else (if q < 22623625 then (q == 22620366) else (q == 22623625)))) else (if q < 22852086 then (if q < 22772187 then (if q < 22738076 then (q == 22638886) else (q == 22738076)) else (if q < 22774797 then (q == 22772187) else (q == 22774797))) else (if q < 22876607 then (if q < 22854894 then (q == 22852086) else (q == 22854894)) else (if q < 22944895 then (q == 22876607) else (q == 22944895))))) else (if q < 23139440 then (if q < 23022184 then (if q < 22963596 then (if q < 22962697 then (q == 22960087) else (q == 22962697)) else (if q < 22981538 then (q == 22963596) else (q == 22981538))) else (if q < 23072913 then (if q < 23030738 then (q == 23022184) else (q == 23030738)) else (if q < 23073837 then (q == 23072913) else (q == 23073837)))) else (if q < 23287037 then (if q < 23228485 then (if q < 23207138 then (q == 23139440) else (q == 23207138)) else (if q < 23256258 then (q == 23228485) else (q == 23256258))) else (if q < 23296169 then (if q < 23293228 then (q == 23287037) else (q == 23293228)) else (if q < 23305774 then (q == 23296169) else (q == 23305774))))))) else (if q < 24043704 then (if q < 23709729 then (if q < 23504962 then (if q < 23404871 then (if q < 23373968 then (if q < 23345303 then (q == 23337766) else (q == 23345303)) else (if q < 23395681 then (q == 23373968) else (q == 23395681))) else (if q < 23456946 then (if q < 23417067 then (q == 23404871) else (q == 23417067)) else (if q < 23485611 then (q == 23456946) else (q == 23485611)))) else (if q < 23602429 then (if q < 23521689 then (if q < 23512499 then (q == 23504962) else (q == 23512499)) else (if q < 23539631 then (q == 23521689) else (q == 23539631))) else (if q < 23656410 then (if q < 23624142 then (q == 23602429) else (q == 23624142)) else (if q < 23661112 then (q == 23656410) else (q == 23661112))))) else (if q < 23954673 then (if q < 23806111 then (if q < 23738401 then (if q < 23710232 then (q == 23709729) else (q == 23710232)) else (if q < 23777930 then (q == 23738401) else (q == 23777930))) else (if q < 23856840 then (if q < 23821372 then (q == 23806111) else (q == 23821372)) else (if q < 23932061 then (q == 23856840) else (q == 23932061)))) else (if q < 23975377 then (if q < 23972475 then (if q < 23957283 then (q == 23954673) else (q == 23957283)) else (if q < 23975160 then (q == 23972475) else (q == 23975160))) else (if q < 24034572 then (if q < 23976020 then (q == 23975377) else (q == 23976020)) else (if q < 24040763 then (q == 24034572) else (q == 24040763)))))) else (if q < 24475714 then (if q < 24289467 then (if q < 24142573 then (if q < 24085301 then (if q < 24071542 then (q == 24043704) else (q == 24071542)) else (if q < 24092838 then (q == 24085301) else (q == 24092838))) else (if q < 24164602 then (if q < 24145183 then (q == 24142573) else (q == 24145183)) else (if q < 24214503 then (q == 24164602) else (q == 24214503)))) else (if q < 24408004 then (if q < 24305616 then (if q < 24297004 then (q == 24289467) else (q == 24297004)) else (if q < 24386356 then (q == 24305616) else (q == 24386356))) else (if q < 24426845 then (if q < 24408647 then (q == 24408004) else (q == 24408647)) else (if q < 24429455 then (q == 24426845) else (q == 24429455))))) else (if q < 24725522 then (if q < 24704175 then (if q < 24525465 then (if q < 24478655 then (q == 24475714) else (q == 24478655)) else (if q < 24587357 then (q == 24525465) else (q == 24587357))) else (if q < 24722695 then (if q < 24722117 then (q == 24704175) else (q == 24722117)) else (if q < 24722912 then (q == 24722695) else (q == 24722912)))) else (if q < 24843598 then (if q < 24819077 then (if q < 24753691 then (q == 24725522) else (q == 24753691)) else (if q < 24821885 then (q == 24819077) else (q == 24821885))) else (if q < 24894207 then (if q < 24892718 then (q == 24843598) else (q == 24892718)) else (if q < 24920887 then (q == 24894207) else (q == 24920887)))))))))) else (if q < 33768612 then (if q < 28517524 then (if q < 26492456 then (if q < 25569420 then (if q < 25254028 then (if q < 25114547 then (if q < 24979153 then (if q < 24960416 then (q == 24944449) else (if q < 24971616 then (q == 24960416) else (q == 24971616))) else (if q < 24987765 then (if q < 24987548 then (q == 24979153) else (q == 24987548)) else (if q < 25053151 then (q == 24987765) else (q == 25053151)))) else (if q < 25158149 then (if q < 25155539 then (if q < 25154961 then (q == 25114547) else (q == 25154961)) else (if q < 25157646 then (q == 25155539) else (q == 25157646))) else (if q < 25223249 then (if q < 25176990 then (q == 25158149) else (q == 25176990)) else (if q < 25226190 then (q == 25223249) else (q == 25226190))))) else (if q < 25423937 then (if q < 25379978 then (if q < 25309392 then (if q < 25304757 then (q == 25254028) else (q == 25304757)) else (if q < 25312294 then (q == 25309392) else (q == 25312294))) else (if q < 25396989 then (if q < 25389583 then (q == 25379978) else (q == 25389583)) else (if q < 25420392 then (q == 25396989) else (q == 25420392)))) else (if q < 25488680 then (if q < 25479490 then (if q < 25471953 then (q == 25423937) else (q == 25471953)) else (if q < 25488102 then (q == 25479490) else (q == 25488102))) else (if q < 25506622 then (if q < 25501226 then (q == 25488680) else (q == 25501226)) else (if q < 25540755 then (q == 25506622) else (q == 25540755)))))) else (if q < 26059829 then (if q < 25831663 then (if q < 25735083 then (if q < 25591133 then (if q < 25590490 then (q == 25569420) else (q == 25590490)) else (if q < 25707951 then (q == 25591133) else (q == 25707951))) else (if q < 25744921 then (if q < 25735300 then (q == 25735083) else (q == 25735300)) else (if q < 25822210 then (q == 25744921) else (q == 25822210)))) else (if q < 25991541 then (if q < 25905181 then (if q < 25834273 then (q == 25831663) else (q == 25834273)) else (if q < 25939466 then (q == 25905181) else (q == 25939466))) else (if q < 26052292 then (if q < 26001563 then (q == 25991541) else (q == 26001563)) else (if q < 26056284 then (q == 26052292) else (q == 26056284))))) else (if q < 26322072 then (if q < 26170034 then (if q < 26127513 then (if q < 26126935 then (q == 26059829) else (q == 26126935)) else (if q < 26167927 then (q == 26127513) else (q == 26167927))) else (if q < 26188771 then (if q < 26170829 then (q == 26170034) else (q == 26170829)) else (if q < 26235637 then (q == 26188771) else (q == 26235637)))) else (if q < 26392366 then (if q < 26338025 then (if q < 26324682 then (q == 26322072) else (q == 26324682)) else (if q < 26340635 then (q == 26338025) else (q == 26340635))) else (if q < 26427070 then (if q < 26401971 then (q == 26392366) else (q == 26401971)) else (if q < 26491878 then (q == 26427070) else (q == 26491878))))))) else (if q < 27507746 then (if q < 26954756 then (if q < 26754699 then (if q < 26602878 then (if q < 26562464 then (if q < 26501068 then (q == 26492456) else (q == 26501068)) else (if q < 26581808 then (q == 26562464) else (q == 26581808))) else (if q < 26671166 then (if q < 26621398 then (q == 26602878) else (q == 26621398)) else (if q < 26689108 then (q == 26671166) else (q == 26689108)))) else (if q < 26911440 then (if q < 26834598 then (if q < 26757309 then (q == 26754699) else (q == 26757309)) else (if q < 26837500 then (q == 26834598) else (q == 26837500))) else (if q < 26927407 then (if q < 26917569 then (q == 26911440) else (q == 26917569)) else (if q < 26954539 then (q == 26927407) else (q == 26954539))))) else (if q < 27183217 then (if q < 27072217 then (if q < 27055425 then (if q < 27004696 then (q == 26954756) else (q == 27004696)) else (if q < 27071574 then (q == 27055425) else (q == 27071574))) else (if q < 27139901 then (if q < 27121952 then (q == 27072217) else (q == 27121952)) else (if q < 27174605 then (q == 27139901) else (q == 27174605)))) else (if q < 27387383 then (if q < 27309999 then (if q < 27238770 then (q == 27183217) else (q == 27238770)) else (if q < 27350413 then (q == 27309999) else (q == 27350413))) else (if q < 27504201 then (if q < 27439458 then (q == 27387383) else (q == 27439458)) else (if q < 27504844 then (q == 27504201) else (q == 27504844)))))) else (if q < 28017084 then (if q < 27702291 then (if q < 27636688 then (if q < 27585035 then (if q < 27574852 then (q == 27507746) else (q == 27574852)) else (if q < 27593589 then (q == 27585035) else (q == 27593589))) else (if q < 27683554 then (if q < 27674942 then (q == 27636688) else (q == 27674942)) else (if q < 27702074 then (q == 27683554) else (q == 27702074)))) else (if q < 27849888 then (if q < 27803884 then (if q < 27769989 then (q == 27702291) else (q == 27769989)) else (if q < 27819109 then (q == 27803884) else (q == 27819109))) else (if q < 27939795 then (if q < 27937185 then (q == 27849888) else (q == 27937185)) else (if q < 27958532 then (q == 27939795) else (q == 27958532))))) else (if q < 28186993 then (if q < 28075350 then (if q < 28026216 then (if q < 28023275 then (q == 28017084) else (q == 28023275)) else (if q < 28067813 then (q == 28026216) else (q == 28067813))) else (if q < 28134918 then (if q < 28093926 then (q == 28075350) else (q == 28093926)) else (if q < 28137025 then (q == 28134918) else (q == 28137025)))) else (if q < 28359357 then (if q < 28272580 then (if q < 28251736 then (q == 28186993) else (q == 28251736)) else (if q < 28322387 then (q == 28272580) else (q == 28322387))) else (if q < 28384223 then (if q < 28368962 then (q == 28359357) else (q == 28368962)) else (if q < 28516625 then (q == 28384223) else (q == 28516625)))))))) else (if q < 30900081 then (if q < 29717595 then (if q < 29150208 then (if q < 28705424 then (if q < 28597423 then (if q < 28520134 then (q == 28517524) else (if q < 28569869 then (q == 28520134) else (q == 28569869))) else (if q < 28687330 then (if q < 28686687 then (q == 28597423) else (q == 28686687)) else (if q < 28705207 then (q == 28687330) else (q == 28705207)))) else (if q < 29035663 then (if q < 28801589 then (if q < 28708034 then (q == 28705424) else (q == 28708034)) else (if q < 28884560 then (q == 28801589) else (q == 28884560))) else (if q < 29041506 then (if q < 29038565 then (q == 29035663) else (q == 29038565)) else (if q < 29106892 then (q == 29041506) else (q == 29106892))))) else (if q < 29434222 then (if q < 29267026 then (if q < 29208702 then (if q < 29205761 then (q == 29150208) else (q == 29205761)) else (if q < 29266127 then (q == 29208702) else (q == 29266127))) else (if q < 29317404 then (if q < 29284968 then (q == 29267026) else (q == 29284968)) else (if q < 29406449 then (q == 29317404) else (q == 29406449)))) else (if q < 29523267 then (if q < 29471192 then (if q < 29455569 then (q == 29434222) else (q == 29455569)) else (if q < 29483738 then (q == 29471192) else (q == 29483738))) else (if q < 29677398 then (if q < 29541843 then (q == 29523267) else (q == 29541843)) else (if q < 29699111 then (q == 29677398) else (q == 29699111)))))) else (if q < 30153984 then (if q < 29964542 then (if q < 29789041 then (if q < 29720497 then (if q < 29717812 then (q == 29717595) else (q == 29717812)) else (if q < 29786100 then (q == 29720497) else (q == 29786100))) else (if q < 29887693 then (if q < 29816879 then (q == 29789041) else (q == 29816879)) else (if q < 29959840 then (q == 29887693) else (q == 29959840)))) else (if q < 30042341 then (if q < 30013662 then (if q < 29984075 then (q == 29964542) else (q == 29984075)) else (if q < 30034804 then (q == 30013662) else (q == 30034804))) else (if q < 30110025 then (if q < 30050953 then (q == 30042341) else (q == 30050953)) else (if q < 30153341 then (q == 30110025) else (q == 30153341))))) else (if q < 30564414 then (if q < 30289378 then (if q < 30218727 then (if q < 30218149 then (q == 30153984) else (q == 30218149)) else (if q < 30270802 then (q == 30218727) else (q == 30270802))) else (if q < 30468032 then (if q < 30448613 then (q == 30289378) else (q == 30448613)) else (if q < 30483580 then (q == 30468032) else (q == 30483580)))) else (if q < 30689786 then (if q < 30600434 then (if q < 30592897 then (q == 30564414) else (q == 30592897)) else (if q < 30653678 then (q == 30600434) else (q == 30653678))) else (if q < 30732885 then (if q < 30712077 then (q == 30689786) else (q == 30712077)) else (if q < 30798488 then (q == 30732885) else (q == 30798488))))))) else (if q < 32237793 then (if q < 31480420 then (if q < 31196148 then (if q < 31122413 then (if q < 30903486 then (if q < 30900876 then (q == 30900081) else (q == 30900876)) else (if q < 31054729 then (q == 30903486) else (q == 31054729))) else (if q < 31147028 then (if q < 31125315 then (q == 31122413) else (q == 31125315)) else (if q < 31165729 then (q == 31147028) else (q == 31165729)))) else (if q < 31251959 then (if q < 31233118 then (if q < 31231115 then (q == 31196148) else (q == 31231115)) else (if q < 31234017 then (q == 31233118) else (q == 31234017))) else (if q < 31401213 then (if q < 31292511 then (q == 31251959) else (q == 31292511)) else (if q < 31461579 then (q == 31401213) else (q == 31461579))))) else (if q < 31782920 then (if q < 31666066 then (if q < 31567547 then (if q < 31490258 then (q == 31480420) else (q == 31490258)) else (if q < 31612822 then (q == 31567547) else (q == 31612822))) else (if q < 31684803 then (if q < 31684586 then (q == 31666066) else (q == 31684586)) else (if q < 31775383 then (q == 31684803) else (q == 31775383)))) else (if q < 31913264 then (if q < 31872850 then (if q < 31801621 then (q == 31782920) else (q == 31801621)) else (if q < 31894563 then (q == 31872850) else (q == 31894563))) else (if q < 32048351 then (if q < 31980653 then (q == 31913264) else (q == 31980653)) else (if q < 32137703 then (q == 32048351) else (q == 32137703)))))) else (if q < 32867072 then (if q < 32500036 then (if q < 32304899 then (if q < 32245506 then (if q < 32242896 then (q == 32237793) else (q == 32242896)) else (if q < 32246405 then (q == 32245506) else (q == 32246405))) else (if q < 32413601 then (if q < 32366735 then (q == 32304899) else (q == 32366735)) else (if q < 32415604 then (q == 32413601) else (q == 32415604)))) else (if q < 32656777 then (if q < 32579935 then (if q < 32502646 then (q == 32500036) else (q == 32502646)) else (if q < 32644065 then (q == 32579935) else (q == 32644065))) else (if q < 32795308 then (if q < 32699876 then (q == 32656777) else (q == 32699876)) else (if q < 32795886 then (q == 32795308) else (q == 32795886))))) else (if q < 33249538 then (if q < 33089404 then (if q < 32993041 then (if q < 32885238 then (q == 32867072) else (q == 32885238)) else (if q < 33060739 then (q == 32993041) else (q == 33060739))) else (if q < 33163139 then (if q < 33132720 then (q == 33089404) else (q == 33132720)) else (if q < 33230837 then (q == 33163139) else (q == 33230837)))) else (if q < 33428570 then (if q < 33425382 then (if q < 33250181 then (q == 33249538) else (q == 33250181)) else (if q < 33427992 then (q == 33425382) else (q == 33427992))) else (if q < 33579813 then (if q < 33447411 then (q == 33428570) else (q == 33447411)) else (if q < 33690813 then (q == 33579813) else (q == 33690813))))))))) else (if q < 41084430 then (if q < 36975553 then (if q < 35339093 then (if q < 34440958 then (if q < 34104694 then (if q < 33880255 then (if q < 33771553 then (q == 33768612) else (if q < 33808274 then (q == 33771553) else (q == 33808274))) else (if q < 33996174 then (if q < 33978372 then (q == 33880255) else (q == 33978372)) else (if q < 33997073 then (q == 33996174) else (q == 33997073)))) else (if q < 34271890 then (if q < 34243225 then (if q < 34175527 then (q == 34104694) else (q == 34175527)) else (if q < 34261962 then (q == 34243225) else (q == 34261962))) else (if q < 34329315 then (if q < 34326705 then (q == 34271890) else (q == 34326705)) else (if q < 34438348 then (q == 34329315) else (q == 34438348))))) else (if q < 34873299 then (if q < 34694589 then (if q < 34546926 then (if q < 34450544 then (q == 34440958) else (q == 34450544)) else (if q < 34611056 then (q == 34546926) else (q == 34611056))) else (if q < 34781000 then (if q < 34762299 then (q == 34694589) else (q == 34762299)) else (if q < 34852229 then (q == 34781000) else (q == 34852229)))) else (if q < 35076850 then (if q < 35011464 then (if q < 34990760 then (q == 34873299) else (q == 34990760)) else (if q < 35027730 then (q == 35011464) else (q == 35027730))) else (if q < 35178660 then (if q < 35105019 then (q == 35076850) else (q == 35105019)) else (if q < 35216529 then (q == 35178660) else (q == 35216529)))))) else (if q < 36210216 then (if q < 35758999 then (if q < 35511801 then (if q < 35462932 then (if q < 35444091 then (q == 35339093) else (q == 35444091)) else (if q < 35509191 then (q == 35462932) else (q == 35509191))) else (if q < 35623444 then (if q < 35620834 then (q == 35511801) else (q == 35620834)) else (if q < 35709879 then (q == 35623444) else (q == 35709879)))) else (if q < 35877075 then (if q < 35775265 then (if q < 35774622 then (q == 35758999) else (q == 35774622)) else (if q < 35855362 then (q == 35775265) else (q == 35855362))) else (if q < 35964064 then (if q < 35963165 then (q == 35877075) else (q == 35963165)) else (if q < 36191626 then (q == 35964064) else (q == 36191626))))) else (if q < 36522157 then (if q < 36338234 then (if q < 36259336 then (if q < 36228917 then (q == 36210216) else (q == 36228917)) else (if q < 36287505 then (q == 36259336) else (q == 36287505))) else (if q < 36457414 then (if q < 36345771 then (q == 36338234) else (q == 36345771)) else (if q < 36521579 then (q == 36457414) else (q == 36521579)))) else (if q < 36787010 then (if q < 36626577 then (if q < 36524767 then (q == 36522157) else (q == 36524767)) else (if q < 36778398 then (q == 36626577) else (q == 36778398))) else (if q < 36957108 then (if q < 36867750 then (q == 36787010) else (q == 36867750)) else (if q < 36957751 then (q == 36957108) else (q == 36957751))))))) else (if q < 38834741 then (if q < 37960884 then (if q < 37411082 then (if q < 37206916 then (if q < 36978455 then (if q < 36976452 then (q == 36975553) else (q == 36976452)) else (if q < 37145651 then (q == 36978455) else (q == 37145651))) else (if q < 37358159 then (if q < 37306084 then (q == 37206916) else (q == 37306084)) else (if q < 37374112 then (q == 37358159) else (q == 37374112)))) else (if q < 37707253 then (if q < 37534545 then (if q < 37429923 then (q == 37411082) else (q == 37429923)) else (if q < 37704643 then (q == 37534545) else (q == 37704643))) else (if q < 37790786 then (if q < 37725990 then (q == 37707253) else (q == 37725990)) else (if q < 37793688 then (q == 37790786) else (q == 37793688))))) else (if q < 38423470 then (if q < 37990843 then (if q < 37988016 then (if q < 37969496 then (q == 37960884) else (q == 37969496)) else (if q < 37988233 then (q == 37988016) else (q == 37988233))) else (if q < 38158617 then (if q < 38158039 then (q == 37990843) else (q == 38158039)) else (if q < 38420860 then (q == 38158617) else (q == 38420860)))) else (if q < 38717031 then (if q < 38541223 then (if q < 38488570 then (q == 38423470) else (q == 38488570)) else (if q < 38593568 then (q == 38541223) else (q == 38593568))) else (if q < 38754001 then (if q < 38738378 then (q == 38717031) else (q == 38738378)) else (if q < 38806076 then (q == 38754001) else (q == 38806076)))))) else (if q < 39936487 then (if q < 39392834 then (if q < 39171005 then (if q < 39059362 then (if q < 38973272 then (q == 38834741) else (q == 38973272)) else (if q < 39170502 then (q == 39059362) else (q == 39170502))) else (if q < 39325150 then (if q < 39173907 then (q == 39171005) else (q == 39173907)) else (if q < 39341103 then (q == 39325150) else (q == 39341103)))) else (if q < 39603346 then (if q < 39501536 then (if q < 39436150 then (q == 39392834) else (q == 39436150)) else (if q < 39553611 then (q == 39501536) else (q == 39553611))) else (if q < 39741511 then (if q < 39605956 then (q == 39603346) else (q == 39605956)) else (if q < 39757777 then (q == 39741511) else (q == 39757777))))) else (if q < 40504669 then (if q < 40186295 then (if q < 40074652 then (if q < 40072042 then (q == 39936487) else (q == 40072042)) else (if q < 40183685 then (q == 40074652) else (q == 40183685))) else (if q < 40353491 then (if q < 40241848 then (q == 40186295) else (q == 40241848)) else (if q < 40439926 then (q == 40353491) else (q == 40439926)))) else (if q < 40773067 then (if q < 40575320 then (if q < 40507279 then (q == 40504669) else (q == 40507279)) else (if q < 40684022 then (q == 40575320) else (q == 40684022))) else (if q < 40850356 then (if q < 40822187 then (q == 40773067) else (q == 40822187)) else (if q < 40940263 then (q == 40850356) else (q == 40940263)))))))) else (if q < 48444559 then (if q < 44499338 then (if q < 42699543 then (if q < 41708502 then (if q < 41519959 then (if q < 41254814 then (if q < 41189428 then (q == 41084430) else (q == 41189428)) else (if q < 41517057 then (q == 41254814) else (q == 41517057))) else (if q < 41687155 then (if q < 41520602 then (q == 41519959) else (q == 41520602)) else (if q < 41689765 then (q == 41687155) else (q == 41689765)))) else (if q < 42270104 then (if q < 42266595 then (if q < 41936963 then (q == 41708502) else (q == 41936963)) else (if q < 42267494 then (q == 42266595) else (q == 42267494))) else (if q < 42523735 then (if q < 42437300 then (q == 42270104) else (q == 42437300)) else (if q < 42532347 then (q == 42523735) else (q == 42532347))))) else (if q < 43536123 then (if q < 43278983 then (if q < 43051421 then (if q < 42720890 then (q == 42699543) else (q == 42720890)) else (if q < 43156419 then (q == 43051421) else (q == 43156419))) else (if q < 43449081 then (if q < 43279882 then (q == 43278983) else (q == 43279882)) else (if q < 43484048 then (q == 43449081) else (q == 43484048)))) else (if q < 44166197 then (if q < 43733353 then (if q < 43714512 then (q == 43536123) else (q == 43714512)) else (if q < 43903954 then (q == 43733353) else (q == 43903954))) else (if q < 44461469 then (if q < 44168807 then (q == 44166197) else (q == 44168807)) else (if q < 44462047 then (q == 44461469) else (q == 44462047)))))) else (if q < 46252616 then (if q < 45246873 then (if q < 44896998 then (if q < 44726900 then (if q < 44666534 then (q == 44499338) else (q == 44666534)) else (if q < 44804699 then (q == 44726900) else (q == 44804699))) else (if q < 45138171 then (if q < 44916342 then (q == 44896998) else (q == 44916342)) else (if q < 45245974 then (q == 45138171) else (q == 45245974)))) else (if q < 45644533 then (if q < 45474435 then (if q < 45362792 then (q == 45246873) else (q == 45362792)) else (if q < 45503114 then (q == 45474435) else (q == 45503114))) else (if q < 46061207 then (if q < 45909386 then (q == 45644533) else (q == 45909386)) else (if q < 46250006 then (q == 46061207) else (q == 46250006))))) else (if q < 47262394 then (if q < 46693891 then (if q < 46545278 then (if q < 46428460 then (q == 46252616) else (q == 46428460)) else (if q < 46656921 then (q == 46545278) else (q == 46656921))) else (if q < 47000151 then (if q < 46810709 then (q == 46693891) else (q == 46810709)) else (if q < 47243693 then (q == 47000151) else (q == 47243693)))) else (if q < 47876377 then (if q < 47441426 then (if q < 47329783 then (q == 47262394) else (q == 47329783)) else (if q < 47558244 then (q == 47441426) else (q == 47558244))) else (if q < 48011932 then (if q < 47993195 then (q == 47876377) else (q == 47993195)) else (if q < 48342171 then (q == 48011932) else (q == 48342171))))))) else (if q < 52723242 then (if q < 50472237 then (if q < 49459849 then (if q < 48777700 then (if q < 48623912 then (if q < 48512269 then (q == 48444559) else (q == 48512269)) else (if q < 48740730 then (q == 48623912) else (q == 48740730))) else (if q < 49229385 then (if q < 49024320 then (q == 48777700) else (q == 49024320)) else (if q < 49456947 then (q == 49229385) else (q == 49456947)))) else (if q < 49787478 then (if q < 49525235 then (if q < 49524657 then (q == 49459849) else (q == 49524657)) else (if q < 49627045 then (q == 49525235) else (q == 49627045))) else (if q < 49960186 then (if q < 49790088 then (q == 49787478) else (q == 49790088)) else (if q < 50207384 then (q == 49960186) else (q == 50207384))))) else (if q < 51219772 then (if q < 50969964 then (if q < 50639433 then (if q < 50537623 then (q == 50472237) else (q == 50537623)) else (if q < 50707721 then (q == 50639433) else (q == 50707721))) else (if q < 50991311 then (if q < 50972574 then (q == 50969964) else (q == 50972574)) else (if q < 51108129 then (q == 50991311) else (q == 51108129)))) else (if q < 51806544 then (if q < 51540756 then (if q < 51423938 then (q == 51219772) else (q == 51423938)) else (if q < 51720109 then (q == 51540756) else (q == 51720109))) else (if q < 52556046 then (if q < 52439228 then (q == 51806544) else (q == 52439228)) else (if q < 52606424 then (q == 52556046) else (q == 52606424)))))) else (if q < 57169275 then (if q < 54523037 then (if q < 53507747 then (if q < 53186763 then (if q < 53075120 then (q == 52723242) else (q == 53075120)) else (if q < 53303581 then (q == 53186763) else (q == 53303581))) else (if q < 54189896 then (if q < 54087508 then (q == 53507747) else (q == 54087508)) else (if q < 54520135 then (q == 54189896) else (q == 54520135)))) else (if q < 55532815 then (if q < 55202284 then (if q < 54690233 then (q == 54523037) else (q == 54690233)) else (if q < 55270572 then (q == 55202284) else (q == 55270572))) else (if q < 55702621 then (if q < 55535425 then (q == 55532815) else (q == 55535425)) else (if q < 56282960 then (q == 55702621) else (q == 56282960))))) else (if q < 60993663 then (if q < 59253084 then (if q < 57727368 then (if q < 57286093 then (q == 57169275) else (q == 57286093)) else (if q < 58909854 then (q == 57727368) else (q == 58909854))) else (if q < 60265472 then (if q < 59811177 then (q == 59253084) else (q == 59811177)) else (if q < 60823565 then (q == 60265472) else (q == 60823565)))) else (if q < 63973042 then (if q < 62790556 then (if q < 62006051 then (q == 60993663) else (q == 62006051)) else (if q < 63472705 then (q == 62790556) else (q == 63472705))) else (if q < 66568902 then (if q < 65556514 then (q == 63973042) else (q == 65556514)) else (if q < 68535893 then (q == 66568902) else (q == 68535893)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 245896218 14352635 hit5) (upCost.drop 0) 5 86772630 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 17) 2 68535893 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 17) 1 49003940 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 16) 2 68535893 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 17) 2 68535893 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 17) 2 68535893 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 16) 1 49303459 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 15) 2 68535893 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 16) 2 68535893 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 16) 2 68535893 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 15) 1 49794912 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 14) 2 68535893 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 15) 2 68535893 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 15) 2 68535893 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 14) 1 50340248 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 13) 2 68535893 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 14) 2 68535893 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 14) 2 68535893 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 13) 1 50534654 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 12) 2 68535893 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 13) 2 68535893 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 13) 2 68535893 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 12) 1 51607905 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 11) 2 68535893 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 12) 2 68535893 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 12) 2 68535893 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 11) 1 51843841 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 10) 2 68535893 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 11) 2 68535893 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 11) 2 68535893 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 10) 1 52338218 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 9) 2 68535893 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 10) 2 68535893 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 10) 2 68535893 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 9) 1 52596971 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 8) 2 68535893 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 9) 2 68535893 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 9) 2 68535893 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 8) 1 54321472 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 7) 2 68535893 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 8) 2 68535893 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 8) 2 68535893 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 7) 1 56366697 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 6) 2 68535893 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 7) 2 68535893 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 7) 2 68535893 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 6) 1 57126132 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 5) 2 68535893 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 6) 2 68535893 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 6) 2 68535893 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 5) 1 57521218 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 4) 2 68535893 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 5) 2 68535893 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 5) 2 68535893 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 4) 1 58343039 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 3) 2 68535893 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 2 68535893 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 2 68535893 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 3) 1 59657677 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 2) 2 68535893 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 3) 2 68535893 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 3) 2 68535893 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 2) 1 60118485 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 1) 2 68535893 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 2) 2 68535893 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 2) 2 68535893 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 1) 1 62600666 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 68535893 0 = false := by
  change scan (hit5) (5935227 :: downCost.drop 1) 2 68535893 0 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 1) 2 68535893 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 245896218 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 245896218 101125265 2 5 14352635 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := SparseExchangePoints.answer
