import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 250673443+96348040 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 27866840 then (if q < 22730521 then (if q < 20710877 then (if q < 19948297 then (if q < 19437278 then (if q < 19257347 then (if q < 19195250 then (if q < 19177448 then (if q < 19154836 then (q == 19079615) else (q == 19154836)) else (if q < 19180058 then (q == 19177448) else (q == 19180058))) else (if q < 19198152 then (if q < 19197935 then (q == 19195250) else (q == 19197935)) else (if q < 19198795 then (q == 19198152) else (q == 19198795)))) else (if q < 19308076 then (if q < 19266479 then (if q < 19263538 then (q == 19257347) else (q == 19263538)) else (if q < 19294317 then (q == 19266479) else (q == 19294317))) else (if q < 19365348 then (if q < 19315613 then (q == 19308076) else (q == 19315613)) else (if q < 19367958 then (q == 19365348) else (if q < 19387377 then (q == 19367958) else (q == 19387377)))))) else (if q < 19652230 then (if q < 19609131 then (if q < 19519779 then (if q < 19512242 then (q == 19437278) else (q == 19512242)) else (if q < 19528391 then (q == 19519779) else (q == 19528391))) else (if q < 19631422 then (if q < 19630779 then (q == 19609131) else (q == 19630779)) else (if q < 19649620 then (q == 19631422) else (q == 19649620)))) else (if q < 19810132 then (if q < 19701430 then (if q < 19698489 then (q == 19652230) else (q == 19698489)) else (if q < 19748240 then (q == 19701430) else (q == 19748240))) else (if q < 19944892 then (if q < 19926950 then (q == 19810132) else (q == 19926950)) else (if q < 19945470 then (q == 19944892) else (if q < 19945687 then (q == 19945470) else (q == 19945687))))))) else (if q < 20378314 then (if q < 20167224 then (if q < 20066373 then (if q < 20041852 then (if q < 19976466 then (q == 19948297) else (q == 19976466)) else (if q < 20044660 then (q == 20041852) else (q == 20044660))) else (if q < 20116982 then (if q < 20115493 then (q == 20066373) else (q == 20115493)) else (if q < 20143662 then (q == 20116982) else (q == 20143662)))) else (if q < 20210323 then (if q < 20194391 then (if q < 20183191 then (q == 20167224) else (q == 20183191)) else (if q < 20201928 then (q == 20194391) else (q == 20201928))) else (if q < 20275926 then (if q < 20210540 then (q == 20210323) else (q == 20210540)) else (if q < 20337322 then (q == 20275926) else (if q < 20377736 then (q == 20337322) else (q == 20377736)))))) else (if q < 20532167 then (if q < 20446024 then (if q < 20380924 then (if q < 20380421 then (q == 20378314) else (q == 20380421)) else (if q < 20399765 then (q == 20380924) else (q == 20399765))) else (if q < 20476803 then (if q < 20448965 then (q == 20446024) else (q == 20448965)) else (if q < 20527532 then (q == 20476803) else (q == 20527532)))) else (if q < 20619764 then (if q < 20602753 then (if q < 20535069 then (q == 20532167) else (q == 20535069)) else (if q < 20612358 then (q == 20602753) else (q == 20612358))) else (if q < 20646712 then (if q < 20643167 then (q == 20619764) else (q == 20643167)) else (if q < 20694728 then (q == 20646712) else (if q < 20702265 then (q == 20694728) else (q == 20702265)))))))) else (if q < 21624746 then (if q < 21214316 then (if q < 20930726 then (if q < 20763530 then (if q < 20724001 then (if q < 20711455 then (q == 20710877) else (q == 20711455)) else (if q < 20729397 then (q == 20724001) else (q == 20729397))) else (if q < 20813265 then (if q < 20792195 then (q == 20763530) else (q == 20792195)) else (if q < 20813908 then (q == 20813265) else (q == 20813908)))) else (if q < 21044985 then (if q < 20958075 then (if q < 20957858 then (q == 20930726) else (q == 20957858)) else (if q < 20967696 then (q == 20958075) else (q == 20967696))) else (if q < 21057048 then (if q < 21054438 then (q == 21044985) else (q == 21054438)) else (if q < 21127956 then (q == 21057048) else (if q < 21162241 then (q == 21127956) else (q == 21162241)))))) else (if q < 21392809 then (if q < 21282604 then (if q < 21275067 then (if q < 21224338 then (q == 21214316) else (q == 21224338)) else (if q < 21279059 then (q == 21275067) else (q == 21279059))) else (if q < 21350288 then (if q < 21349710 then (q == 21282604) else (q == 21349710)) else (if q < 21390702 then (q == 21350288) else (q == 21390702)))) else (if q < 21544847 then (if q < 21411546 then (if q < 21393604 then (q == 21392809) else (q == 21393604)) else (if q < 21458412 then (q == 21411546) else (q == 21458412))) else (if q < 21560800 then (if q < 21547457 then (q == 21544847) else (q == 21547457)) else (if q < 21563410 then (q == 21560800) else (if q < 21615141 then (q == 21563410) else (q == 21615141))))))) else (if q < 22150182 then (if q < 21844173 then (if q < 21723843 then (if q < 21714653 then (if q < 21649845 then (q == 21624746) else (q == 21649845)) else (if q < 21715231 then (q == 21714653) else (q == 21715231))) else (if q < 21804583 then (if q < 21785239 then (q == 21723843) else (q == 21785239)) else (if q < 21825653 then (q == 21804583) else (q == 21825653)))) else (if q < 21980084 then (if q < 21911883 then (if q < 21893941 then (q == 21844173) else (q == 21893941)) else (if q < 21977474 then (q == 21911883) else (q == 21977474))) else (if q < 22060275 then (if q < 22057373 then (q == 21980084) else (q == 22057373)) else (if q < 22134215 then (q == 22060275) else (if q < 22140344 then (q == 22134215) else (q == 22140344)))))) else (if q < 22397380 then (if q < 22278200 then (if q < 22177531 then (if q < 22177314 then (q == 22150182) else (q == 22177314)) else (if q < 22227471 then (q == 22177531) else (q == 22227471))) else (if q < 22294992 then (if q < 22294349 then (q == 22278200) else (q == 22294349)) else (if q < 22344727 then (q == 22294992) else (if q < 22362676 then (q == 22344727) else (q == 22362676))))) else (if q < 22573188 then (if q < 22461545 then (if q < 22405992 then (q == 22397380) else (q == 22405992)) else (if q < 22532774 then (q == 22461545) else (q == 22532774))) else (if q < 22662233 then (if q < 22610158 then (q == 22573188) else (q == 22610158)) else (if q < 22726976 then (q == 22662233) else (if q < 22727619 then (q == 22726976) else (q == 22727619))))))))) else (if q < 25110468 then (if q < 23792644 then (if q < 23246050 then (if q < 22925066 then (if q < 22859463 then (if q < 22807810 then (if q < 22797627 then (q == 22730521) else (q == 22797627)) else (if q < 22816364 then (q == 22807810) else (q == 22816364))) else (if q < 22906329 then (if q < 22897717 then (q == 22859463) else (q == 22897717)) else (if q < 22924849 then (q == 22906329) else (q == 22924849)))) else (if q < 23072663 then (if q < 23026659 then (if q < 22992764 then (q == 22925066) else (q == 22992764)) else (if q < 23041884 then (q == 23026659) else (q == 23041884))) else (if q < 23162570 then (if q < 23159960 then (q == 23072663) else (q == 23159960)) else (if q < 23181307 then (q == 23162570) else (if q < 23239859 then (q == 23181307) else (q == 23239859)))))) else (if q < 23474511 then (if q < 23316701 then (if q < 23290588 then (if q < 23248991 then (q == 23246050) else (q == 23248991)) else (if q < 23298125 then (q == 23290588) else (q == 23298125))) else (if q < 23359800 then (if q < 23357693 then (q == 23316701) else (q == 23357693)) else (if q < 23409768 then (q == 23359800) else (q == 23409768)))) else (if q < 23591737 then (if q < 23545162 then (if q < 23495355 then (q == 23474511) else (q == 23495355)) else (if q < 23582132 then (q == 23545162) else (q == 23582132))) else (if q < 23739400 then (if q < 23606998 then (q == 23591737) else (q == 23606998)) else (if q < 23740299 then (q == 23739400) else (if q < 23742909 then (q == 23740299) else (q == 23742909))))))) else (if q < 24489801 then (if q < 24107335 then (if q < 23927982 then (if q < 23909462 then (if q < 23820198 then (q == 23792644) else (q == 23820198)) else (if q < 23910105 then (q == 23909462) else (q == 23910105))) else (if q < 23930809 then (if q < 23928199 then (q == 23927982) else (q == 23928199)) else (if q < 24024364 then (q == 23930809) else (q == 24024364)))) else (if q < 24329667 then (if q < 24261340 then (if q < 24258438 then (q == 24107335) else (q == 24258438)) else (if q < 24264281 then (q == 24261340) else (q == 24264281))) else (if q < 24428536 then (if q < 24372983 then (q == 24329667) else (q == 24372983)) else (if q < 24431477 then (q == 24428536) else (if q < 24488902 then (q == 24431477) else (q == 24488902)))))) else (if q < 24764618 then (if q < 24656997 then (if q < 24540179 then (if q < 24507743 then (q == 24489801) else (q == 24507743)) else (if q < 24629224 then (q == 24540179) else (q == 24629224))) else (if q < 24693967 then (if q < 24678344 then (q == 24656997) else (q == 24678344)) else (if q < 24706513 then (q == 24693967) else (if q < 24746042 then (q == 24706513) else (q == 24746042))))) else (if q < 24940587 then (if q < 24921886 then (if q < 24900173 then (q == 24764618) else (q == 24900173)) else (if q < 24940370 then (q == 24921886) else (q == 24940370))) else (if q < 25008875 then (if q < 24943272 then (q == 24940587) else (q == 24943272)) else (if q < 25011816 then (q == 25008875) else (if q < 25039654 then (q == 25011816) else (q == 25039654)))))))) else (if q < 26418923 then (if q < 25706355 then (if q < 25332800 then (if q < 25236437 then (if q < 25187317 then (if q < 25182615 then (q == 25110468) else (q == 25182615)) else (if q < 25206850 then (q == 25187317) else (q == 25206850))) else (if q < 25265116 then (if q < 25257579 then (q == 25236437) else (q == 25257579)) else (if q < 25273728 then (q == 25265116) else (q == 25273728)))) else (if q < 25441502 then (if q < 25376759 then (if q < 25376116 then (q == 25332800) else (q == 25376116)) else (if q < 25440924 then (q == 25376759) else (q == 25440924))) else (if q < 25512153 then (if q < 25493577 then (q == 25441502) else (q == 25493577)) else (if q < 25671388 then (q == 25512153) else (if q < 25690807 then (q == 25671388) else (q == 25690807)))))) else (if q < 26021263 then (if q < 25876453 then (if q < 25815672 then (if q < 25787189 then (q == 25706355) else (q == 25787189)) else (if q < 25823209 then (q == 25815672) else (q == 25823209))) else (if q < 25934852 then (if q < 25912561 then (q == 25876453) else (q == 25912561)) else (if q < 25955660 then (q == 25934852) else (q == 25955660)))) else (if q < 26277504 then (if q < 26123651 then (if q < 26122856 then (q == 26021263) else (q == 26122856)) else (if q < 26126261 then (q == 26123651) else (q == 26126261))) else (if q < 26348090 then (if q < 26345188 then (q == 26277504) else (q == 26345188)) else (if q < 26369803 then (q == 26348090) else (if q < 26388504 then (q == 26369803) else (q == 26388504))))))) else (if q < 27024396 then (if q < 26703195 then (if q < 26474734 then (if q < 26455893 then (if q < 26453890 then (q == 26418923) else (q == 26453890)) else (if q < 26456792 then (q == 26455893) else (q == 26456792))) else (if q < 26623988 then (if q < 26515286 then (q == 26474734) else (q == 26515286)) else (if q < 26684354 then (q == 26623988) else (q == 26684354)))) else (if q < 26888841 then (if q < 26790322 then (if q < 26713033 then (q == 26703195) else (q == 26713033)) else (if q < 26835597 then (q == 26790322) else (q == 26835597))) else (if q < 26907578 then (if q < 26907361 then (q == 26888841) else (q == 26907361)) else (if q < 26998158 then (q == 26907578) else (if q < 27005695 then (q == 26998158) else (q == 27005695)))))) else (if q < 27468281 then (if q < 27203428 then (if q < 27117338 then (if q < 27095625 then (q == 27024396) else (q == 27095625)) else (if q < 27136039 then (q == 27117338) else (q == 27136039))) else (if q < 27360478 then (if q < 27271126 then (q == 27203428) else (q == 27271126)) else (if q < 27460568 then (q == 27360478) else (if q < 27465671 then (q == 27460568) else (q == 27465671))))) else (if q < 27636376 then (if q < 27527674 then (if q < 27469180 then (q == 27468281) else (q == 27469180)) else (if q < 27589510 then (q == 27527674) else (q == 27589510))) else (if q < 27722811 then (if q < 27638379 then (q == 27636376) else (q == 27638379)) else (if q < 27725421 then (q == 27722811) else (if q < 27802710 then (q == 27725421) else (q == 27802710)))))))))) else (if q < 35576266 then (if q < 31451692 then (if q < 29552090 then (if q < 28651345 then (if q < 28283514 then (if q < 28018661 then (if q < 27922651 then (if q < 27879552 then (q == 27866840) else (q == 27879552)) else (if q < 28018083 then (q == 27922651) else (q == 28018083))) else (if q < 28108013 then (if q < 28089847 then (q == 28018661) else (q == 28089847)) else (if q < 28215816 then (q == 28108013) else (q == 28215816)))) else (if q < 28453612 then (if q < 28355495 then (if q < 28312179 then (q == 28283514) else (q == 28312179)) else (if q < 28385914 then (q == 28355495) else (q == 28385914))) else (if q < 28472956 then (if q < 28472313 then (q == 28453612) else (q == 28472313)) else (if q < 28648157 then (q == 28472956) else (if q < 28650767 then (q == 28648157) else (q == 28650767)))))) else (if q < 29201147 then (if q < 28991387 then (if q < 28802588 then (if q < 28670186 then (q == 28651345) else (q == 28670186)) else (if q < 28913588 then (q == 28802588) else (q == 28913588))) else (if q < 29031049 then (if q < 28994328 then (q == 28991387) else (q == 28994328)) else (if q < 29103030 then (q == 29031049) else (q == 29103030)))) else (if q < 29398302 then (if q < 29219848 then (if q < 29218949 then (q == 29201147) else (q == 29218949)) else (if q < 29327469 then (q == 29219848) else (q == 29327469))) else (if q < 29484737 then (if q < 29466000 then (q == 29398302) else (q == 29466000)) else (if q < 29494665 then (q == 29484737) else (if q < 29549480 then (q == 29494665) else (q == 29549480))))))) else (if q < 30439304 then (if q < 30003775 then (if q < 29769701 then (if q < 29663733 then (if q < 29661123 then (q == 29552090) else (q == 29661123)) else (if q < 29673319 then (q == 29663733) else (q == 29673319))) else (if q < 29917364 then (if q < 29833831 then (q == 29769701) else (q == 29833831)) else (if q < 29985074 then (q == 29917364) else (q == 29985074)))) else (if q < 30234239 then (if q < 30096074 then (if q < 30075004 then (q == 30003775) else (q == 30075004)) else (if q < 30213535 then (q == 30096074) else (q == 30213535))) else (if q < 30299625 then (if q < 30250505 then (q == 30234239) else (q == 30250505)) else (if q < 30327794 then (q == 30299625) else (if q < 30401435 then (q == 30327794) else (q == 30401435)))))) else (if q < 30981774 then (if q < 30731966 then (if q < 30666866 then (if q < 30561868 then (q == 30439304) else (q == 30561868)) else (if q < 30685707 then (q == 30666866) else (q == 30685707))) else (if q < 30843609 then (if q < 30734576 then (q == 30731966) else (q == 30734576)) else (if q < 30846219 then (q == 30843609) else (if q < 30932654 then (q == 30846219) else (q == 30932654))))) else (if q < 31099850 then (if q < 30998040 then (if q < 30997397 then (q == 30981774) else (q == 30997397)) else (if q < 31078137 then (q == 30998040) else (q == 31078137))) else (if q < 31186839 then (if q < 31185940 then (q == 31099850) else (q == 31185940)) else (if q < 31414401 then (q == 31186839) else (if q < 31432991 then (q == 31414401) else (q == 31432991)))))))) else (if q < 33211008 then (if q < 32201230 then (if q < 31747542 then (if q < 31568546 then (if q < 31510280 then (if q < 31482111 then (q == 31451692) else (q == 31482111)) else (if q < 31561009 then (q == 31510280) else (q == 31561009))) else (if q < 31744354 then (if q < 31680189 then (q == 31568546) else (q == 31680189)) else (if q < 31744932 then (q == 31744354) else (q == 31744932)))) else (if q < 32090525 then (if q < 32001173 then (if q < 31849352 then (q == 31747542) else (q == 31849352)) else (if q < 32009785 then (q == 32001173) else (q == 32009785))) else (if q < 32180526 then (if q < 32179883 then (q == 32090525) else (q == 32179883)) else (if q < 32198328 then (q == 32180526) else (if q < 32199227 then (q == 32198328) else (q == 32199227)))))) else (if q < 32757320 then (if q < 32580934 then (if q < 32429691 then (if q < 32368426 then (q == 32201230) else (q == 32368426)) else (if q < 32528859 then (q == 32429691) else (q == 32528859))) else (if q < 32633857 then (if q < 32596887 then (q == 32580934) else (q == 32596887)) else (if q < 32652698 then (q == 32633857) else (q == 32652698)))) else (if q < 33013561 then (if q < 32930028 then (if q < 32927418 then (q == 32757320) else (q == 32927418)) else (if q < 32948765 then (q == 32930028) else (q == 32948765))) else (if q < 33183659 then (if q < 33016463 then (q == 33013561) else (q == 33016463)) else (if q < 33192271 then (q == 33183659) else (if q < 33210791 then (q == 33192271) else (q == 33210791))))))) else (if q < 34393780 then (if q < 33816343 then (if q < 33643635 then (if q < 33380814 then (if q < 33213618 then (q == 33211008) else (q == 33213618)) else (if q < 33381392 then (q == 33380814) else (q == 33381392))) else (if q < 33711345 then (if q < 33646245 then (q == 33643635) else (q == 33646245)) else (if q < 33763998 then (q == 33711345) else (q == 33763998)))) else (if q < 34028851 then (if q < 33961153 then (if q < 33939806 then (q == 33816343) else (q == 33939806)) else (if q < 33976776 then (q == 33961153) else (q == 33976776))) else (if q < 34196047 then (if q < 34057516 then (q == 34028851) else (q == 34057516)) else (if q < 34282137 then (q == 34196047) else (if q < 34393277 then (q == 34282137) else (q == 34393277)))))) else (if q < 34828731 then (if q < 34615609 then (if q < 34547925 then (if q < 34396682 then (q == 34393780) else (q == 34396682)) else (if q < 34563878 then (q == 34547925) else (q == 34563878))) else (if q < 34724311 then (if q < 34658925 then (q == 34615609) else (q == 34658925)) else (if q < 34776386 then (q == 34724311) else (if q < 34826121 then (q == 34776386) else (q == 34826121))))) else (if q < 35294817 then (if q < 34980552 then (if q < 34964286 then (q == 34828731) else (q == 34964286)) else (if q < 35159262 then (q == 34980552) else (q == 35159262))) else (if q < 35406460 then (if q < 35297427 then (q == 35294817) else (q == 35297427)) else (if q < 35409070 then (q == 35406460) else (if q < 35464623 then (q == 35409070) else (q == 35464623))))))))) else (if q < 42781019 then (if q < 38758898 then (if q < 36912540 then (if q < 36073131 then (if q < 35798095 then (if q < 35727444 then (if q < 35662701 then (q == 35576266) else (q == 35662701)) else (if q < 35730054 then (q == 35727444) else (q == 35730054))) else (if q < 35995842 then (if q < 35906797 then (q == 35798095) else (q == 35906797)) else (if q < 36044962 then (q == 35995842) else (q == 36044962)))) else (if q < 36477589 then (if q < 36307205 then (if q < 36163038 then (q == 36073131) else (q == 36163038)) else (if q < 36412203 then (q == 36307205) else (q == 36412203))) else (if q < 36742734 then (if q < 36739832 then (q == 36477589) else (q == 36739832)) else (if q < 36743377 then (q == 36742734) else (if q < 36909930 then (q == 36743377) else (q == 36909930)))))) else (if q < 37755122 then (if q < 37490269 then (if q < 37159738 then (if q < 36931277 then (q == 36912540) else (q == 36931277)) else (if q < 37489370 then (q == 37159738) else (q == 37489370))) else (if q < 37660075 then (if q < 37492879 then (q == 37490269) else (q == 37492879)) else (if q < 37746510 then (q == 37660075) else (q == 37746510)))) else (if q < 38379194 then (if q < 37943665 then (if q < 37922318 then (q == 37755122) else (q == 37922318)) else (if q < 38274196 then (q == 37943665) else (q == 38274196))) else (if q < 38502657 then (if q < 38501758 then (q == 38379194) else (q == 38501758)) else (if q < 38671856 then (q == 38502657) else (if q < 38706823 then (q == 38671856) else (q == 38706823))))))) else (if q < 40585567 then (if q < 39722113 then (if q < 39388972 then (if q < 38956128 then (if q < 38937287 then (q == 38758898) else (q == 38937287)) else (if q < 39126729 then (q == 38956128) else (q == 39126729))) else (if q < 39684244 then (if q < 39391582 then (q == 39388972) else (q == 39391582)) else (if q < 39684822 then (q == 39684244) else (q == 39684822)))) else (if q < 40119773 then (if q < 39949675 then (if q < 39889309 then (q == 39722113) else (q == 39889309)) else (if q < 40027474 then (q == 39949675) else (q == 40027474))) else (if q < 40360946 then (if q < 40139117 then (q == 40119773) else (q == 40139117)) else (if q < 40468749 then (q == 40360946) else (if q < 40469648 then (q == 40468749) else (q == 40469648)))))) else (if q < 41768053 then (if q < 41132161 then (if q < 40725889 then (if q < 40697210 then (q == 40585567) else (q == 40697210)) else (if q < 40867308 then (q == 40725889) else (q == 40867308))) else (if q < 41472781 then (if q < 41283982 then (q == 41132161) else (q == 41283982)) else (if q < 41475391 then (q == 41472781) else (if q < 41651235 then (q == 41475391) else (q == 41651235))))) else (if q < 42222926 then (if q < 41916666 then (if q < 41879696 then (q == 41768053) else (q == 41879696)) else (if q < 42033484 then (q == 41916666) else (q == 42033484))) else (if q < 42485169 then (if q < 42466468 then (q == 42222926) else (q == 42466468)) else (if q < 42552558 then (q == 42485169) else (if q < 42664201 then (q == 42552558) else (q == 42664201)))))))) else (if q < 47662003 then (if q < 45010253 then (if q < 43963505 then (if q < 43564946 then (if q < 43215970 then (if q < 43099152 then (q == 42781019) else (q == 43099152)) else (if q < 43234707 then (q == 43215970) else (q == 43234707))) else (if q < 43735044 then (if q < 43667334 then (q == 43564946) else (q == 43667334)) else (if q < 43846687 then (q == 43735044) else (q == 43846687)))) else (if q < 44679722 then (if q < 44247095 then (if q < 44000475 then (q == 43963505) else (q == 44000475)) else (if q < 44452160 then (q == 44247095) else (q == 44452160))) else (if q < 44747432 then (if q < 44682624 then (q == 44679722) else (q == 44682624)) else (if q < 44748010 then (q == 44747432) else (if q < 44849820 then (q == 44748010) else (q == 44849820)))))) else (if q < 46192739 then (if q < 45695012 then (if q < 45182961 then (if q < 45012863 then (q == 45010253) else (q == 45012863)) else (if q < 45430159 then (q == 45182961) else (q == 45430159))) else (if q < 45862208 then (if q < 45760398 then (q == 45695012) else (q == 45760398)) else (if q < 45930496 then (q == 45862208) else (q == 45930496)))) else (if q < 46442547 then (if q < 46214086 then (if q < 46195349 then (q == 46192739) else (q == 46195349)) else (if q < 46330904 then (q == 46214086) else (q == 46330904))) else (if q < 46763531 then (if q < 46646713 then (q == 46442547) else (q == 46646713)) else (if q < 46942884 then (q == 46763531) else (if q < 47029319 then (q == 46942884) else (q == 47029319))))))) else (if q < 50925396 then (if q < 49310283 then (if q < 48297895 then (if q < 47829199 then (if q < 47778821 then (q == 47662003) else (q == 47778821)) else (if q < 47946017 then (q == 47829199) else (q == 47946017))) else (if q < 48526356 then (if q < 48409538 then (q == 48297895) else (q == 48409538)) else (if q < 48730522 then (q == 48526356) else (q == 48730522)))) else (if q < 49913008 then (if q < 49742910 then (if q < 49412671 then (q == 49310283) else (q == 49412671)) else (if q < 49745812 then (q == 49742910) else (q == 49745812))) else (if q < 50493347 then (if q < 50425059 then (q == 49913008) else (q == 50425059)) else (if q < 50755590 then (q == 50493347) else (if q < 50758200 then (q == 50755590) else (q == 50758200)))))) else (if q < 56046340 then (if q < 52950143 then (if q < 52392050 then (if q < 51505735 then (q == 50925396) else (q == 51505735)) else (if q < 52508868 then (q == 52392050) else (q == 52508868))) else (if q < 54475859 then (if q < 54132629 then (q == 52950143) else (q == 54132629)) else (if q < 55033952 then (q == 54475859) else (if q < 55488247 then (q == 55033952) else (q == 55488247))))) else (if q < 58695480 then (if q < 57228826 then (if q < 56216438 then (q == 56046340) else (q == 56216438)) else (if q < 58013331 then (q == 57228826) else (q == 58013331))) else (if q < 60779289 then (if q < 59195817 then (q == 58695480) else (q == 59195817)) else (if q < 61791677 then (q == 60779289) else (if q < 63758668 then (q == 61791677) else (q == 63758668)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 250673443 19071070 hit5) (upCost.drop 0) 5 77276970 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 15) 2 63758668 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 15) 1 44226715 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 14) 2 63758668 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 63758668 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 63758668 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 14) 1 44526234 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 13) 2 63758668 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 63758668 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 63758668 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 13) 1 45017687 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 12) 2 63758668 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 63758668 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 63758668 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 12) 1 45563023 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 11) 2 63758668 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 63758668 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 63758668 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 11) 1 45757429 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 10) 2 63758668 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 63758668 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 63758668 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 10) 1 46830680 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 9) 2 63758668 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 63758668 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 63758668 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 9) 1 47066616 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 8) 2 63758668 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 63758668 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 63758668 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 8) 1 47560993 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 7) 2 63758668 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 63758668 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 63758668 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 7) 1 47819746 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 6) 2 63758668 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 63758668 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 63758668 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 6) 1 49544247 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 5) 2 63758668 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 63758668 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 63758668 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 5) 1 51589472 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 4) 2 63758668 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 63758668 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 63758668 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 4) 1 52348907 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 3) 2 63758668 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 63758668 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 63758668 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 3) 1 52743993 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 2) 2 63758668 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 63758668 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 63758668 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 2) 1 53565814 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 1) 2 63758668 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 63758668 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 63758668 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 1) 1 54880452 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 63758668 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 2 63758668 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 2 63758668 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250673443 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250673443 96348040 2 5 19071070 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8878216,10192854] : List ℕ).toFinset downCost.toFinset 2 10192854 19071070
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := SparseExchangePoints.answer
