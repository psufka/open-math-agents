import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 254774434+92247049 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29542644 then (if q < 24930058 then (if q < 22904704 then (if q < 22176513 then (if q < 21686198 then (if q < 21392586 then (if q < 21275768 then (if q < 21275125 then (q == 21231809) else (q == 21275125)) else (if q < 21339933 then (q == 21275768) else (if q < 21340511 then (q == 21339933) else (q == 21340511)))) else (if q < 21570397 then (if q < 21411162 then (q == 21392586) else (q == 21411162)) else (if q < 21589816 then (q == 21570397) else (if q < 21605364 then (q == 21589816) else (q == 21605364))))) else (if q < 21833861 then (if q < 21722218 then (if q < 21714681 then (q == 21686198) else (q == 21714681)) else (if q < 21775462 then (q == 21722218) else (if q < 21811570 then (q == 21775462) else (q == 21811570)))) else (if q < 22021865 then (if q < 21854669 then (q == 21833861) else (if q < 21920272 then (q == 21854669) else (q == 21920272))) else (if q < 22022660 then (q == 22021865) else (if q < 22025270 then (q == 22022660) else (q == 22025270)))))) else (if q < 22414295 then (if q < 22317932 then (if q < 22247099 then (if q < 22244197 then (q == 22176513) else (q == 22244197)) else (if q < 22268812 then (q == 22247099) else (if q < 22287513 then (q == 22268812) else (q == 22287513)))) else (if q < 22354902 then (if q < 22352899 then (q == 22317932) else (q == 22352899)) else (if q < 22355801 then (q == 22354902) else (if q < 22373743 then (q == 22355801) else (q == 22373743))))) else (if q < 22689331 then (if q < 22583363 then (if q < 22522997 then (q == 22414295) else (q == 22522997)) else (if q < 22602204 then (q == 22583363) else (if q < 22612042 then (q == 22602204) else (q == 22612042)))) else (if q < 22806370 then (if q < 22734606 then (q == 22689331) else (if q < 22787850 then (q == 22734606) else (q == 22787850))) else (if q < 22806587 then (q == 22806370) else (if q < 22897167 then (q == 22806587) else (q == 22897167))))))) else (if q < 23821660 then (if q < 23367290 then (if q < 23102437 then (if q < 22994634 then (if q < 22923405 then (q == 22904704) else (q == 22923405)) else (if q < 23016347 then (q == 22994634) else (if q < 23035048 then (q == 23016347) else (q == 23035048)))) else (if q < 23259487 then (if q < 23170135 then (q == 23102437) else (q == 23170135)) else (if q < 23359577 then (q == 23259487) else (if q < 23364680 then (q == 23359577) else (q == 23364680))))) else (if q < 23537388 then (if q < 23426683 then (if q < 23368189 then (q == 23367290) else (q == 23368189)) else (if q < 23488519 then (q == 23426683) else (if q < 23535385 then (q == 23488519) else (q == 23535385)))) else (if q < 23701719 then (if q < 23621820 then (q == 23537388) else (if q < 23624430 then (q == 23621820) else (q == 23624430))) else (if q < 23765849 then (q == 23701719) else (if q < 23778561 then (q == 23765849) else (q == 23778561)))))) else (if q < 24352621 then (if q < 24114825 then (if q < 23917670 then (if q < 23917092 then (q == 23821660) else (q == 23917092)) else (if q < 23988856 then (q == 23917670) else (if q < 24007022 then (q == 23988856) else (q == 24007022)))) else (if q < 24211188 then (if q < 24182523 then (q == 24114825) else (q == 24182523)) else (if q < 24254504 then (q == 24211188) else (if q < 24284923 then (q == 24254504) else (q == 24284923))))) else (if q < 24550354 then (if q < 24371965 then (if q < 24371322 then (q == 24352621) else (q == 24371322)) else (if q < 24547166 then (q == 24371965) else (if q < 24549776 then (q == 24547166) else (q == 24549776)))) else (if q < 24812597 then (if q < 24569195 then (q == 24550354) else (if q < 24701597 then (q == 24569195) else (q == 24701597))) else (if q < 24890396 then (q == 24812597) else (if q < 24893337 then (q == 24890396) else (q == 24893337)))))))) else (if q < 27084949 then (if q < 25995083 then (if q < 25448489 then (if q < 25226478 then (if q < 25100156 then (if q < 25002039 then (q == 24930058) else (q == 25002039)) else (if q < 25117958 then (q == 25100156) else (if q < 25118857 then (q == 25117958) else (q == 25118857)))) else (if q < 25365009 then (if q < 25297311 then (q == 25226478) else (q == 25297311)) else (if q < 25383746 then (q == 25365009) else (if q < 25393674 then (q == 25383746) else (q == 25393674))))) else (if q < 25668710 then (if q < 25560132 then (if q < 25451099 then (q == 25448489) else (q == 25451099)) else (if q < 25562742 then (q == 25560132) else (if q < 25572328 then (q == 25562742) else (q == 25572328)))) else (if q < 25884083 then (if q < 25732840 then (q == 25668710) else (if q < 25816373 then (q == 25732840) else (q == 25816373))) else (if q < 25902784 then (q == 25884083) else (if q < 25974013 then (q == 25902784) else (q == 25974013)))))) else (if q < 26584716 then (if q < 26226803 then (if q < 26133248 then (if q < 26112544 then (q == 25995083) else (q == 26112544)) else (if q < 26149514 then (q == 26133248) else (if q < 26198634 then (q == 26149514) else (q == 26198634)))) else (if q < 26338313 then (if q < 26300444 then (q == 26226803) else (q == 26300444)) else (if q < 26460877 then (q == 26338313) else (if q < 26565875 then (q == 26460877) else (q == 26565875))))) else (if q < 26831663 then (if q < 26633585 then (if q < 26630975 then (q == 26584716) else (q == 26630975)) else (if q < 26742618 then (q == 26633585) else (if q < 26745228 then (q == 26742618) else (q == 26745228)))) else (if q < 26897049 then (if q < 26880783 then (q == 26831663) else (if q < 26896406 then (q == 26880783) else (q == 26896406))) else (if q < 26977146 then (q == 26897049) else (if q < 26998859 then (q == 26977146) else (q == 26998859))))))) else (if q < 28100239 then (if q < 27643363 then (if q < 27381120 then (if q < 27313410 then (if q < 27085848 then (q == 27084949) else (q == 27085848)) else (if q < 27332000 then (q == 27313410) else (if q < 27350701 then (q == 27332000) else (q == 27350701)))) else (if q < 27460018 then (if q < 27409289 then (q == 27381120) else (q == 27409289)) else (if q < 27467555 then (q == 27460018) else (if q < 27579198 then (q == 27467555) else (q == 27579198))))) else (if q < 27908794 then (if q < 27646551 then (if q < 27643941 then (q == 27643363) else (q == 27643941)) else (if q < 27748361 then (q == 27646551) else (if q < 27900182 then (q == 27748361) else (q == 27900182)))) else (if q < 28079535 then (if q < 27989534 then (q == 27908794) else (if q < 28078892 then (q == 27989534) else (q == 28078892))) else (if q < 28097337 then (q == 28079535) else (if q < 28098236 then (q == 28097337) else (q == 28098236)))))) else (if q < 28829037 then (if q < 28495896 then (if q < 28328700 then (if q < 28267435 then (q == 28100239) else (q == 28267435)) else (if q < 28427868 then (q == 28328700) else (if q < 28479943 then (q == 28427868) else (q == 28479943)))) else (if q < 28551707 then (if q < 28532866 then (q == 28495896) else (q == 28532866)) else (if q < 28656329 then (q == 28551707) else (if q < 28826427 then (q == 28656329) else (q == 28826427))))) else (if q < 29091280 then (if q < 28912570 then (if q < 28847774 then (q == 28829037) else (q == 28847774)) else (if q < 28915472 then (q == 28912570) else (if q < 29082668 then (q == 28915472) else (q == 29082668)))) else (if q < 29112627 then (if q < 29109800 then (q == 29091280) else (if q < 29110017 then (q == 29109800) else (q == 29110017))) else (if q < 29279823 then (q == 29112627) else (if q < 29280401 then (q == 29279823) else (q == 29280401))))))))) else (if q < 36624898 then (if q < 32311212 then (if q < 30725130 then (if q < 30095056 then (if q < 29838815 then (if q < 29610354 then (if q < 29545254 then (q == 29542644) else (q == 29545254)) else (if q < 29663007 then (q == 29610354) else (if q < 29715352 then (q == 29663007) else (q == 29715352)))) else (if q < 29875785 then (if q < 29860162 then (q == 29838815) else (q == 29860162)) else (if q < 29927860 then (q == 29875785) else (if q < 29956525 then (q == 29927860) else (q == 29956525))))) else (if q < 30446934 then (if q < 30292286 then (if q < 30181146 then (q == 30095056) else (q == 30181146)) else (if q < 30292789 then (q == 30292286) else (if q < 30295691 then (q == 30292789) else (q == 30295691)))) else (if q < 30557934 then (if q < 30462887 then (q == 30446934) else (if q < 30514618 then (q == 30462887) else (q == 30514618))) else (if q < 30623320 then (q == 30557934) else (if q < 30675395 then (q == 30623320) else (q == 30675395)))))) else (if q < 31475275 then (if q < 31193826 then (if q < 30863295 then (if q < 30727740 then (q == 30725130) else (q == 30727740)) else (if q < 30879561 then (q == 30863295) else (if q < 31058271 then (q == 30879561) else (q == 31058271)))) else (if q < 31305469 then (if q < 31196436 then (q == 31193826) else (q == 31196436)) else (if q < 31308079 then (q == 31305469) else (if q < 31363632 then (q == 31308079) else (q == 31363632))))) else (if q < 31805806 then (if q < 31626453 then (if q < 31561710 then (q == 31475275) else (q == 31561710)) else (if q < 31629063 then (q == 31626453) else (if q < 31697104 then (q == 31629063) else (q == 31697104)))) else (if q < 31972140 then (if q < 31894851 then (q == 31805806) else (if q < 31943971 then (q == 31894851) else (q == 31943971))) else (if q < 32062047 then (q == 31972140) else (if q < 32206214 then (q == 32062047) else (q == 32206214))))))) else (if q < 34570865 then (if q < 33389278 then (if q < 32808939 then (if q < 32638841 then (if q < 32376598 then (q == 32311212) else (q == 32376598)) else (if q < 32641743 then (q == 32638841) else (if q < 32642386 then (q == 32641743) else (q == 32642386)))) else (if q < 32830286 then (if q < 32811549 then (q == 32808939) else (q == 32811549)) else (if q < 33058747 then (q == 32830286) else (if q < 33388379 then (q == 33058747) else (q == 33388379))))) else (if q < 33821327 then (if q < 33559084 then (if q < 33391888 then (q == 33389278) else (q == 33391888)) else (if q < 33645519 then (q == 33559084) else (if q < 33654131 then (q == 33645519) else (q == 33654131)))) else (if q < 34278203 then (if q < 33842674 then (q == 33821327) else (if q < 34173205 then (q == 33842674) else (q == 34173205))) else (if q < 34400767 then (q == 34278203) else (if q < 34401666 then (q == 34400767) else (q == 34401666)))))) else (if q < 35621122 then (if q < 35025738 then (if q < 34657907 then (if q < 34605832 then (q == 34570865) else (q == 34605832)) else (if q < 34836296 then (q == 34657907) else (if q < 34855137 then (q == 34836296) else (q == 34855137)))) else (if q < 35290591 then (if q < 35287981 then (q == 35025738) else (q == 35287981)) else (if q < 35583253 then (q == 35290591) else (if q < 35583831 then (q == 35583253) else (q == 35583831))))) else (if q < 36038126 then (if q < 35848684 then (if q < 35788318 then (q == 35621122) else (q == 35788318)) else (if q < 35926483 then (q == 35848684) else (if q < 36018782 then (q == 35926483) else (q == 36018782)))) else (if q < 36368657 then (if q < 36259955 then (q == 36038126) else (if q < 36367758 then (q == 36259955) else (q == 36367758))) else (if q < 36484576 then (q == 36368657) else (if q < 36596219 then (q == 36484576) else (q == 36596219)))))))) else (if q < 42094358 then (if q < 39566343 then (if q < 37932493 then (if q < 37374400 then (if q < 37031170 then (if q < 36766317 then (q == 36624898) else (q == 36766317)) else (if q < 37182991 then (q == 37031170) else (if q < 37371790 then (q == 37182991) else (q == 37371790)))) else (if q < 37667062 then (if q < 37550244 then (q == 37374400) else (q == 37550244)) else (if q < 37778705 then (q == 37667062) else (if q < 37815675 then (q == 37778705) else (q == 37815675))))) else (if q < 38563210 then (if q < 38365477 then (if q < 38121935 then (q == 37932493) else (q == 38121935)) else (if q < 38384178 then (q == 38365477) else (if q < 38451567 then (q == 38384178) else (q == 38451567)))) else (if q < 39114979 then (if q < 38680028 then (q == 38563210) else (if q < 38998161 then (q == 38680028) else (q == 38998161))) else (if q < 39133716 then (q == 39114979) else (if q < 39463955 then (q == 39133716) else (q == 39463955)))))) else (if q < 40647019 then (if q < 40146104 then (if q < 39745696 then (if q < 39634053 then (q == 39566343) else (q == 39634053)) else (if q < 39862514 then (q == 39745696) else (if q < 39899484 then (q == 39862514) else (q == 39899484)))) else (if q < 40578731 then (if q < 40351169 then (q == 40146104) else (q == 40351169)) else (if q < 40581633 then (q == 40578731) else (if q < 40646441 then (q == 40581633) else (q == 40646441))))) else (if q < 41329168 then (if q < 40909262 then (if q < 40748829 then (q == 40647019) else (q == 40748829)) else (if q < 40911872 then (q == 40909262) else (if q < 41081970 then (q == 40911872) else (q == 41081970)))) else (if q < 41761217 then (if q < 41594021 then (q == 41329168) else (if q < 41659407 then (q == 41594021) else (q == 41659407))) else (if q < 41829505 then (q == 41761217) else (if q < 42091748 then (q == 41829505) else (q == 42091748))))))) else (if q < 46324068 then (if q < 43728208 then (if q < 42662540 then (if q < 42229913 then (if q < 42113095 then (q == 42094358) else (q == 42113095)) else (if q < 42341556 then (q == 42229913) else (if q < 42545722 then (q == 42341556) else (q == 42545722)))) else (if q < 42928328 then (if q < 42841893 then (q == 42662540) else (q == 42841893)) else (if q < 43561012 then (q == 42928328) else (if q < 43677830 then (q == 43561012) else (q == 43677830))))) else (if q < 44629531 then (if q < 44196904 then (if q < 43845026 then (q == 43728208) else (q == 43845026)) else (if q < 44308547 then (q == 44196904) else (if q < 44425365 then (q == 44308547) else (q == 44425365)))) else (if q < 45641919 then (if q < 45209292 then (q == 44629531) else (if q < 45311680 then (q == 45209292) else (q == 45311680))) else (if q < 45644821 then (q == 45641919) else (if q < 45812017 then (q == 45644821) else (q == 45812017)))))) else (if q < 50932961 then (if q < 47404744 then (if q < 46654599 then (if q < 46392356 then (q == 46324068) else (q == 46392356)) else (if q < 46657209 then (q == 46654599) else (if q < 46824405 then (q == 46657209) else (q == 46824405)))) else (if q < 48849152 then (if q < 48291059 then (q == 47404744) else (if q < 48407877 then (q == 48291059) else (q == 48407877))) else (if q < 50031638 then (q == 48849152) else (if q < 50374868 then (q == 50031638) else (q == 50374868))))) else (if q < 53912340 then (if q < 51945349 then (if q < 51387256 then (q == 50932961) else (q == 51387256)) else (if q < 52115447 then (q == 51945349) else (if q < 53127835 then (q == 52115447) else (q == 53127835)))) else (if q < 56678298 then (if q < 54594489 then (q == 53912340) else (if q < 55094826 then (q == 54594489) else (q == 55094826))) else (if q < 57690686 then (q == 56678298) else (if q < 59657677 then (q == 57690686) else (q == 59657677))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 254774434 21207529 hit5) (upCost.drop 0) 5 71039520 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 14) 2 59657677 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 14) 1 40125724 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 13) 2 59657677 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 59657677 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 59657677 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 13) 1 40425243 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 12) 2 59657677 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 59657677 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 59657677 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 12) 1 40916696 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 11) 2 59657677 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 59657677 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 59657677 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 11) 1 41462032 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 10) 2 59657677 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 59657677 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 59657677 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 10) 1 41656438 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 9) 2 59657677 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 59657677 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 59657677 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 9) 1 42729689 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 8) 2 59657677 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 59657677 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 59657677 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 8) 1 42965625 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 7) 2 59657677 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 59657677 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 59657677 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 7) 1 43460002 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 2 59657677 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 59657677 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 59657677 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 6) 1 43718755 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 2 59657677 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 59657677 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 59657677 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 5) 1 45443256 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 4) 2 59657677 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 59657677 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 59657677 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 4) 1 47488481 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 3) 2 59657677 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 59657677 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 59657677 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 3) 1 48247916 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 2) 2 59657677 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 59657677 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 59657677 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 2) 1 48643002 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 1) 2 59657677 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 59657677 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 59657677 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 1) 1 49464823 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 59657677 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 2 59657677 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 2 59657677 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 254774434 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 254774434 92247049 2 5 21207529 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([10192854,11014675] : List ℕ).toFinset downCost.toFinset 2 11014675 21207529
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := SparseExchangePoints.answer
