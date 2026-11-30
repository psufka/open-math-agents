import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 251775168+95246315 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 27892603 then (if q < 22641184 then (if q < 20622118 then (if q < 19711540 then (if q < 19425807 then (if q < 19276011 then (if q < 19108598 then (if q < 19092666 then (q == 19081466) else (if q < 19100203 then (q == 19092666) else (q == 19100203))) else (if q < 19174201 then (if q < 19108815 then (q == 19108598) else (q == 19108815)) else (if q < 19235597 then (q == 19174201) else (q == 19235597)))) else (if q < 19298040 then (if q < 19278696 then (if q < 19276589 then (q == 19276011) else (q == 19276589)) else (if q < 19279199 then (q == 19278696) else (q == 19279199))) else (if q < 19347240 then (if q < 19344299 then (q == 19298040) else (q == 19344299)) else (if q < 19375078 then (q == 19347240) else (q == 19375078))))) else (if q < 19593003 then (if q < 19510633 then (if q < 19433344 then (if q < 19430442 then (q == 19425807) else (q == 19430442)) else (if q < 19501028 then (q == 19433344) else (q == 19501028))) else (if q < 19541442 then (if q < 19518039 then (q == 19510633) else (q == 19518039)) else (if q < 19544987 then (q == 19541442) else (q == 19544987)))) else (if q < 19622276 then (if q < 19609152 then (if q < 19600540 then (q == 19593003) else (q == 19600540)) else (if q < 19609730 then (q == 19609152) else (q == 19609730))) else (if q < 19661805 then (if q < 19627672 then (q == 19622276) else (q == 19627672)) else (if q < 19690470 then (q == 19661805) else (q == 19690470)))))) else (if q < 20247985 then (if q < 19955323 then (if q < 19856350 then (if q < 19829001 then (if q < 19712183 then (q == 19711540) else (q == 19712183)) else (if q < 19856133 then (q == 19829001) else (q == 19856133))) else (if q < 19943260 then (if q < 19865971 then (q == 19856350) else (q == 19865971)) else (if q < 19952713 then (q == 19943260) else (q == 19952713)))) else (if q < 20122613 then (if q < 20060516 then (if q < 20026231 then (q == 19955323) else (q == 20026231)) else (if q < 20112591 then (q == 20060516) else (q == 20112591))) else (if q < 20177334 then (if q < 20173342 then (q == 20122613) else (q == 20173342)) else (if q < 20180879 then (q == 20177334) else (q == 20180879))))) else (if q < 20445732 then (if q < 20291879 then (if q < 20288977 then (if q < 20248563 then (q == 20247985) else (q == 20248563)) else (if q < 20291084 then (q == 20288977) else (q == 20291084))) else (if q < 20356687 then (if q < 20309821 then (q == 20291879) else (q == 20309821)) else (if q < 20443122 then (q == 20356687) else (q == 20443122)))) else (if q < 20523021 then (if q < 20461685 then (if q < 20459075 then (q == 20445732) else (q == 20459075)) else (if q < 20513416 then (q == 20461685) else (q == 20513416))) else (if q < 20612928 then (if q < 20548120 then (q == 20523021) else (q == 20548120)) else (if q < 20613506 then (q == 20612928) else (q == 20613506))))))) else (if q < 21695902 then (if q < 21125746 then (if q < 20878359 then (if q < 20742448 then (if q < 20702858 then (if q < 20683514 then (q == 20622118) else (q == 20683514)) else (if q < 20723928 then (q == 20702858) else (q == 20723928))) else (if q < 20810158 then (if q < 20792216 then (q == 20742448) else (q == 20792216)) else (if q < 20875749 then (q == 20810158) else (q == 20875749)))) else (if q < 21038619 then (if q < 20958550 then (if q < 20955648 then (q == 20878359) else (q == 20955648)) else (if q < 21032490 then (q == 20958550) else (q == 21032490))) else (if q < 21075589 then (if q < 21048457 then (q == 21038619) else (q == 21048457)) else (if q < 21075806 then (q == 21075589) else (q == 21075806))))) else (if q < 21359820 then (if q < 21243002 then (if q < 21192624 then (if q < 21176475 then (q == 21125746) else (q == 21176475)) else (if q < 21193267 then (q == 21192624) else (q == 21193267))) else (if q < 21295655 then (if q < 21260951 then (q == 21243002) else (q == 21260951)) else (if q < 21304267 then (q == 21295655) else (q == 21304267)))) else (if q < 21560508 then (if q < 21471463 then (if q < 21431049 then (q == 21359820) else (q == 21431049)) else (if q < 21508433 then (q == 21471463) else (q == 21508433))) else (if q < 21625894 then (if q < 21625251 then (q == 21560508) else (q == 21625251)) else (if q < 21628796 then (q == 21625894) else (q == 21628796)))))) else (if q < 22144325 then (if q < 21891039 then (if q < 21795992 then (if q < 21714639 then (if q < 21706085 then (q == 21695902) else (q == 21706085)) else (if q < 21757738 then (q == 21714639) else (q == 21757738))) else (if q < 21823124 then (if q < 21804604 then (q == 21795992) else (q == 21804604)) else (if q < 21823341 then (q == 21823124) else (q == 21823341)))) else (if q < 22058235 then (if q < 21940159 then (if q < 21924934 then (q == 21891039) else (q == 21924934)) else (if q < 21970938 then (q == 21940159) else (q == 21970938))) else (if q < 22079582 then (if q < 22060845 then (q == 22058235) else (q == 22060845)) else (if q < 22138134 then (q == 22079582) else (q == 22138134))))) else (if q < 22372786 then (if q < 22214976 then (if q < 22188863 then (if q < 22147266 then (q == 22144325) else (q == 22147266)) else (if q < 22196400 then (q == 22188863) else (q == 22196400))) else (if q < 22258075 then (if q < 22255968 then (q == 22214976) else (q == 22255968)) else (if q < 22308043 then (q == 22258075) else (q == 22308043)))) else (if q < 22490012 then (if q < 22443437 then (if q < 22393630 then (q == 22372786) else (q == 22393630)) else (if q < 22480407 then (q == 22443437) else (q == 22480407))) else (if q < 22637675 then (if q < 22505273 then (q == 22490012) else (q == 22505273)) else (if q < 22638574 then (q == 22637675) else (q == 22638574)))))))) else (if q < 25021926 then (if q < 23838862 then (if q < 23326811 then (if q < 22829084 then (if q < 22807737 then (if q < 22690919 then (q == 22641184) else (if q < 22718473 then (q == 22690919) else (q == 22718473))) else (if q < 22826257 then (if q < 22808380 then (q == 22807737) else (q == 22808380)) else (if q < 22826474 then (q == 22826257) else (q == 22826474)))) else (if q < 23159615 then (if q < 23005610 then (if q < 22922639 then (q == 22829084) else (q == 22922639)) else (if q < 23156713 then (q == 23005610) else (q == 23156713))) else (if q < 23227942 then (if q < 23162556 then (q == 23159615) else (q == 23162556)) else (if q < 23271258 then (q == 23227942) else (q == 23271258))))) else (if q < 23576619 then (if q < 23406018 then (if q < 23387177 then (if q < 23329752 then (q == 23326811) else (q == 23329752)) else (if q < 23388076 then (q == 23387177) else (q == 23388076))) else (if q < 23527499 then (if q < 23438454 then (q == 23406018) else (q == 23438454)) else (if q < 23555272 then (q == 23527499) else (q == 23555272)))) else (if q < 23662893 then (if q < 23604788 then (if q < 23592242 then (q == 23576619) else (q == 23592242)) else (if q < 23644317 then (q == 23604788) else (q == 23644317))) else (if q < 23820161 then (if q < 23798448 then (q == 23662893) else (q == 23798448)) else (if q < 23838645 then (q == 23820161) else (q == 23838645)))))) else (if q < 24339199 then (if q < 24105125 then (if q < 23937929 then (if q < 23907150 then (if q < 23841547 then (q == 23838862) else (q == 23841547)) else (if q < 23910091 then (q == 23907150) else (q == 23910091))) else (if q < 24080890 then (if q < 24008743 then (q == 23937929) else (q == 24008743)) else (if q < 24085592 then (q == 24080890) else (q == 24085592)))) else (if q < 24172003 then (if q < 24155854 then (if q < 24134712 then (q == 24105125) else (q == 24134712)) else (if q < 24163391 then (q == 24155854) else (q == 24163391))) else (if q < 24274391 then (if q < 24231075 then (q == 24172003) else (q == 24231075)) else (if q < 24275034 then (q == 24274391) else (q == 24275034))))) else (if q < 24713947 then (if q < 24569663 then (if q < 24391852 then (if q < 24339777 then (q == 24339199) else (q == 24339777)) else (if q < 24410428 then (q == 24391852) else (q == 24410428))) else (if q < 24604630 then (if q < 24589082 then (q == 24569663) else (q == 24589082)) else (if q < 24685464 then (q == 24604630) else (q == 24685464)))) else (if q < 24833127 then (if q < 24774728 then (if q < 24721484 then (q == 24713947) else (q == 24721484)) else (if q < 24810836 then (q == 24774728) else (q == 24810836))) else (if q < 24919538 then (if q < 24853935 then (q == 24833127) else (q == 24853935)) else (if q < 25021131 then (q == 24919538) else (q == 25021131))))))) else (if q < 26363946 then (if q < 25611308 then (if q < 25352165 then (if q < 25246365 then (if q < 25175779 then (if q < 25024536 then (q == 25021926) else (q == 25024536)) else (if q < 25243463 then (q == 25175779) else (q == 25243463))) else (if q < 25286779 then (if q < 25268078 then (q == 25246365) else (q == 25268078)) else (if q < 25317198 then (q == 25286779) else (q == 25317198)))) else (if q < 25413561 then (if q < 25355067 then (if q < 25354168 then (q == 25352165) else (q == 25354168)) else (if q < 25373009 then (q == 25355067) else (q == 25373009))) else (if q < 25582629 then (if q < 25522263 then (q == 25413561) else (q == 25522263)) else (if q < 25601470 then (q == 25582629) else (q == 25601470))))) else (if q < 25922671 then (if q < 25805636 then (if q < 25733872 then (if q < 25688597 then (q == 25611308) else (q == 25688597)) else (if q < 25787116 then (q == 25733872) else (q == 25787116))) else (if q < 25896433 then (if q < 25805853 then (q == 25805636) else (q == 25805853)) else (if q < 25903970 then (q == 25896433) else (q == 25903970)))) else (if q < 26101703 then (if q < 26015613 then (if q < 25993900 then (q == 25922671) else (q == 25993900)) else (if q < 26034314 then (q == 26015613) else (q == 26034314))) else (if q < 26258753 then (if q < 26169401 then (q == 26101703) else (q == 26169401)) else (if q < 26358843 then (q == 26258753) else (q == 26358843)))))) else (if q < 27006288 then (if q < 26623696 then (if q < 26487785 then (if q < 26367455 then (if q < 26366556 then (q == 26363946) else (q == 26366556)) else (if q < 26425949 then (q == 26367455) else (q == 26425949))) else (if q < 26536654 then (if q < 26534651 then (q == 26487785) else (q == 26534651)) else (if q < 26621086 then (q == 26536654) else (q == 26621086)))) else (if q < 26820926 then (if q < 26765115 then (if q < 26700985 then (q == 26623696) else (q == 26700985)) else (if q < 26777827 then (q == 26765115) else (q == 26777827))) else (if q < 26916936 then (if q < 26916358 then (q == 26820926) else (q == 26916358)) else (if q < 26988122 then (q == 26916936) else (q == 26988122))))) else (if q < 27371231 then (if q < 27253770 then (if q < 27181789 then (if q < 27114091 then (q == 27006288) else (q == 27114091)) else (if q < 27210454 then (q == 27181789) else (q == 27210454))) else (if q < 27351887 then (if q < 27284189 then (q == 27253770) else (q == 27284189)) else (if q < 27370588 then (q == 27351887) else (q == 27370588)))) else (if q < 27568461 then (if q < 27549042 then (if q < 27546432 then (q == 27371231) else (q == 27546432)) else (if q < 27549620 then (q == 27549042) else (q == 27549620))) else (if q < 27811863 then (if q < 27700863 then (q == 27568461) else (q == 27700863)) else (if q < 27889662 then (q == 27811863) else (q == 27889662))))))))) else (if q < 35310478 then (if q < 31097502 then (if q < 29565141 then (if q < 28571594 then (if q < 28296577 then (if q < 28099422 then (if q < 27929324 then (q == 27892603) else (if q < 28001305 then (q == 27929324) else (q == 28001305))) else (if q < 28118123 then (if q < 28117224 then (q == 28099422) else (q == 28117224)) else (if q < 28225744 then (q == 28118123) else (q == 28225744)))) else (if q < 28447755 then (if q < 28383012 then (if q < 28364275 then (q == 28296577) else (q == 28364275)) else (if q < 28392940 then (q == 28383012) else (q == 28392940))) else (if q < 28559398 then (if q < 28450365 then (q == 28447755) else (q == 28450365)) else (if q < 28562008 then (q == 28559398) else (q == 28562008))))) else (if q < 29111810 then (if q < 28883349 then (if q < 28732106 then (if q < 28667976 then (q == 28571594) else (q == 28667976)) else (if q < 28815639 then (q == 28732106) else (q == 28815639))) else (if q < 28973279 then (if q < 28902050 then (q == 28883349) else (q == 28902050)) else (if q < 28994349 then (q == 28973279) else (q == 28994349)))) else (if q < 29226069 then (if q < 29148780 then (if q < 29132514 then (q == 29111810) else (q == 29132514)) else (if q < 29197900 then (q == 29148780) else (q == 29197900))) else (if q < 29337579 then (if q < 29299710 then (q == 29226069) else (q == 29299710)) else (if q < 29460143 then (q == 29337579) else (q == 29460143)))))) else (if q < 30349967 then (if q < 29895672 then (if q < 29741884 then (if q < 29630241 then (if q < 29583982 then (q == 29565141) else (q == 29583982)) else (if q < 29632851 then (q == 29630241) else (q == 29632851))) else (if q < 29830929 then (if q < 29744494 then (q == 29741884) else (q == 29744494)) else (if q < 29880049 then (q == 29830929) else (q == 29880049)))) else (if q < 30084215 then (if q < 29976412 then (if q < 29896315 then (q == 29895672) else (q == 29896315)) else (if q < 29998125 then (q == 29976412) else (q == 29998125))) else (if q < 30312676 then (if q < 30085114 then (q == 30084215) else (q == 30085114)) else (if q < 30331266 then (q == 30312676) else (q == 30331266))))) else (if q < 30645817 then (if q < 30466821 then (if q < 30408555 then (if q < 30380386 then (q == 30349967) else (q == 30380386)) else (if q < 30459284 then (q == 30408555) else (q == 30459284))) else (if q < 30642629 then (if q < 30578464 then (q == 30466821) else (q == 30578464)) else (if q < 30643207 then (q == 30642629) else (q == 30643207)))) else (if q < 30988800 then (if q < 30899448 then (if q < 30747627 then (q == 30645817) else (q == 30747627)) else (if q < 30908060 then (q == 30899448) else (q == 30908060))) else (if q < 31078801 then (if q < 31078158 then (q == 30988800) else (q == 31078158)) else (if q < 31096603 then (q == 31078801) else (q == 31096603))))))) else (if q < 33094322 then (if q < 32090546 then (if q < 31550973 then (if q < 31427134 then (if q < 31266701 then (if q < 31099505 then (q == 31097502) else (q == 31099505)) else (if q < 31327966 then (q == 31266701) else (q == 31327966))) else (if q < 31495162 then (if q < 31479209 then (q == 31427134) else (q == 31479209)) else (if q < 31532132 then (q == 31495162) else (q == 31532132)))) else (if q < 31847040 then (if q < 31825693 then (if q < 31655595 then (q == 31550973) else (q == 31655595)) else (if q < 31828303 then (q == 31825693) else (q == 31828303))) else (if q < 31914738 then (if q < 31911836 then (q == 31847040) else (q == 31911836)) else (if q < 32081934 then (q == 31914738) else (q == 32081934))))) else (if q < 32609620 then (if q < 32279089 then (if q < 32109283 then (if q < 32109066 then (q == 32090546) else (q == 32109066)) else (if q < 32111893 then (q == 32109283) else (q == 32111893))) else (if q < 32541910 then (if q < 32279667 then (q == 32279089) else (q == 32279667)) else (if q < 32544520 then (q == 32541910) else (q == 32544520)))) else (if q < 32859428 then (if q < 32714618 then (if q < 32662273 then (q == 32609620) else (q == 32662273)) else (if q < 32838081 then (q == 32714618) else (q == 32838081))) else (if q < 32927126 then (if q < 32875051 then (q == 32859428) else (q == 32875051)) else (if q < 32955791 then (q == 32927126) else (q == 32955791)))))) else (if q < 34193092 then (if q < 33557200 then (if q < 33294957 then (if q < 33291552 then (if q < 33180412 then (q == 33094322) else (q == 33180412)) else (if q < 33292055 then (q == 33291552) else (q == 33292055))) else (if q < 33462153 then (if q < 33446200 then (q == 33294957) else (q == 33446200)) else (if q < 33513884 then (q == 33462153) else (q == 33513884)))) else (if q < 33727006 then (if q < 33674661 then (if q < 33622586 then (q == 33557200) else (q == 33622586)) else (if q < 33724396 then (q == 33674661) else (q == 33724396))) else (if q < 33878827 then (if q < 33862561 then (q == 33727006) else (q == 33862561)) else (if q < 34057537 then (q == 33878827) else (q == 34057537))))) else (if q < 34628329 then (if q < 34362898 then (if q < 34304735 then (if q < 34195702 then (q == 34193092) else (q == 34195702)) else (if q < 34307345 then (q == 34304735) else (q == 34307345))) else (if q < 34560976 then (if q < 34474541 then (q == 34362898) else (q == 34474541)) else (if q < 34625719 then (q == 34560976) else (q == 34625719)))) else (if q < 34943237 then (if q < 34805072 then (if q < 34696370 then (q == 34628329) else (q == 34696370)) else (if q < 34894117 then (q == 34805072) else (q == 34894117))) else (if q < 35061313 then (if q < 34971406 then (q == 34943237) else (q == 34971406)) else (if q < 35205480 then (q == 35061313) else (q == 35205480)))))))) else (if q < 42565609 then (if q < 38620388 then (if q < 36820593 then (if q < 35829552 then (if q < 35641009 then (if q < 35375864 then (q == 35310478) else (if q < 35638107 then (q == 35375864) else (q == 35638107))) else (if q < 35808205 then (if q < 35641652 then (q == 35641009) else (q == 35641652)) else (if q < 35810815 then (q == 35808205) else (q == 35810815)))) else (if q < 36391154 then (if q < 36387645 then (if q < 36058013 then (q == 35829552) else (q == 36058013)) else (if q < 36388544 then (q == 36387645) else (q == 36388544))) else (if q < 36644785 then (if q < 36558350 then (q == 36391154) else (q == 36558350)) else (if q < 36653397 then (q == 36644785) else (q == 36653397))))) else (if q < 37657173 then (if q < 37400033 then (if q < 37172471 then (if q < 36841940 then (q == 36820593) else (q == 36841940)) else (if q < 37277469 then (q == 37172471) else (q == 37277469))) else (if q < 37570131 then (if q < 37400932 then (q == 37400033) else (q == 37400932)) else (if q < 37605098 then (q == 37570131) else (q == 37605098)))) else (if q < 38287247 then (if q < 37854403 then (if q < 37835562 then (q == 37657173) else (q == 37835562)) else (if q < 38025004 then (q == 37854403) else (q == 38025004))) else (if q < 38582519 then (if q < 38289857 then (q == 38287247) else (q == 38289857)) else (if q < 38583097 then (q == 38582519) else (q == 38583097)))))) else (if q < 40373666 then (if q < 39367923 then (if q < 39018048 then (if q < 38847950 then (if q < 38787584 then (q == 38620388) else (q == 38787584)) else (if q < 38925749 then (q == 38847950) else (q == 38925749))) else (if q < 39259221 then (if q < 39037392 then (q == 39018048) else (q == 39037392)) else (if q < 39367024 then (q == 39259221) else (q == 39367024)))) else (if q < 39765583 then (if q < 39595485 then (if q < 39483842 then (q == 39367923) else (q == 39483842)) else (if q < 39624164 then (q == 39595485) else (q == 39624164))) else (if q < 40182257 then (if q < 40030436 then (q == 39765583) else (q == 40030436)) else (if q < 40371056 then (q == 40182257) else (q == 40371056))))) else (if q < 41383444 then (if q < 40814941 then (if q < 40666328 then (if q < 40549510 then (q == 40373666) else (q == 40549510)) else (if q < 40777971 then (q == 40666328) else (q == 40777971))) else (if q < 41121201 then (if q < 40931759 then (q == 40814941) else (q == 40931759)) else (if q < 41364743 then (q == 41121201) else (q == 41364743)))) else (if q < 41997427 then (if q < 41562476 then (if q < 41450833 then (q == 41383444) else (q == 41450833)) else (if q < 41679294 then (q == 41562476) else (q == 41679294))) else (if q < 42132982 then (if q < 42114245 then (q == 41997427) else (q == 42114245)) else (if q < 42463221 then (q == 42132982) else (q == 42463221))))))) else (if q < 46844292 then (if q < 44593287 then (if q < 43580899 then (if q < 42898750 then (if q < 42744962 then (if q < 42633319 then (q == 42565609) else (q == 42633319)) else (if q < 42861780 then (q == 42744962) else (q == 42861780))) else (if q < 43350435 then (if q < 43145370 then (q == 42898750) else (q == 43145370)) else (if q < 43577997 then (q == 43350435) else (q == 43577997)))) else (if q < 43908528 then (if q < 43646285 then (if q < 43645707 then (q == 43580899) else (q == 43645707)) else (if q < 43748095 then (q == 43646285) else (q == 43748095))) else (if q < 44081236 then (if q < 43911138 then (q == 43908528) else (q == 43911138)) else (if q < 44328434 then (q == 44081236) else (q == 44328434))))) else (if q < 45340822 then (if q < 45091014 then (if q < 44760483 then (if q < 44658673 then (q == 44593287) else (q == 44658673)) else (if q < 44828771 then (q == 44760483) else (q == 44828771))) else (if q < 45112361 then (if q < 45093624 then (q == 45091014) else (q == 45093624)) else (if q < 45229179 then (q == 45112361) else (q == 45229179)))) else (if q < 45927594 then (if q < 45661806 then (if q < 45544988 then (q == 45340822) else (q == 45544988)) else (if q < 45841159 then (q == 45661806) else (q == 45841159))) else (if q < 46677096 then (if q < 46560278 then (q == 45927594) else (q == 46560278)) else (if q < 46727474 then (q == 46677096) else (q == 46727474)))))) else (if q < 51290325 then (if q < 48644087 then (if q < 47628797 then (if q < 47307813 then (if q < 47196170 then (q == 46844292) else (q == 47196170)) else (if q < 47424631 then (q == 47307813) else (q == 47424631))) else (if q < 48310946 then (if q < 48208558 then (q == 47628797) else (q == 48208558)) else (if q < 48641185 then (q == 48310946) else (q == 48641185)))) else (if q < 49653865 then (if q < 49323334 then (if q < 48811283 then (q == 48644087) else (q == 48811283)) else (if q < 49391622 then (q == 49323334) else (q == 49391622))) else (if q < 49823671 then (if q < 49656475 then (q == 49653865) else (q == 49656475)) else (if q < 50404010 then (q == 49823671) else (q == 50404010))))) else (if q < 55114713 then (if q < 53374134 then (if q < 51848418 then (if q < 51407143 then (q == 51290325) else (q == 51407143)) else (if q < 53030904 then (q == 51848418) else (q == 53030904))) else (if q < 54386522 then (if q < 53932227 then (q == 53374134) else (q == 53932227)) else (if q < 54944615 then (q == 54386522) else (q == 54944615)))) else (if q < 58094092 then (if q < 56911606 then (if q < 56127101 then (q == 55114713) else (q == 56127101)) else (if q < 57593755 then (q == 56911606) else (q == 57593755))) else (if q < 60689952 then (if q < 59677564 then (q == 58094092) else (q == 59677564)) else (if q < 62656943 then (q == 60689952) else (q == 62656943))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 251775168 19071070 hit5) (upCost.drop 0) 5 76175245 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 15) 2 62656943 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 15) 1 43124990 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 14) 2 62656943 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 62656943 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 62656943 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 14) 1 43424509 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 13) 2 62656943 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 62656943 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 62656943 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 13) 1 43915962 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 12) 2 62656943 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 62656943 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 62656943 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 12) 1 44461298 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 11) 2 62656943 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 62656943 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 62656943 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 11) 1 44655704 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 10) 2 62656943 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 62656943 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 62656943 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 10) 1 45728955 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 9) 2 62656943 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 62656943 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 62656943 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 9) 1 45964891 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 8) 2 62656943 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 62656943 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 62656943 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 8) 1 46459268 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 7) 2 62656943 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 62656943 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 62656943 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 7) 1 46718021 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 6) 2 62656943 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 62656943 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 62656943 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 6) 1 48442522 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 5) 2 62656943 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 62656943 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 62656943 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 5) 1 50487747 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 4) 2 62656943 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 62656943 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 62656943 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 4) 1 51247182 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 3) 2 62656943 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 62656943 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 62656943 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 3) 1 51642268 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 2) 2 62656943 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 62656943 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 62656943 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 2) 1 52464089 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 1) 2 62656943 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 62656943 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 62656943 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 1) 1 53778727 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 62656943 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 2 62656943 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 2 62656943 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 251775168 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 251775168 95246315 2 5 19071070 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := SparseExchangePoints.answer
