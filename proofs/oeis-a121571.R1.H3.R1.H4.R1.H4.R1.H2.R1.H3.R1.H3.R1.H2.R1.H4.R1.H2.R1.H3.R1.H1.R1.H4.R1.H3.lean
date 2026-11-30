import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def hit4 (q : ℕ) : Bool := (if q < 33375044 then (if q < 26848461 then (if q < 23903436 then (if q < 22458421 then (if q < 21853561 then (if q < 21480422 then (if q < 21325774 then (if q < 21285863 then (if q < 21282675 then (q == 21217669) else (if q < 21285285 then (q == 21282675) else (q == 21285285))) else (if q < 21302874 then (if q < 21295468 then (q == 21285863) else (q == 21295468)) else (if q < 21323951 then (q == 21302874) else (q == 21323951)))) else (if q < 21435594 then (if q < 21347121 then (q == 21325774) else (if q < 21358185 then (q == 21347121) else (q == 21358185))) else (if q < 21451743 then (if q < 21443131 then (q == 21435594) else (q == 21443131)) else (if q < 21463939 then (q == 21451743) else (q == 21463939))))) else (if q < 21621841 then (if q < 21548106 then (if q < 21503304 then (q == 21480422) else (if q < 21532483 then (q == 21503304) else (q == 21532483))) else (if q < 21560321 then (if q < 21557711 then (q == 21548106) else (q == 21557711)) else (if q < 21575582 then (q == 21560321) else (q == 21575582)))) else (if q < 21768735 then (if q < 21707984 then (if q < 21703282 then (q == 21621841) else (q == 21703282)) else (if q < 21708883 then (q == 21707984) else (q == 21708883))) else (if q < 21787446 then (if q < 21776272 then (q == 21768735) else (q == 21776272)) else (if q < 21793136 then (q == 21787446) else (q == 21793136)))))) else (if q < 22118414 then (if q < 21968012 then (if q < 21870545 then (if q < 21863014 then (q == 21853561) else (if q < 21865624 then (q == 21863014) else (q == 21865624))) else (if q < 21905214 then (if q < 21878082 then (q == 21870545) else (q == 21878082)) else (if q < 21906113 then (q == 21905214) else (q == 21906113)))) else (if q < 22073309 then (if q < 22032820 then (q == 21968012) else (if q < 22038515 then (q == 22032820) else (q == 22038515))) else (if q < 22082767 then (if q < 22075919 then (q == 22073309) else (q == 22075919)) else (if q < 22094656 then (q == 22082767) else (q == 22094656))))) else (if q < 22295641 then (if q < 22162354 then (if q < 22119255 then (q == 22118414) else (if q < 22138811 then (q == 22119255) else (q == 22138811))) else (if q < 22227957 then (if q < 22211474 then (q == 22162354) else (q == 22211474)) else (if q < 22288512 then (q == 22227957) else (q == 22288512)))) else (if q < 22339241 then (if q < 22307856 then (if q < 22298251 then (q == 22295641) else (q == 22298251)) else (if q < 22336339 then (q == 22307856) else (q == 22336339))) else (if q < 22450884 then (if q < 22400155 then (q == 22339241) else (q == 22400155)) else (if q < 22455519 then (q == 22450884) else (q == 22455519))))))) else (if q < 23221001 then (if q < 22865949 then (if q < 22652749 then (if q < 22540671 then (if q < 22468349 then (q == 22458421) else (if q < 22506437 then (q == 22468349) else (q == 22506437))) else (if q < 22625617 then (if q < 22618080 then (q == 22540671) else (q == 22618080)) else (if q < 22634229 then (q == 22625617) else (q == 22634229)))) else (if q < 22751939 then (if q < 22730592 then (q == 22652749) else (if q < 22743385 then (q == 22730592) else (q == 22743385))) else (if q < 22786050 then (if q < 22771868 then (q == 22751939) else (q == 22771868)) else (if q < 22788660 then (q == 22786050) else (q == 22788660))))) else (if q < 22958758 then (if q < 22890470 then (if q < 22868757 then (q == 22865949) else (if q < 22886346 then (q == 22868757) else (q == 22886346))) else (if q < 22909889 then (if q < 22891048 then (q == 22890470) else (q == 22891048)) else (if q < 22951221 then (q == 22909889) else (q == 22951221)))) else (if q < 23036047 then (if q < 22980400 then (if q < 22977459 then (q == 22958758) else (q == 22977459)) else (if q < 23005628 then (q == 22980400) else (q == 23005628))) else (if q < 23087700 then (if q < 23086776 then (q == 23036047) else (q == 23086776)) else (if q < 23151199 then (q == 23087700) else (q == 23151199)))))) else (if q < 23542573 then (if q < 23430930 then (if q < 23310032 then (if q < 23300900 then (q == 23221001) else (if q < 23301478 then (q == 23300900) else (q == 23301478))) else (if q < 23351629 then (if q < 23310931 then (q == 23310032) else (q == 23310931)) else (if q < 23418734 then (q == 23351629) else (q == 23418734)))) else (if q < 23499474 then (if q < 23478127 then (if q < 23470809 then (q == 23430930) else (q == 23470809)) else (if q < 23480737 then (q == 23478127) else (q == 23480737))) else (if q < 23519403 then (if q < 23518825 then (q == 23499474) else (q == 23518825)) else (if q < 23535552 then (q == 23519403) else (q == 23535552))))) else (if q < 23675874 then (if q < 23638005 then (if q < 23567172 then (q == 23542573) else (if q < 23616292 then (q == 23567172) else (q == 23616292))) else (if q < 23670273 then (if q < 23659391 then (q == 23638005) else (q == 23659391)) else (if q < 23674975 then (q == 23670273) else (q == 23674975)))) else (if q < 23784256 then (if q < 23753163 then (if q < 23752264 then (q == 23675874) else (q == 23752264)) else (if q < 23755773 then (q == 23753163) else (q == 23755773))) else (if q < 23835235 then (if q < 23791793 then (q == 23784256) else (q == 23791793)) else (if q < 23898734 then (q == 23835235) else (q == 23898734)))))))) else (if q < 25437800 then (if q < 24736558 then (if q < 24303330 then (if q < 24073534 then (if q < 23971146 then (if q < 23954354 then (q == 23903436) else (if q < 23968536 then (q == 23954354) else (q == 23968536))) else (if q < 24048435 then (if q < 23989023 then (q == 23971146) else (q == 23989023)) else (if q < 24057567 then (q == 24048435) else (q == 24057567)))) else (if q < 24100666 then (if q < 24085405 then (q == 24073534) else (if q < 24099164 then (q == 24085405) else (q == 24099164))) else (if q < 24228366 then (if q < 24178465 then (q == 24100666) else (q == 24178465)) else (if q < 24233967 then (q == 24228366) else (q == 24233967))))) else (if q < 24483964 then (if q < 24421867 then (if q < 24313866 then (q == 24303330) else (if q < 24314707 then (q == 24313866) else (q == 24314707))) else (if q < 24440708 then (if q < 24422510 then (q == 24421867) else (q == 24422510)) else (if q < 24443318 then (q == 24440708) else (q == 24443318)))) else (if q < 24539328 then (if q < 24531791 then (if q < 24492518 then (q == 24483964) else (q == 24492518)) else (if q < 24534693 then (q == 24531791) else (q == 24534693))) else (if q < 24701889 then (if q < 24601220 then (q == 24539328) else (q == 24601220)) else (if q < 24718038 then (q == 24701889) else (q == 24718038)))))) else (if q < 25118190 then (if q < 24947391 then (if q < 24835748 then (if q < 24767554 then (q == 24736558) else (if q < 24832940 then (q == 24767554) else (q == 24832940))) else (if q < 24908070 then (if q < 24857461 then (q == 24835748) else (q == 24857461)) else (if q < 24934750 then (q == 24908070) else (q == 24934750)))) else (if q < 24985479 then (if q < 24966742 then (q == 24947391) else (if q < 24974279 then (q == 24966742) else (q == 24974279))) else (if q < 25064209 then (if q < 25001411 then (q == 24985479) else (q == 25001411)) else (if q < 25085922 then (q == 25064209) else (q == 25085922))))) else (if q < 25267891 then (if q < 25172012 then (if q < 25169402 then (q == 25118190) else (if q < 25171509 then (q == 25169402) else (q == 25171509))) else (if q < 25200181 then (if q < 25190853 then (q == 25172012) else (q == 25190853)) else (if q < 25240053 then (q == 25200181) else (q == 25240053)))) else (if q < 25393841 then (if q < 25318620 then (if q < 25283152 then (q == 25267891) else (q == 25283152)) else (if q < 25340697 then (q == 25318620) else (q == 25340697))) else (if q < 25416453 then (if q < 25410852 then (q == 25393841) else (q == 25410852)) else (if q < 25434255 then (q == 25416453) else (q == 25434255))))))) else (if q < 26066155 then (if q < 25721814 then (if q < 25554618 then (if q < 25502543 then (if q < 25485816 then (q == 25437800) else (if q < 25496352 then (q == 25485816) else (q == 25496352))) else (if q < 25515089 then (if q < 25505484 then (q == 25502543) else (q == 25505484)) else (if q < 25547081 then (q == 25515089) else (q == 25547081)))) else (if q < 25604996 then (if q < 25583283 then (q == 25554618) else (if q < 25604353 then (q == 25583283) else (q == 25604353))) else (if q < 25676283 then (if q < 25626382 then (q == 25604996) else (q == 25626382)) else (if q < 25714277 then (q == 25676283) else (q == 25714277))))) else (if q < 25848136 then (if q < 25758784 then (if q < 25748946 then (q == 25721814) else (if q < 25751247 then (q == 25748946) else (q == 25751247))) else (if q < 25836073 then (if q < 25769958 then (q == 25758784) else (q == 25769958)) else (if q < 25845526 then (q == 25836073) else (q == 25845526)))) else (if q < 25919044 then (if q < 25870427 then (if q < 25865725 then (q == 25848136) else (q == 25865725)) else (if q < 25888625 then (q == 25870427) else (q == 25888625))) else (if q < 25987245 then (if q < 25947716 then (q == 25919044) else (q == 25947716)) else (if q < 26015426 then (q == 25987245) else (q == 26015426)))))) else (if q < 26498782 then (if q < 26351888 then (if q < 26183897 then (if q < 26141376 then (q == 26066155) else (if q < 26181790 then (q == 26141376) else (q == 26181790))) else (if q < 26184692 then (if q < 26184475 then (q == 26183897) else (q == 26184475)) else (if q < 26280857 then (q == 26184692) else (q == 26280857)))) else (if q < 26406229 then (if q < 26355987 then (if q < 26354498 then (q == 26351888) else (q == 26354498)) else (if q < 26382667 then (q == 26355987) else (q == 26382667))) else (if q < 26433396 then (if q < 26423818 then (q == 26406229) else (q == 26423818)) else (if q < 26440933 then (q == 26433396) else (q == 26440933))))) else (if q < 26617319 then (if q < 26523183 then (if q < 26506319 then (q == 26498782) else (if q < 26514931 then (q == 26506319) else (q == 26514931))) else (if q < 26595671 then (if q < 26576327 then (q == 26523183) else (q == 26576327)) else (if q < 26616741 then (q == 26595671) else (q == 26616741)))) else (if q < 26685029 then (if q < 26636160 then (if q < 26635261 then (q == 26617319) else (q == 26635261)) else (if q < 26638770 then (q == 26636160) else (q == 26638770))) else (if q < 26768562 then (if q < 26687970 then (q == 26685029) else (q == 26687970)) else (if q < 26771172 then (q == 26768562) else (q == 26771172))))))))) else (if q < 29973703 then (if q < 28200856 then (if q < 27518064 then (if q < 27153764 then (if q < 26968402 then (if q < 26931432 then (if q < 26851363 then (q == 26848461) else (if q < 26858769 then (q == 26851363) else (q == 26858769))) else (if q < 26941270 then (if q < 26933733 then (q == 26931432) else (q == 26933733)) else (if q < 26963006 then (q == 26941270) else (q == 26963006)))) else (if q < 27052913 then (if q < 27018559 then (q == 26968402) else (if q < 27031200 then (q == 27018559) else (q == 27031200))) else (if q < 27103522 then (if q < 27069288 then (q == 27052913) else (q == 27069288)) else (if q < 27130202 then (q == 27103522) else (q == 27130202))))) else (if q < 27293443 then (if q < 27188468 then (if q < 27169731 then (q == 27153764) else (if q < 27180931 then (q == 27169731) else (q == 27180931))) else (if q < 27197080 then (if q < 27196863 then (q == 27188468) else (q == 27196863)) else (if q < 27283990 then (q == 27197080) else (q == 27283990)))) else (if q < 27401246 then (if q < 27364276 then (if q < 27323862 then (q == 27293443) else (q == 27323862)) else (if q < 27366961 then (q == 27364276) else (q == 27366961))) else (if q < 27463343 then (if q < 27453321 then (q == 27401246) else (q == 27453321)) else (if q < 27514072 then (q == 27463343) else (q == 27514072)))))) else (if q < 27799805 then (if q < 27629707 then (if q < 27588715 then (if q < 27518707 then (q == 27518064) else (if q < 27521609 then (q == 27518707) else (q == 27521609))) else (if q < 27598898 then (if q < 27589293 then (q == 27588715) else (q == 27589293)) else (if q < 27606304 then (q == 27598898) else (q == 27606304)))) else (if q < 27688805 then (if q < 27650551 then (q == 27629707) else (if q < 27681268 then (q == 27650551) else (q == 27681268))) else (if q < 27715937 then (if q < 27697417 then (q == 27688805) else (q == 27697417)) else (if q < 27783852 then (q == 27715937) else (q == 27783852))))) else (if q < 28031525 then (if q < 27951048 then (if q < 27817747 then (q == 27799805) else (if q < 27863751 then (q == 27817747) else (q == 27863751))) else (if q < 27954236 then (if q < 27953658 then (q == 27951048) else (q == 27953658)) else (if q < 28030947 then (q == 27954236) else (q == 28030947)))) else (if q < 28081676 then (if q < 28040978 then (if q < 28040079 then (q == 28031525) else (q == 28040079)) else (if q < 28043588 then (q == 28040978) else (q == 28043588))) else (if q < 28148781 then (if q < 28083178 then (q == 28081676) else (q == 28083178)) else (if q < 28150888 then (q == 28148781) else (q == 28150888))))))) else (if q < 29120755 then (if q < 28611286 then (if q < 28398086 then (if q < 28296378 then (if q < 28216479 then (q == 28200856) else (if q < 28265599 then (q == 28216479) else (q == 28265599))) else (if q < 28373220 then (if q < 28336250 then (q == 28296378) else (q == 28336250)) else (if q < 28379349 then (q == 28373220) else (q == 28379349)))) else (if q < 28531387 then (if q < 28466476 then (q == 28398086) else (if q < 28517205 then (q == 28466476) else (q == 28517205))) else (if q < 28583732 then (if q < 28533997 then (q == 28531387) else (q == 28533997)) else (if q < 28601681 then (q == 28583732) else (q == 28601681))))) else (if q < 28815452 then (if q < 28701193 then (if q < 28636385 then (q == 28611286) else (if q < 28700550 then (q == 28636385) else (q == 28700550))) else (if q < 28771779 then (if q < 28719070 then (q == 28701193) else (q == 28719070)) else (if q < 28812193 then (q == 28771779) else (q == 28812193)))) else (if q < 28966624 then (if q < 28898423 then (if q < 28830713 then (q == 28815452) else (q == 28830713)) else (if q < 28964014 then (q == 28898423) else (q == 28964014))) else (if q < 29046815 then (if q < 29043913 then (q == 28966624) else (q == 29043913)) else (if q < 29055369 then (q == 29046815) else (q == 29055369)))))) else (if q < 29487996 then (if q < 29265664 then (if q < 29164071 then (if q < 29136722 then (q == 29120755) else (if q < 29163854 then (q == 29136722) else (q == 29163854))) else (if q < 29222565 then (if q < 29214011 then (q == 29164071) else (q == 29214011)) else (if q < 29264740 then (q == 29222565) else (q == 29264740)))) else (if q < 29420312 then (if q < 29331267 then (if q < 29280889 then (q == 29265664) else (q == 29280889)) else (if q < 29398965 then (q == 29331267) else (q == 29398965))) else (if q < 29478864 then (if q < 29448085 then (q == 29420312) else (q == 29448085)) else (if q < 29485055 then (q == 29478864) else (q == 29485055))))) else (if q < 29713516 then (if q < 29537130 then (if q < 29497601 then (q == 29487996) else (if q < 29529593 then (q == 29497601) else (q == 29529593))) else (if q < 29596698 then (if q < 29555706 then (q == 29537130) else (q == 29555706)) else (if q < 29648773 then (q == 29596698) else (q == 29648773)))) else (if q < 29802904 then (if q < 29734360 then (if q < 29731458 then (q == 29713516) else (q == 29731458)) else (if q < 29784167 then (q == 29734360) else (q == 29784167))) else (if q < 29846003 then (if q < 29830742 then (q == 29802904) else (q == 29830742)) else (if q < 29901556 then (q == 29846003) else (q == 29901556)))))))) else (if q < 31581410 then (if q < 30725940 then (if q < 30232590 then (if q < 30123888 then (if q < 29997938 then (if q < 29978405 then (q == 29973703) else (if q < 29979304 then (q == 29978405) else (q == 29979304))) else (if q < 30048667 then (if q < 30013199 then (q == 29997938) else (q == 30013199)) else (if q < 30059203 then (q == 30048667) else (q == 30059203)))) else (if q < 30166987 then (if q < 30146500 then (q == 30123888) else (if q < 30149110 then (q == 30146500) else (q == 30149110))) else (if q < 30167847 then (if q < 30167204 then (q == 30166987) else (q == 30167204)) else (if q < 30226399 then (q == 30167847) else (q == 30226399))))) else (if q < 30406330 then (if q < 30277128 then (if q < 30235531 then (q == 30232590) else (if q < 30263369 then (q == 30235531) else (q == 30263369))) else (if q < 30303241 then (if q < 30284665 then (q == 30277128) else (q == 30284665)) else (if q < 30346340 then (q == 30303241) else (q == 30346340)))) else (if q < 30578277 then (if q < 30497443 then (if q < 30481895 then (q == 30406330) else (q == 30481895)) else (if q < 30568672 then (q == 30497443) else (q == 30568672))) else (if q < 30667541 then (if q < 30606760 then (q == 30578277) else (q == 30606760)) else (if q < 30670482 then (q == 30667541) else (q == 30670482)))))) else (if q < 31179592 then (if q < 30917349 then (if q < 30896002 then (if q < 30746748 then (q == 30725940) else (if q < 30779184 then (q == 30746748) else (q == 30779184))) else (if q < 30914522 then (if q < 30913944 then (q == 30896002) else (q == 30913944)) else (if q < 30914739 then (q == 30914522) else (q == 30914739)))) else (if q < 31136276 then (if q < 31010904 then (if q < 30945518 then (q == 30917349) else (q == 30945518)) else (if q < 31086034 then (q == 31010904) else (q == 31086034))) else (if q < 31160891 then (if q < 31139178 then (q == 31136276) else (q == 31139178)) else (if q < 31179375 then (q == 31160891) else (q == 31179375))))) else (if q < 31418017 then (if q < 31250821 then (if q < 31244978 then (q == 31179592) else (if q < 31247880 then (q == 31244978) else (q == 31247880))) else (if q < 31349473 then (if q < 31306374 then (q == 31250821) else (q == 31306374)) else (if q < 31415076 then (q == 31349473) else (q == 31415076)))) else (if q < 31494283 then (if q < 31445855 then (if q < 31421620 then (q == 31418017) else (q == 31421620)) else (if q < 31475442 then (q == 31445855) else (q == 31475442))) else (if q < 31504121 then (if q < 31496584 then (q == 31494283) else (q == 31496584)) else (if q < 31571805 then (q == 31504121) else (q == 31571805))))))) else (if q < 32362656 then (if q < 31929812 then (if q < 31732582 then (if q < 31679929 then (if q < 31588816 then (q == 31581410) else (if q < 31615764 then (q == 31588816) else (q == 31615764))) else (if q < 31693053 then (if q < 31680507 then (q == 31679929) else (q == 31680507)) else (if q < 31698449 then (q == 31693053) else (q == 31698449)))) else (if q < 31886713 then (if q < 31751158 then (q == 31732582) else (if q < 31789246 then (q == 31751158) else (q == 31789246))) else (if q < 31926910 then (if q < 31908426 then (q == 31886713) else (q == 31908426)) else (if q < 31927127 then (q == 31926910) else (q == 31927127))))) else (if q < 32173857 then (if q < 32062214 then (if q < 32026194 then (q == 31929812) else (if q < 32054677 then (q == 32026194) else (q == 32054677))) else (if q < 32151566 then (if q < 32097008 then (q == 32062214) else (q == 32097008)) else (if q < 32169155 then (q == 32151566) else (q == 32169155)))) else (if q < 32260268 then (if q < 32244119 then (if q < 32193390 then (q == 32173857) else (q == 32193390)) else (if q < 32251656 then (q == 32244119) else (q == 32251656))) else (if q < 32319340 then (if q < 32318762 then (q == 32260268) else (q == 32318762)) else (if q < 32361861 then (q == 32319340) else (q == 32361861)))))) else (if q < 32899101 then (if q < 32657928 then (if q < 32513899 then (if q < 32380598 then (q == 32362656) else (if q < 32427464 then (q == 32380598) else (q == 32427464))) else (if q < 32584193 then (if q < 32516509 then (q == 32513899) else (q == 32516509)) else (if q < 32593798 then (q == 32584193) else (q == 32593798)))) else (if q < 32802212 then (if q < 32713739 then (if q < 32692895 then (q == 32657928) else (q == 32692895)) else (if q < 32754291 then (q == 32713739) else (q == 32754291))) else (if q < 32862993 then (if q < 32809749 then (q == 32802212) else (q == 32809749)) else (if q < 32880935 then (q == 32862993) else (q == 32880935))))) else (if q < 33146583 then (if q < 33074602 then (if q < 32942200 then (q == 32899101) else (if q < 33029327 then (q == 32942200) else (q == 33029327))) else (if q < 33109396 then (if q < 33103267 then (q == 33074602) else (q == 33103267)) else (if q < 33146366 then (q == 33109396) else (q == 33146366)))) else (if q < 33264044 then (if q < 33244700 then (if q < 33237163 then (q == 33146583) else (q == 33237163)) else (if q < 33263401 then (q == 33244700) else (q == 33263401))) else (if q < 33334630 then (if q < 33331728 then (q == 33264044) else (q == 33331728)) else (if q < 33356343 then (q == 33334630) else (q == 33356343)))))))))) else (if q < 43747216 then (if q < 38064677 then (if q < 35789128 then (if q < 34551184 then (if q < 33961816 then (if q < 33776862 then (if q < 33501826 then (if q < 33442433 then (q == 33375044) else (if q < 33461274 then (q == 33442433) else (q == 33461274))) else (if q < 33704676 then (if q < 33699573 then (q == 33501826) else (q == 33699573)) else (if q < 33766679 then (q == 33704676) else (q == 33766679)))) else (if q < 33828515 then (if q < 33785416 then (q == 33776862) else (if q < 33822137 then (q == 33785416) else (q == 33822137))) else (if q < 33893901 then (if q < 33875381 then (q == 33828515) else (q == 33875381)) else (if q < 33894118 then (q == 33893901) else (q == 33894118))))) else (if q < 34257666 then (if q < 34010936 then (if q < 33984698 then (q == 33961816) else (if q < 33992235 then (q == 33984698) else (q == 33992235))) else (if q < 34118557 then (if q < 34041715 then (q == 34010936) else (q == 34041715)) else (if q < 34257088 then (q == 34118557) else (q == 34257088)))) else (if q < 34452211 then (if q < 34328852 then (if q < 34285753 then (q == 34257666) else (q == 34285753)) else (if q < 34347018 then (q == 34328852) else (q == 34347018))) else (if q < 34464407 then (if q < 34454821 then (q == 34452211) else (q == 34454821)) else (if q < 34514214 then (q == 34464407) else (q == 34514214)))))) else (if q < 35118882 then (if q < 34789250 then (if q < 34624919 then (if q < 34560789 then (q == 34551184) else (if q < 34576050 then (q == 34560789) else (q == 34576050))) else (if q < 34709351 then (if q < 34708452 then (q == 34624919) else (q == 34708452)) else (if q < 34711961 then (q == 34709351) else (q == 34711961)))) else (if q < 34909191 then (if q < 34866092 then (q == 34789250) else (if q < 34887162 then (q == 34866092) else (q == 34887162))) else (if q < 35041593 then (if q < 35004623 then (q == 34909191) else (q == 35004623)) else (if q < 35076387 then (q == 35041593) else (q == 35076387))))) else (if q < 35457954 then (if q < 35270054 then (if q < 35230392 then (q == 35118882) else (if q < 35233333 then (q == 35230392) else (q == 35233333))) else (if q < 35342035 then (if q < 35298719 then (q == 35270054) else (q == 35298719)) else (if q < 35440152 then (q == 35342035) else (q == 35440152)))) else (if q < 35637307 then (if q < 35476795 then (if q < 35458853 then (q == 35457954) else (q == 35458853)) else (if q < 35634697 then (q == 35476795) else (q == 35634697))) else (if q < 35733670 then (if q < 35723742 then (q == 35637307) else (q == 35723742)) else (if q < 35788485 then (q == 35733670) else (q == 35788485))))))) else (if q < 36903904 then (if q < 36314009 then (if q < 36008706 then (if q < 35900128 then (if q < 35869225 then (q == 35789128) else (if q < 35890938 then (q == 35869225) else (q == 35890938))) else (if q < 35977927 then (if q < 35912324 then (q == 35900128) else (q == 35912324)) else (if q < 35980868 then (q == 35977927) else (q == 35980868)))) else (if q < 36205489 then (if q < 36151667 then (q == 36008706) else (if q < 36156369 then (q == 36151667) else (q == 36156369))) else (if q < 36242780 then (if q < 36224079 then (q == 36205489) else (q == 36224079)) else (if q < 36301368 then (q == 36242780) else (q == 36301368))))) else (if q < 36566799 then (if q < 36471277 then (if q < 36352097 then (q == 36314009) else (if q < 36452540 then (q == 36352097) else (q == 36452540))) else (if q < 36536020 then (if q < 36481205 then (q == 36471277) else (q == 36481205)) else (if q < 36538630 then (q == 36536020) else (q == 36538630)))) else (if q < 36784724 then (if q < 36659859 then (if q < 36640440 then (q == 36566799) else (q == 36640440)) else (if q < 36756241 then (q == 36659859) else (q == 36756241))) else (if q < 36800873 then (if q < 36792261 then (q == 36784724) else (q == 36792261)) else (if q < 36881613 then (q == 36800873) else (q == 36881613)))))) else (if q < 37548408 then (if q < 37237045 then (if q < 36971614 then (if q < 36924712 then (q == 36903904) else (if q < 36970971 then (q == 36924712) else (q == 36970971))) else (if q < 37082614 then (if q < 36990315 then (q == 36971614) else (q == 36990315)) else (if q < 37220779 then (q == 37082614) else (q == 37220779)))) else (if q < 37387975 then (if q < 37317142 then (if q < 37314334 then (q == 37237045) else (q == 37314334)) else (if q < 37338855 then (q == 37317142) else (q == 37338855))) else (if q < 37425844 then (if q < 37424945 then (q == 37387975) else (q == 37424945)) else (if q < 37443786 then (q == 37425844) else (q == 37443786))))) else (if q < 37804649 then (if q < 37718506 then (if q < 37653406 then (q == 37548408) else (if q < 37672247 then (q == 37653406) else (q == 37672247))) else (if q < 37749285 then (if q < 37721116 then (q == 37718506) else (q == 37721116)) else (if q < 37800014 then (q == 37749285) else (q == 37800014)))) else (if q < 37974747 then (if q < 37919194 then (if q < 37807551 then (q == 37804649) else (q == 37807551)) else (if q < 37967210 then (q == 37919194) else (q == 37967210))) else (if q < 37983937 then (if q < 37983359 then (q == 37974747) else (q == 37983359)) else (if q < 38001879 then (q == 37983937) else (q == 38001879)))))))) else (if q < 40632785 then (if q < 39406697 then (if q < 38767864 then (if q < 38437333 then (if q < 38240178 then (if q < 38086390 then (q == 38064677) else (if q < 38172480 then (q == 38086390) else (q == 38172480))) else (if q < 38419531 then (if q < 38329530 then (q == 38240178) else (q == 38329530)) else (if q < 38434723 then (q == 38419531) else (q == 38434723)))) else (if q < 38547549 then (if q < 38438232 then (q == 38437333) else (if q < 38496820 then (q == 38438232) else (q == 38496820))) else (if q < 38607431 then (if q < 38555086 then (q == 38547549) else (q == 38555086)) else (if q < 38730894 then (q == 38607431) else (q == 38730894))))) else (if q < 38996325 then (if q < 38848604 then (if q < 38819939 then (q == 38767864) else (if q < 38835892 then (q == 38819939) else (q == 38835892))) else (if q < 38987135 then (if q < 38891703 then (q == 38848604) else (q == 38891703)) else (if q < 38987713 then (q == 38987135) else (q == 38987713)))) else (if q < 39184868 then (if q < 39166423 then (if q < 39077065 then (q == 38996325) else (q == 39077065)) else (if q < 39184365 then (q == 39166423) else (q == 39184365))) else (if q < 39252566 then (if q < 39187770 then (q == 39184868) else (q == 39187770)) else (if q < 39354966 then (q == 39252566) else (q == 39354966)))))) else (if q < 40003003 then (if q < 39619819 then (if q < 39450013 then (if q < 39422664 then (q == 39406697) else (if q < 39449796 then (q == 39422664) else (q == 39449796))) else (if q < 39567474 then (if q < 39515399 then (q == 39450013) else (q == 39515399)) else (if q < 39617209 then (q == 39567474) else (q == 39617209)))) else (if q < 39771640 then (if q < 39620397 then (q == 39619819) else (if q < 39639238 then (q == 39620397) else (q == 39639238))) else (if q < 39950350 then (if q < 39882640 then (q == 39771640) else (q == 39882640)) else (if q < 40000101 then (q == 39950350) else (q == 40000101))))) else (if q < 40367354 then (if q < 40197331 then (if q < 40170199 then (q == 40003003) else (if q < 40178811 then (q == 40170199) else (q == 40178811))) else (if q < 40200158 then (if q < 40197548 then (q == 40197331) else (q == 40197548)) else (if q < 40296521 then (q == 40200158) else (q == 40296521)))) else (if q < 40521142 then (if q < 40453789 then (if q < 40435052 then (q == 40367354) else (q == 40435052)) else (if q < 40518532 then (q == 40453789) else (q == 40518532))) else (if q < 40630175 then (if q < 40589183 then (q == 40521142) else (q == 40589183)) else (if q < 40632282 then (q == 40630175) else (q == 40632282))))))) else (if q < 41967092 then (if q < 41268677 then (if q < 40963316 then (if q < 40802883 then (if q < 40697885 then (q == 40632785) else (if q < 40786930 then (q == 40697885) else (q == 40786930))) else (if q < 40864219 then (if q < 40854614 then (q == 40802883) else (q == 40854614)) else (if q < 40954126 then (q == 40864219) else (q == 40954126)))) else (if q < 41065126 then (if q < 41015391 then (q == 40963316) else (if q < 41044056 then (q == 41015391) else (q == 41044056))) else (if q < 41203291 then (if q < 41182587 then (q == 41065126) else (q == 41182587)) else (if q < 41219557 then (q == 41203291) else (q == 41219557))))) else (if q < 41645465 then (if q < 41530920 then (if q < 41296846 then (q == 41268677) else (if q < 41379817 then (q == 41296846) else (q == 41379817))) else (if q < 41534465 then (if q < 41533822 then (q == 41530920) else (q == 41533822)) else (if q < 41602149 then (q == 41534465) else (q == 41602149)))) else (if q < 41815271 then (if q < 41703628 then (if q < 41701018 then (q == 41645465) else (q == 41701018)) else (if q < 41812661 then (q == 41703628) else (q == 41812661))) else (if q < 41950826 then (if q < 41901706 then (q == 41815271) else (q == 41901706)) else (if q < 41966449 then (q == 41950826) else (q == 41966449)))))) else (if q < 42716594 then (if q < 42451163 then (if q < 42281357 then (if q < 42037100 then (q == 41967092) else (if q < 42145802 then (q == 42037100) else (q == 42145802))) else (if q < 42312136 then (if q < 42283967 then (q == 42281357) else (q == 42283967)) else (if q < 42402043 then (q == 42312136) else (q == 42402043)))) else (if q < 42546210 then (if q < 42530061 then (if q < 42479332 then (q == 42451163) else (q == 42479332)) else (if q < 42537598 then (q == 42530061) else (q == 42537598))) else (if q < 42713406 then (if q < 42649241 then (q == 42546210) else (q == 42649241)) else (if q < 42713984 then (q == 42713406) else (q == 42713984))))) else (if q < 43170282 then (if q < 42982382 then (if q < 42784635 then (q == 42716594) else (if q < 42978837 then (q == 42784635) else (q == 42978837))) else (if q < 43148935 then (if q < 43059671 then (q == 42982382) else (q == 43059671)) else (if q < 43149578 then (q == 43148935) else (q == 43149578)))) else (if q < 43549986 then (if q < 43398743 then (if q < 43293745 then (q == 43170282) else (q == 43293745)) else (if q < 43497911 then (q == 43398743) else (q == 43497911))) else (if q < 43728375 then (if q < 43726372 then (q == 43549986) else (q == 43726372)) else (if q < 43729274 then (q == 43728375) else (q == 43729274))))))))) else (if q < 52431744 then (if q < 47572107 then (if q < 45658396 then (if q < 44741662 then (if q < 44180060 then (if q < 43917817 then (if q < 43896470 then (q == 43747216) else (if q < 43899080 then (q == 43896470) else (q == 43899080))) else (if q < 44161323 then (if q < 43985515 then (q == 43917817) else (q == 43985515)) else (if q < 44179843 then (q == 44161323) else (q == 44179843)))) else (if q < 44513201 then (if q < 44182670 then (q == 44180060) else (if q < 44475910 then (q == 44182670) else (q == 44475910))) else (if q < 44733050 then (if q < 44680397 then (q == 44513201) else (q == 44680397)) else (if q < 44740763 then (q == 44733050) else (q == 44740763))))) else (if q < 45195133 then (if q < 44930205 then (if q < 44908858 then (q == 44741662) else (if q < 44910861 then (q == 44908858) else (q == 44910861))) else (if q < 44997903 then (if q < 44945828 then (q == 44930205) else (q == 44945828)) else (if q < 45152034 then (q == 44997903) else (q == 45152034)))) else (if q < 45488298 then (if q < 45362329 then (if q < 45260736 then (q == 45195133) else (q == 45260736)) else (if q < 45365734 then (q == 45362329) else (q == 45365734))) else (if q < 45584661 then (if q < 45516977 then (q == 45488298) else (q == 45516977)) else (if q < 45627977 then (q == 45584661) else (q == 45627977)))))) else (if q < 46707754 then (if q < 46128314 then (if q < 45923249 then (if q < 45693363 then (q == 45658396) else (if q < 45745438 then (q == 45693363) else (q == 45745438))) else (if q < 45942668 then (if q < 45923827 then (q == 45923249) else (q == 45923827)) else (if q < 46075070 then (q == 45942668) else (q == 46075070)))) else (if q < 46375512 then (if q < 46263869 then (q == 46128314) else (if q < 46266479 then (q == 46263869) else (q == 46266479))) else (if q < 46599951 then (if q < 46378122 then (q == 46375512) else (q == 46378122)) else (if q < 46670784 then (q == 46599951) else (q == 46670784))))) else (if q < 47014014 then (if q < 46824572 then (if q < 46708653 then (q == 46707754) else (if q < 46767147 then (q == 46708653) else (q == 46767147))) else (if q < 46936215 then (if q < 46875849 then (q == 46824572) else (q == 46875849)) else (if q < 46964894 then (q == 46936215) else (q == 46964894)))) else (if q < 47276257 then (if q < 47106313 then (if q < 47042183 then (q == 47014014) else (q == 47042183)) else (if q < 47257556 then (q == 47106313) else (q == 47257556))) else (if q < 47455289 then (if q < 47347486 then (q == 47276257) else (q == 47347486)) else (if q < 47522987 then (q == 47455289) else (q == 47522987))))))) else (if q < 50085692 then (if q < 48791563 then (if q < 48458422 then (if q < 47890240 then (if q < 47711786 then (q == 47572107) else (if q < 47712429 then (q == 47711786) else (q == 47712429))) else (if q < 48118701 then (if q < 48007058 then (q == 47890240) else (q == 48007058)) else (if q < 48270522 then (q == 48118701) else (q == 48270522)))) else (if q < 48637775 then (if q < 48459321 then (q == 48458422) else (if q < 48461931 then (q == 48459321) else (q == 48461931))) else (if q < 48724174 then (if q < 48705473 then (q == 48637775) else (q == 48705473)) else (if q < 48754593 then (q == 48724174) else (q == 48754593))))) else (if q < 49473712 then (if q < 49243248 then (if q < 48903206 then (q == 48791563) else (if q < 49020024 then (q == 48903206) else (q == 49020024))) else (if q < 49470810 then (if q < 49453008 then (q == 49243248) else (q == 49453008)) else (if q < 49471709 then (q == 49470810) else (q == 49471709)))) else (if q < 49803951 then (if q < 49640908 then (if q < 49539098 then (q == 49473712) else (q == 49539098)) else (if q < 49801341 then (q == 49640908) else (q == 49801341))) else (if q < 49925180 then (if q < 49906339 then (q == 49803951) else (q == 49906339)) else (if q < 49974049 then (q == 49925180) else (q == 49974049)))))) else (if q < 51249258 then (if q < 50691165 then (if q < 50486100 then (if q < 50202510 then (q == 50085692) else (if q < 50221247 then (q == 50202510) else (q == 50221247))) else (if q < 50653296 then (if q < 50551486 then (q == 50486100) else (q == 50551486)) else (if q < 50653874 then (q == 50653296) else (q == 50653874)))) else (if q < 50986437 then (if q < 50918727 then (if q < 50721584 then (q == 50691165) else (q == 50721584)) else (if q < 50983827 then (q == 50918727) else (q == 50983827))) else (if q < 51088825 then (if q < 50987015 then (q == 50986437) else (q == 50987015)) else (if q < 51233635 then (q == 51088825) else (q == 51233635))))) else (if q < 51733972 then (if q < 51438700 then (if q < 51329998 then (q == 51249258) else (if q < 51437801 then (q == 51329998) else (q == 51437801))) else (if q < 51666262 then (if q < 51554619 then (q == 51438700) else (q == 51554619)) else (if q < 51669164 then (q == 51666262) else (q == 51669164)))) else (if q < 51999403 then (if q < 51836360 then (if q < 51820407 then (q == 51733972) else (q == 51820407)) else (if q < 51996793 then (q == 51836360) else (q == 51996793))) else (if q < 52169501 then (if q < 52101213 then (q == 51999403) else (q == 52101213)) else (if q < 52253034 then (q == 52169501) else (q == 52253034)))))))) else (if q < 58923717 then (if q < 54969527 then (if q < 53435520 then (if q < 52885718 then (if q < 52620287 then (if q < 52453091 then (q == 52431744) else (if q < 52569909 then (q == 52453091) else (q == 52569909))) else (if q < 52737105 then (if q < 52681552 then (q == 52620287) else (q == 52681552)) else (if q < 52848748 then (q == 52737105) else (q == 52848748)))) else (if q < 53181889 then (if q < 53002536 then (q == 52885718) else (if q < 53179279 then (q == 53002536) else (q == 53179279))) else (if q < 53268324 then (if q < 53200626 then (q == 53181889) else (q == 53200626)) else (if q < 53317444 then (q == 53268324) else (q == 53317444))))) else (if q < 54203759 then (if q < 53750071 then (if q < 53521610 then (q == 53435520) else (if q < 53633253 then (q == 53521610) else (q == 53633253))) else (if q < 54068204 then (if q < 54015859 then (q == 53750071) else (q == 54015859)) else (if q < 54185022 then (q == 54068204) else (q == 54185022)))) else (if q < 54704096 then (if q < 54536900 then (if q < 54533998 then (q == 54203759) else (q == 54533998)) else (if q < 54648543 then (q == 54536900) else (q == 54648543))) else (if q < 54815739 then (if q < 54765361 then (q == 54704096) else (q == 54765361)) else (if q < 54932557 then (q == 54815739) else (q == 54932557)))))) else (if q < 56732352 then (if q < 55717062 then (if q < 55546678 then (if q < 55216147 then (q == 54969527) else (if q < 55284435 then (q == 55216147) else (q == 55284435))) else (if q < 55651676 then (if q < 55549288 then (q == 55546678) else (q == 55549288)) else (if q < 55716484 then (q == 55651676) else (q == 55716484)))) else (if q < 56296823 then (if q < 55981915 then (if q < 55979305 then (q == 55717062) else (q == 55979305)) else (if q < 56152013 then (q == 55981915) else (q == 56152013))) else (if q < 56664064 then (if q < 56399211 then (q == 56296823) else (q == 56399211)) else (if q < 56729450 then (q == 56664064) else (q == 56729450))))) else (if q < 57411599 then (if q < 57161791 then (if q < 56899548 then (q == 56732352) else (if q < 56994595 then (q == 56899548) else (q == 56994595))) else (if q < 57183138 then (if q < 57164401 then (q == 57161791) else (q == 57164401)) else (if q < 57299956 then (q == 57183138) else (q == 57299956)))) else (if q < 57911936 then (if q < 57742130 then (if q < 57741231 then (q == 57411599) else (q == 57741231)) else (if q < 57744740 then (q == 57742130) else (q == 57744740))) else (if q < 58631055 then (if q < 57998371 then (q == 57911936) else (q == 57998371)) else (if q < 58747873 then (q == 58631055) else (q == 58747873))))))) else (if q < 64215366 then (if q < 61462399 then (if q < 60279335 then (if q < 59378590 then (if q < 59189148 then (q == 58923717) else (if q < 59266947 then (q == 59189148) else (q == 59266947))) else (if q < 59825040 then (if q < 59495408 then (q == 59378590) else (q == 59495408)) else (if q < 59936683 then (q == 59825040) else (q == 59936683)))) else (if q < 60837428 then (if q < 60371634 then (q == 60279335) else (if q < 60714864 then (q == 60371634) else (q == 60714864))) else (if q < 61119169 then (if q < 61007526 then (q == 60837428) else (q == 61007526)) else (if q < 61272957 then (q == 61119169) else (q == 61272957))))) else (if q < 62474787 then (if q < 62019914 then (if q < 61724642 then (q == 61462399) else (if q < 61727252 then (q == 61724642) else (q == 61727252))) else (if q < 62285345 then (if q < 62020492 then (q == 62019914) else (q == 62020492)) else (if q < 62455443 then (q == 62285345) else (q == 62455443)))) else (if q < 63467831 then (if q < 63032880 then (if q < 62804419 then (q == 62474787) else (q == 62804419)) else (if q < 63202978 then (q == 63032880) else (q == 63202978))) else (if q < 63919195 then (if q < 63486568 then (q == 63467831) else (q == 63486568)) else (if q < 63986905 then (q == 63919195) else (q == 63986905)))))) else (if q < 68030682 then (if q < 65682020 then (if q < 64999871 then (if q < 64252336 then (q == 64215366) else (if q < 64934485 then (q == 64252336) else (q == 64934485))) else (if q < 65434822 then (if q < 65101681 then (q == 64999871) else (q == 65101681)) else (if q < 65570377 then (q == 65434822) else (q == 65570377)))) else (if q < 67015392 then (if q < 66182357 then (if q < 66003004 then (q == 65682020) else (q == 66003004)) else (if q < 66582765 then (q == 66182357) else (q == 66582765))) else (if q < 67185490 then (if q < 67018294 then (q == 67015392) else (q == 67018294)) else (if q < 67765829 then (q == 67185490) else (q == 67765829))))) else (if q < 70164869 then (if q < 68778217 then (if q < 68197878 then (q == 68030682) else (if q < 68549756 then (q == 68197878) else (q == 68549756))) else (if q < 69664532 then (if q < 68982383 then (q == 68778217) else (q == 68982383)) else (if q < 69997673 then (q == 69664532) else (q == 69997673)))) else (if q < 74727720 then (if q < 71748341 then (if q < 70745208 then (q == 70164869) else (q == 70745208)) else (if q < 72760729 then (q == 71748341) else (q == 72760729))) else (if q < 76468299 then (if q < 75285813 then (q == 74727720) else (q == 75285813)) else (if q < 81031150 then (q == 76468299) else (q == 81031150)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 247939684 21207529 hit4) (upCost.drop 0) 4 77874270 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 14) 2 81031150 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 14) 1 61499197 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 13) 2 81031150 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 81031150 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 81031150 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 13) 1 61798716 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 12) 2 81031150 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 81031150 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 81031150 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 12) 1 62290169 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 11) 2 81031150 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 81031150 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 81031150 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 11) 1 62835505 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 10) 2 81031150 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 81031150 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 81031150 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 10) 1 63029911 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 9) 2 81031150 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 81031150 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 81031150 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 9) 1 64103162 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 8) 2 81031150 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 81031150 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 81031150 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 8) 1 64339098 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 7) 2 81031150 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 81031150 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 81031150 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 7) 1 64833475 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 6) 2 81031150 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 81031150 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 81031150 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 6) 1 65092228 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 5) 2 81031150 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 81031150 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 81031150 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 5) 1 66816729 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 4) 2 81031150 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 81031150 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 81031150 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 4) 1 68861954 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 3) 2 81031150 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 81031150 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 81031150 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 3) 1 69621389 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 2) 2 81031150 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 81031150 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 81031150 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 2) 1 70016475 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 1) 2 81031150 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 81031150 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 81031150 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 1) 1 70838296 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 81031150 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 2 81031150 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 2 81031150 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247939684 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247939684 99081799 2 4 21207529 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10192854,11014675] : List ℕ).toFinset downCost.toFinset 2 11014675 21207529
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := SparseExchangePoints.answer
