import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+107960015 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 47595404 then (if q < 38302506 then (if q < 33845434 then (if q < 31975456 then (if q < 30960166 then (if q < 30391288 then (if q < 30179196 then (if q < 30128467 then (if q < 30125857 then (q == 30104232) else (q == 30125857)) else (if q < 30137599 then (q == 30128467) else (if q < 30176586 then (q == 30137599) else (q == 30176586)))) else (if q < 30254417 then (if q < 30204175 then (q == 30179196) else (if q < 30214902 then (q == 30204175) else (q == 30214902))) else (if q < 30271428 then (q == 30254417) else (if q < 30308398 then (q == 30271428) else (q == 30308398))))) else (if q < 30706957 then (if q < 30536859 then (if q < 30483717 then (q == 30391288) else (if q < 30520205 then (q == 30483717) else (q == 30520205))) else (if q < 30650913 then (q == 30536859) else (if q < 30687401 then (q == 30650913) else (q == 30687401)))) else (if q < 30816590 then (if q < 30730500 then (q == 30706957) else (if q < 30737289 then (q == 30730500) else (q == 30737289))) else (if q < 30907387 then (q == 30816590) else (if q < 30952832 then (q == 30907387) else (q == 30952832)))))) else (if q < 31573774 then (if q < 31216563 then (if q < 30990547 then (if q < 30962437 then (q == 30960166) else (if q < 30988102 then (q == 30962437) else (q == 30988102))) else (if q < 31055933 then (q == 30990547) else (if q < 31078833 then (q == 31055933) else (q == 31078833)))) else (if q < 31490884 then (if q < 31320085 then (q == 31216563) else (if q < 31436903 then (q == 31320085) else (q == 31436903))) else (if q < 31498739 then (q == 31490884) else (if q < 31546195 then (q == 31498739) else (q == 31546195))))) else (if q < 31719345 then (if q < 31624503 then (if q < 31595121 then (q == 31573774) else (if q < 31623604 then (q == 31595121) else (q == 31623604))) else (if q < 31632040 then (q == 31624503) else (if q < 31711939 then (q == 31632040) else (q == 31711939)))) else (if q < 31826368 then (if q < 31735637 then (q == 31719345) else (if q < 31738082 then (q == 31735637) else (q == 31738082))) else (if q < 31828978 then (q == 31826368) else (if q < 31919775 then (q == 31828978) else (q == 31919775))))))) else (if q < 33011464 then (if q < 32410354 then (if q < 32221408 then (if q < 32135318 then (if q < 31999076 then (q == 31975456) else (if q < 32071223 then (q == 31999076) else (q == 32071223))) else (if q < 32142652 then (q == 32135318) else (if q < 32153214 then (q == 32142652) else (q == 32153214)))) else (if q < 32293730 then (if q < 32238419 then (q == 32221408) else (if q < 32261319 then (q == 32238419) else (q == 32261319))) else (if q < 32371139 then (q == 32293730) else (if q < 32408083 then (q == 32371139) else (q == 32408083))))) else (if q < 32722991 then (if q < 32511127 then (if q < 32483651 then (q == 32410354) else (if q < 32503850 then (q == 32483651) else (q == 32503850))) else (if q < 32644428 then (q == 32511127) else (if q < 32704280 then (q == 32644428) else (q == 32704280)))) else (if q < 32841658 then (if q < 32728681 then (q == 32722991) else (if q < 32806090 then (q == 32728681) else (q == 32806090))) else (if q < 32903557 then (q == 32841658) else (if q < 33008854 then (q == 32903557) else (q == 33008854)))))) else (if q < 33403894 then (if q < 33185999 then (if q < 33097899 then (if q < 33018312 then (q == 33011464) else (if q < 33074356 then (q == 33018312) else (q == 33074356))) else (if q < 33155618 then (q == 33097899) else (if q < 33183554 then (q == 33155618) else (q == 33183554)))) else (if q < 33274285 then (if q < 33231186 then (q == 33185999) else (if q < 33233796 then (q == 33231186) else (q == 33233796))) else (if q < 33335700 then (q == 33274285) else (if q < 33386429 then (q == 33335700) else (q == 33386429))))) else (if q < 33686336 then (if q < 33590569 then (if q < 33476216 then (q == 33403894) else (if q < 33553625 then (q == 33476216) else (q == 33553625))) else (if q < 33666137 then (q == 33590569) else (if q < 33678930 then (q == 33666137) else (q == 33678930)))) else (if q < 33819056 then (if q < 33707413 then (q == 33686336) else (if q < 33741647 then (q == 33707413) else (q == 33741647))) else (if q < 33821891 then (q == 33819056) else (if q < 33826593 then (q == 33821891) else (q == 33826593)))))))) else (if q < 36218697 then (if q < 34889899 then (if q < 34456771 then (if q < 34237023 then (if q < 33941173 then (if q < 33886766 then (q == 33845434) else (if q < 33915945 then (q == 33886766) else (q == 33915945))) else (if q < 34086744 then (q == 33941173) else (if q < 34170908 then (q == 34086744) else (q == 34170908)))) else (if q < 34413672 then (if q < 34246476 then (q == 34237023) else (if q < 34338104 then (q == 34246476) else (q == 34338104))) else (if q < 34416282 then (q == 34413672) else (if q < 34454948 then (q == 34416282) else (q == 34454948))))) else (if q < 34679103 then (if q < 34502717 then (if q < 34466229 then (q == 34456771) else (if q < 34478118 then (q == 34466229) else (q == 34478118))) else (if q < 34594936 then (q == 34502717) else (if q < 34611419 then (q == 34594936) else (q == 34611419)))) else (if q < 34719801 then (if q < 34688708 then (q == 34679103) else (if q < 34691318 then (q == 34688708) else (q == 34691318))) else (if q < 34834279 then (q == 34719801) else (if q < 34838981 then (q == 34834279) else (q == 34838981)))))) else (if q < 35467336 then (if q < 35213764 then (if q < 35009079 then (if q < 34924133 then (q == 34889899) else (if q < 35001542 then (q == 34924133) else (q == 35001542))) else (if q < 35036211 then (q == 35009079) else (if q < 35169512 then (q == 35036211) else (q == 35169512)))) else (if q < 35269808 then (if q < 35249411 then (q == 35213764) else (if q < 35250252 then (q == 35249411) else (q == 35250252))) else (if q < 35293351 then (q == 35269808) else (if q < 35419509 then (q == 35293351) else (q == 35419509))))) else (if q < 35902865 then (if q < 35861589 then (if q < 35470238 then (q == 35467336) else (if q < 35637434 then (q == 35470238) else (q == 35637434))) else (if q < 35882936 then (q == 35861589) else (if q < 35902287 then (q == 35882936) else (q == 35902287)))) else (if q < 36053735 then (if q < 35999754 then (q == 35902865) else (if q < 36021467 then (q == 35999754) else (q == 36021467))) else (if q < 36135726 then (q == 36053735) else (if q < 36136625 then (q == 36135726) else (q == 36136625))))))) else (if q < 37359363 then (if q < 36705503 then (if q < 36482626 then (if q < 36351998 then (if q < 36276242 then (q == 36218697) else (if q < 36282196 then (q == 36276242) else (q == 36282196))) else (if q < 36431897 then (q == 36351998) else (if q < 36441029 then (q == 36431897) else (q == 36441029)))) else (if q < 36649822 then (if q < 36561927 then (q == 36482626) else (if q < 36611828 then (q == 36561927) else (q == 36611828))) else (if q < 36686792 then (q == 36649822) else (if q < 36698169 then (q == 36686792) else (q == 36698169))))) else (if q < 36922790 then (if q < 36824170 then (if q < 36801270 then (q == 36705503) else (if q < 36805972 then (q == 36801270) else (q == 36805972))) else (if q < 36883261 then (q == 36824170) else (if q < 36915253 then (q == 36883261) else (q == 36915253)))) else (if q < 37216402 then (if q < 37085351 then (q == 36922790) else (if q < 37120020 then (q == 37085351) else (q == 37120020))) else (if q < 37291532 then (q == 37216402) else (if q < 37318212 then (q == 37291532) else (q == 37318212)))))) else (if q < 37966745 then (if q < 37574315 then (if q < 37458728 then (if q < 37368941 then (q == 37359363) else (if q < 37434327 then (q == 37368941) else (q == 37434327))) else (if q < 37552864 then (q == 37458728) else (if q < 37571705 then (q == 37552864) else (q == 37571705)))) else (if q < 37794314 then (if q < 37623515 then (q == 37574315) else (if q < 37724159 then (q == 37623515) else (q == 37724159))) else (if q < 37869278 then (q == 37794314) else (if q < 37898551 then (q == 37869278) else (q == 37898551))))) else (if q < 38116476 then (if q < 38065747 then (if q < 37988458 then (q == 37966745) else (if q < 38039067 then (q == 37988458) else (q == 38039067))) else (if q < 38097739 then (q == 38065747) else (if q < 38105276 then (q == 38097739) else (q == 38105276)))) else (if q < 38219535 then (if q < 38132408 then (q == 38116476) else (if q < 38153420 then (q == 38132408) else (q == 38153420))) else (if q < 38228988 then (q == 38219535) else (if q < 38249187 then (q == 38228988) else (q == 38249187))))))))) else (if q < 42628598 then (if q < 40423541 then (if q < 39452750 then (if q < 38889781 then (if q < 38541849 then (if q < 38449617 then (if q < 38331178 then (q == 38302506) else (if q < 38398888 then (q == 38331178) else (q == 38398888))) else (if q < 38471694 then (q == 38449617) else (if q < 38524838 then (q == 38471694) else (q == 38524838)))) else (if q < 38735350 then (if q < 38565252 then (q == 38541849) else (if q < 38616813 then (q == 38565252) else (q == 38616813))) else (if q < 38807280 then (q == 38735350) else (if q < 38882244 then (q == 38807280) else (q == 38882244))))) else (if q < 39018723 then (if q < 38967070 then (if q < 38900955 then (q == 38889781) else (if q < 38906645 then (q == 38900955) else (q == 38906645))) else (if q < 38976523 then (q == 38967070) else (if q < 38979133 then (q == 38976523) else (q == 38979133)))) else (if q < 39231923 then (if q < 39019622 then (q == 39018723) else (if q < 39152024 then (q == 39019622) else (q == 39152024))) else (if q < 39314894 then (q == 39231923) else (if q < 39402021 then (q == 39314894) else (q == 39402021)))))) else (if q < 39979458 then (if q < 39654180 then (if q < 39537226 then (if q < 39486984 then (q == 39452750) else (if q < 39513664 then (q == 39486984) else (q == 39513664))) else (if q < 39564393 then (q == 39537226) else (if q < 39571930 then (q == 39564393) else (q == 39571930)))) else (if q < 39766258 then (if q < 39707324 then (q == 39654180) else (if q < 39747738 then (q == 39707324) else (q == 39747738))) else (if q < 39899559 then (q == 39766258) else (if q < 39902169 then (q == 39899559) else (q == 39902169))))) else (if q < 40149556 then (if q < 40064730 then (if q < 39982360 then (q == 39979458) else (if q < 39989766 then (q == 39982360) else (q == 39989766))) else (if q < 40072267 then (q == 40064730) else (if q < 40099399 then (q == 40072267) else (q == 40099399)))) else (if q < 40334510 then (if q < 40200285 then (q == 40149556) else (if q < 40201209 then (q == 40200285) else (q == 40201209))) else (if q < 40414409 then (q == 40334510) else (if q < 40414987 then (q == 40414409) else (q == 40414987))))))) else (if q < 41597473 then (if q < 41084655 then (if q < 40719712 then (if q < 40532243 then (if q < 40424440 then (q == 40423541) else (if q < 40465138 then (q == 40424440) else (q == 40465138))) else (if q < 40584318 then (q == 40532243) else (if q < 40649061 then (q == 40584318) else (q == 40649061)))) else (if q < 40948744 then (if q < 40781548 then (q == 40719712) else (if q < 40914849 then (q == 40781548) else (q == 40914849))) else (if q < 40994748 then (q == 40948744) else (if q < 41082045 then (q == 40994748) else (q == 41082045))))) else (if q < 41214175 then (if q < 41171076 then (if q < 41102532 then (q == 41084655) else (if q < 41161944 then (q == 41102532) else (q == 41161944))) else (if q < 41198914 then (q == 41171076) else (if q < 41212673 then (q == 41198914) else (q == 41212673)))) else (if q < 41347476 then (if q < 41281885 then (q == 41214175) else (if q < 41341875 then (q == 41281885) else (q == 41341875))) else (if q < 41427375 then (q == 41347476) else (if q < 41504217 then (q == 41427375) else (q == 41504217)))))) else (if q < 42353562 then (if q < 41881063 then (if q < 41714729 then (if q < 41606027 then (q == 41597473) else (if q < 41648202 then (q == 41606027) else (q == 41648202))) else (if q < 41831547 then (q == 41714729) else (if q < 41850067 then (q == 41831547) else (q == 41850067)))) else (if q < 42114920 then (if q < 41946449 then (q == 41881063) else (if q < 42021579 then (q == 41946449) else (q == 42021579))) else (if q < 42186366 then (q == 42114920) else (if q < 42285018 then (q == 42186366) else (q == 42285018))))) else (if q < 42524361 then (if q < 42396661 then (if q < 42357165 then (q == 42353562) else (if q < 42381400 then (q == 42357165) else (q == 42381400))) else (if q < 42432129 then (q == 42396661) else (if q < 42507350 then (q == 42432129) else (q == 42507350)))) else (if q < 42609861 then (if q < 42529962 then (q == 42524361) else (if q < 42551309 then (q == 42529962) else (q == 42551309))) else (if q < 42616052 then (q == 42609861) else (if q < 42618993 then (q == 42616052) else (q == 42618993)))))))) else (if q < 44712407 then (if q < 43737757 then (if q < 43128935 then (if q < 42865357 then (if q < 42686703 then (if q < 42660590 then (q == 42628598) else (if q < 42668127 then (q == 42660590) else (q == 42668127))) else (if q < 42789792 then (q == 42686703) else (if q < 42862455 then (q == 42789792) else (q == 42862455)))) else (if q < 43032553 then (if q < 42961739 then (q == 42865357) else (if q < 42990222 then (q == 42961739) else (q == 42990222))) else (if q < 43104700 then (q == 43032553) else (if q < 43109402 then (q == 43104700) else (q == 43109402))))) else (if q < 43394366 then (if q < 43297406 then (if q < 43179664 then (q == 43128935) else (if q < 43254885 then (q == 43179664) else (q == 43254885))) else (if q < 43297984 then (q == 43297406) else (if q < 43298201 then (q == 43297984) else (q == 43298201)))) else (if q < 43537327 then (if q < 43469496 then (q == 43394366) else (if q < 43519738 then (q == 43469496) else (q == 43519738))) else (if q < 43628440 then (q == 43537327) else (if q < 43689836 then (q == 43628440) else (q == 43689836)))))) else (if q < 44270175 then (if q < 44044941 then (if q < 43877745 then (if q < 43798538 then (q == 43737757) else (if q < 43801479 then (q == 43798538) else (q == 43801479))) else (if q < 43964872 then (q == 43877745) else (if q < 43972278 then (q == 43964872) else (q == 43972278)))) else (if q < 44172708 then (if q < 44076515 then (q == 44044941) else (if q < 44081911 then (q == 44076515) else (q == 44081911))) else (if q < 44217031 then (q == 44172708) else (if q < 44267273 then (q == 44217031) else (q == 44267273))))) else (if q < 44552617 then (if q < 44310589 then (if q < 44291888 then (q == 44270175) else (if q < 44310372 then (q == 44291888) else (q == 44310372))) else (if q < 44437371 then (q == 44310589) else (if q < 44480470 then (q == 44437371) else (q == 44480470)))) else (if q < 44635118 then (if q < 44576852 then (q == 44552617) else (if q < 44627581 then (q == 44576852) else (q == 44627581))) else (if q < 44702224 then (q == 44635118) else (if q < 44702802 then (q == 44702224) else (q == 44702802))))))) else (if q < 46168878 then (if q < 45449759 then (if q < 44920243 then (if q < 44810926 then (if q < 44719813 then (q == 44712407) else (if q < 44764060 then (q == 44719813) else (q == 44764060))) else (if q < 44829446 then (q == 44810926) else (if q < 44897361 then (q == 44829446) else (q == 44897361)))) else (if q < 45193211 then (if q < 44977260 then (q == 44920243) else (if q < 45185674 then (q == 44977260) else (q == 45185674))) else (if q < 45264397 then (q == 45193211) else (if q < 45282563 then (q == 45264397) else (q == 45282563))))) else (if q < 45715190 then (if q < 45511595 then (if q < 45486729 then (q == 45449759) else (if q < 45492858 then (q == 45486729) else (q == 45492858))) else (if q < 45644896 then (q == 45511595) else (if q < 45647506 then (q == 45644896) else (q == 45647506)))) else (if q < 45885288 then (if q < 45724795 then (q == 45715190) else (if q < 45844736 then (q == 45724795) else (q == 45844736))) else (if q < 46011932 then (q == 45885288) else (if q < 46160324 then (q == 46011932) else (q == 46160324)))))) else (if q < 46916413 then (if q < 46375697 then (if q < 46277363 then (if q < 46205599 then (q == 46168878) else (if q < 46234264 then (q == 46205599) else (q == 46234264))) else (if q < 46277580 then (q == 46277363) else (if q < 46368160 then (q == 46277580) else (q == 46368160)))) else (if q < 46835673 then (if q < 46394398 then (q == 46375697) else (if q < 46669215 then (q == 46394398) else (q == 46669215))) else (if q < 46847869 then (q == 46835673) else (if q < 46897676 then (q == 46847869) else (q == 46897676))))) else (if q < 47172712 then (if q < 47087212 then (if q < 46944251 then (q == 46916413) else (if q < 46959512 then (q == 46944251) else (q == 46959512))) else (if q < 47091914 then (q == 47087212) else (if q < 47092813 then (q == 47091914) else (q == 47092813)))) else (if q < 47416750 then (if q < 47249554 then (q == 47172712) else (if q < 47388085 then (q == 47249554) else (q == 47388085))) else (if q < 47459849 then (q == 47416750) else (if q < 47502344 then (q == 47459849) else (q == 47502344)))))))))) else (if q < 60841884 then (if q < 53427518 then (if q < 50385341 then (if q < 49021935 then (if q < 48361389 then (if q < 47860257 then (if q < 47691786 then (if q < 47682181 then (q == 47595404) else (q == 47682181)) else (if q < 47720269 then (q == 47691786) else (if q < 47839449 then (q == 47720269) else (q == 47839449)))) else (if q < 48249879 then (if q < 48018159 then (q == 47860257) else (if q < 48172590 then (q == 48018159) else (q == 48172590))) else (if q < 48252687 then (q == 48249879) else (if q < 48274400 then (q == 48252687) else (q == 48274400))))) else (if q < 48735559 then (if q < 48588951 then (if q < 48364330 then (q == 48361389) else (if q < 48535129 then (q == 48364330) else (q == 48535129))) else (if q < 48607792 then (q == 48588951) else (if q < 48684830 then (q == 48607792) else (q == 48684830)))) else (if q < 48902755 then (if q < 48854739 then (q == 48735559) else (if q < 48864667 then (q == 48854739) else (q == 48864667))) else (if q < 48919482 then (q == 48902755) else (if q < 49000222 then (q == 48919482) else (q == 49000222)))))) else (if q < 49697796 then (if q < 49282664 then (if q < 49168186 then (if q < 49043321 then (q == 49021935) else (if q < 49139703 then (q == 49043321) else (q == 49139703))) else (if q < 49175723 then (q == 49168186) else (if q < 49265075 then (q == 49175723) else (q == 49265075)))) else (if q < 49373777 then (if q < 49287366 then (q == 49282664) else (if q < 49355076 then (q == 49287366) else (q == 49355076))) else (if q < 49432365 then (q == 49373777) else (if q < 49483094 then (q == 49432365) else (q == 49483094))))) else (if q < 50012610 then (if q < 49915721 then (if q < 49771437 then (q == 49697796) else (if q < 49827248 then (q == 49771437) else (q == 49827248))) else (if q < 49923258 then (q == 49915721) else (if q < 49931870 then (q == 49923258) else (q == 49931870)))) else (if q < 50188111 then (if q < 50055709 then (q == 50012610) else (if q < 50101968 then (q == 50055709) else (q == 50101968))) else (if q < 50350672 then (q == 50188111) else (if q < 50358209 then (q == 50350672) else (q == 50358209))))))) else (if q < 51950936 then (if q < 51114356 then (if q < 50880282 then (if q < 50555942 then (if q < 50448139 then (q == 50385341) else (if q < 50469852 then (q == 50448139) else (q == 50469852))) else (if q < 50574783 then (q == 50555942) else (if q < 50818185 then (q == 50574783) else (q == 50818185)))) else (if q < 50938548 then (if q < 50931011 then (q == 50880282) else (if q < 50935646 then (q == 50931011) else (q == 50935646))) else (if q < 51098207 then (q == 50938548) else (if q < 51105744 then (q == 51098207) else (q == 51105744))))) else (if q < 51565720 then (if q < 51370597 then (if q < 51132876 then (q == 51114356) else (if q < 51232066 then (q == 51132876) else (q == 51232066))) else (if q < 51371175 then (q == 51370597) else (if q < 51460527 then (q == 51371175) else (q == 51460527)))) else (if q < 51738428 then (if q < 51567827 then (q == 51565720) else (if q < 51568330 then (q == 51567827) else (q == 51568330))) else (if q < 51790159 then (q == 51738428) else (if q < 51898861 then (q == 51790159) else (q == 51898861)))))) else (if q < 52581010 then (if q < 52232391 then (if q < 52022700 then (if q < 51979601 then (q == 51950936) else (if q < 52000671 then (q == 51979601) else (q == 52000671))) else (if q < 52118132 then (q == 52022700) else (if q < 52155102 then (q == 52118132) else (q == 52155102)))) else (if q < 52537694 then (if q < 52315362 then (q == 52232391) else (if q < 52383563 then (q == 52315362) else (q == 52383563))) else (if q < 52553661 then (q == 52537694) else (if q < 52580793 then (q == 52553661) else (q == 52580793))))) else (if q < 52972645 then (if q < 52837251 then (if q < 52748206 then (q == 52581010) else (if q < 52750816 then (q == 52748206) else (q == 52750816))) else (if q < 52901994 then (q == 52837251) else (if q < 52902637 then (q == 52901994) else (q == 52902637)))) else (if q < 53247681 then (if q < 53013637 then (q == 52972645) else (if q < 53081347 then (q == 53013637) else (q == 53081347))) else (if q < 53337588 then (q == 53247681) else (if q < 53414877 then (q == 53337588) else (q == 53414877)))))))) else (if q < 56628908 then (if q < 54913523 then (if q < 53995216 then (if q < 53680308 then (if q < 53584786 then (if q < 53465606 then (q == 53427518) else (if q < 53566049 then (q == 53465606) else (q == 53566049))) else (if q < 53649529 then (q == 53584786) else (if q < 53652139 then (q == 53649529) else (q == 53652139)))) else (if q < 53914382 then (if q < 53720180 then (q == 53680308) else (if q < 53763279 then (q == 53720180) else (q == 53763279))) else (if q < 53917927 then (q == 53914382) else (if q < 53985611 then (q == 53917927) else (q == 53985611))))) else (if q < 54427843 then (if q < 54196123 then (if q < 54084480 then (q == 53995216) else (if q < 54085123 then (q == 54084480) else (q == 54085123))) else (if q < 54334288 then (q == 54196123) else (if q < 54350554 then (q == 54334288) else (q == 54350554)))) else (if q < 54832015 then (if q < 54661917 then (q == 54427843) else (if q < 54664819 then (q == 54661917) else (q == 54664819))) else (if q < 54834625 then (q == 54832015) else (if q < 54862794 then (q == 54834625) else (q == 54862794)))))) else (if q < 55677207 then (if q < 55168097 then (if q < 55096868 then (if q < 54921060 then (q == 54913523) else (if q < 55032703 then (q == 54921060) else (q == 55032703))) else (if q < 55097446 then (q == 55096868) else (if q < 55115388 then (q == 55097446) else (q == 55115388)))) else (if q < 55610329 then (if q < 55443133 then (q == 55168097) else (if q < 55533040 then (q == 55443133) else (q == 55533040))) else (if q < 55661058 then (q == 55610329) else (if q < 55668595 then (q == 55661058) else (q == 55668595))))) else (if q < 56279932 then (if q < 55933448 then (if q < 55844403 then (q == 55677207) else (if q < 55881373 then (q == 55844403) else (q == 55881373))) else (if q < 56109834 then (q == 55933448) else (if q < 56130678 then (q == 56109834) else (q == 56130678)))) else (if q < 56520206 then (if q < 56297874 then (q == 56279932) else (if q < 56301279 then (q == 56297874) else (q == 56301279))) else (if q < 56563305 then (q == 56520206) else (if q < 56563522 then (q == 56563305) else (q == 56563522))))))) else (if q < 58458532 then (if q < 57702692 then (if q < 57292320 then (if q < 56878213 then (if q < 56680983 then (q == 56628908) else (if q < 56859372 then (q == 56680983) else (q == 56859372))) else (if q < 57063859 then (q == 56878213) else (if q < 57116512 then (q == 57063859) else (q == 57116512)))) else (if q < 57313667 then (if q < 57310840 then (q == 57292320) else (if q < 57311057 then (q == 57310840) else (q == 57311057))) else (if q < 57535496 then (q == 57313667) else (if q < 57644198 then (q == 57535496) else (q == 57644198))))) else (if q < 57977728 then (if q < 57871760 then (if q < 57745791 then (q == 57702692) else (if q < 57811394 then (q == 57745791) else (q == 57811394))) else (if q < 57900439 then (q == 57871760) else (if q < 57968123 then (q == 57900439) else (q == 57968123)))) else (if q < 58128900 then (if q < 58041858 then (q == 57977728) else (if q < 58076825 then (q == 58041858) else (q == 58076825))) else (if q < 58283031 then (q == 58128900) else (if q < 58326130 then (q == 58283031) else (q == 58326130)))))) else (if q < 59425645 then (if q < 59054246 then (if q < 58647974 then (if q < 58493326 then (q == 58458532) else (if q < 58647331 then (q == 58493326) else (q == 58647331))) else (if q < 58715658 then (q == 58647974) else (if q < 58758974 then (q == 58715658) else (q == 58758974)))) else (if q < 59259311 then (if q < 59150609 then (q == 59054246) else (if q < 59206067 then (q == 59150609) else (q == 59206067))) else (if q < 59394866 then (q == 59259311) else (if q < 59397476 then (q == 59394866) else (q == 59397476))))) else (if q < 59955569 then (if q < 59730948 then (if q < 59641018 then (q == 59425645) else (if q < 59659719 then (q == 59641018) else (q == 59659719))) else (if q < 59838751 then (q == 59730948) else (if q < 59898144 then (q == 59838751) else (q == 59898144)))) else (if q < 60388553 then (if q < 60095891 then (q == 59955569) else (if q < 60173180 then (q == 60095891) else (q == 60173180))) else (if q < 60407254 then (q == 60388553) else (if q < 60653984 then (q == 60407254) else (q == 60653984))))))))) else (if q < 70430953 then (if q < 65384031 then (if q < 63105046 then (if q < 62184803 then (if q < 61626710 then (if q < 61021237 then (if q < 60842783 then (q == 60841884) else (if q < 60860725 then (q == 60842783) else (q == 60860725))) else (if q < 61138055 then (q == 61021237) else (if q < 61589419 then (q == 61138055) else (q == 61589419)))) else (if q < 61855171 then (if q < 61836470 then (q == 61626710) else (if q < 61854272 then (q == 61836470) else (q == 61854272))) else (if q < 61922560 then (q == 61855171) else (if q < 62024370 then (q == 61922560) else (q == 62024370))))) else (if q < 62771905 then (if q < 62374245 then (if q < 62265543 then (q == 62184803) else (if q < 62308642 then (q == 62265543) else (q == 62308642))) else (if q < 62601807 then (q == 62374245) else (if q < 62604709 then (q == 62601807) else (q == 62604709)))) else (if q < 63036758 then (if q < 62932338 then (q == 62771905) else (if q < 62934948 then (q == 62932338) else (q == 62934948))) else (if q < 63037336 then (q == 63036758) else (if q < 63056177 then (q == 63037336) else (q == 63056177)))))) else (if q < 64203869 then (if q < 63821263 then (if q < 63617097 then (if q < 63188579 then (q == 63105046) else (if q < 63367289 then (q == 63188579) else (q == 63367289))) else (if q < 63713460 then (q == 63617097) else (if q < 63784293 then (q == 63713460) else (q == 63784293)))) else (if q < 64049724 then (if q < 63822162 then (q == 63821263) else (if q < 63938081 then (q == 63822162) else (q == 63938081))) else (if q < 64114824 then (q == 64049724) else (if q < 64117434 then (q == 64114824) else (q == 64117434))))) else (if q < 64636496 then (if q < 64380255 then (if q < 64219822 then (q == 64203869) else (if q < 64371065 then (q == 64219822) else (q == 64371065))) else (if q < 64460995 then (q == 64380255) else (if q < 64568798 then (q == 64460995) else (q == 64568798)))) else (if q < 65003749 then (if q < 64685616 then (q == 64636496) else (if q < 64951404 then (q == 64685616) else (q == 64951404))) else (if q < 65120567 then (q == 65003749) else (if q < 65232210 then (q == 65120567) else (q == 65232210))))))) else (if q < 67930140 then (if q < 66587221 then (if q < 65868102 then (if q < 65700906 then (if q < 65562741 then (q == 65384031) else (if q < 65584088 then (q == 65562741) else (q == 65584088))) else (if q < 65751284 then (q == 65700906) else (if q < 65818982 then (q == 65751284) else (q == 65818982)))) else (if q < 66133533 then (if q < 65905072 then (q == 65868102) else (if q < 66016715 then (q == 65905072) else (q == 66016715))) else (if q < 66399321 then (q == 66133533) else (if q < 66566517 then (q == 66399321) else (q == 66566517))))) else (if q < 67316019 then (if q < 66917460 then (if q < 66652607 then (q == 66587221) else (if q < 66914850 then (q == 66652607) else (q == 66914850))) else (if q < 67087558 then (q == 66917460) else (if q < 67199201 then (q == 67087558) else (q == 67199201)))) else (if q < 67664995 then (if q < 67334756 then (q == 67316019) else (if q < 67599609 then (q == 67334756) else (q == 67599609))) else (if q < 67667897 then (q == 67664995) else (if q < 67835093 then (q == 67667897) else (q == 67835093)))))) else (if q < 69112912 then (if q < 68677675 then (if q < 68100524 then (if q < 68097336 then (q == 67930140) else (if q < 68099946 then (q == 68097336) else (q == 68099946))) else (if q < 68347144 then (q == 68100524) else (if q < 68362767 then (q == 68347144) else (q == 68362767)))) else (if q < 68847481 then (if q < 68680285 then (q == 68677675) else (if q < 68782673 then (q == 68680285) else (q == 68782673))) else (if q < 68933916 then (q == 68847481) else (if q < 69110302 then (q == 68933916) else (q == 69110302))))) else (if q < 70124693 then (if q < 69566600 then (if q < 69283010 then (q == 69112912) else (if q < 69545253 then (q == 69283010) else (q == 69545253))) else (if q < 69683418 then (q == 69566600) else (if q < 69795061 then (q == 69683418) else (q == 69795061)))) else (if q < 70295398 then (if q < 70125592 then (q == 70124693) else (if q < 70292788 then (q == 70125592) else (q == 70292788))) else (if q < 70314135 then (q == 70295398) else (if q < 70381833 then (q == 70314135) else (q == 70381833)))))))) else (if q < 78386466 then (if q < 74854740 then (if q < 72662797 then (if q < 71878870 then (if q < 71307179 then (if q < 70872228 then (q == 70430953) else (if q < 71129368 then (q == 70872228) else (q == 71129368))) else (if q < 71650409 then (q == 71307179) else (if q < 71762052 then (q == 71650409) else (q == 71762052)))) else (if q < 72320145 then (if q < 72054714 then (q == 71878870) else (if q < 72208502 then (q == 72054714) else (q == 72208502))) else (if q < 72397944 then (q == 72320145) else (if q < 72660187 then (q == 72397944) else (q == 72660187))))) else (if q < 73845861 then (if q < 73390988 then (if q < 72956037 then (q == 72662797) else (if q < 73220890 then (q == 72956037) else (q == 73220890))) else (if q < 73410332 then (q == 73390988) else (if q < 73502631 then (q == 73410332) else (q == 73502631)))) else (if q < 74138523 then (if q < 73968425 then (q == 73845861) else (if q < 74108104 then (q == 73968425) else (q == 74108104))) else (if q < 74403376 then (q == 74138523) else (if q < 74403954 then (q == 74403376) else (q == 74403954)))))) else (if q < 76598828 then (if q < 75586440 then (if q < 75150911 then (if q < 74855639 then (q == 74854740) else (if q < 74858249 then (q == 74855639) else (q == 74858249))) else (if q < 75187881 then (q == 75150911) else (if q < 75416342 then (q == 75187881) else (q == 75416342)))) else (if q < 76037226 then (if q < 75870030 then (q == 75586440) else (if q < 75935416 then (q == 75870030) else (q == 75935416))) else (if q < 76302657 then (q == 76037226) else (if q < 76370367 then (q == 76302657) else (q == 76370367))))) else (if q < 77485143 then (if q < 77050192 then (if q < 76617565 then (q == 76598828) else (if q < 76938549 then (q == 76617565) else (q == 76938549))) else (if q < 77117902 then (q == 77050192) else (if q < 77383333 then (q == 77117902) else (q == 77383333)))) else (if q < 78065482 then (if q < 77950937 then (q == 77485143) else (if q < 77953839 then (q == 77950937) else (q == 77953839))) else (if q < 78121035 then (q == 78065482) else (if q < 78232678 then (q == 78121035) else (q == 78232678))))))) else (if q < 82683886 then (if q < 80316487 then (if q < 79398854 then (if q < 78966227 then (if q < 78565819 then (q == 78386466) else (if q < 78701374 then (q == 78565819) else (q == 78701374))) else (if q < 79133423 then (q == 78966227) else (if q < 79134001 then (q == 79133423) else (q == 79134001)))) else (if q < 79917928 then (if q < 79568952 then (q == 79398854) else (if q < 79713762 then (q == 79568952) else (q == 79713762))) else (if q < 80146389 then (q == 79917928) else (if q < 80149291 then (q == 80146389) else (q == 80149291))))) else (if q < 81328875 then (if q < 80933218 then (if q < 80581340 then (q == 80316487) else (if q < 80600077 then (q == 80581340) else (q == 80600077))) else (if q < 81100414 then (q == 80933218) else (if q < 81161679 then (q == 81100414) else (q == 81161679)))) else (if q < 82047994 then (if q < 81365845 then (q == 81328875) else (if q < 81680753 then (q == 81365845) else (q == 81680753))) else (if q < 82113380 then (q == 82047994) else (if q < 82548331 then (q == 82113380) else (q == 82548331)))))) else (if q < 87403844 then (if q < 84879338 then (if q < 83295866 then (if q < 82795529 then (q == 82683886) else (if q < 83128670 then (q == 82795529) else (q == 83128670))) else (if q < 83696274 then (q == 83295866) else (if q < 84131803 then (q == 83696274) else (q == 84131803)))) else (if q < 85891726 then (if q < 85144191 then (q == 84879338) else (if q < 85663265 then (q == 85144191) else (q == 85663265))) else (if q < 86221358 then (q == 85891726) else (if q < 87111182 then (q == 86221358) else (q == 87111182))))) else (if q < 91966695 then (if q < 88416810 then (if q < 87669275 then (q == 87403844) else (if q < 87858717 then (q == 87669275) else (q == 87858717))) else (if q < 88851761 then (q == 88416810) else (if q < 89599296 then (q == 88851761) else (q == 89599296)))) else (if q < 93581808 then (if q < 92399322 then (q == 91966695) else (if q < 93414612 then (q == 92399322) else (q == 93414612))) else (if q < 94162147 then (q == 93581808) else (if q < 98144659 then (q == 94162147) else (q == 98144659)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 239061468 30085745 hit3) (upCost.drop 0) 3 77874270 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 34) 3 98144659 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 34) 2 75755370 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 33) 3 98144659 0 = false := by
  change scan (hit3) (22389289 :: downCost.drop 34) 3 98144659 0 = false
  exact scan_reassemble (hit3) 22389289 (downCost.drop 34) 3 98144659 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 33) 2 75777289 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 32) 3 98144659 0 = false := by
  change scan (hit3) (22367370 :: downCost.drop 33) 3 98144659 0 = false
  exact scan_reassemble (hit3) 22367370 (downCost.drop 33) 3 98144659 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 32) 2 75789733 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 31) 3 98144659 0 = false := by
  change scan (hit3) (22354926 :: downCost.drop 32) 3 98144659 0 = false
  exact scan_reassemble (hit3) 22354926 (downCost.drop 32) 3 98144659 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 31) 2 75833699 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 30) 3 98144659 0 = false := by
  change scan (hit3) (22310960 :: downCost.drop 31) 3 98144659 0 = false
  exact scan_reassemble (hit3) 22310960 (downCost.drop 31) 3 98144659 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 30) 2 75869150 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 29) 3 98144659 0 = false := by
  change scan (hit3) (22275509 :: downCost.drop 30) 3 98144659 0 = false
  exact scan_reassemble (hit3) 22275509 (downCost.drop 30) 3 98144659 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 29) 2 75932833 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 28) 3 98144659 0 = false := by
  change scan (hit3) (22211826 :: downCost.drop 29) 3 98144659 0 = false
  exact scan_reassemble (hit3) 22211826 (downCost.drop 29) 3 98144659 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 28) 2 76040279 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 27) 3 98144659 0 = false := by
  change scan (hit3) (22104380 :: downCost.drop 28) 3 98144659 0 = false
  exact scan_reassemble (hit3) 22104380 (downCost.drop 28) 3 98144659 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 27) 2 76104992 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 26) 3 98144659 0 = false := by
  change scan (hit3) (22039667 :: downCost.drop 27) 3 98144659 0 = false
  exact scan_reassemble (hit3) 22039667 (downCost.drop 27) 3 98144659 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 26) 2 76140369 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 25) 3 98144659 0 = false := by
  change scan (hit3) (22004290 :: downCost.drop 26) 3 98144659 0 = false
  exact scan_reassemble (hit3) 22004290 (downCost.drop 26) 3 98144659 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 25) 2 76217572 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 24) 3 98144659 0 = false := by
  change scan (hit3) (21927087 :: downCost.drop 25) 3 98144659 0 = false
  exact scan_reassemble (hit3) 21927087 (downCost.drop 25) 3 98144659 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 24) 2 76259566 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 23) 3 98144659 0 = false := by
  change scan (hit3) (21885093 :: downCost.drop 24) 3 98144659 0 = false
  exact scan_reassemble (hit3) 21885093 (downCost.drop 24) 3 98144659 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 23) 2 76350771 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 22) 3 98144659 0 = false := by
  change scan (hit3) (21793888 :: downCost.drop 23) 3 98144659 0 = false
  exact scan_reassemble (hit3) 21793888 (downCost.drop 23) 3 98144659 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 22) 2 76755343 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 21) 3 98144659 0 = false := by
  change scan (hit3) (21389316 :: downCost.drop 22) 3 98144659 0 = false
  exact scan_reassemble (hit3) 21389316 (downCost.drop 22) 3 98144659 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 21) 2 76898490 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 20) 3 98144659 0 = false := by
  change scan (hit3) (21246169 :: downCost.drop 21) 3 98144659 0 = false
  exact scan_reassemble (hit3) 21246169 (downCost.drop 21) 3 98144659 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 20) 2 77139221 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 19) 3 98144659 0 = false := by
  change scan (hit3) (21005438 :: downCost.drop 20) 3 98144659 0 = false
  exact scan_reassemble (hit3) 21005438 (downCost.drop 20) 3 98144659 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 19) 2 77226828 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk32 : scan (hit3) (downCost.drop 18) 3 98144659 0 = false := by
  change scan (hit3) (20917831 :: downCost.drop 19) 3 98144659 0 = false
  exact scan_reassemble (hit3) 20917831 (downCost.drop 19) 3 98144659 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk33 : scan (hit3) (downCost.drop 18) 2 77725092 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk34 : scan (hit3) (downCost.drop 17) 3 98144659 0 = false := by
  change scan (hit3) (20419567 :: downCost.drop 18) 3 98144659 0 = false
  exact scan_reassemble (hit3) 20419567 (downCost.drop 18) 3 98144659 0
    (by decide) (by decide) down3Chunk32 down3Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk35 : scan (hit3) (downCost.drop 17) 2 77837597 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk36 : scan (hit3) (downCost.drop 16) 3 98144659 0 = false := by
  change scan (hit3) (20307062 :: downCost.drop 17) 3 98144659 0 = false
  exact scan_reassemble (hit3) 20307062 (downCost.drop 17) 3 98144659 0
    (by decide) (by decide) down3Chunk34 down3Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk37 : scan (hit3) (downCost.drop 16) 2 78202962 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk38 : scan (hit3) (downCost.drop 15) 3 98144659 0 = false := by
  change scan (hit3) (19941697 :: downCost.drop 16) 3 98144659 0 = false
  exact scan_reassemble (hit3) 19941697 (downCost.drop 16) 3 98144659 0
    (by decide) (by decide) down3Chunk36 down3Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk39 : scan (hit3) (downCost.drop 15) 2 78612706 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk40 : scan (hit3) (downCost.drop 14) 3 98144659 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 3 98144659 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 3 98144659 0
    (by decide) (by decide) down3Chunk38 down3Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk41 : scan (hit3) (downCost.drop 15) 2 78912225 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk42 : scan (hit3) (downCost.drop 15) 1 59380272 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk43 : scan (hit3) (downCost.drop 14) 2 78912225 19232434 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 78912225 19232434 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 78912225 19232434
    (by decide) (by decide) down3Chunk41 down3Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk44 : scan (hit3) (downCost.drop 13) 3 98144659 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 3 98144659 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 3 98144659 0
    (by decide) (by decide) down3Chunk40 down3Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk45 : scan (hit3) (downCost.drop 15) 2 79403678 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk46 : scan (hit3) (downCost.drop 15) 1 59871725 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk47 : scan (hit3) (downCost.drop 14) 2 79403678 18740981 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 79403678 18740981 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 79403678 18740981
    (by decide) (by decide) down3Chunk45 down3Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk48 : scan (hit3) (downCost.drop 14) 1 60171244 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk49 : scan (hit3) (downCost.drop 13) 2 79403678 18740981 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 79403678 18740981 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 79403678 18740981
    (by decide) (by decide) down3Chunk47 down3Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk50 : scan (hit3) (downCost.drop 12) 3 98144659 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 3 98144659 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 3 98144659 0
    (by decide) (by decide) down3Chunk44 down3Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk51 : scan (hit3) (downCost.drop 15) 2 79949014 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk52 : scan (hit3) (downCost.drop 15) 1 60417061 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk53 : scan (hit3) (downCost.drop 14) 2 79949014 18195645 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 79949014 18195645 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 79949014 18195645
    (by decide) (by decide) down3Chunk51 down3Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk54 : scan (hit3) (downCost.drop 14) 1 60716580 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk55 : scan (hit3) (downCost.drop 13) 2 79949014 18195645 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 79949014 18195645 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 79949014 18195645
    (by decide) (by decide) down3Chunk53 down3Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk56 : scan (hit3) (downCost.drop 13) 1 61208033 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk57 : scan (hit3) (downCost.drop 12) 2 79949014 18195645 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 79949014 18195645 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 79949014 18195645
    (by decide) (by decide) down3Chunk55 down3Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk58 : scan (hit3) (downCost.drop 11) 3 98144659 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 3 98144659 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 3 98144659 0
    (by decide) (by decide) down3Chunk50 down3Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk59 : scan (hit3) (downCost.drop 15) 2 80143420 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk60 : scan (hit3) (downCost.drop 15) 1 60611467 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk61 : scan (hit3) (downCost.drop 14) 2 80143420 18001239 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 80143420 18001239 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 80143420 18001239
    (by decide) (by decide) down3Chunk59 down3Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk62 : scan (hit3) (downCost.drop 14) 1 60910986 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk63 : scan (hit3) (downCost.drop 13) 2 80143420 18001239 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 80143420 18001239 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 80143420 18001239
    (by decide) (by decide) down3Chunk61 down3Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk64 : scan (hit3) (downCost.drop 13) 1 61402439 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk65 : scan (hit3) (downCost.drop 12) 2 80143420 18001239 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 80143420 18001239 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 80143420 18001239
    (by decide) (by decide) down3Chunk63 down3Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk66 : scan (hit3) (downCost.drop 12) 1 61947775 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk67 : scan (hit3) (downCost.drop 11) 2 80143420 18001239 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 80143420 18001239 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 80143420 18001239
    (by decide) (by decide) down3Chunk65 down3Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk68 : scan (hit3) (downCost.drop 10) 3 98144659 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 3 98144659 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 3 98144659 0
    (by decide) (by decide) down3Chunk58 down3Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk69 : scan (hit3) (downCost.drop 15) 2 81216671 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk70 : scan (hit3) (downCost.drop 15) 1 61684718 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk71 : scan (hit3) (downCost.drop 14) 2 81216671 16927988 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 81216671 16927988 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 81216671 16927988
    (by decide) (by decide) down3Chunk69 down3Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk72 : scan (hit3) (downCost.drop 14) 1 61984237 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk73 : scan (hit3) (downCost.drop 13) 2 81216671 16927988 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 81216671 16927988 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 81216671 16927988
    (by decide) (by decide) down3Chunk71 down3Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk74 : scan (hit3) (downCost.drop 13) 1 62475690 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk75 : scan (hit3) (downCost.drop 12) 2 81216671 16927988 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 81216671 16927988 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 81216671 16927988
    (by decide) (by decide) down3Chunk73 down3Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk76 : scan (hit3) (downCost.drop 12) 1 63021026 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk77 : scan (hit3) (downCost.drop 11) 2 81216671 16927988 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 81216671 16927988 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 81216671 16927988
    (by decide) (by decide) down3Chunk75 down3Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk78 : scan (hit3) (downCost.drop 11) 1 63215432 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk79 : scan (hit3) (downCost.drop 10) 2 81216671 16927988 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 81216671 16927988 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 81216671 16927988
    (by decide) (by decide) down3Chunk77 down3Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk80 : scan (hit3) (downCost.drop 9) 3 98144659 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 3 98144659 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 3 98144659 0
    (by decide) (by decide) down3Chunk68 down3Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk81 : scan (hit3) (downCost.drop 15) 2 81452607 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk82 : scan (hit3) (downCost.drop 15) 1 61920654 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk83 : scan (hit3) (downCost.drop 14) 2 81452607 16692052 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 81452607 16692052 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 81452607 16692052
    (by decide) (by decide) down3Chunk81 down3Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk84 : scan (hit3) (downCost.drop 14) 1 62220173 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk85 : scan (hit3) (downCost.drop 13) 2 81452607 16692052 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 81452607 16692052 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 81452607 16692052
    (by decide) (by decide) down3Chunk83 down3Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk86 : scan (hit3) (downCost.drop 13) 1 62711626 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk87 : scan (hit3) (downCost.drop 12) 2 81452607 16692052 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 81452607 16692052 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 81452607 16692052
    (by decide) (by decide) down3Chunk85 down3Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk88 : scan (hit3) (downCost.drop 12) 1 63256962 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk89 : scan (hit3) (downCost.drop 11) 2 81452607 16692052 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 81452607 16692052 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 81452607 16692052
    (by decide) (by decide) down3Chunk87 down3Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk90 : scan (hit3) (downCost.drop 11) 1 63451368 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk91 : scan (hit3) (downCost.drop 10) 2 81452607 16692052 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 81452607 16692052 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 81452607 16692052
    (by decide) (by decide) down3Chunk89 down3Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk92 : scan (hit3) (downCost.drop 10) 1 64524619 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk93 : scan (hit3) (downCost.drop 9) 2 81452607 16692052 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 81452607 16692052 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 81452607 16692052
    (by decide) (by decide) down3Chunk91 down3Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk94 : scan (hit3) (downCost.drop 8) 3 98144659 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 3 98144659 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 3 98144659 0
    (by decide) (by decide) down3Chunk80 down3Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk95 : scan (hit3) (downCost.drop 15) 2 81946984 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk96 : scan (hit3) (downCost.drop 15) 1 62415031 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk97 : scan (hit3) (downCost.drop 14) 2 81946984 16197675 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 81946984 16197675 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 81946984 16197675
    (by decide) (by decide) down3Chunk95 down3Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk98 : scan (hit3) (downCost.drop 14) 1 62714550 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk99 : scan (hit3) (downCost.drop 13) 2 81946984 16197675 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 81946984 16197675 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 81946984 16197675
    (by decide) (by decide) down3Chunk97 down3Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk100 : scan (hit3) (downCost.drop 13) 1 63206003 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk101 : scan (hit3) (downCost.drop 12) 2 81946984 16197675 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 81946984 16197675 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 81946984 16197675
    (by decide) (by decide) down3Chunk99 down3Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk102 : scan (hit3) (downCost.drop 12) 1 63751339 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk103 : scan (hit3) (downCost.drop 11) 2 81946984 16197675 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 81946984 16197675 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 81946984 16197675
    (by decide) (by decide) down3Chunk101 down3Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk104 : scan (hit3) (downCost.drop 11) 1 63945745 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk105 : scan (hit3) (downCost.drop 10) 2 81946984 16197675 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 81946984 16197675 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 81946984 16197675
    (by decide) (by decide) down3Chunk103 down3Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk106 : scan (hit3) (downCost.drop 10) 1 65018996 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk107 : scan (hit3) (downCost.drop 9) 2 81946984 16197675 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 81946984 16197675 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 81946984 16197675
    (by decide) (by decide) down3Chunk105 down3Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk108 : scan (hit3) (downCost.drop 9) 1 65254932 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk109 : scan (hit3) (downCost.drop 8) 2 81946984 16197675 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 81946984 16197675 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 81946984 16197675
    (by decide) (by decide) down3Chunk107 down3Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk110 : scan (hit3) (downCost.drop 7) 3 98144659 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 3 98144659 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 3 98144659 0
    (by decide) (by decide) down3Chunk94 down3Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk111 : scan (hit3) (downCost.drop 15) 2 82205737 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk112 : scan (hit3) (downCost.drop 15) 1 62673784 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk113 : scan (hit3) (downCost.drop 14) 2 82205737 15938922 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 82205737 15938922 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 82205737 15938922
    (by decide) (by decide) down3Chunk111 down3Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk114 : scan (hit3) (downCost.drop 14) 1 62973303 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk115 : scan (hit3) (downCost.drop 13) 2 82205737 15938922 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 82205737 15938922 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 82205737 15938922
    (by decide) (by decide) down3Chunk113 down3Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk116 : scan (hit3) (downCost.drop 13) 1 63464756 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk117 : scan (hit3) (downCost.drop 12) 2 82205737 15938922 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 82205737 15938922 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 82205737 15938922
    (by decide) (by decide) down3Chunk115 down3Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk118 : scan (hit3) (downCost.drop 12) 1 64010092 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk119 : scan (hit3) (downCost.drop 11) 2 82205737 15938922 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 82205737 15938922 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 82205737 15938922
    (by decide) (by decide) down3Chunk117 down3Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk120 : scan (hit3) (downCost.drop 11) 1 64204498 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk121 : scan (hit3) (downCost.drop 10) 2 82205737 15938922 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 82205737 15938922 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 82205737 15938922
    (by decide) (by decide) down3Chunk119 down3Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk122 : scan (hit3) (downCost.drop 10) 1 65277749 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk123 : scan (hit3) (downCost.drop 9) 2 82205737 15938922 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 82205737 15938922 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 82205737 15938922
    (by decide) (by decide) down3Chunk121 down3Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk124 : scan (hit3) (downCost.drop 9) 1 65513685 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk125 : scan (hit3) (downCost.drop 8) 2 82205737 15938922 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 82205737 15938922 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 82205737 15938922
    (by decide) (by decide) down3Chunk123 down3Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk126 : scan (hit3) (downCost.drop 8) 1 66008062 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk127 : scan (hit3) (downCost.drop 7) 2 82205737 15938922 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 82205737 15938922 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 82205737 15938922
    (by decide) (by decide) down3Chunk125 down3Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk128 : scan (hit3) (downCost.drop 6) 3 98144659 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 3 98144659 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 3 98144659 0
    (by decide) (by decide) down3Chunk110 down3Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk129 : scan (hit3) (downCost.drop 15) 2 83930238 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk130 : scan (hit3) (downCost.drop 15) 1 64398285 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk131 : scan (hit3) (downCost.drop 14) 2 83930238 14214421 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 83930238 14214421 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 83930238 14214421
    (by decide) (by decide) down3Chunk129 down3Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk132 : scan (hit3) (downCost.drop 14) 1 64697804 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk133 : scan (hit3) (downCost.drop 13) 2 83930238 14214421 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 83930238 14214421 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 83930238 14214421
    (by decide) (by decide) down3Chunk131 down3Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk134 : scan (hit3) (downCost.drop 13) 1 65189257 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk135 : scan (hit3) (downCost.drop 12) 2 83930238 14214421 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 83930238 14214421 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 83930238 14214421
    (by decide) (by decide) down3Chunk133 down3Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk136 : scan (hit3) (downCost.drop 12) 1 65734593 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk137 : scan (hit3) (downCost.drop 11) 2 83930238 14214421 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 83930238 14214421 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 83930238 14214421
    (by decide) (by decide) down3Chunk135 down3Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk138 : scan (hit3) (downCost.drop 11) 1 65928999 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk139 : scan (hit3) (downCost.drop 10) 2 83930238 14214421 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 83930238 14214421 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 83930238 14214421
    (by decide) (by decide) down3Chunk137 down3Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk140 : scan (hit3) (downCost.drop 10) 1 67002250 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk141 : scan (hit3) (downCost.drop 9) 2 83930238 14214421 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 83930238 14214421 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 83930238 14214421
    (by decide) (by decide) down3Chunk139 down3Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk142 : scan (hit3) (downCost.drop 9) 1 67238186 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk143 : scan (hit3) (downCost.drop 8) 2 83930238 14214421 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 83930238 14214421 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 83930238 14214421
    (by decide) (by decide) down3Chunk141 down3Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk144 : scan (hit3) (downCost.drop 8) 1 67732563 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk145 : scan (hit3) (downCost.drop 7) 2 83930238 14214421 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 83930238 14214421 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 83930238 14214421
    (by decide) (by decide) down3Chunk143 down3Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk146 : scan (hit3) (downCost.drop 7) 1 67991316 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk147 : scan (hit3) (downCost.drop 6) 2 83930238 14214421 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 83930238 14214421 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 83930238 14214421
    (by decide) (by decide) down3Chunk145 down3Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk148 : scan (hit3) (downCost.drop 5) 3 98144659 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 3 98144659 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 3 98144659 0
    (by decide) (by decide) down3Chunk128 down3Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk149 : scan (hit3) (downCost.drop 15) 2 85975463 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk150 : scan (hit3) (downCost.drop 15) 1 66443510 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk151 : scan (hit3) (downCost.drop 14) 2 85975463 12169196 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 85975463 12169196 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 85975463 12169196
    (by decide) (by decide) down3Chunk149 down3Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk152 : scan (hit3) (downCost.drop 14) 1 66743029 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk153 : scan (hit3) (downCost.drop 13) 2 85975463 12169196 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 85975463 12169196 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 85975463 12169196
    (by decide) (by decide) down3Chunk151 down3Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk154 : scan (hit3) (downCost.drop 13) 1 67234482 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk155 : scan (hit3) (downCost.drop 12) 2 85975463 12169196 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 85975463 12169196 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 85975463 12169196
    (by decide) (by decide) down3Chunk153 down3Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk156 : scan (hit3) (downCost.drop 12) 1 67779818 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk157 : scan (hit3) (downCost.drop 11) 2 85975463 12169196 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 85975463 12169196 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 85975463 12169196
    (by decide) (by decide) down3Chunk155 down3Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk158 : scan (hit3) (downCost.drop 11) 1 67974224 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk159 : scan (hit3) (downCost.drop 10) 2 85975463 12169196 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 85975463 12169196 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 85975463 12169196
    (by decide) (by decide) down3Chunk157 down3Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk160 : scan (hit3) (downCost.drop 10) 1 69047475 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk161 : scan (hit3) (downCost.drop 9) 2 85975463 12169196 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 85975463 12169196 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 85975463 12169196
    (by decide) (by decide) down3Chunk159 down3Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk162 : scan (hit3) (downCost.drop 9) 1 69283411 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk163 : scan (hit3) (downCost.drop 8) 2 85975463 12169196 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 85975463 12169196 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 85975463 12169196
    (by decide) (by decide) down3Chunk161 down3Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk164 : scan (hit3) (downCost.drop 8) 1 69777788 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk165 : scan (hit3) (downCost.drop 7) 2 85975463 12169196 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 85975463 12169196 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 85975463 12169196
    (by decide) (by decide) down3Chunk163 down3Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk166 : scan (hit3) (downCost.drop 7) 1 70036541 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk167 : scan (hit3) (downCost.drop 6) 2 85975463 12169196 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 85975463 12169196 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 85975463 12169196
    (by decide) (by decide) down3Chunk165 down3Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk168 : scan (hit3) (downCost.drop 6) 1 71761042 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk169 : scan (hit3) (downCost.drop 5) 2 85975463 12169196 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 85975463 12169196 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 85975463 12169196
    (by decide) (by decide) down3Chunk167 down3Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk170 : scan (hit3) (downCost.drop 4) 3 98144659 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 3 98144659 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 3 98144659 0
    (by decide) (by decide) down3Chunk148 down3Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk171 : scan (hit3) (downCost.drop 15) 2 86734898 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk172 : scan (hit3) (downCost.drop 15) 1 67202945 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk173 : scan (hit3) (downCost.drop 14) 2 86734898 11409761 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 86734898 11409761 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 86734898 11409761
    (by decide) (by decide) down3Chunk171 down3Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk174 : scan (hit3) (downCost.drop 14) 1 67502464 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk175 : scan (hit3) (downCost.drop 13) 2 86734898 11409761 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 86734898 11409761 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 86734898 11409761
    (by decide) (by decide) down3Chunk173 down3Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk176 : scan (hit3) (downCost.drop 13) 1 67993917 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk177 : scan (hit3) (downCost.drop 12) 2 86734898 11409761 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 86734898 11409761 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 86734898 11409761
    (by decide) (by decide) down3Chunk175 down3Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk178 : scan (hit3) (downCost.drop 12) 1 68539253 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk179 : scan (hit3) (downCost.drop 11) 2 86734898 11409761 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 86734898 11409761 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 86734898 11409761
    (by decide) (by decide) down3Chunk177 down3Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk180 : scan (hit3) (downCost.drop 11) 1 68733659 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk181 : scan (hit3) (downCost.drop 10) 2 86734898 11409761 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 86734898 11409761 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 86734898 11409761
    (by decide) (by decide) down3Chunk179 down3Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk182 : scan (hit3) (downCost.drop 10) 1 69806910 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk183 : scan (hit3) (downCost.drop 9) 2 86734898 11409761 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 86734898 11409761 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 86734898 11409761
    (by decide) (by decide) down3Chunk181 down3Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk184 : scan (hit3) (downCost.drop 9) 1 70042846 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk185 : scan (hit3) (downCost.drop 8) 2 86734898 11409761 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 86734898 11409761 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 86734898 11409761
    (by decide) (by decide) down3Chunk183 down3Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk186 : scan (hit3) (downCost.drop 8) 1 70537223 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk187 : scan (hit3) (downCost.drop 7) 2 86734898 11409761 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 86734898 11409761 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 86734898 11409761
    (by decide) (by decide) down3Chunk185 down3Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk188 : scan (hit3) (downCost.drop 7) 1 70795976 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk189 : scan (hit3) (downCost.drop 6) 2 86734898 11409761 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 86734898 11409761 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 86734898 11409761
    (by decide) (by decide) down3Chunk187 down3Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk190 : scan (hit3) (downCost.drop 6) 1 72520477 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk191 : scan (hit3) (downCost.drop 5) 2 86734898 11409761 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 86734898 11409761 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 86734898 11409761
    (by decide) (by decide) down3Chunk189 down3Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk192 : scan (hit3) (downCost.drop 5) 1 74565702 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk193 : scan (hit3) (downCost.drop 4) 2 86734898 11409761 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 86734898 11409761 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 86734898 11409761
    (by decide) (by decide) down3Chunk191 down3Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk194 : scan (hit3) (downCost.drop 3) 3 98144659 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 3 98144659 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 3 98144659 0
    (by decide) (by decide) down3Chunk170 down3Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk195 : scan (hit3) (downCost.drop 15) 2 87129984 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk196 : scan (hit3) (downCost.drop 15) 1 67598031 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk197 : scan (hit3) (downCost.drop 14) 2 87129984 11014675 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 87129984 11014675
    (by decide) (by decide) down3Chunk195 down3Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk198 : scan (hit3) (downCost.drop 14) 1 67897550 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk199 : scan (hit3) (downCost.drop 13) 2 87129984 11014675 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 87129984 11014675
    (by decide) (by decide) down3Chunk197 down3Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk200 : scan (hit3) (downCost.drop 13) 1 68389003 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk201 : scan (hit3) (downCost.drop 12) 2 87129984 11014675 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 87129984 11014675
    (by decide) (by decide) down3Chunk199 down3Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk202 : scan (hit3) (downCost.drop 12) 1 68934339 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk203 : scan (hit3) (downCost.drop 11) 2 87129984 11014675 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 87129984 11014675
    (by decide) (by decide) down3Chunk201 down3Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk204 : scan (hit3) (downCost.drop 11) 1 69128745 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk205 : scan (hit3) (downCost.drop 10) 2 87129984 11014675 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 87129984 11014675
    (by decide) (by decide) down3Chunk203 down3Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk206 : scan (hit3) (downCost.drop 10) 1 70201996 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk207 : scan (hit3) (downCost.drop 9) 2 87129984 11014675 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 87129984 11014675
    (by decide) (by decide) down3Chunk205 down3Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk208 : scan (hit3) (downCost.drop 9) 1 70437932 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk209 : scan (hit3) (downCost.drop 8) 2 87129984 11014675 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 87129984 11014675
    (by decide) (by decide) down3Chunk207 down3Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk210 : scan (hit3) (downCost.drop 8) 1 70932309 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk211 : scan (hit3) (downCost.drop 7) 2 87129984 11014675 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 87129984 11014675
    (by decide) (by decide) down3Chunk209 down3Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk212 : scan (hit3) (downCost.drop 7) 1 71191062 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk213 : scan (hit3) (downCost.drop 6) 2 87129984 11014675 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 87129984 11014675
    (by decide) (by decide) down3Chunk211 down3Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk214 : scan (hit3) (downCost.drop 6) 1 72915563 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk215 : scan (hit3) (downCost.drop 5) 2 87129984 11014675 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 87129984 11014675
    (by decide) (by decide) down3Chunk213 down3Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk216 : scan (hit3) (downCost.drop 5) 1 74960788 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk217 : scan (hit3) (downCost.drop 4) 2 87129984 11014675 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 87129984 11014675
    (by decide) (by decide) down3Chunk215 down3Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk218 : scan (hit3) (downCost.drop 4) 1 75720223 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk219 : scan (hit3) (downCost.drop 3) 2 87129984 11014675 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 87129984 11014675 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 87129984 11014675
    (by decide) (by decide) down3Chunk217 down3Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk220 : scan (hit3) (downCost.drop 2) 3 98144659 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 3 98144659 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 3 98144659 0
    (by decide) (by decide) down3Chunk194 down3Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk221 : scan (hit3) (downCost.drop 15) 2 87951805 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk222 : scan (hit3) (downCost.drop 15) 1 68419852 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk223 : scan (hit3) (downCost.drop 14) 2 87951805 10192854 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 87951805 10192854
    (by decide) (by decide) down3Chunk221 down3Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk224 : scan (hit3) (downCost.drop 14) 1 68719371 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk225 : scan (hit3) (downCost.drop 13) 2 87951805 10192854 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 87951805 10192854
    (by decide) (by decide) down3Chunk223 down3Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk226 : scan (hit3) (downCost.drop 13) 1 69210824 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk227 : scan (hit3) (downCost.drop 12) 2 87951805 10192854 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 87951805 10192854
    (by decide) (by decide) down3Chunk225 down3Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk228 : scan (hit3) (downCost.drop 12) 1 69756160 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk229 : scan (hit3) (downCost.drop 11) 2 87951805 10192854 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 87951805 10192854
    (by decide) (by decide) down3Chunk227 down3Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk230 : scan (hit3) (downCost.drop 11) 1 69950566 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk231 : scan (hit3) (downCost.drop 10) 2 87951805 10192854 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 87951805 10192854
    (by decide) (by decide) down3Chunk229 down3Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk232 : scan (hit3) (downCost.drop 10) 1 71023817 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk233 : scan (hit3) (downCost.drop 9) 2 87951805 10192854 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 87951805 10192854
    (by decide) (by decide) down3Chunk231 down3Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk234 : scan (hit3) (downCost.drop 9) 1 71259753 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk235 : scan (hit3) (downCost.drop 8) 2 87951805 10192854 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 87951805 10192854
    (by decide) (by decide) down3Chunk233 down3Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk236 : scan (hit3) (downCost.drop 8) 1 71754130 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk237 : scan (hit3) (downCost.drop 7) 2 87951805 10192854 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 87951805 10192854
    (by decide) (by decide) down3Chunk235 down3Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk238 : scan (hit3) (downCost.drop 7) 1 72012883 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk239 : scan (hit3) (downCost.drop 6) 2 87951805 10192854 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 87951805 10192854
    (by decide) (by decide) down3Chunk237 down3Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk240 : scan (hit3) (downCost.drop 6) 1 73737384 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk241 : scan (hit3) (downCost.drop 5) 2 87951805 10192854 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 87951805 10192854
    (by decide) (by decide) down3Chunk239 down3Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk242 : scan (hit3) (downCost.drop 5) 1 75782609 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk243 : scan (hit3) (downCost.drop 4) 2 87951805 10192854 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 87951805 10192854
    (by decide) (by decide) down3Chunk241 down3Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk244 : scan (hit3) (downCost.drop 4) 1 76542044 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk245 : scan (hit3) (downCost.drop 3) 2 87951805 10192854 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 87951805 10192854
    (by decide) (by decide) down3Chunk243 down3Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk246 : scan (hit3) (downCost.drop 3) 1 76937130 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk247 : scan (hit3) (downCost.drop 2) 2 87951805 10192854 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 2 87951805 10192854 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 2 87951805 10192854
    (by decide) (by decide) down3Chunk245 down3Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk248 : scan (hit3) (downCost.drop 1) 3 98144659 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 2) 3 98144659 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 2) 3 98144659 0
    (by decide) (by decide) down3Chunk220 down3Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk249 : scan (hit3) (downCost.drop 15) 2 89266443 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk250 : scan (hit3) (downCost.drop 15) 1 69734490 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk251 : scan (hit3) (downCost.drop 14) 2 89266443 8878216 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 89266443 8878216
    (by decide) (by decide) down3Chunk249 down3Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk252 : scan (hit3) (downCost.drop 14) 1 70034009 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk253 : scan (hit3) (downCost.drop 13) 2 89266443 8878216 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 89266443 8878216
    (by decide) (by decide) down3Chunk251 down3Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk254 : scan (hit3) (downCost.drop 13) 1 70525462 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk255 : scan (hit3) (downCost.drop 12) 2 89266443 8878216 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 89266443 8878216
    (by decide) (by decide) down3Chunk253 down3Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk256 : scan (hit3) (downCost.drop 12) 1 71070798 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk257 : scan (hit3) (downCost.drop 11) 2 89266443 8878216 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 89266443 8878216
    (by decide) (by decide) down3Chunk255 down3Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk258 : scan (hit3) (downCost.drop 11) 1 71265204 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk259 : scan (hit3) (downCost.drop 10) 2 89266443 8878216 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 89266443 8878216
    (by decide) (by decide) down3Chunk257 down3Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk260 : scan (hit3) (downCost.drop 10) 1 72338455 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk261 : scan (hit3) (downCost.drop 9) 2 89266443 8878216 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 89266443 8878216
    (by decide) (by decide) down3Chunk259 down3Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk262 : scan (hit3) (downCost.drop 9) 1 72574391 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk263 : scan (hit3) (downCost.drop 8) 2 89266443 8878216 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 89266443 8878216
    (by decide) (by decide) down3Chunk261 down3Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk264 : scan (hit3) (downCost.drop 8) 1 73068768 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk265 : scan (hit3) (downCost.drop 7) 2 89266443 8878216 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 89266443 8878216
    (by decide) (by decide) down3Chunk263 down3Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk266 : scan (hit3) (downCost.drop 7) 1 73327521 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk267 : scan (hit3) (downCost.drop 6) 2 89266443 8878216 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 89266443 8878216
    (by decide) (by decide) down3Chunk265 down3Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk268 : scan (hit3) (downCost.drop 6) 1 75052022 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk269 : scan (hit3) (downCost.drop 5) 2 89266443 8878216 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 89266443 8878216
    (by decide) (by decide) down3Chunk267 down3Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk270 : scan (hit3) (downCost.drop 5) 1 77097247 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk271 : scan (hit3) (downCost.drop 4) 2 89266443 8878216 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 89266443 8878216
    (by decide) (by decide) down3Chunk269 down3Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk272 : scan (hit3) (downCost.drop 4) 1 77856682 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk273 : scan (hit3) (downCost.drop 3) 2 89266443 8878216 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 89266443 8878216
    (by decide) (by decide) down3Chunk271 down3Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk274 : scan (hit3) (downCost.drop 3) 1 78251768 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk275 : scan (hit3) (downCost.drop 2) 2 89266443 8878216 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 2 89266443 8878216
    (by decide) (by decide) down3Chunk273 down3Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk276 : scan (hit3) (downCost.drop 2) 1 79073589 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk277 : scan (hit3) (downCost.drop 1) 2 89266443 8878216 = false := by
  change scan (hit3) (10192854 :: downCost.drop 2) 2 89266443 8878216 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 2) 2 89266443 8878216
    (by decide) (by decide) down3Chunk275 down3Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 3 98144659 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 1) 3 98144659 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 1) 3 98144659 0
    (by decide) (by decide) down3Chunk248 down3Chunk277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 107960015 3 3 30085745 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781] : List ℕ).toFinset upCost.toFinset 3 4252781 9815356
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up3
  · simpa only [List.drop_zero] using down3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H4 := SparseExchangePoints.answer
