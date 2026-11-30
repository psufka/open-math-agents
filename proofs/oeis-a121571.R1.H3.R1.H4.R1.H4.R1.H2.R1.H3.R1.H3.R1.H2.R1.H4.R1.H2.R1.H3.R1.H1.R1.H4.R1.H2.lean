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
private theorem qBound : ∀ q ∈ queries, q ≤ 247478876+99542607 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 32042218 then (if q < 25197366 then (if q < 21941230 then (if q < 20515810 then (if q < 19709386 then (if q < 19483025 then (if q < 19293909 then (if q < 19208888 then (if q < 19156179 then (if q < 19153393 then (q == 19073494) else (q == 19153393)) else (if q < 19158789 then (q == 19156179) else (q == 19158789))) else (if q < 19249586 then (if q < 19230235 then (q == 19208888) else (q == 19230235)) else (if q < 19250164 then (q == 19249586) else (q == 19250164)))) else (if q < 19397431 then (if q < 19347053 then (if q < 19328887 then (q == 19293909) else (q == 19328887)) else (if q < 19368766 then (q == 19347053) else (q == 19368766))) else (if q < 19440530 then (if q < 19401034 then (q == 19397431) else (q == 19401034)) else (if q < 19465129 then (q == 19440530) else (q == 19465129))))) else (if q < 19623541 then (if q < 19557348 then (if q < 19514249 then (if q < 19483924 then (q == 19483025) else (q == 19483924)) else (if q < 19551219 then (q == 19514249) else (q == 19551219))) else (if q < 19573831 then (if q < 19568230 then (q == 19557348) else (q == 19568230)) else (if q < 19576085 then (q == 19573831) else (q == 19576085)))) else (if q < 19662862 then (if q < 19651120 then (if q < 19629495 then (q == 19623541) else (q == 19629495)) else (if q < 19653730 then (q == 19651120) else (q == 19653730))) else (if q < 19700950 then (if q < 19672467 then (q == 19662862) else (q == 19672467)) else (if q < 19701849 then (q == 19700950) else (if q < 19704459 then (q == 19701849) else (q == 19704459))))))) else (if q < 20148569 then (if q < 19906324 then (if q < 19789285 then (if q < 19740165 then (if q < 19711996 then (q == 19709386) else (q == 19711996)) else (if q < 19779680 then (q == 19740165) else (q == 19779680))) else (if q < 19833661 then (if q < 19796691 then (q == 19789285) else (q == 19796691)) else (if q < 19840938 then (q == 19833661) else (q == 19840938)))) else (if q < 20034091 then (if q < 19974239 then (if q < 19909226 then (q == 19906324) else (q == 19909226)) else (if q < 19997121 then (q == 19974239) else (q == 19997121))) else (if q < 20052802 then (if q < 20045468 then (q == 20034091) else (q == 20045468)) else (if q < 20076422 then (q == 20052802) else (q == 20076422))))) else (if q < 20298754 then (if q < 20230560 then (if q < 20171469 then (if q < 20153271 then (q == 20148569) else (q == 20153271)) else (if q < 20212664 then (q == 20171469) else (q == 20212664))) else (if q < 20262552 then (if q < 20233368 then (q == 20230560) else (q == 20233368)) else (if q < 20270089 then (q == 20262552) else (q == 20270089)))) else (if q < 20342070 then (if q < 20341275 then (if q < 20338665 then (q == 20298754) else (q == 20338665)) else (if q < 20341853 then (q == 20341275) else (q == 20341853))) else (if q < 20485429 then (if q < 20432650 then (q == 20342070) else (q == 20432650)) else (if q < 20487700 then (q == 20485429) else (if q < 20513365 then (q == 20487700) else (q == 20513365)))))))) else (if q < 21260900 then (if q < 20921614 then (if q < 20721774 then (if q < 20588473 then (if q < 20563607 then (if q < 20560997 then (q == 20515810) else (q == 20560997)) else (if q < 20581196 then (q == 20563607) else (q == 20581196))) else (if q < 20665511 then (if q < 20604096 then (q == 20588473) else (q == 20604096)) else (if q < 20716240 then (q == 20665511) else (q == 20716240)))) else (if q < 20845348 then (if q < 20781626 then (if q < 20733705 then (q == 20721774) else (q == 20733705)) else (if q < 20806027 then (q == 20781626) else (q == 20806027))) else (if q < 20900163 then (if q < 20883436 then (q == 20845348) else (q == 20883436)) else (if q < 20919004 then (q == 20900163) else (q == 20919004))))) else (if q < 21120384 then (if q < 21016147 then (if q < 20980903 then (if q < 20962166 then (q == 20921614) else (q == 20962166)) else (if q < 21008741 then (q == 20980903) else (q == 21008741))) else (if q < 21071458 then (if q < 21024002 then (q == 21016147) else (q == 21024002)) else (if q < 21088810 then (q == 21071458) else (q == 21088810)))) else (if q < 21157303 then (if q < 21151702 then (if q < 21148867 then (q == 21120384) else (q == 21148867)) else (if q < 21156404 then (q == 21151702) else (q == 21156404))) else (if q < 21216577 then (if q < 21175245 then (q == 21157303) else (q == 21175245)) else (if q < 21237202 then (q == 21216577) else (if q < 21245756 then (q == 21237202) else (q == 21245756))))))) else (if q < 21576287 then (if q < 21413046 then (if q < 21335757 then (if q < 21311142 then (if q < 21263345 then (q == 21260900) else (q == 21263345)) else (if q < 21314044 then (q == 21311142) else (q == 21314044))) else (if q < 21354241 then (if q < 21351631 then (q == 21335757) else (q == 21351631)) else (if q < 21354458 then (q == 21354241) else (q == 21354458)))) else (if q < 21481240 then (if q < 21452575 then (if q < 21445038 then (q == 21413046) else (q == 21445038)) else (if q < 21463775 then (q == 21452575) else (q == 21463775))) else (if q < 21524339 then (if q < 21500719 then (q == 21481240) else (q == 21500719)) else (if q < 21566834 then (q == 21524339) else (q == 21566834))))) else (if q < 21763682 then (if q < 21743483 then (if q < 21667915 then (if q < 21596486 then (q == 21576287) else (q == 21596486)) else (if q < 21678477 then (q == 21667915) else (q == 21678477))) else (if q < 21746671 then (if q < 21746093 then (q == 21743483) else (q == 21746093)) else (if q < 21756276 then (q == 21746671) else (q == 21756276)))) else (if q < 21818993 then (if q < 21786582 then (if q < 21784759 then (q == 21763682) else (q == 21784759)) else (if q < 21807929 then (q == 21786582) else (q == 21807929))) else (if q < 21903939 then (if q < 21896402 then (q == 21818993) else (q == 21896402)) else (if q < 21912551 then (q == 21903939) else (if q < 21924747 then (q == 21912551) else (q == 21924747))))))))) else (if q < 23438267 then (if q < 22672282 then (if q < 22323822 then (if q < 22164090 then (if q < 22018519 then (if q < 21993291 then (if q < 21964112 then (q == 21941230) else (q == 21964112)) else (if q < 22008914 then (q == 21993291) else (q == 22008914))) else (if q < 22036390 then (if q < 22021129 then (q == 22018519) else (q == 22021129)) else (if q < 22082649 then (q == 22036390) else (q == 22082649)))) else (if q < 22237080 then (if q < 22169691 then (if q < 22168792 then (q == 22164090) else (q == 22168792)) else (if q < 22229543 then (q == 22169691) else (q == 22229543))) else (if q < 22253944 then (if q < 22248254 then (q == 22237080) else (q == 22248254)) else (if q < 22314369 then (q == 22253944) else (q == 22314369))))) else (if q < 22499323 then (if q < 22366022 then (if q < 22331353 then (if q < 22326432 then (q == 22323822) else (q == 22326432)) else (if q < 22338890 then (q == 22331353) else (q == 22338890))) else (if q < 22428820 then (if q < 22366921 then (q == 22366022) else (q == 22366921)) else (if q < 22493628 then (q == 22428820) else (q == 22493628)))) else (if q < 22555464 then (if q < 22536727 then (if q < 22534117 then (q == 22499323) else (q == 22534117)) else (if q < 22543575 then (q == 22536727) else (q == 22543575))) else (if q < 22580063 then (if q < 22579222 then (q == 22555464) else (q == 22579222)) else (if q < 22599619 then (q == 22580063) else (if q < 22623162 then (q == 22599619) else (q == 22623162))))))) else (if q < 23086425 then (if q < 22860963 then (if q < 22759059 then (if q < 22749320 then (if q < 22688765 then (q == 22672282) else (q == 22688765)) else (if q < 22756449 then (q == 22749320) else (q == 22756449))) else (if q < 22797147 then (if q < 22768664 then (q == 22759059) else (q == 22768664)) else (if q < 22800049 then (q == 22797147) else (q == 22800049)))) else (if q < 22929157 then (if q < 22916327 then (if q < 22911692 then (q == 22860963) else (q == 22911692)) else (if q < 22919229 then (q == 22916327) else (q == 22919229))) else (if q < 23001479 then (if q < 22967245 then (q == 22929157) else (q == 22967245)) else (if q < 23078888 then (q == 23001479) else (q == 23078888))))) else (if q < 23249468 then (if q < 23204193 then (if q < 23113557 then (if q < 23095037 then (q == 23086425) else (q == 23095037)) else (if q < 23191400 then (q == 23113557) else (q == 23191400))) else (if q < 23232676 then (if q < 23212747 then (q == 23204193) else (q == 23212747)) else (if q < 23246858 then (q == 23232676) else (q == 23246858)))) else (if q < 23351278 then (if q < 23329565 then (if q < 23326757 then (q == 23249468) else (q == 23326757)) else (if q < 23347154 then (q == 23329565) else (q == 23347154))) else (if q < 23370697 then (if q < 23351856 then (q == 23351278) else (q == 23351856)) else (if q < 23412029 then (q == 23370697) else (if q < 23419566 then (q == 23412029) else (q == 23419566)))))))) else (if q < 24245064 then (if q < 23938935 then (if q < 23761708 then (if q < 23547584 then (if q < 23466436 then (if q < 23441208 then (q == 23438267) else (q == 23441208)) else (if q < 23496855 then (q == 23466436) else (q == 23496855))) else (if q < 23612007 then (if q < 23548508 then (q == 23547584) else (q == 23548508)) else (if q < 23681809 then (q == 23612007) else (q == 23681809)))) else (if q < 23812437 then (if q < 23770840 then (if q < 23762286 then (q == 23761708) else (q == 23762286)) else (if q < 23771739 then (q == 23770840) else (q == 23771739))) else (if q < 23891738 then (if q < 23879542 then (q == 23812437) else (q == 23879542)) else (if q < 23931617 then (q == 23891738) else (q == 23931617))))) else (if q < 24077100 then (if q < 23980211 then (if q < 23960282 then (if q < 23941545 then (q == 23938935) else (q == 23941545)) else (if q < 23979633 then (q == 23960282) else (q == 23979633))) else (if q < 24003381 then (if q < 23996360 then (q == 23980211) else (q == 23996360)) else (if q < 24027980 then (q == 24003381) else (q == 24027980)))) else (if q < 24135783 then (if q < 24120199 then (if q < 24098813 then (q == 24077100) else (q == 24098813)) else (if q < 24131081 then (q == 24120199) else (q == 24131081))) else (if q < 24213072 then (if q < 24136682 then (q == 24135783) else (q == 24136682)) else (if q < 24213971 then (q == 24213072) else (if q < 24216581 then (q == 24213971) else (q == 24216581))))))) else (if q < 24689174 then (if q < 24449831 then (if q < 24364244 then (if q < 24296043 then (if q < 24252601 then (q == 24245064) else (q == 24252601)) else (if q < 24359542 then (q == 24296043) else (q == 24359542))) else (if q < 24429344 then (if q < 24415162 then (q == 24364244) else (q == 24415162)) else (if q < 24431954 then (q == 24429344) else (q == 24431954)))) else (if q < 24546213 then (if q < 24518375 then (if q < 24509243 then (q == 24449831) else (q == 24509243)) else (if q < 24534342 then (q == 24518375) else (q == 24534342))) else (if q < 24561474 then (if q < 24559972 then (q == 24546213) else (q == 24559972)) else (if q < 24639273 then (q == 24561474) else (q == 24639273))))) else (if q < 24904126 then (if q < 24775515 then (if q < 24764138 then (if q < 24694775 then (q == 24689174) else (q == 24694775)) else (if q < 24774674 then (q == 24764138) else (q == 24774674))) else (if q < 24883318 then (if q < 24882675 then (q == 24775515) else (q == 24882675)) else (if q < 24901516 then (q == 24883318) else (q == 24901516)))) else (if q < 24995501 then (if q < 24953326 then (if q < 24944772 then (q == 24904126) else (q == 24944772)) else (if q < 24992599 then (q == 24953326) else (q == 24992599))) else (if q < 25062028 then (if q < 25000136 then (q == 24995501) else (q == 25000136)) else (if q < 25162697 then (q == 25062028) else (if q < 25178846 then (q == 25162697) else (q == 25178846)))))))))) else (if q < 28278555 then (if q < 26815306 then (if q < 25966292 then (if q < 25632317 then (if q < 25427550 then (if q < 25318269 then (if q < 25293748 then (if q < 25228362 then (q == 25197366) else (q == 25228362)) else (if q < 25296556 then (q == 25293748) else (q == 25296556))) else (if q < 25395558 then (if q < 25368878 then (q == 25318269) else (q == 25368878)) else (if q < 25408199 then (q == 25395558) else (q == 25408199)))) else (if q < 25525017 then (if q < 25446287 then (if q < 25435087 then (q == 25427550) else (q == 25435087)) else (if q < 25462219 then (q == 25446287) else (q == 25462219))) else (if q < 25578998 then (if q < 25546730 then (q == 25525017) else (q == 25546730)) else (if q < 25630210 then (q == 25578998) else (q == 25630210))))) else (if q < 25801505 then (if q < 25700861 then (if q < 25651661 then (if q < 25632820 then (q == 25632317) else (q == 25632820)) else (if q < 25660989 then (q == 25651661) else (q == 25660989))) else (if q < 25743960 then (if q < 25728699 then (q == 25700861) else (q == 25728699)) else (if q < 25779428 then (q == 25743960) else (q == 25779428)))) else (if q < 25895063 then (if q < 25871660 then (if q < 25854649 then (q == 25801505) else (q == 25854649)) else (if q < 25877261 then (q == 25871660) else (q == 25877261))) else (if q < 25946624 then (if q < 25898608 then (q == 25895063) else (q == 25898608)) else (if q < 25957160 then (q == 25946624) else (if q < 25963351 then (q == 25957160) else (q == 25963351))))))) else (if q < 26306334 then (if q < 26137091 then (if q < 26044091 then (if q < 26007889 then (if q < 25975897 then (q == 25966292) else (q == 25975897)) else (if q < 26015426 then (q == 26007889) else (q == 26015426))) else (if q < 26065804 then (if q < 26065161 then (q == 26044091) else (q == 26065161)) else (if q < 26087190 then (q == 26065804) else (q == 26087190)))) else (if q < 26212055 then (if q < 26182622 then (if q < 26175085 then (q == 26137091) else (q == 26175085)) else (if q < 26209754 then (q == 26182622) else (q == 26209754))) else (if q < 26230766 then (if q < 26219592 then (q == 26212055) else (q == 26219592)) else (if q < 26296881 then (q == 26230766) else (q == 26296881))))) else (if q < 26476234 then (if q < 26349433 then (if q < 26326533 then (if q < 26308944 then (q == 26306334) else (q == 26308944)) else (if q < 26331235 then (q == 26326533) else (q == 26331235))) else (if q < 26408524 then (if q < 26379852 then (q == 26349433) else (q == 26379852)) else (if q < 26448053 then (q == 26408524) else (q == 26448053)))) else (if q < 26644705 then (if q < 26602184 then (if q < 26526963 then (q == 26476234) else (q == 26526963)) else (if q < 26642598 then (q == 26602184) else (q == 26642598))) else (if q < 26645500 then (if q < 26645283 then (q == 26644705) else (q == 26645283)) else (if q < 26741665 then (q == 26645500) else (if q < 26812696 then (q == 26741665) else (q == 26812696)))))))) else (if q < 27530096 then (if q < 27096968 then (if q < 26967127 then (if q < 26884626 then (if q < 26843475 then (if q < 26816795 then (q == 26815306) else (q == 26816795)) else (if q < 26867037 then (q == 26843475) else (q == 26867037))) else (if q < 26901741 then (if q < 26894204 then (q == 26884626) else (q == 26894204)) else (if q < 26959590 then (q == 26901741) else (q == 26959590)))) else (if q < 27056479 then (if q < 26983991 then (if q < 26975739 then (q == 26967127) else (q == 26975739)) else (if q < 27037135 then (q == 26983991) else (q == 27037135))) else (if q < 27078127 then (if q < 27077549 then (q == 27056479) else (q == 27077549)) else (if q < 27096069 then (q == 27078127) else (q == 27096069))))) else (if q < 27319577 then (if q < 27229370 then (if q < 27145837 then (if q < 27099578 then (q == 27096968) else (q == 27099578)) else (if q < 27148778 then (q == 27145837) else (q == 27148778))) else (if q < 27309269 then (if q < 27231980 then (q == 27229370) else (q == 27231980)) else (if q < 27312171 then (q == 27309269) else (q == 27312171)))) else (if q < 27423814 then (if q < 27394541 then (if q < 27392240 then (q == 27319577) else (q == 27392240)) else (if q < 27402078 then (q == 27394541) else (q == 27402078))) else (if q < 27479367 then (if q < 27429210 then (q == 27423814) else (q == 27429210)) else (if q < 27492008 then (q == 27479367) else (if q < 27513721 then (q == 27492008) else (q == 27513721))))))) else (if q < 27924151 then (if q < 27657888 then (if q < 27630539 then (if q < 27591010 then (if q < 27564330 then (q == 27530096) else (q == 27564330)) else (if q < 27614572 then (q == 27591010) else (q == 27614572))) else (if q < 27649276 then (if q < 27641739 then (q == 27630539) else (q == 27641739)) else (if q < 27657671 then (q == 27649276) else (q == 27657671)))) else (if q < 27825084 then (if q < 27754251 then (if q < 27744798 then (q == 27657888) else (q == 27744798)) else (if q < 27784670 then (q == 27754251) else (q == 27784670))) else (if q < 27862054 then (if q < 27827769 then (q == 27825084) else (q == 27827769)) else (if q < 27914129 then (q == 27862054) else (q == 27914129))))) else (if q < 28067112 then (if q < 27982417 then (if q < 27978872 then (if q < 27974880 then (q == 27924151) else (q == 27974880)) else (if q < 27979515 then (q == 27978872) else (q == 27979515))) else (if q < 28050101 then (if q < 28049523 then (q == 27982417) else (q == 28049523)) else (if q < 28059706 then (q == 28050101) else (q == 28059706)))) else (if q < 28149613 then (if q < 28111359 then (if q < 28090515 then (q == 28067112) else (q == 28090515)) else (if q < 28142076 then (q == 28111359) else (q == 28142076))) else (if q < 28176745 then (if q < 28158225 then (q == 28149613) else (q == 28158225)) else (if q < 28244660 then (q == 28176745) else (if q < 28260613 then (q == 28244660) else (q == 28260613))))))))) else (if q < 30192266 then (if q < 29232587 then (if q < 28726407 then (if q < 28501786 then (if q < 28415044 then (if q < 28411856 then (if q < 28324559 then (q == 28278555) else (q == 28324559)) else (if q < 28414466 then (q == 28411856) else (q == 28414466))) else (if q < 28492333 then (if q < 28491755 then (q == 28415044) else (q == 28491755)) else (if q < 28500887 then (q == 28492333) else (q == 28500887)))) else (if q < 28609589 then (if q < 28542484 then (if q < 28504396 then (q == 28501786) else (q == 28504396)) else (if q < 28543986 then (q == 28542484) else (q == 28543986))) else (if q < 28661664 then (if q < 28611696 then (q == 28609589) else (q == 28611696)) else (if q < 28677287 then (q == 28661664) else (q == 28677287))))) else (if q < 28992195 then (if q < 28840157 then (if q < 28797058 then (if q < 28757186 then (q == 28726407) else (q == 28757186)) else (if q < 28834028 then (q == 28797058) else (q == 28834028))) else (if q < 28927284 then (if q < 28858894 then (q == 28840157) else (q == 28858894)) else (if q < 28978013 then (q == 28927284) else (q == 28978013)))) else (if q < 29072094 then (if q < 29044540 then (if q < 28994805 then (q == 28992195) else (q == 28994805)) else (if q < 29062489 then (q == 29044540) else (q == 29062489))) else (if q < 29161358 then (if q < 29097193 then (q == 29072094) else (q == 29097193)) else (if q < 29162001 then (q == 29161358) else (if q < 29179878 then (q == 29162001) else (q == 29179878))))))) else (if q < 29725548 then (if q < 29507623 then (if q < 29359231 then (if q < 29276260 then (if q < 29273001 then (q == 29232587) else (q == 29273001)) else (if q < 29291521 then (q == 29276260) else (q == 29291521))) else (if q < 29427432 then (if q < 29424822 then (q == 29359231) else (q == 29424822)) else (if q < 29504721 then (q == 29427432) else (q == 29504721)))) else (if q < 29624662 then (if q < 29581563 then (if q < 29516177 then (q == 29507623) else (q == 29516177)) else (if q < 29597530 then (q == 29581563) else (q == 29597530))) else (if q < 29674819 then (if q < 29624879 then (q == 29624662) else (q == 29624879)) else (if q < 29683373 then (q == 29674819) else (q == 29683373))))) else (if q < 29945863 then (if q < 29859773 then (if q < 29741697 then (if q < 29726472 then (q == 29725548) else (q == 29726472)) else (if q < 29792075 then (q == 29741697) else (q == 29792075))) else (if q < 29908893 then (if q < 29881120 then (q == 29859773) else (q == 29881120)) else (if q < 29939672 then (q == 29908893) else (q == 29939672)))) else (if q < 29997938 then (if q < 29958409 then (if q < 29948804 then (q == 29945863) else (q == 29948804)) else (if q < 29990401 then (q == 29958409) else (q == 29990401))) else (if q < 30057506 then (if q < 30016514 then (q == 29997938) else (q == 30016514)) else (if q < 30109581 then (q == 30057506) else (if q < 30174324 then (q == 30109581) else (q == 30174324)))))))) else (if q < 31067568 then (if q < 30609918 then (if q < 30439213 then (if q < 30291550 then (if q < 30244975 then (if q < 30195168 then (q == 30192266) else (q == 30195168)) else (if q < 30263712 then (q == 30244975) else (q == 30263712))) else (if q < 30362364 then (if q < 30306811 then (q == 30291550) else (q == 30306811)) else (if q < 30434511 then (q == 30362364) else (q == 30434511)))) else (if q < 30509475 then (if q < 30458746 then (if q < 30440112 then (q == 30439213) else (q == 30440112)) else (if q < 30474007 then (q == 30458746) else (q == 30474007))) else (if q < 30584696 then (if q < 30520011 then (q == 30509475) else (q == 30520011)) else (if q < 30607308 then (q == 30584696) else (q == 30607308))))) else (if q < 30737936 then (if q < 30687207 then (if q < 30628012 then (if q < 30627795 then (q == 30609918) else (q == 30627795)) else (if q < 30628655 then (q == 30628012) else (q == 30628655))) else (if q < 30696339 then (if q < 30693398 then (q == 30687207) else (q == 30693398)) else (if q < 30724177 then (q == 30696339) else (q == 30724177)))) else (if q < 30867138 then (if q < 30764049 then (if q < 30745473 then (q == 30737936) else (q == 30745473)) else (if q < 30807148 then (q == 30764049) else (q == 30807148))) else (if q < 30958251 then (if q < 30942703 then (q == 30867138) else (q == 30942703)) else (if q < 31029480 then (q == 30958251) else (if q < 31039085 then (q == 31029480) else (q == 31039085))))))) else (if q < 31621699 then (if q < 31375330 then (if q < 31207556 then (if q < 31131290 then (if q < 31128349 then (q == 31067568) else (q == 31128349)) else (if q < 31186748 then (q == 31131290) else (q == 31186748))) else (if q < 31356810 then (if q < 31239992 then (q == 31207556) else (q == 31239992)) else (if q < 31374752 then (q == 31356810) else (q == 31374752)))) else (if q < 31471712 then (if q < 31378157 then (if q < 31375547 then (q == 31375330) else (q == 31375547)) else (if q < 31406326 then (q == 31378157) else (q == 31406326))) else (if q < 31597084 then (if q < 31546842 then (q == 31471712) else (q == 31546842)) else (if q < 31599986 then (q == 31597084) else (q == 31599986))))) else (if q < 31875884 then (if q < 31708688 then (if q < 31640400 then (if q < 31640183 then (q == 31621699) else (q == 31640183)) else (if q < 31705786 then (q == 31640400) else (q == 31705786))) else (if q < 31767182 then (if q < 31711629 then (q == 31708688) else (q == 31711629)) else (if q < 31810281 then (q == 31767182) else (q == 31810281)))) else (if q < 31936250 then (if q < 31882428 then (if q < 31878825 then (q == 31875884) else (q == 31878825)) else (if q < 31906663 then (q == 31882428) else (q == 31906663))) else (if q < 31957392 then (if q < 31955091 then (q == 31936250) else (q == 31955091)) else (if q < 31964929 then (q == 31957392) else (if q < 32032613 then (q == 31964929) else (q == 32032613))))))))))) else (if q < 42497908 then (if q < 36812905 then (if q < 34237670 then (if q < 32977317 then (if q < 32515485 then (if q < 32211966 then (if q < 32141315 then (if q < 32076572 then (if q < 32049624 then (q == 32042218) else (q == 32049624)) else (if q < 32140737 then (q == 32076572) else (q == 32140737))) else (if q < 32159257 then (if q < 32153861 then (q == 32141315) else (q == 32153861)) else (if q < 32193390 then (q == 32159257) else (q == 32193390)))) else (if q < 32387718 then (if q < 32347521 then (if q < 32250054 then (q == 32211966) else (q == 32250054)) else (if q < 32369234 then (q == 32347521) else (q == 32369234))) else (if q < 32390620 then (if q < 32387935 then (q == 32387718) else (q == 32387935)) else (if q < 32487002 then (q == 32390620) else (q == 32487002))))) else (if q < 32712464 then (if q < 32629963 then (if q < 32557816 then (if q < 32523022 then (q == 32515485) else (q == 32523022)) else (if q < 32612374 then (q == 32557816) else (q == 32612374))) else (if q < 32654198 then (if q < 32634665 then (q == 32629963) else (q == 32634665)) else (if q < 32704927 then (q == 32654198) else (q == 32704927)))) else (if q < 32822669 then (if q < 32779570 then (if q < 32721076 then (q == 32712464) else (q == 32721076)) else (if q < 32780148 then (q == 32779570) else (q == 32780148))) else (if q < 32841406 then (if q < 32823464 then (q == 32822669) else (q == 32823464)) else (if q < 32888272 then (q == 32841406) else (if q < 32974707 then (q == 32888272) else (q == 32974707))))))) else (if q < 33570204 then (if q < 33270557 then (if q < 33153703 then (if q < 33054606 then (if q < 33045001 then (q == 32977317) else (q == 33045001)) else (if q < 33118736 then (q == 33054606) else (q == 33118736))) else (if q < 33215099 then (if q < 33174547 then (q == 33153703) else (q == 33174547)) else (if q < 33263020 then (q == 33215099) else (q == 33263020)))) else (if q < 33403008 then (if q < 33341743 then (if q < 33323801 then (q == 33270557) else (q == 33323801)) else (if q < 33359909 then (q == 33341743) else (q == 33359909))) else (if q < 33535410 then (if q < 33490135 then (q == 33403008) else (q == 33490135)) else (if q < 33564075 then (q == 33535410) else (q == 33564075))))) else (if q < 33795438 then (if q < 33705508 then (if q < 33607391 then (if q < 33607174 then (q == 33570204) else (q == 33607174)) else (if q < 33697971 then (q == 33607391) else (q == 33697971))) else (if q < 33724852 then (if q < 33724209 then (q == 33705508) else (q == 33724209)) else (if q < 33792536 then (q == 33724852) else (q == 33792536)))) else (if q < 33922082 then (if q < 33835852 then (if q < 33817151 then (q == 33795438) else (q == 33817151)) else (if q < 33903241 then (q == 33835852) else (q == 33903241))) else (if q < 34160381 then (if q < 33962634 then (q == 33922082) else (q == 33962634)) else (if q < 34165484 then (q == 34160381) else (if q < 34227487 then (q == 34165484) else (q == 34227487)))))))) else (if q < 35465431 then (if q < 34789660 then (if q < 34445506 then (if q < 34336189 then (if q < 34282945 then (if q < 34246224 then (q == 34237670) else (q == 34246224)) else (if q < 34289323 then (q == 34282945) else (q == 34289323))) else (if q < 34354926 then (if q < 34354709 then (q == 34336189) else (q == 34354709)) else (if q < 34422624 then (q == 34354926) else (q == 34422624)))) else (if q < 34579365 then (if q < 34471744 then (if q < 34453043 then (q == 34445506) else (q == 34453043)) else (if q < 34502523 then (q == 34471744) else (q == 34502523))) else (if q < 34718474 then (if q < 34717896 then (q == 34579365) else (q == 34717896)) else (if q < 34746561 then (q == 34718474) else (q == 34746561))))) else (if q < 35036858 then (if q < 34925215 then (if q < 34913019 then (if q < 34807826 then (q == 34789660) else (q == 34807826)) else (if q < 34915629 then (q == 34913019) else (q == 34915629))) else (if q < 35011992 then (if q < 34975022 then (q == 34925215) else (q == 34975022)) else (if q < 35021597 then (q == 35011992) else (q == 35021597)))) else (if q < 35172769 then (if q < 35169260 then (if q < 35085727 then (q == 35036858) else (q == 35085727)) else (if q < 35170159 then (q == 35169260) else (q == 35170159))) else (if q < 35326900 then (if q < 35250058 then (q == 35172769) else (q == 35250058)) else (if q < 35347970 then (q == 35326900) else (if q < 35369999 then (q == 35347970) else (q == 35369999))))))) else (if q < 36194478 then (if q < 35802843 then (if q < 35691200 then (if q < 35537195 then (if q < 35502401 then (q == 35465431) else (q == 35502401)) else (if q < 35579690 then (q == 35537195) else (q == 35579690))) else (if q < 35730862 then (if q < 35694141 then (q == 35691200) else (q == 35694141)) else (if q < 35759527 then (q == 35730862) else (q == 35759527)))) else (if q < 35937603 then (if q < 35918762 then (if q < 35900960 then (q == 35802843) else (q == 35900960)) else (if q < 35919661 then (q == 35918762) else (q == 35919661))) else (if q < 36098115 then (if q < 36095505 then (q == 35937603) else (q == 36095505)) else (if q < 36184550 then (q == 36098115) else (q == 36184550))))) else (if q < 36441676 then (if q < 36351746 then (if q < 36249936 then (if q < 36249293 then (q == 36194478) else (q == 36249293)) else (if q < 36330033 then (q == 36249936) else (q == 36330033))) else (if q < 36373132 then (if q < 36360936 then (q == 36351746) else (q == 36360936)) else (if q < 36438735 then (q == 36373132) else (q == 36438735)))) else (if q < 36666297 then (if q < 36612475 then (if q < 36469514 then (q == 36441676) else (q == 36469514)) else (if q < 36617177 then (q == 36612475) else (q == 36617177))) else (if q < 36703588 then (if q < 36684887 then (q == 36666297) else (q == 36684887)) else (if q < 36762176 then (q == 36703588) else (if q < 36774817 then (q == 36762176) else (q == 36774817))))))))) else (if q < 39537873 then (if q < 38181924 then (if q < 37431779 then (if q < 37120667 then (if q < 36996828 then (if q < 36932085 then (if q < 36913348 then (q == 36812905) else (q == 36913348)) else (if q < 36942013 then (q == 36932085) else (q == 36942013))) else (if q < 37027607 then (if q < 36999438 then (q == 36996828) else (q == 36999438)) else (if q < 37101248 then (q == 37027607) else (q == 37101248)))) else (if q < 37261681 then (if q < 37245532 then (if q < 37217049 then (q == 37120667) else (q == 37217049)) else (if q < 37253069 then (q == 37245532) else (q == 37253069))) else (if q < 37364712 then (if q < 37342421 then (q == 37261681) else (q == 37342421)) else (if q < 37385520 then (q == 37364712) else (q == 37385520))))) else (if q < 37799663 then (if q < 37681587 then (if q < 37451123 then (if q < 37432422 then (q == 37431779) else (q == 37432422)) else (if q < 37543422 then (q == 37451123) else (q == 37543422))) else (if q < 37775142 then (if q < 37697853 then (q == 37681587) else (q == 37697853)) else (if q < 37777950 then (q == 37775142) else (q == 37777950)))) else (if q < 37904594 then (if q < 37885753 then (if q < 37848783 then (q == 37799663) else (q == 37848783)) else (if q < 37886652 then (q == 37885753) else (q == 37886652))) else (if q < 38114214 then (if q < 38009216 then (q == 37904594) else (q == 38009216)) else (if q < 38133055 then (q == 38114214) else (if q < 38179314 then (q == 38133055) else (q == 38179314))))))) else (if q < 38880339 then (if q < 38444167 then (if q < 38268359 then (if q < 38260822 then (if q < 38210093 then (q == 38181924) else (q == 38210093)) else (if q < 38265457 then (q == 38260822) else (q == 38265457))) else (if q < 38428018 then (if q < 38380002 then (q == 38268359) else (q == 38380002)) else (if q < 38435555 then (q == 38428018) else (q == 38435555)))) else (if q < 38547198 then (if q < 38462687 then (if q < 38444745 then (q == 38444167) else (q == 38444745)) else (if q < 38525485 then (q == 38462687) else (q == 38525485))) else (if q < 38700986 then (if q < 38633288 then (q == 38547198) else (q == 38633288)) else (if q < 38790338 then (q == 38700986) else (q == 38790338))))) else (if q < 39191702 then (if q < 38957628 then (if q < 38898141 then (if q < 38895531 then (q == 38880339) else (q == 38895531)) else (if q < 38899040 then (q == 38898141) else (q == 38899040))) else (if q < 39015894 then (if q < 39008357 then (q == 38957628) else (q == 39008357)) else (if q < 39068239 then (q == 39015894) else (q == 39068239)))) else (if q < 39309412 then (if q < 39280747 then (if q < 39228672 then (q == 39191702) else (q == 39228672)) else (if q < 39296700 then (q == 39280747) else (q == 39296700))) else (if q < 39447943 then (if q < 39352511 then (q == 39309412) else (q == 39352511)) else (if q < 39448521 then (q == 39447943) else (if q < 39457133 then (q == 39448521) else (q == 39457133)))))))) else (if q < 41049991 then (if q < 40100046 then (if q < 39883472 then (if q < 39648578 then (if q < 39645173 then (if q < 39627231 then (q == 39537873) else (q == 39627231)) else (if q < 39645676 then (q == 39645173) else (q == 39645676))) else (if q < 39815774 then (if q < 39713374 then (q == 39648578) else (q == 39713374)) else (if q < 39867505 then (q == 39815774) else (q == 39867505)))) else (if q < 40028282 then (if q < 39910821 then (if q < 39910604 then (q == 39883472) else (q == 39910604)) else (if q < 39976207 then (q == 39910821) else (q == 39976207))) else (if q < 40080627 then (if q < 40078017 then (q == 40028282) else (q == 40078017)) else (if q < 40081205 then (q == 40080627) else (q == 40081205))))) else (if q < 40658139 then (if q < 40460909 then (if q < 40343448 then (if q < 40232448 then (q == 40100046) else (q == 40232448)) else (if q < 40411158 then (q == 40343448) else (q == 40411158))) else (if q < 40631007 then (if q < 40463811 then (q == 40460909) else (q == 40463811)) else (if q < 40639619 then (q == 40631007) else (q == 40639619)))) else (if q < 40828162 then (if q < 40660966 then (if q < 40658356 then (q == 40658139) else (q == 40658356)) else (if q < 40757329 then (q == 40660966) else (q == 40757329))) else (if q < 40914597 then (if q < 40895860 then (q == 40828162) else (q == 40895860)) else (if q < 40979340 then (q == 40914597) else (if q < 40981950 then (q == 40979340) else (q == 40981950))))))) else (if q < 41680365 then (if q < 41325027 then (if q < 41158693 then (if q < 41093090 then (if q < 41090983 then (q == 41049991) else (q == 41090983)) else (if q < 41093593 then (q == 41093090) else (q == 41093593))) else (if q < 41263691 then (if q < 41247738 then (q == 41158693) else (q == 41247738)) else (if q < 41315422 then (q == 41263691) else (q == 41315422)))) else (if q < 41504864 then (if q < 41424124 then (if q < 41414934 then (q == 41325027) else (q == 41414934)) else (if q < 41476199 then (q == 41424124) else (q == 41476199))) else (if q < 41643395 then (if q < 41525934 then (q == 41504864) else (q == 41525934)) else (if q < 41664099 then (q == 41643395) else (q == 41664099))))) else (if q < 42106273 then (if q < 41991728 then (if q < 41757654 then (if q < 41729485 then (q == 41680365) else (q == 41729485)) else (if q < 41840625 then (q == 41757654) else (q == 41840625))) else (if q < 41995273 then (if q < 41994630 then (q == 41991728) else (q == 41994630)) else (if q < 42062957 then (q == 41995273) else (q == 42062957)))) else (if q < 42276079 then (if q < 42164436 then (if q < 42161826 then (q == 42106273) else (q == 42161826)) else (if q < 42273469 then (q == 42164436) else (q == 42273469))) else (if q < 42411634 then (if q < 42362514 then (q == 42276079) else (q == 42362514)) else (if q < 42427257 then (q == 42411634) else (if q < 42427900 then (q == 42427257) else (q == 42427900)))))))))) else (if q < 51790806 then (if q < 46724677 then (if q < 44446323 then (if q < 43439645 then (if q < 42990869 then (if q < 42772944 then (if q < 42742165 then (if q < 42606610 then (q == 42497908) else (q == 42606610)) else (if q < 42744775 then (q == 42742165) else (q == 42744775))) else (if q < 42911971 then (if q < 42862851 then (q == 42772944) else (q == 42862851)) else (if q < 42940140 then (q == 42911971) else (q == 42940140)))) else (if q < 43174214 then (if q < 43007018 then (if q < 42998406 then (q == 42990869) else (q == 42998406)) else (if q < 43110049 then (q == 43007018) else (q == 43110049))) else (if q < 43177402 then (if q < 43174792 then (q == 43174214) else (q == 43174792)) else (if q < 43245443 then (q == 43177402) else (q == 43245443))))) else (if q < 43958719 then (if q < 43610386 then (if q < 43520479 then (if q < 43443190 then (q == 43439645) else (q == 43443190)) else (if q < 43609743 then (q == 43520479) else (q == 43609743))) else (if q < 43754553 then (if q < 43631090 then (q == 43610386) else (q == 43631090)) else (if q < 43859551 then (q == 43754553) else (q == 43859551)))) else (if q < 44190082 then (if q < 44187180 then (if q < 44010794 then (q == 43958719) else (q == 44010794)) else (if q < 44189183 then (q == 44187180) else (q == 44189183))) else (if q < 44357278 then (if q < 44208024 then (q == 44190082) else (q == 44208024)) else (if q < 44359888 then (q == 44357278) else (if q < 44378625 then (q == 44359888) else (q == 44378625))))))) else (if q < 45612842 then (if q < 45193858 then (if q < 44643478 then (if q < 44640651 then (if q < 44622131 then (q == 44446323) else (q == 44622131)) else (if q < 44640868 then (q == 44640651) else (q == 44640868))) else (if q < 44974009 then (if q < 44936718 then (q == 44643478) else (q == 44936718)) else (if q < 45141205 then (q == 44974009) else (q == 45141205)))) else (if q < 45371669 then (if q < 45202470 then (if q < 45201571 then (q == 45193858) else (q == 45201571)) else (if q < 45369666 then (q == 45202470) else (q == 45369666))) else (if q < 45406636 then (if q < 45391013 then (q == 45371669) else (q == 45391013)) else (if q < 45458711 then (q == 45406636) else (q == 45458711))))) else (if q < 46088785 then (if q < 45826542 then (if q < 45721544 then (if q < 45655941 then (q == 45612842) else (q == 45655941)) else (if q < 45823137 then (q == 45721544) else (q == 45823137))) else (if q < 45977785 then (if q < 45949106 then (q == 45826542) else (q == 45949106)) else (if q < 46045469 then (q == 45977785) else (q == 46045469)))) else (if q < 46384057 then (if q < 46154171 then (if q < 46119204 then (q == 46088785) else (q == 46119204)) else (if q < 46206246 then (q == 46154171) else (q == 46206246))) else (if q < 46403476 then (if q < 46384635 then (q == 46384057) else (q == 46384635)) else (if q < 46535878 then (q == 46403476) else (if q < 46589122 then (q == 46535878) else (q == 46589122)))))))) else (if q < 49184982 then (if q < 47718364 then (if q < 47227955 then (if q < 47060759 then (if q < 46836320 then (if q < 46727287 then (q == 46724677) else (q == 46727287)) else (if q < 46838930 then (q == 46836320) else (q == 46838930))) else (if q < 47168562 then (if q < 47131592 then (q == 47060759) else (q == 47131592)) else (if q < 47169461 then (q == 47168562) else (q == 47169461)))) else (if q < 47425702 then (if q < 47336657 then (if q < 47285380 then (q == 47227955) else (q == 47285380)) else (if q < 47397023 then (q == 47336657) else (q == 47397023))) else (if q < 47502991 then (if q < 47474822 then (q == 47425702) else (q == 47474822)) else (if q < 47567121 then (q == 47502991) else (q == 47567121))))) else (if q < 48351048 then (if q < 47983795 then (if q < 47808294 then (if q < 47737065 then (q == 47718364) else (q == 47737065)) else (if q < 47916097 then (q == 47808294) else (q == 47916097))) else (if q < 48172594 then (if q < 48032915 then (q == 47983795) else (q == 48032915)) else (if q < 48173237 then (q == 48172594) else (q == 48173237)))) else (if q < 48919230 then (if q < 48579509 then (if q < 48467866 then (q == 48351048) else (q == 48467866)) else (if q < 48731330 then (q == 48579509) else (q == 48731330))) else (if q < 48922739 then (if q < 48920129 then (q == 48919230) else (q == 48920129)) else (if q < 49098583 then (q == 48922739) else (if q < 49166281 then (q == 49098583) else (q == 49166281))))))) else (if q < 50434857 then (if q < 49932517 then (if q < 49480832 then (if q < 49252371 then (if q < 49215401 then (q == 49184982) else (q == 49215401)) else (if q < 49364014 then (q == 49252371) else (q == 49364014))) else (if q < 49913816 then (if q < 49704056 then (q == 49480832) else (q == 49704056)) else (if q < 49931618 then (q == 49913816) else (q == 49931618)))) else (if q < 50262149 then (if q < 49999906 then (if q < 49934520 then (q == 49932517) else (q == 49934520)) else (if q < 50101716 then (q == 49999906) else (q == 50101716))) else (if q < 50367147 then (if q < 50264759 then (q == 50262149) else (q == 50264759)) else (if q < 50385988 then (q == 50367147) else (q == 50385988))))) else (if q < 51151973 then (if q < 50946908 then (if q < 50663318 then (if q < 50546500 then (q == 50434857) else (q == 50546500)) else (if q < 50682055 then (q == 50663318) else (q == 50682055))) else (if q < 51114104 then (if q < 51012294 then (q == 50946908) else (q == 51012294)) else (if q < 51114682 then (q == 51114104) else (q == 51114682)))) else (if q < 51447245 then (if q < 51379535 then (if q < 51182392 then (q == 51151973) else (q == 51182392)) else (if q < 51444635 then (q == 51379535) else (q == 51444635))) else (if q < 51549633 then (if q < 51447823 then (q == 51447245) else (q == 51447823)) else (if q < 51694443 then (q == 51549633) else (if q < 51710066 then (q == 51694443) else (q == 51710066))))))))) else (if q < 58202039 then (if q < 54529012 then (if q < 53030717 then (if q < 52297168 then (if q < 52127070 then (if q < 51899508 then (if q < 51898609 then (q == 51790806) else (q == 51898609)) else (if q < 52015427 then (q == 51899508) else (q == 52015427))) else (if q < 52194780 then (if q < 52129972 then (q == 52127070) else (q == 52129972)) else (if q < 52281215 then (q == 52194780) else (q == 52281215)))) else (if q < 52630309 then (if q < 52460211 then (if q < 52457601 then (q == 52297168) else (q == 52457601)) else (if q < 52562021 then (q == 52460211) else (q == 52562021))) else (if q < 52892552 then (if q < 52713842 then (q == 52630309) else (q == 52713842)) else (if q < 52913899 then (q == 52892552) else (q == 52913899))))) else (if q < 53642697 then (if q < 53309556 then (if q < 53142360 then (if q < 53081095 then (q == 53030717) else (q == 53081095)) else (if q < 53197913 then (q == 53142360) else (q == 53197913))) else (if q < 53463344 then (if q < 53346526 then (q == 53309556) else (q == 53346526)) else (if q < 53640087 then (q == 53463344) else (q == 53640087)))) else (if q < 53896328 then (if q < 53729132 then (if q < 53661434 then (q == 53642697) else (q == 53661434)) else (if q < 53778252 then (q == 53729132) else (q == 53778252))) else (if q < 54094061 then (if q < 53982418 then (q == 53896328) else (q == 53982418)) else (if q < 54210879 then (q == 54094061) else (if q < 54476667 then (q == 54210879) else (q == 54476667))))))) else (if q < 56177292 then (if q < 55276547 then (if q < 54997708 then (if q < 54664567 then (if q < 54645830 then (q == 54529012) else (q == 54645830)) else (if q < 54994806 then (q == 54664567) else (q == 54994806))) else (if q < 55164904 then (if q < 55109351 then (q == 54997708) else (q == 55109351)) else (if q < 55226169 then (q == 55164904) else (q == 55226169)))) else (if q < 55745243 then (if q < 55430335 then (if q < 55393365 then (q == 55276547) else (q == 55393365)) else (if q < 55676955 then (q == 55430335) else (q == 55676955))) else (if q < 56010096 then (if q < 56007486 then (q == 55745243) else (q == 56007486)) else (if q < 56112484 then (q == 56010096) else (q == 56112484))))) else (if q < 57190258 then (if q < 56612821 then (if q < 56440113 then (if q < 56177870 then (q == 56177292) else (q == 56177870)) else (if q < 56442723 then (q == 56440113) else (q == 56442723))) else (if q < 56860019 then (if q < 56757631 then (q == 56612821) else (q == 56757631)) else (if q < 57124872 then (q == 56860019) else (q == 57124872)))) else (if q < 57622599 then (if q < 57360356 then (if q < 57193160 then (q == 57190258) else (q == 57193160)) else (if q < 57455403 then (q == 57360356) else (q == 57455403))) else (if q < 57643946 then (if q < 57625209 then (q == 57622599) else (q == 57625209)) else (if q < 57760764 then (q == 57643946) else (if q < 57872407 then (q == 57760764) else (q == 57872407)))))))) else (if q < 63947376 then (if q < 61175672 then (if q < 59649956 then (if q < 58459179 then (if q < 58205548 then (if q < 58202938 then (q == 58202039) else (q == 58202938)) else (if q < 58372744 then (q == 58205548) else (q == 58372744))) else (if q < 59208681 then (if q < 59091863 then (q == 58459179) else (q == 59091863)) else (if q < 59384525 then (q == 59208681) else (q == 59384525)))) else (if q < 60285848 then (if q < 59839398 then (if q < 59727755 then (q == 59649956) else (q == 59727755)) else (if q < 59956216 then (q == 59839398) else (q == 59956216))) else (if q < 60740143 then (if q < 60397491 then (q == 60285848) else (q == 60397491)) else (if q < 60832442 then (q == 60740143) else (q == 60832442))))) else (if q < 62480722 then (if q < 61733765 then (if q < 61468334 then (if q < 61298236 then (q == 61175672) else (q == 61298236)) else (if q < 61579977 then (q == 61468334) else (q == 61579977))) else (if q < 62185450 then (if q < 61923207 then (q == 61733765) else (q == 61923207)) else (if q < 62188060 then (q == 62185450) else (q == 62188060)))) else (if q < 62935595 then (if q < 62746153 then (if q < 62481300 then (q == 62480722) else (q == 62481300)) else (if q < 62916251 then (q == 62746153) else (q == 62916251))) else (if q < 63493688 then (if q < 63265227 then (q == 62935595) else (q == 63265227)) else (if q < 63663786 then (q == 63493688) else (if q < 63928639 then (q == 63663786) else (q == 63928639))))))) else (if q < 67646298 then (if q < 65895630 then (if q < 64713144 then (if q < 64447713 then (if q < 64380003 then (q == 63947376) else (q == 64380003)) else (if q < 64676174 then (q == 64447713) else (q == 64676174))) else (if q < 65460679 then (if q < 65395293 then (q == 64713144) else (q == 65395293)) else (if q < 65562489 then (q == 65460679) else (q == 65562489)))) else (if q < 66643165 then (if q < 66142828 then (if q < 66031185 then (q == 65895630) else (q == 66031185)) else (if q < 66463812 then (q == 66142828) else (q == 66463812))) else (if q < 67476200 then (if q < 67043573 then (q == 66643165) else (q == 67043573)) else (if q < 67479102 then (q == 67476200) else (q == 67479102))))) else (if q < 70458481 then (if q < 69010564 then (if q < 68491490 then (if q < 68226637 then (q == 67646298) else (q == 68226637)) else (if q < 68658686 then (q == 68491490) else (q == 68658686))) else (if q < 69443191 then (if q < 69239025 then (q == 69010564) else (q == 69239025)) else (if q < 70125340 then (q == 69443191) else (q == 70125340)))) else (if q < 73221537 then (if q < 71206016 then (if q < 70625677 then (q == 70458481) else (q == 70625677)) else (if q < 72209149 then (q == 71206016) else (q == 72209149))) else (if q < 75746621 then (if q < 75188528 then (q == 73221537) else (q == 75188528)) else (if q < 76929107 then (q == 75746621) else (if q < 81491958 then (q == 76929107) else (q == 81491958))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 247478876 19071070 hit4) (upCost.drop 0) 4 80471537 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 15) 2 81491958 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 15) 1 61960005 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 14) 2 81491958 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 81491958 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 81491958 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 14) 1 62259524 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 13) 2 81491958 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 81491958 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 81491958 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 1 62750977 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 12) 2 81491958 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 81491958 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 81491958 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 1 63296313 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 2 81491958 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 81491958 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 81491958 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 11) 1 63490719 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 10) 2 81491958 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 81491958 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 81491958 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 10) 1 64563970 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 9) 2 81491958 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 81491958 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 81491958 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 9) 1 64799906 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 8) 2 81491958 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 81491958 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 81491958 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 8) 1 65294283 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 7) 2 81491958 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 81491958 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 81491958 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 7) 1 65553036 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 6) 2 81491958 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 81491958 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 81491958 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 6) 1 67277537 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 5) 2 81491958 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 81491958 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 81491958 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 5) 1 69322762 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 4) 2 81491958 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 81491958 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 81491958 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 4) 1 70082197 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 3) 2 81491958 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 81491958 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 81491958 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 3) 1 70477283 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 2) 2 81491958 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 81491958 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 81491958 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 2) 1 71299104 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 1) 2 81491958 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 81491958 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 81491958 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 1) 1 72613742 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 81491958 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 2 81491958 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 2 81491958 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247478876 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247478876 99542607 2 4 19071070 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8878216,10192854] : List ℕ).toFinset downCost.toFinset 2 10192854 19071070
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := SparseExchangePoints.answer
