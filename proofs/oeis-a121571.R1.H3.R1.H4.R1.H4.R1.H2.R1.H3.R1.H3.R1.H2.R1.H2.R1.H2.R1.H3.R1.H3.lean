import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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



private def downCost : List ℕ := [4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [300826816,301448189,305397408,305724604,308450574,309558226,313874798,317820142,319283240,319721795,320643716,322339319]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 241599926+80739393 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 27285571 then (if q < 22534210 then (if q < 20549297 then (if q < 19576788 then (if q < 19135741 then (if q < 18892964 then (if q < 18783882 then (if q < 18731542 then (if q < 18679308 then (if q < 18672882 then (q == 18672239) else (q == 18672882)) else (if q < 18710050 then (q == 18679308) else (q == 18710050))) else (if q < 18776146 then (if q < 18764835 then (q == 18731542) else (q == 18764835)) else (if q < 18781930 then (q == 18776146) else (q == 18781930)))) else (if q < 18810595 then (if q < 18801673 then (if q < 18799063 then (q == 18783882) else (q == 18799063)) else (if q < 18801681 then (q == 18801673) else (q == 18801681))) else (if q < 18853694 then (if q < 18821050 then (q == 18810595) else (q == 18821050)) else (if q < 18878373 then (q == 18853694) else (q == 18878373))))) else (if q < 19043073 then (if q < 18974736 then (if q < 18919442 then (if q < 18898036 then (q == 18892964) else (q == 18898036)) else (if q < 18938511 then (q == 18919442) else (q == 18938511))) else (if q < 19039056 then (if q < 19002484 then (q == 18974736) else (q == 19002484)) else (if q < 19040123 then (q == 19039056) else (q == 19040123)))) else (if q < 19089243 then (if q < 19058738 then (if q < 19055304 then (q == 19043073) else (q == 19055304)) else (if q < 19083438 then (q == 19058738) else (q == 19083438))) else (if q < 19098847 then (if q < 19097748 then (q == 19089243) else (q == 19097748)) else (if q < 19101380 then (q == 19098847) else (q == 19101380)))))) else (if q < 19422384 then (if q < 19336591 then (if q < 19240228 then (if q < 19207549 then (if q < 19149761 then (q == 19135741) else (q == 19149761)) else (if q < 19237618 then (q == 19207549) else (q == 19237618))) else (if q < 19252583 then (if q < 19246638 then (q == 19240228) else (q == 19246638)) else (if q < 19329841 then (q == 19252583) else (q == 19329841)))) else (if q < 19397519 then (if q < 19364226 then (if q < 19362601 then (q == 19336591) else (q == 19362601)) else (if q < 19388445 then (q == 19364226) else (q == 19388445))) else (if q < 19412038 then (if q < 19412004 then (q == 19397519) else (q == 19412004)) else (if q < 19419774 then (q == 19412038) else (q == 19419774))))) else (if q < 19481044 then (if q < 19457608 then (if q < 19450553 then (if q < 19438013 then (q == 19422384) else (q == 19438013)) else (if q < 19456942 then (q == 19450553) else (q == 19456942))) else (if q < 19465145 then (if q < 19459552 then (q == 19457608) else (q == 19459552)) else (if q < 19465734 then (q == 19465145) else (q == 19465734)))) else (if q < 19529465 then (if q < 19514337 then (if q < 19493859 then (q == 19481044) else (q == 19493859)) else (if q < 19523681 then (q == 19514337) else (q == 19523681))) else (if q < 19568585 then (if q < 19567666 then (q == 19529465) else (q == 19567666)) else (if q < 19571195 then (q == 19568585) else (q == 19571195))))))) else (if q < 20157967 then (if q < 19827000 then (if q < 19676015 then (if q < 19616906 then (if q < 19589256 then (if q < 19579779 then (q == 19576788) else (q == 19579779)) else (if q < 19601229 then (q == 19589256) else (q == 19601229))) else (if q < 19645571 then (if q < 19640499 then (q == 19616906) else (q == 19640499)) else (if q < 19668478 then (q == 19645571) else (q == 19668478)))) else (if q < 19787658 then (if q < 19691422 then (if q < 19684627 then (q == 19676015) else (q == 19684627)) else (if q < 19722271 then (q == 19691422) else (q == 19722271))) else (if q < 19804806 then (if q < 19793024 then (q == 19787658) else (q == 19793024)) else (if q < 19808240 then (q == 19804806) else (q == 19808240))))) else (if q < 20055461 then (if q < 19964994 then (if q < 19904289 then (if q < 19901726 then (q == 19827000) else (q == 19901726)) else (if q < 19931830 then (q == 19904289) else (q == 19931830))) else (if q < 20000118 then (if q < 19987124 then (q == 19964994) else (q == 19987124)) else (if q < 20033411 then (q == 20000118) else (q == 20033411)))) else (if q < 20120799 then (if q < 20095826 then (if q < 20084126 then (q == 20055461) else (q == 20084126)) else (if q < 20110136 then (q == 20095826) else (q == 20110136))) else (if q < 20135980 then (if q < 20135337 then (q == 20120799) else (q == 20135337)) else (if q < 20145054 then (q == 20135980) else (q == 20145054)))))) else (if q < 20264971 then (if q < 20221940 then (if q < 20205143 then (if q < 20162149 then (if q < 20159539 then (q == 20157967) else (q == 20159539)) else (if q < 20198088 then (q == 20162149) else (q == 20198088))) else (if q < 20207087 then (if q < 20206499 then (q == 20205143) else (q == 20206499)) else (if q < 20212680 then (q == 20207087) else (q == 20212680)))) else (if q < 20258512 then (if q < 20243361 then (if q < 20235256 then (q == 20221940) else (q == 20235256)) else (if q < 20246980 then (q == 20243361) else (q == 20246980))) else (if q < 20261872 then (if q < 20259026 then (q == 20258512) else (q == 20259026)) else (if q < 20262361 then (q == 20261872) else (q == 20262361))))) else (if q < 20432162 then (if q < 20338758 then (if q < 20315201 then (if q < 20308699 then (q == 20264971) else (q == 20308699)) else (if q < 20327314 then (q == 20315201) else (q == 20327314))) else (if q < 20415780 then (if q < 20367359 then (q == 20338758) else (q == 20367359)) else (if q < 20424426 then (q == 20415780) else (q == 20424426)))) else (if q < 20503221 then (if q < 20469330 then (if q < 20450401 then (q == 20432162) else (q == 20450401)) else (if q < 20477533 then (q == 20469330) else (q == 20477533))) else (if q < 20537160 then (if q < 20506198 then (q == 20503221) else (q == 20506198)) else (if q < 20540559 then (q == 20537160) else (if q < 20545665 then (q == 20540559) else (q == 20545665))))))))) else (if q < 21652394 then (if q < 21107607 then (if q < 20882872 then (if q < 20694555 then (if q < 20589557 then (if q < 20573892 then (if q < 20552341 then (q == 20549297) else (q == 20552341)) else (if q < 20574535 then (q == 20573892) else (q == 20574535))) else (if q < 20685535 then (if q < 20592167 then (q == 20589557) else (q == 20592167)) else (if q < 20688403 then (q == 20685535) else (q == 20688403)))) else (if q < 20826210 then (if q < 20734659 then (if q < 20696908 then (q == 20694555) else (q == 20696908)) else (if q < 20748921 then (q == 20734659) else (q == 20748921))) else (if q < 20859955 then (if q < 20845364 then (q == 20826210) else (q == 20845364)) else (if q < 20867691 then (q == 20859955) else (q == 20867691))))) else (if q < 20977382 then (if q < 20905502 then (if q < 20885633 then (if q < 20885482 then (q == 20882872) else (q == 20885482)) else (if q < 20904859 then (q == 20885633) else (q == 20904859))) else (if q < 20941776 then (if q < 20913651 then (q == 20905502) else (q == 20913651)) else (if q < 20969475 then (q == 20941776) else (q == 20969475)))) else (if q < 21037173 then (if q < 21006047 then (if q < 20990896 then (q == 20977382) else (q == 20990896)) else (if q < 21012506 then (q == 21006047) else (q == 21012506))) else (if q < 21056234 then (if q < 21045799 then (q == 21037173) else (q == 21045799)) else (if q < 21086293 then (q == 21056234) else (q == 21086293)))))) else (if q < 21352206 then (if q < 21250756 then (if q < 21139113 then (if q < 21123932 then (if q < 21114894 then (q == 21107607) else (q == 21114894)) else (if q < 21131576 then (q == 21123932) else (q == 21131576))) else (if q < 21165282 then (if q < 21147725 then (q == 21139113) else (q == 21147725)) else (if q < 21225068 then (q == 21165282) else (q == 21225068)))) else (if q < 21321427 then (if q < 21318477 then (if q < 21296832 then (q == 21250756) else (q == 21296832)) else (if q < 21321087 then (q == 21318477) else (q == 21321087))) else (if q < 21329592 then (if q < 21324037 then (q == 21321427) else (q == 21324037)) else (if q < 21339702 then (q == 21329592) else (q == 21339702))))) else (if q < 21558053 then (if q < 21448035 then (if q < 21442090 then (if q < 21379747 then (q == 21352206) else (q == 21379747)) else (if q < 21446410 then (q == 21442090) else (q == 21446410))) else (if q < 21495813 then (if q < 21481328 then (q == 21448035) else (q == 21481328)) else (if q < 21496456 then (q == 21495813) else (q == 21496456)))) else (if q < 21586280 then (if q < 21577668 then (if q < 21570131 then (q == 21558053) else (q == 21570131)) else (if q < 21583897 then (q == 21577668) else (q == 21583897))) else (if q < 21607490 then (if q < 21607456 then (q == 21586280) else (q == 21607456)) else (if q < 21651618 then (q == 21607490) else (q == 21651618))))))) else (if q < 22136320 then (if q < 21880079 then (if q < 21775231 then (if q < 21689311 then (if q < 21660597 then (if q < 21655004 then (q == 21652394) else (q == 21655004)) else (if q < 21661186 then (q == 21660597) else (q == 21661186))) else (if q < 21710278 then (if q < 21706943 then (q == 21689311) else (q == 21706943)) else (if q < 21771797 then (q == 21710278) else (q == 21771797)))) else (if q < 21863697 then (if q < 21855142 then (if q < 21784708 then (q == 21775231) else (q == 21784708)) else (if q < 21857752 then (q == 21855142) else (q == 21857752))) else (if q < 21871467 then (if q < 21869733 then (q == 21863697) else (q == 21869733)) else (if q < 21872343 then (q == 21871467) else (q == 21872343))))) else (if q < 22015639 then (if q < 21917247 then (if q < 21898821 then (if q < 21895260 then (q == 21880079) else (q == 21895260)) else (if q < 21912817 then (q == 21898821) else (q == 21912817))) else (if q < 21972608 then (if q < 21954115 then (q == 21917247) else (q == 21954115)) else (if q < 22000258 then (q == 21972608) else (q == 22000258)))) else (if q < 22077127 then (if q < 22037474 then (if q < 22022452 then (q == 22015639) else (q == 22022452)) else (if q < 22068622 then (q == 22037474) else (q == 22068622))) else (if q < 22111383 then (if q < 22099741 then (q == 22077127) else (q == 22099741)) else (if q < 22127282 then (q == 22111383) else (q == 22127282)))))) else (if q < 22348731 then (if q < 22245958 then (if q < 22210352 then (if q < 22151501 then (if q < 22144825 then (q == 22136320) else (q == 22144825)) else (if q < 22193945 then (q == 22151501) else (q == 22193945))) else (if q < 22228863 then (if q < 22226017 then (q == 22210352) else (q == 22226017)) else (if q < 22243348 then (q == 22228863) else (q == 22243348)))) else (if q < 22330789 then (if q < 22290451 then (if q < 22274127 then (q == 22245958) else (q == 22274127)) else (if q < 22305749 then (q == 22290451) else (q == 22305749))) else (if q < 22333815 then (if q < 22333550 then (q == 22330789) else (q == 22333550)) else (if q < 22342835 then (q == 22333815) else (q == 22342835))))) else (if q < 22460423 then (if q < 22438813 then (if q < 22417392 then (if q < 22399153 then (q == 22348731) else (q == 22399153)) else (if q < 22436321 then (q == 22417392) else (q == 22436321))) else (if q < 22454478 then (if q < 22444524 then (q == 22438813) else (q == 22444524)) else (if q < 22457813 then (q == 22454478) else (q == 22457813)))) else (if q < 22499589 then (if q < 22492052 then (if q < 22491106 then (q == 22460423) else (q == 22491106)) else (if q < 22493716 then (q == 22492052) else (q == 22493716))) else (if q < 22508201 then (if q < 22504151 then (q == 22499589) else (q == 22504151)) else (if q < 22519332 then (q == 22508201) else (if q < 22521813 then (q == 22519332) else (q == 22521813)))))))))) else (if q < 24763444 then (if q < 23679173 then (if q < 23132273 then (if q < 22787286 then (if q < 22672985 then (if q < 22619878 then (if q < 22590056 then (if q < 22587030 then (q == 22534210) else (q == 22587030)) else (if q < 22611232 then (q == 22590056) else (q == 22611232))) else (if q < 22664782 then (if q < 22655394 then (q == 22619878) else (q == 22655394)) else (if q < 22666785 then (q == 22664782) else (q == 22666785)))) else (if q < 22769344 then (if q < 22714054 then (if q < 22701650 then (q == 22672985) else (q == 22701650)) else (if q < 22766394 then (q == 22714054) else (q == 22766394))) else (if q < 22784185 then (if q < 22781575 then (q == 22769344) else (q == 22781575)) else (if q < 22785009 then (q == 22784185) else (q == 22785009))))) else (if q < 23021662 then (if q < 22892360 then (if q < 22860885 then (if q < 22787619 then (q == 22787286) else (q == 22787619)) else (if q < 22883855 then (q == 22860885) else (q == 22883855))) else (if q < 22957887 then (if q < 22944373 then (q == 22892360) else (q == 22944373)) else (if q < 22984996 then (q == 22957887) else (q == 22984996)))) else (if q < 23080260 then (if q < 23041250 then (if q < 23025585 then (q == 23021662) else (q == 23025585)) else (if q < 23053284 then (q == 23041250) else (q == 23053284))) else (if q < 23114716 then (if q < 23081085 then (q == 23080260) else (q == 23081085)) else (if q < 23118253 then (q == 23114716) else (q == 23118253)))))) else (if q < 23413401 then (if q < 23315527 then (if q < 23222740 then (if q < 23192059 then (if q < 23191416 then (q == 23132273) else (q == 23191416)) else (if q < 23220130 then (q == 23192059) else (q == 23220130))) else (if q < 23255736 then (if q < 23241251 then (q == 23222740) else (q == 23241251)) else (if q < 23303059 then (q == 23255736) else (q == 23303059)))) else (if q < 23346738 then (if q < 23334565 then (if q < 23318137 then (q == 23315527) else (q == 23318137)) else (if q < 23343177 then (q == 23334565) else (q == 23343177))) else (if q < 23402286 then (if q < 23360734 then (q == 23346738) else (q == 23360734)) else (if q < 23404896 then (q == 23402286) else (q == 23404896))))) else (if q < 23531720 then (if q < 23511977 then (if q < 23420525 then (if q < 23414320 then (q == 23413401) else (q == 23414320)) else (if q < 23463556 then (q == 23420525) else (q == 23463556))) else (if q < 23516539 then (if q < 23513929 then (q == 23511977) else (q == 23513929)) else (if q < 23525044 then (q == 23516539) else (q == 23525044)))) else (if q < 23608420 then (if q < 23559300 then (if q < 23553271 then (q == 23531720) else (q == 23553271)) else (if q < 23599418 then (q == 23559300) else (q == 23599418))) else (if q < 23641862 then (if q < 23631659 then (q == 23608420) else (q == 23631659)) else (if q < 23673934 then (q == 23641862) else (q == 23673934))))))) else (if q < 24187655 then (if q < 23967249 then (if q < 23796648 then (if q < 23753549 then (if q < 23709207 then (if q < 23691265 then (q == 23679173) else (q == 23691265)) else (if q < 23738368 then (q == 23709207) else (q == 23738368))) else (if q < 23781732 then (if q < 23773120 then (q == 23753549) else (q == 23773120)) else (if q < 23790752 then (q == 23781732) else (q == 23790752)))) else (if q < 23884238 then (if q < 23862251 then (if q < 23847070 then (q == 23796648) else (q == 23847070)) else (if q < 23879808 then (q == 23862251) else (q == 23879808))) else (if q < 23941561 then (if q < 23938951 then (q == 23884238) else (q == 23938951)) else (if q < 23947506 then (q == 23941561) else (q == 23947506))))) else (if q < 24103311 then (if q < 24037973 then (if q < 23970275 then (if q < 23969730 then (q == 23967249) else (q == 23969730)) else (if q < 23982630 then (q == 23970275) else (q == 23982630))) else (if q < 24092648 then (if q < 24065672 then (q == 24037973) else (q == 24065672)) else (if q < 24094273 then (q == 24092648) else (q == 24094273)))) else (if q < 24152431 then (if q < 24142051 then (if q < 24118492 then (q == 24103311) else (q == 24118492)) else (if q < 24144661 then (q == 24142051) else (q == 24144661))) else (if q < 24168060 then (if q < 24160936 then (q == 24152431) else (q == 24160936)) else (if q < 24180600 then (q == 24168060) else (q == 24180600)))))) else (if q < 24425789 then (if q < 24300806 then (if q < 24211091 then (if q < 24195192 then (if q < 24192104 then (q == 24187655) else (q == 24192104)) else (if q < 24203804 then (q == 24195192) else (q == 24203804))) else (if q < 24235203 then (if q < 24229492 then (q == 24211091) else (q == 24229492)) else (if q < 24253032 then (q == 24235203) else (q == 24253032)))) else (if q < 24405804 then (if q < 24309826 then (if q < 24306835 then (q == 24300806) else (q == 24306835)) else (if q < 24346953 then (q == 24309826) else (q == 24346953))) else (if q < 24421469 then (if q < 24414674 then (q == 24405804) else (q == 24414674)) else (if q < 24423179 then (q == 24421469) else (q == 24423179))))) else (if q < 24538287 then (if q < 24485903 then (if q < 24432913 then (if q < 24426708 then (q == 24425789) else (q == 24426708)) else (if q < 24475192 then (q == 24432913) else (q == 24475192))) else (if q < 24523071 then (if q < 24501201 then (q == 24485903) else (q == 24501201)) else (if q < 24528177 then (q == 24523071) else (q == 24528177)))) else (if q < 24639976 then (if q < 24557047 then (if q < 24544183 then (q == 24538287) else (q == 24544183)) else (if q < 24631773 then (q == 24557047) else (q == 24631773))) else (if q < 24695041 then (if q < 24668047 then (q == 24639976) else (q == 24668047)) else (if q < 24703653 then (q == 24695041) else (if q < 24717265 then (q == 24703653) else (q == 24717265))))))))) else (if q < 25874625 then (if q < 25327725 then (if q < 25013480 then (if q < 24892196 then (if q < 24850846 then (if q < 24827876 then (if q < 24785508 then (q == 24763444) else (q == 24785508)) else (if q < 24850203 then (q == 24827876) else (q == 24850203))) else (if q < 24865384 then (if q < 24862237 then (q == 24850846) else (q == 24862237)) else (if q < 24867994 then (q == 24865384) else (q == 24867994)))) else (if q < 24977027 then (if q < 24951987 then (if q < 24951339 then (q == 24892196) else (q == 24951339)) else (if q < 24959894 then (q == 24951987) else (q == 24959894))) else (if q < 24982738 then (if q < 24979637 then (q == 24977027) else (q == 24979637)) else (if q < 24995018 then (q == 24982738) else (q == 24995018))))) else (if q < 25201466 then (if q < 25114025 then (if q < 25068805 then (if q < 25056337 then (q == 25013480) else (q == 25056337)) else (if q < 25079576 then (q == 25068805) else (q == 25079576))) else (if q < 25173324 then (if q < 25157124 then (q == 25114025) else (q == 25157124)) else (if q < 25180448 then (q == 25173324) else (q == 25180448)))) else (if q < 25303939 then (if q < 25222727 then (if q < 25207580 then (q == 25201466) else (q == 25207580)) else (if q < 25275712 then (q == 25222727) else (q == 25275712))) else (if q < 25310168 then (if q < 25306549 then (q == 25303939) else (q == 25306549)) else (if q < 25322214 then (q == 25310168) else (q == 25322214)))))) else (if q < 25615529 then (if q < 25513589 then (if q < 25418192 then (if q < 25404810 then (if q < 25386868 then (q == 25327725) else (q == 25386868)) else (if q < 25415582 then (q == 25404810) else (q == 25415582))) else (if q < 25478968 then (if q < 25430547 then (q == 25418192) else (q == 25430547)) else (if q < 25510979 then (q == 25478968) else (q == 25510979)))) else (if q < 25589968 then (if q < 25566409 then (if q < 25540565 then (q == 25513589) else (q == 25540565)) else (if q < 25575411 then (q == 25566409) else (q == 25575411))) else (if q < 25600348 then (if q < 25597738 then (q == 25589968) else (q == 25597738)) else (if q < 25608853 then (q == 25600348) else (q == 25608853))))) else (if q < 25748723 then (if q < 25646164 then (if q < 25643109 then (if q < 25640021 then (q == 25615529) else (q == 25640021)) else (if q < 25643698 then (q == 25643109) else (q == 25643698))) else (if q < 25707429 then (if q < 25700949 then (q == 25646164) else (q == 25700949)) else (if q < 25715468 then (q == 25707429) else (q == 25715468)))) else (if q < 25827111 then (if q < 25762982 then (if q < 25757743 then (q == 25748723) else (q == 25757743)) else (if q < 25767220 then (q == 25762982) else (q == 25767220))) else (if q < 25840264 then (if q < 25837654 then (q == 25827111) else (q == 25837654)) else (if q < 25862591 then (q == 25840264) else (if q < 25871096 then (q == 25862591) else (q == 25871096)))))))) else (if q < 26516722 then (if q < 26316327 then (if q < 26170795 then (if q < 26004964 then (if q < 25904659 then (if q < 25877772 then (q == 25874625) else (q == 25877772)) else (if q < 25949001 then (q == 25904659) else (q == 25949001))) else (if q < 26059639 then (if q < 26054084 then (q == 26004964) else (q == 26054084)) else (if q < 26082253 then (q == 26059639) else (q == 26082253)))) else (if q < 26228470 then (if q < 26178082 then (if q < 26176457 then (q == 26170795) else (q == 26176457)) else (if q < 26225860 then (q == 26178082) else (q == 26225860))) else (if q < 26313301 then (if q < 26288100 then (q == 26228470) else (q == 26288100)) else (if q < 26313944 then (q == 26313301) else (q == 26313944))))) else (if q < 26399256 then (if q < 26381665 then (if q < 26337503 then (if q < 26336841 then (q == 26316327) else (q == 26336841)) else (if q < 26340113 then (q == 26337503) else (q == 26340113))) else (if q < 26390644 then (if q < 26387556 then (q == 26381665) else (q == 26387556)) else (if q < 26393699 then (q == 26390644) else (q == 26393699)))) else (if q < 26448484 then (if q < 26440325 then (if q < 26399904 then (q == 26399256) else (q == 26399904)) else (if q < 26442935 then (q == 26440325) else (q == 26442935))) else (if q < 26505278 then (if q < 26461397 then (q == 26448484) else (q == 26461397)) else (if q < 26510517 then (q == 26505278) else (q == 26510517)))))) else (if q < 26874872 then (if q < 26670644 then (if q < 26612129 then (if q < 26587799 then (if q < 26561942 then (q == 26516722) else (q == 26561942)) else (if q < 26610126 then (q == 26587799) else (q == 26610126))) else (if q < 26621241 then (if q < 26618631 then (q == 26612129) else (q == 26618631)) else (if q < 26655497 then (q == 26621241) else (q == 26655497)))) else (if q < 26767521 then (if q < 26751856 then (if q < 26727856 then (q == 26670644) else (q == 26727856)) else (if q < 26752499 then (q == 26751856) else (q == 26752499))) else (if q < 26809628 then (if q < 26770131 then (q == 26767521) else (q == 26770131)) else (if q < 26852727 then (q == 26809628) else (q == 26852727))))) else (if q < 27063446 then (if q < 27004174 then (if q < 26926885 then (if q < 26918330 then (q == 26874872) else (q == 26918330)) else (if q < 26976005 then (q == 26926885) else (q == 26976005))) else (if q < 27035796 then (if q < 27023328 then (q == 27004174) else (q == 27023328)) else (if q < 27060836 then (q == 27035796) else (q == 27060836)))) else (if q < 27174571 then (if q < 27147439 then (if q < 27063597 then (q == 27063446) else (q == 27063597)) else (if q < 27163385 then (q == 27147439) else (q == 27163385))) else (if q < 27208932 then (if q < 27190470 then (q == 27174571) else (q == 27190470)) else (if q < 27238248 then (q == 27208932) else (if q < 27264257 then (q == 27238248) else (q == 27264257))))))))))) else (if q < 34917715 then (if q < 30860477 then (if q < 28933851 then (if q < 28175773 then (if q < 27729973 then (if q < 27502001 then (if q < 27359664 then (if q < 27325689 then (if q < 27309477 then (q == 27285571) else (q == 27309477)) else (if q < 27349229 then (q == 27325689) else (q == 27349229))) else (if q < 27403032 then (if q < 27396832 then (q == 27359664) else (q == 27396832)) else (if q < 27499391 then (q == 27403032) else (q == 27499391)))) else (if q < 27624374 then (if q < 27517666 then (if q < 27507556 then (q == 27502001) else (q == 27507556)) else (if q < 27600262 then (q == 27517666) else (q == 27600262))) else (if q < 27673777 then (if q < 27624517 then (q == 27624374) else (q == 27624517)) else (if q < 27674420 then (q == 27673777) else (q == 27674420))))) else (if q < 27924073 then (if q < 27841616 then (if q < 27784758 then (if q < 27764244 then (q == 27729973) else (q == 27764244)) else (if q < 27829582 then (q == 27784758) else (q == 27829582))) else (if q < 27910920 then (if q < 27844763 then (q == 27841616) else (q == 27844763)) else (if q < 27921463 then (q == 27910920) else (q == 27921463)))) else (if q < 28048184 then (if q < 28033106 then (if q < 27958434 then (q == 27924073) else (q == 27958434)) else (if q < 28035716 then (q == 28033106) else (q == 28035716))) else (if q < 28075227 then (if q < 28073224 then (q == 28048184) else (q == 28073224)) else (if q < 28143448 then (q == 28075227) else (q == 28143448)))))) else (if q < 28526695 then (if q < 28409220 then (if q < 28283318 then (if q < 28255091 then (if q < 28202251 then (q == 28175773) else (q == 28202251)) else (if q < 28257545 then (q == 28255091) else (q == 28257545))) else (if q < 28371909 then (if q < 28366247 then (q == 28283318) else (q == 28366247)) else (if q < 28372052 then (q == 28371909) else (q == 28372052)))) else (if q < 28477508 then (if q < 28423922 then (if q < 28421312 then (q == 28409220) else (q == 28421312)) else (if q < 28468415 then (q == 28423922) else (q == 28468415))) else (if q < 28511779 then (if q < 28483713 then (q == 28477508) else (q == 28483713)) else (if q < 28513782 then (q == 28511779) else (q == 28513782))))) else (if q < 28699777 then (if q < 28622488 then (if q < 28532293 then (if q < 28529447 then (q == 28526695) else (q == 28529447)) else (if q < 28577117 then (q == 28532293) else (q == 28577117))) else (if q < 28686165 then (if q < 28671608 then (q == 28622488) else (q == 28671608)) else (if q < 28694847 then (q == 28686165) else (q == 28694847)))) else (if q < 28807581 then (if q < 28742361 then (if q < 28739751 then (q == 28699777) else (q == 28739751)) else (if q < 28797146 then (q == 28742361) else (q == 28797146))) else (if q < 28844749 then (if q < 28822762 then (q == 28807581) else (q == 28822762)) else (if q < 28923308 then (q == 28844749) else (q == 28923308))))))) else (if q < 29931513 then (if q < 29493491 then (if q < 29261317 then (if q < 29087615 then (if q < 28965250 then (if q < 28958824 then (q == 28933851) else (q == 28958824)) else (if q < 29005080 then (q == 28965250) else (q == 29005080))) else (if q < 29205239 then (if q < 29155836 then (q == 29087615) else (q == 29155836)) else (if q < 29231248 then (q == 29205239) else (q == 29231248)))) else (if q < 29370023 then (if q < 29316220 then (if q < 29292680 then (q == 29261317) else (q == 29292680)) else (if q < 29369380 then (q == 29316220) else (q == 29369380))) else (if q < 29435703 then (if q < 29433700 then (q == 29370023) else (q == 29433700)) else (if q < 29489896 then (q == 29435703) else (q == 29489896))))) else (if q < 29708326 then (if q < 29591365 then (if q < 29526170 then (if q < 29496101 then (q == 29493491) else (q == 29496101)) else (if q < 29544681 then (q == 29526170) else (q == 29544681))) else (if q < 29592284 then (if q < 29591508 then (q == 29591365) else (q == 29591508)) else (if q < 29650168 then (q == 29592284) else (q == 29650168)))) else (if q < 29835150 then (if q < 29809623 then (if q < 29731235 then (q == 29708326) else (q == 29731235)) else (if q < 29819969 then (q == 29809623) else (q == 29819969))) else (if q < 29887171 then (if q < 29857137 then (q == 29835150) else (q == 29857137)) else (if q < 29925425 then (q == 29887171) else (q == 29925425)))))) else (if q < 30381768 then (if q < 30243636 then (if q < 30119525 then (if q < 30040215 then (if q < 29977364 then (q == 29931513) else (q == 29977364)) else (if q < 30116915 then (q == 30040215) else (q == 30116915))) else (if q < 30183238 then (if q < 30142764 then (q == 30119525) else (q == 30142764)) else (if q < 30187668 then (q == 30183238) else (q == 30187668)))) else (if q < 30338900 then (if q < 30273705 then (if q < 30270679 then (q == 30243636) else (q == 30270679)) else (if q < 30286060 then (q == 30273705) else (q == 30286060))) else (if q < 30370068 then (if q < 30339043 then (q == 30338900) else (q == 30339043)) else (if q < 30376211 then (q == 30370068) else (q == 30376211))))) else (if q < 30493029 then (if q < 30430996 then (if q < 30406741 then (if q < 30397703 then (q == 30381768) else (q == 30397703)) else (if q < 30421922 then (q == 30406741) else (q == 30421922))) else (if q < 30455861 then (if q < 30448091 then (q == 30430996) else (q == 30448091)) else (if q < 30478770 then (q == 30455861) else (q == 30478770)))) else (if q < 30613256 then (if q < 30603753 then (if q < 30601143 then (q == 30493029) else (q == 30601143)) else (if q < 30604672 then (q == 30603753) else (q == 30604672))) else (if q < 30709234 then (if q < 30653156 then (q == 30613256) else (q == 30653156)) else (if q < 30724899 then (q == 30709234) else (if q < 30764137 then (q == 30724899) else (q == 30764137))))))))) else (if q < 32987592 then (if q < 31869839 then (if q < 31342176 then (if q < 31154276 then (if q < 30937813 then (if q < 30900842 then (if q < 30890299 then (q == 30860477) else (q == 30890299)) else (if q < 30935203 then (q == 30900842) else (q == 30935203))) else (if q < 31129303 then (if q < 31054606 then (q == 30937813) else (q == 31054606)) else (if q < 31131306 then (q == 31129303) else (q == 31131306)))) else (if q < 31255417 then (if q < 31191444 then (if q < 31171424 then (q == 31154276) else (q == 31171424)) else (if q < 31195626 then (q == 31191444) else (q == 31195626))) else (if q < 31291989 then (if q < 31283067 then (q == 31255417) else (q == 31283067)) else (if q < 31298448 then (q == 31291989) else (q == 31298448))))) else (if q < 31631155 then (if q < 31511672 then (if q < 31400691 then (if q < 31351288 then (q == 31342176) else (q == 31351288)) else (if q < 31493161 then (q == 31400691) else (q == 31493161))) else (if q < 31609979 then (if q < 31582774 then (q == 31511672) else (q == 31582774)) else (if q < 31625644 then (q == 31609979) else (q == 31625644)))) else (if q < 31782398 then (if q < 31721622 then (if q < 31675317 then (q == 31631155) else (q == 31675317)) else (if q < 31733977 then (q == 31721622) else (q == 31733977))) else (if q < 31802141 then (if q < 31786960 then (q == 31782398) else (q == 31786960)) else (if q < 31824128 then (q == 31802141) else (q == 31824128)))))) else (if q < 32460020 then (if q < 32240696 then (if q < 31918959 then (if q < 31893432 then (if q < 31878841 then (q == 31869839) else (q == 31878841)) else (if q < 31903778 then (q == 31893432) else (q == 31903778))) else (if q < 32061173 then (if q < 31940946 then (q == 31918959) else (q == 31940946)) else (if q < 32143694 then (q == 32061173) else (q == 32143694)))) else (if q < 32357514 then (if q < 32348759 then (if q < 32308394 then (q == 32240696) else (q == 32308394)) else (if q < 32354564 then (q == 32348759) else (q == 32354564))) else (if q < 32415082 then (if q < 32363069 then (q == 32357514) else (q == 32363069)) else (if q < 32422852 then (q == 32415082) else (q == 32422852))))) else (if q < 32687705 then (if q < 32571663 then (if q < 32514805 then (if q < 32481512 then (q == 32460020) else (q == 32481512)) else (if q < 32531900 then (q == 32514805) else (q == 32531900))) else (if q < 32643543 then (if q < 32617374 then (q == 32571663) else (q == 32617374)) else (if q < 32685095 then (q == 32643543) else (q == 32685095)))) else (if q < 32790093 then (if q < 32703334 then (if q < 32688481 then (q == 32687705) else (q == 32688481)) else (if q < 32746365 then (q == 32703334) else (q == 32746365))) else (if q < 32808708 then (if q < 32805274 then (q == 32790093) else (q == 32805274)) else (if q < 32891229 then (q == 32808708) else (if q < 32905820 then (q == 32891229) else (q == 32905820)))))))) else (if q < 33977850 then (if q < 33472408 then (if q < 33250058 then (if q < 33138415 then (if q < 33073561 then (if q < 33055929 then (q == 32987592) else (q == 33055929)) else (if q < 33096294 then (q == 33073561) else (q == 33096294))) else (if q < 33230315 then (if q < 33162617 then (q == 33138415) else (q == 33162617)) else (if q < 33243829 then (q == 33230315) else (q == 33243829)))) else (if q < 33339226 then (if q < 33279435 then (if q < 33265439 then (q == 33250058) else (q == 33265439)) else (if q < 33326758 then (q == 33279435) else (q == 33326758))) else (if q < 33435240 then (if q < 33366876 then (q == 33339226) else (q == 33366876)) else (if q < 33450869 then (q == 33435240) else (q == 33450869))))) else (if q < 33802481 then (if q < 33537628 then (if q < 33493900 then (if q < 33478001 then (q == 33472408) else (q == 33478001)) else (if q < 33527193 then (q == 33493900) else (q == 33527193))) else (if q < 33592635 then (if q < 33576970 then (q == 33537628) else (q == 33576970)) else (if q < 33688613 then (q == 33592635) else (q == 33688613)))) else (if q < 33821096 then (if q < 33810986 then (if q < 33805431 then (q == 33802481) else (q == 33805431)) else (if q < 33817662 then (q == 33810986) else (q == 33817662))) else (if q < 33885950 then (if q < 33870769 then (q == 33821096) else (q == 33870769)) else (if q < 33907937 then (q == 33885950) else (q == 33907937)))))) else (if q < 34498891 then (if q < 34256217 then (if q < 34150803 then (if q < 34133012 then (if q < 34110685 then (q == 33977850) else (q == 34110685)) else (if q < 34148193 then (q == 34133012) else (q == 34148193))) else (if q < 34227503 then (if q < 34165750 then (q == 34150803) else (q == 34165750)) else (if q < 34253191 then (q == 34227503) else (q == 34253191)))) else (if q < 34351614 then (if q < 34324505 then (if q < 34321555 then (q == 34256217) else (q == 34321555)) else (if q < 34339146 then (q == 34324505) else (q == 34339146))) else (if q < 34438373 then (if q < 34380215 then (q == 34351614) else (q == 34380215)) else (if q < 34446878 then (q == 34438373) else (q == 34446878))))) else (if q < 34707411 then (if q < 34589358 then (if q < 34558521 then (if q < 34550016 then (q == 34498891) else (q == 34550016)) else (if q < 34586748 then (q == 34558521) else (q == 34586748))) else (if q < 34655472 then (if q < 34610534 then (q == 34589358) else (q == 34610534)) else (if q < 34691746 then (q == 34655472) else (q == 34691746)))) else (if q < 34858220 then (if q < 34727352 then (if q < 34713356 then (q == 34707411) else (q == 34713356)) else (if q < 34787143 then (q == 34727352) else (q == 34787143))) else (if q < 34880547 then (if q < 34872811 then (q == 34858220) else (q == 34872811)) else (if q < 34883157 then (q == 34880547) else (if q < 34898338 then (q == 34883157) else (q == 34898338)))))))))) else (if q < 40288649 then (if q < 37145129 then (if q < 35901471 then (if q < 35508669 then (if q < 35246426 then (if q < 35000726 then (if q < 34925918 then (if q < 34920325 then (q == 34917715) else (q == 34920325)) else (if q < 34975038 then (q == 34925918) else (q == 34975038))) else (if q < 35136788 then (if q < 35040552 then (q == 35000726) else (q == 35040552)) else (if q < 35178138 then (q == 35136788) else (q == 35178138)))) else (if q < 35439281 then (if q < 35333867 then (if q < 35265579 then (q == 35246426) else (q == 35265579)) else (if q < 35336893 then (q == 35333867) else (q == 35336893))) else (if q < 35460891 then (if q < 35459266 then (q == 35439281) else (q == 35459266)) else (if q < 35494184 then (q == 35460891) else (q == 35494184))))) else (if q < 35769472 then (if q < 35613667 then (if q < 35534678 then (if q < 35511279 then (q == 35508669) else (q == 35511279)) else (if q < 35596110 then (q == 35534678) else (q == 35596110))) else (if q < 35673453 then (if q < 35667860 then (q == 35613667) else (q == 35667860)) else (if q < 35704134 then (q == 35673453) else (q == 35704134)))) else (if q < 35799531 then (if q < 35784653 then (if q < 35772422 then (q == 35769472) else (q == 35772422)) else (if q < 35788087 then (q == 35784653) else (q == 35788087))) else (if q < 35886290 then (if q < 35861353 then (q == 35799531) else (q == 35861353)) else (if q < 35894795 then (q == 35886290) else (q == 35894795)))))) else (if q < 36517007 then (if q < 36340026 then (if q < 36223208 then (if q < 36034665 then (if q < 36013114 then (q == 35901471) else (q == 36013114)) else (if q < 36194494 then (q == 36034665) else (q == 36194494))) else (if q < 36306137 then (if q < 36258814 then (q == 36223208) else (q == 36258814)) else (if q < 36318605 then (q == 36306137) else (q == 36318605)))) else (if q < 36405364 then (if q < 36346255 then (if q < 36343645 then (q == 36340026) else (q == 36343645)) else (if q < 36361202 then (q == 36346255) else (q == 36361202))) else (if q < 36451669 then (if q < 36422955 then (q == 36405364) else (q == 36422955)) else (if q < 36464024 then (q == 36451669) else (q == 36464024))))) else (if q < 36782200 then (if q < 36633825 then (if q < 36599886 then (if q < 36547066 then (q == 36517007) else (q == 36547066)) else (if q < 36626055 then (q == 36599886) else (q == 36626055))) else (if q < 36679641 then (if q < 36642330 then (q == 36633825) else (q == 36642330)) else (if q < 36694343 then (q == 36679641) else (q == 36694343)))) else (if q < 36907183 then (if q < 36791220 then (if q < 36784810 then (q == 36782200) else (q == 36784810)) else (if q < 36873741 then (q == 36791220) else (q == 36873741))) else (if q < 36956586 then (if q < 36942029 then (q == 36907183) else (q == 36942029)) else (if q < 37038441 then (q == 36956586) else (q == 37038441))))))) else (if q < 38535478 then (if q < 37766522 then (if q < 37417752 then (if q < 37261947 then (if q < 37206882 then (if q < 37204272 then (q == 37145129) else (q == 37204272)) else (if q < 37232570 then (q == 37206882) else (q == 37232570))) else (if q < 37349388 then (if q < 37309270 then (q == 37261947) else (q == 37309270)) else (if q < 37373590 then (q == 37349388) else (q == 37373590)))) else (if q < 37654718 then (if q < 37433381 then (if q < 37426257 then (q == 37417752) else (q == 37426257)) else (if q < 37476412 then (q == 37433381) else (q == 37476412))) else (if q < 37704121 then (if q < 37671125 then (q == 37654718) else (q == 37671125)) else (if q < 37706731 then (q == 37704121) else (q == 37706731))))) else (if q < 38056805 then (if q < 37868462 then (if q < 37803608 then (if q < 37787943 then (q == 37766522) else (q == 37787943)) else (if q < 37853281 then (q == 37803608) else (q == 37853281))) else (if q < 37960362 then (if q < 37954417 then (q == 37868462) else (q == 37954417)) else (if q < 37980105 then (q == 37960362) else (q == 37980105)))) else (if q < 38321658 then (if q < 38127558 then (if q < 38096923 then (q == 38056805) else (q == 38096923)) else (if q < 38307017 then (q == 38127558) else (q == 38307017))) else (if q < 38418660 then (if q < 38389946 then (q == 38321658) else (q == 38389946)) else (if q < 38514057 then (q == 38418660) else (q == 38514057)))))) else (if q < 39316379 then (if q < 38863059 then (if q < 38652189 then (if q < 38593046 then (if q < 38541033 then (q == 38535478) else (q == 38541033)) else (if q < 38600816 then (q == 38593046) else (q == 38600816))) else (if q < 38763450 then (if q < 38709864 then (q == 38652189) else (q == 38709864)) else (if q < 38840732 then (q == 38763450) else (q == 38840732)))) else (if q < 38880850 then (if q < 38874174 then (if q < 38865669 then (q == 38863059) else (q == 38865669)) else (if q < 38875093 then (q == 38874174) else (q == 38875093))) else (if q < 39069193 then (if q < 38957550 then (q == 38880850) else (q == 38957550)) else (if q < 39228938 then (q == 39069193) else (q == 39228938))))) else (if q < 39613204 then (if q < 39402334 then (if q < 39340581 then (if q < 39319405 then (q == 39316379) else (q == 39319405)) else (if q < 39399724 then (q == 39340581) else (q == 39399724))) else (if q < 39457399 then (if q < 39443403 then (q == 39402334) else (q == 39443403)) else (if q < 39517190 then (q == 39457399) else (q == 39517190)))) else (if q < 39770599 then (if q < 39655965 then (if q < 39621709 then (q == 39613204) else (q == 39621709)) else (if q < 39754934 then (q == 39655965) else (q == 39754934))) else (if q < 40063914 then (if q < 39775838 then (q == 39770599) else (q == 39775838)) else (if q < 40211367 then (q == 40063914) else (if q < 40241326 then (q == 40211367) else (q == 40241326))))))))) else (if q < 45953802 then (if q < 42526638 then (if q < 41176241 then (if q < 40676855 then (if q < 40502469 then (if q < 40328767 then (if q < 40326157 then (q == 40288649) else (q == 40326157)) else (if q < 40405467 then (q == 40328767) else (q == 40405467))) else (if q < 40624842 then (if q < 40529578 then (q == 40502469) else (q == 40529578)) else (if q < 40624985 then (q == 40624842) else (q == 40624985)))) else (if q < 40958902 then (if q < 40767322 then (if q < 40764712 then (q == 40676855) else (q == 40764712)) else (if q < 40924541 then (q == 40767322) else (q == 40924541))) else (if q < 41076302 then (if q < 41036184 then (q == 40958902) else (q == 41036184)) else (if q < 41153002 then (q == 41076302) else (q == 41153002))))) else (if q < 41797614 then (if q < 41637230 then (if q < 41424390 then (if q < 41223755 then (q == 41176241) else (q == 41223755)) else (if q < 41514857 then (q == 41424390) else (q == 41514857))) else (if q < 41689243 then (if q < 41686633 then (q == 41637230) else (q == 41686633)) else (if q < 41742829 then (q == 41689243) else (q == 41742829)))) else (if q < 42088083 then (if q < 41971290 then (if q < 41936929 then (q == 41797614) else (q == 41936929)) else (if q < 42072902 then (q == 41971290) else (q == 42072902))) else (if q < 42436778 then (if q < 42372458 then (q == 42088083) else (q == 42372458)) else (if q < 42496569 then (q == 42436778) else (q == 42496569)))))) else (if q < 44171892 then (if q < 43448559 then (if q < 43119993 then (if q < 42820437 then (if q < 42708794 then (q == 42526638) else (q == 42708794)) else (if q < 42857605 then (q == 42820437) else (q == 42857605))) else (if q < 43382236 then (if q < 43190746 then (q == 43119993) else (q == 43190746)) else (if q < 43384846 then (q == 43382236) else (q == 43384846)))) else (if q < 43938281 then (if q < 43604221 then (if q < 43536000 then (q == 43448559) else (q == 43536000)) else (if q < 43721182 then (q == 43604221) else (q == 43721182))) else (if q < 44132381 then (if q < 43974555 then (q == 43938281) else (q == 43974555)) else (if q < 44156711 then (q == 44132381) else (q == 44156711))))) else (if q < 45169099 then (if q < 44896476 then (if q < 44610447 then (if q < 44283535 then (q == 44171892) else (q == 44283535)) else (if q < 44722090 then (q == 44610447) else (q == 44722090))) else (if q < 44941414 then (if q < 44904246 then (q == 44896476) else (q == 44904246)) else (if q < 45144162 then (q == 44941414) else (q == 45144162)))) else (if q < 45622835 then (if q < 45532368 then (if q < 45184280 then (q == 45169099) else (q == 45184280)) else (if q < 45619809 then (q == 45532368) else (q == 45619809))) else (if q < 45688173 then (if q < 45644011 then (q == 45622835) else (q == 45644011)) else (if q < 45746833 then (q == 45688173) else (if q < 45916634 then (q == 45746833) else (q == 45916634)))))))) else (if q < 49346723 then (if q < 47589826 then (if q < 46805899 then (if q < 46544756 then (if q < 46074029 then (if q < 46058364 then (q == 45953802) else (q == 46058364)) else (if q < 46367344 then (q == 46074029) else (q == 46367344))) else (if q < 46632197 then (if q < 46592079 then (q == 46544756) else (q == 46592079)) else (if q < 46802949 then (q == 46632197) else (q == 46802949)))) else (if q < 47151271 then (if q < 47070752 then (if q < 46980285 then (q == 46805899) else (q == 46980285)) else (if q < 47136090 then (q == 47070752) else (q == 47136090))) else (if q < 47339614 then (if q < 47227971 then (q == 47151271) else (q == 47227971)) else (if q < 47379732 then (q == 47339614) else (q == 47379732))))) else (if q < 48511747 then (if q < 47920793 then (if q < 47818287 then (if q < 47727820 then (q == 47589826) else (q == 47727820)) else (if q < 47883625 then (q == 47818287) else (q == 47883625))) else (if q < 48240359 then (if q < 47992673 then (q == 47920793) else (q == 47992673)) else (if q < 48266047 then (q == 48240359) else (q == 48266047)))) else (if q < 48740208 then (if q < 48675888 then (if q < 48599188 then (q == 48511747) else (q == 48599188)) else (if q < 48704602 then (q == 48675888) else (q == 48704602))) else (if q < 48886758 then (if q < 48799999 then (q == 48740208) else (q == 48799999)) else (if q < 49037743 then (q == 48886758) else (q == 49037743)))))) else (if q < 51710332 then (if q < 50207350 then (if q < 49785278 then (if q < 49626523 then (if q < 49423423 then (q == 49346723) else (q == 49423423)) else (if q < 49688276 then (q == 49626523) else (q == 49688276))) else (if q < 49907651 then (if q < 49899146 then (q == 49785278) else (q == 49899146)) else (if q < 49959664 then (q == 49907651) else (q == 49959664)))) else (if q < 50788411 then (if q < 50435811 then (if q < 50349856 then (q == 50207350) else (q == 50349856)) else (if q < 50707199 then (q == 50435811) else (q == 50707199))) else (if q < 51362244 then (if q < 51322126 then (q == 50788411) else (q == 51322126)) else (if q < 51655267 then (q == 51362244) else (q == 51655267))))) else (if q < 54224223 then (if q < 52722720 then (if q < 51866137 then (if q < 51800799 then (q == 51710332) else (q == 51800799)) else (if q < 52402802 then (q == 51866137) else (q == 52402802))) else (if q < 53405935 then (if q < 53329235 then (q == 52722720) else (q == 53329235)) else (if q < 53767790 then (q == 53405935) else (q == 53767790)))) else (if q < 58169567 then (if q < 54689711 then (if q < 54418323 then (q == 54224223) else (q == 54418323)) else (if q < 56385314 then (q == 54689711) else (q == 56385314))) else (if q < 60071220 then (if q < 59632665 then (q == 58169567) else (q == 59632665)) else (if q < 60993141 then (q == 60071220) else (if q < 62688744 then (q == 60993141) else (q == 62688744))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 241599926 18648927 hit4) (upCost.drop 0) 4 62090466 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 16) 3 62688744 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 16) 2 43947763 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 15) 3 62688744 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 3 62688744 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 3 62688744 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 15) 2 44493099 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 14) 3 62688744 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 3 62688744 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 3 62688744 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 14) 2 44687505 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 13) 3 62688744 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 3 62688744 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 3 62688744 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 18) 2 45760756 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 18) 1 26228803 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 17) 2 45760756 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 45760756 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 45760756 16927988
    (by decide) (by decide) down4Chunk7 down4Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 17) 1 26528322 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 16) 2 45760756 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 45760756 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 45760756 16927988
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 16) 1 27019775 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 15) 2 45760756 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 45760756 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 45760756 16927988
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 15) 1 27565111 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 14) 2 45760756 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 45760756 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 45760756 16927988
    (by decide) (by decide) down4Chunk13 down4Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 14) 1 27759517 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 13) 2 45760756 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 45760756 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 45760756 16927988
    (by decide) (by decide) down4Chunk15 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 12) 3 62688744 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 3 62688744 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 3 62688744 0
    (by decide) (by decide) down4Chunk6 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 18) 2 45996692 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 18) 1 26464739 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 17) 2 45996692 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 45996692 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 45996692 16692052
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 17) 1 26764258 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 16) 2 45996692 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 45996692 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 45996692 16692052
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 16) 1 27255711 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 15) 2 45996692 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 45996692 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 45996692 16692052
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 15) 1 27801047 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 14) 2 45996692 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 45996692 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 45996692 16692052
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 14) 1 27995453 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 13) 2 45996692 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 45996692 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 45996692 16692052
    (by decide) (by decide) down4Chunk27 down4Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 13) 1 29068704 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 12) 2 45996692 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 45996692 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 45996692 16692052
    (by decide) (by decide) down4Chunk29 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 11) 3 62688744 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 3 62688744 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 3 62688744 0
    (by decide) (by decide) down4Chunk18 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 18) 2 46491069 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 18) 1 26959116 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 17) 2 46491069 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 46491069 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 46491069 16197675
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 17) 1 27258635 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 16) 2 46491069 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 46491069 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 46491069 16197675
    (by decide) (by decide) down4Chunk35 down4Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 16) 1 27750088 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 15) 2 46491069 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 46491069 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 46491069 16197675
    (by decide) (by decide) down4Chunk37 down4Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 15) 1 28295424 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 14) 2 46491069 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 46491069 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 46491069 16197675
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 14) 1 28489830 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 13) 2 46491069 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 46491069 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 46491069 16197675
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 13) 1 29563081 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 12) 2 46491069 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 46491069 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 46491069 16197675
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 12) 1 29799017 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 11) 2 46491069 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 2 46491069 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 2 46491069 16197675
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 10) 3 62688744 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 11) 3 62688744 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 11) 3 62688744 0
    (by decide) (by decide) down4Chunk32 down4Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 18) 2 46749822 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 18) 1 27217869 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 17) 2 46749822 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 46749822 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 46749822 15938922
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 17) 1 27517388 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 16) 2 46749822 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 46749822 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 46749822 15938922
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 16) 1 28008841 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 15) 2 46749822 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 46749822 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 46749822 15938922
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 15) 1 28554177 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 14) 2 46749822 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 46749822 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 46749822 15938922
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 14) 1 28748583 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 13) 2 46749822 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 46749822 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 46749822 15938922
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 13) 1 29821834 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 12) 2 46749822 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 46749822 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 46749822 15938922
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 12) 1 30057770 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 11) 2 46749822 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 2 46749822 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 2 46749822 15938922
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 11) 1 30552147 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 10) 2 46749822 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 11) 2 46749822 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 11) 2 46749822 15938922
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 9) 3 62688744 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 10) 3 62688744 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 10) 3 62688744 0
    (by decide) (by decide) down4Chunk48 down4Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 18) 2 48474323 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 18) 1 28942370 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 17) 2 48474323 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 48474323 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 48474323 14214421
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 17) 1 29241889 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 16) 2 48474323 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 48474323 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 48474323 14214421
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 16) 1 29733342 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 15) 2 48474323 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 48474323 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 48474323 14214421
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 15) 1 30278678 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 14) 2 48474323 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 48474323 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 48474323 14214421
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 14) 1 30473084 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 13) 2 48474323 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 48474323 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 48474323 14214421
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 13) 1 31546335 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 12) 2 48474323 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 48474323 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 48474323 14214421
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 12) 1 31782271 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 11) 2 48474323 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 2 48474323 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 2 48474323 14214421
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 11) 1 32276648 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 10) 2 48474323 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 11) 2 48474323 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 11) 2 48474323 14214421
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 10) 1 32535401 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 9) 2 48474323 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 10) 2 48474323 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 10) 2 48474323 14214421
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 8) 3 62688744 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 9) 3 62688744 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 9) 3 62688744 0
    (by decide) (by decide) down4Chunk66 down4Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 18) 2 50519548 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 18) 1 30987595 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 17) 2 50519548 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 50519548 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 50519548 12169196
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 17) 1 31287114 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 16) 2 50519548 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 50519548 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 50519548 12169196
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 16) 1 31778567 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 15) 2 50519548 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 50519548 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 50519548 12169196
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 15) 1 32323903 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 14) 2 50519548 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 50519548 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 50519548 12169196
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 14) 1 32518309 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 13) 2 50519548 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 50519548 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 50519548 12169196
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 13) 1 33591560 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 12) 2 50519548 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 50519548 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 50519548 12169196
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 12) 1 33827496 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 11) 2 50519548 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 2 50519548 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 2 50519548 12169196
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 11) 1 34321873 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 10) 2 50519548 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 11) 2 50519548 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 11) 2 50519548 12169196
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 10) 1 34580626 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 9) 2 50519548 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 10) 2 50519548 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 10) 2 50519548 12169196
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 9) 1 36305127 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 8) 2 50519548 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 9) 2 50519548 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 9) 2 50519548 12169196
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 7) 3 62688744 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 8) 3 62688744 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 8) 3 62688744 0
    (by decide) (by decide) down4Chunk86 down4Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 18) 2 51278983 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 18) 1 31747030 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 17) 2 51278983 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 51278983 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 51278983 11409761
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 17) 1 32046549 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 16) 2 51278983 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 51278983 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 51278983 11409761
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 16) 1 32538002 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 15) 2 51278983 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 51278983 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 51278983 11409761
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 15) 1 33083338 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 14) 2 51278983 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 51278983 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 51278983 11409761
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 14) 1 33277744 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 13) 2 51278983 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 51278983 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 51278983 11409761
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 13) 1 34350995 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 12) 2 51278983 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 51278983 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 51278983 11409761
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 12) 1 34586931 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 11) 2 51278983 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 2 51278983 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 2 51278983 11409761
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 11) 1 35081308 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 10) 2 51278983 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 11) 2 51278983 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 11) 2 51278983 11409761
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 10) 1 35340061 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 9) 2 51278983 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 10) 2 51278983 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 10) 2 51278983 11409761
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 9) 1 37064562 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 8) 2 51278983 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 9) 2 51278983 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 9) 2 51278983 11409761
    (by decide) (by decide) down4Chunk127 down4Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 8) 1 39109787 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 7) 2 51278983 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 8) 2 51278983 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 8) 2 51278983 11409761
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 6) 3 62688744 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 7) 3 62688744 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 7) 3 62688744 0
    (by decide) (by decide) down4Chunk108 down4Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 18) 2 51674069 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 18) 1 32142116 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 17) 2 51674069 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 51674069 11014675
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 17) 1 32441635 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 16) 2 51674069 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 51674069 11014675
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 16) 1 32933088 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 15) 2 51674069 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 51674069 11014675
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 15) 1 33478424 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 14) 2 51674069 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 51674069 11014675
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 14) 1 33672830 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 13) 2 51674069 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 51674069 11014675
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 13) 1 34746081 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 12) 2 51674069 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 51674069 11014675
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 12) 1 34982017 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 11) 2 51674069 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 2 51674069 11014675
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 11) 1 35476394 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 10) 2 51674069 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 11) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 11) 2 51674069 11014675
    (by decide) (by decide) down4Chunk147 down4Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 10) 1 35735147 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 9) 2 51674069 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 10) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 10) 2 51674069 11014675
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 9) 1 37459648 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 8) 2 51674069 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 9) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 9) 2 51674069 11014675
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 8) 1 39504873 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 7) 2 51674069 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 8) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 8) 2 51674069 11014675
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 7) 1 40264308 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 6) 2 51674069 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 7) 2 51674069 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 7) 2 51674069 11014675
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 5) 3 62688744 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 6) 3 62688744 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 6) 3 62688744 0
    (by decide) (by decide) down4Chunk132 down4Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 18) 2 52495890 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 18) 1 32963937 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 17) 2 52495890 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 52495890 10192854
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 17) 1 33263456 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 16) 2 52495890 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 52495890 10192854
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 16) 1 33754909 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 15) 2 52495890 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 52495890 10192854
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 15) 1 34300245 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 14) 2 52495890 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 52495890 10192854
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 14) 1 34494651 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 13) 2 52495890 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 52495890 10192854
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 13) 1 35567902 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 12) 2 52495890 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 52495890 10192854
    (by decide) (by decide) down4Chunk169 down4Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 12) 1 35803838 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 11) 2 52495890 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 2 52495890 10192854
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 11) 1 36298215 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 10) 2 52495890 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 11) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 11) 2 52495890 10192854
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 10) 1 36556968 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 9) 2 52495890 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 10) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 10) 2 52495890 10192854
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 9) 1 38281469 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 8) 2 52495890 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 9) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 9) 2 52495890 10192854
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 8) 1 40326694 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 7) 2 52495890 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 8) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 8) 2 52495890 10192854
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 7) 1 41086129 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 6) 2 52495890 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 7) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 7) 2 52495890 10192854
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 6) 1 41481215 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 5) 2 52495890 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 6) 2 52495890 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 6) 2 52495890 10192854
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 4) 3 62688744 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 5) 3 62688744 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 5) 3 62688744 0
    (by decide) (by decide) down4Chunk158 down4Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 18) 2 53810528 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 18) 1 34278575 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 17) 2 53810528 8878216 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 53810528 8878216
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 17) 1 34578094 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 16) 2 53810528 8878216 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 53810528 8878216
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 16) 1 35069547 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 15) 2 53810528 8878216 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 53810528 8878216
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 15) 1 35614883 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 14) 2 53810528 8878216 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 53810528 8878216
    (by decide) (by decide) down4Chunk193 down4Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 14) 1 35809289 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 13) 2 53810528 8878216 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 53810528 8878216
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 13) 1 36882540 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 12) 2 53810528 8878216 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 53810528 8878216
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 12) 1 37118476 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 11) 2 53810528 8878216 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 2 53810528 8878216
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 11) 1 37612853 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 10) 2 53810528 8878216 = false := by
  change scan (hit4) (16197675 :: downCost.drop 11) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 11) 2 53810528 8878216
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 10) 1 37871606 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 9) 2 53810528 8878216 = false := by
  change scan (hit4) (15938922 :: downCost.drop 10) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 10) 2 53810528 8878216
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 9) 1 39596107 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 8) 2 53810528 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 9) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 9) 2 53810528 8878216
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 8) 1 41641332 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 7) 2 53810528 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 8) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 8) 2 53810528 8878216
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 7) 1 42400767 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 6) 2 53810528 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 7) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 7) 2 53810528 8878216
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 6) 1 42795853 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 5) 2 53810528 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 6) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 6) 2 53810528 8878216
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 5) 1 43617674 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 4) 2 53810528 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 5) 2 53810528 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 5) 2 53810528 8878216
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 3) 3 62688744 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 4) 3 62688744 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 4) 3 62688744 0
    (by decide) (by decide) down4Chunk186 down4Chunk215

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 18) 2 54271336 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 18) 1 34739383 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 17) 2 54271336 8417408 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 54271336 8417408
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 17) 1 35038902 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 16) 2 54271336 8417408 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 54271336 8417408
    (by decide) (by decide) down4Chunk219 down4Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 16) 1 35530355 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 15) 2 54271336 8417408 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 54271336 8417408
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 15) 1 36075691 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 14) 2 54271336 8417408 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 54271336 8417408
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 14) 1 36270097 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 13) 2 54271336 8417408 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 54271336 8417408
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 13) 1 37343348 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 12) 2 54271336 8417408 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 54271336 8417408
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 12) 1 37579284 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 11) 2 54271336 8417408 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 2 54271336 8417408
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 11) 1 38073661 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 10) 2 54271336 8417408 = false := by
  change scan (hit4) (16197675 :: downCost.drop 11) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 11) 2 54271336 8417408
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 10) 1 38332414 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 9) 2 54271336 8417408 = false := by
  change scan (hit4) (15938922 :: downCost.drop 10) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 10) 2 54271336 8417408
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 9) 1 40056915 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 8) 2 54271336 8417408 = false := by
  change scan (hit4) (14214421 :: downCost.drop 9) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 9) 2 54271336 8417408
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 8) 1 42102140 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 7) 2 54271336 8417408 = false := by
  change scan (hit4) (12169196 :: downCost.drop 8) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 8) 2 54271336 8417408
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 7) 1 42861575 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 6) 2 54271336 8417408 = false := by
  change scan (hit4) (11409761 :: downCost.drop 7) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 7) 2 54271336 8417408
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 6) 1 43256661 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 5) 2 54271336 8417408 = false := by
  change scan (hit4) (11014675 :: downCost.drop 6) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 6) 2 54271336 8417408
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 5) 1 44078482 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 4) 2 54271336 8417408 = false := by
  change scan (hit4) (10192854 :: downCost.drop 5) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 5) 2 54271336 8417408
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 4) 1 45393120 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 3) 2 54271336 8417408 = false := by
  change scan (hit4) (8878216 :: downCost.drop 4) 2 54271336 8417408 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 4) 2 54271336 8417408
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk248 : scan (hit4) (downCost.drop 2) 3 62688744 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 3) 3 62688744 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 3) 3 62688744 0
    (by decide) (by decide) down4Chunk216 down4Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk249 : scan (hit4) (downCost.drop 18) 2 56753517 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk250 : scan (hit4) (downCost.drop 18) 1 37221564 25467180 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk251 : scan (hit4) (downCost.drop 17) 2 56753517 5935227 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 56753517 5935227
    (by decide) (by decide) down4Chunk249 down4Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk252 : scan (hit4) (downCost.drop 17) 1 37521083 25167661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk253 : scan (hit4) (downCost.drop 16) 2 56753517 5935227 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 56753517 5935227
    (by decide) (by decide) down4Chunk251 down4Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk254 : scan (hit4) (downCost.drop 16) 1 38012536 24676208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk255 : scan (hit4) (downCost.drop 15) 2 56753517 5935227 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 56753517 5935227
    (by decide) (by decide) down4Chunk253 down4Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk256 : scan (hit4) (downCost.drop 15) 1 38557872 24130872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk257 : scan (hit4) (downCost.drop 14) 2 56753517 5935227 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 56753517 5935227
    (by decide) (by decide) down4Chunk255 down4Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk258 : scan (hit4) (downCost.drop 14) 1 38752278 23936466 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk259 : scan (hit4) (downCost.drop 13) 2 56753517 5935227 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 56753517 5935227
    (by decide) (by decide) down4Chunk257 down4Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk260 : scan (hit4) (downCost.drop 13) 1 39825529 22863215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk261 : scan (hit4) (downCost.drop 12) 2 56753517 5935227 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 56753517 5935227
    (by decide) (by decide) down4Chunk259 down4Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk262 : scan (hit4) (downCost.drop 12) 1 40061465 22627279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk263 : scan (hit4) (downCost.drop 11) 2 56753517 5935227 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 2 56753517 5935227
    (by decide) (by decide) down4Chunk261 down4Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk264 : scan (hit4) (downCost.drop 11) 1 40555842 22132902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk265 : scan (hit4) (downCost.drop 10) 2 56753517 5935227 = false := by
  change scan (hit4) (16197675 :: downCost.drop 11) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 11) 2 56753517 5935227
    (by decide) (by decide) down4Chunk263 down4Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk266 : scan (hit4) (downCost.drop 10) 1 40814595 21874149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk267 : scan (hit4) (downCost.drop 9) 2 56753517 5935227 = false := by
  change scan (hit4) (15938922 :: downCost.drop 10) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 10) 2 56753517 5935227
    (by decide) (by decide) down4Chunk265 down4Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk268 : scan (hit4) (downCost.drop 9) 1 42539096 20149648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk269 : scan (hit4) (downCost.drop 8) 2 56753517 5935227 = false := by
  change scan (hit4) (14214421 :: downCost.drop 9) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 9) 2 56753517 5935227
    (by decide) (by decide) down4Chunk267 down4Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk270 : scan (hit4) (downCost.drop 8) 1 44584321 18104423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk271 : scan (hit4) (downCost.drop 7) 2 56753517 5935227 = false := by
  change scan (hit4) (12169196 :: downCost.drop 8) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 8) 2 56753517 5935227
    (by decide) (by decide) down4Chunk269 down4Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk272 : scan (hit4) (downCost.drop 7) 1 45343756 17344988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk273 : scan (hit4) (downCost.drop 6) 2 56753517 5935227 = false := by
  change scan (hit4) (11409761 :: downCost.drop 7) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 7) 2 56753517 5935227
    (by decide) (by decide) down4Chunk271 down4Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk274 : scan (hit4) (downCost.drop 6) 1 45738842 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk275 : scan (hit4) (downCost.drop 5) 2 56753517 5935227 = false := by
  change scan (hit4) (11014675 :: downCost.drop 6) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 6) 2 56753517 5935227
    (by decide) (by decide) down4Chunk273 down4Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk276 : scan (hit4) (downCost.drop 5) 1 46560663 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk277 : scan (hit4) (downCost.drop 4) 2 56753517 5935227 = false := by
  change scan (hit4) (10192854 :: downCost.drop 5) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 5) 2 56753517 5935227
    (by decide) (by decide) down4Chunk275 down4Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk278 : scan (hit4) (downCost.drop 4) 1 47875301 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk279 : scan (hit4) (downCost.drop 3) 2 56753517 5935227 = false := by
  change scan (hit4) (8878216 :: downCost.drop 4) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 4) 2 56753517 5935227
    (by decide) (by decide) down4Chunk277 down4Chunk278

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk280 : scan (hit4) (downCost.drop 3) 1 48336109 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk281 : scan (hit4) (downCost.drop 2) 2 56753517 5935227 = false := by
  change scan (hit4) (8417408 :: downCost.drop 3) 2 56753517 5935227 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 3) 2 56753517 5935227
    (by decide) (by decide) down4Chunk279 down4Chunk280

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk282 : scan (hit4) (downCost.drop 1) 3 62688744 0 = false := by
  change scan (hit4) (5935227 :: downCost.drop 2) 3 62688744 0 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 2) 3 62688744 0
    (by decide) (by decide) down4Chunk248 down4Chunk281

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk283 : scan (hit4) (downCost.drop 18) 2 58392452 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk284 : scan (hit4) (downCost.drop 18) 1 38860499 23828245 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk285 : scan (hit4) (downCost.drop 17) 2 58392452 4296292 = false := by
  change scan (hit4) (19531953 :: downCost.drop 18) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 18) 2 58392452 4296292
    (by decide) (by decide) down4Chunk283 down4Chunk284

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk286 : scan (hit4) (downCost.drop 17) 1 39160018 23528726 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk287 : scan (hit4) (downCost.drop 16) 2 58392452 4296292 = false := by
  change scan (hit4) (19232434 :: downCost.drop 17) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 17) 2 58392452 4296292
    (by decide) (by decide) down4Chunk285 down4Chunk286

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk288 : scan (hit4) (downCost.drop 16) 1 39651471 23037273 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk289 : scan (hit4) (downCost.drop 15) 2 58392452 4296292 = false := by
  change scan (hit4) (18740981 :: downCost.drop 16) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 16) 2 58392452 4296292
    (by decide) (by decide) down4Chunk287 down4Chunk288

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk290 : scan (hit4) (downCost.drop 15) 1 40196807 22491937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk291 : scan (hit4) (downCost.drop 14) 2 58392452 4296292 = false := by
  change scan (hit4) (18195645 :: downCost.drop 15) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 15) 2 58392452 4296292
    (by decide) (by decide) down4Chunk289 down4Chunk290

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk292 : scan (hit4) (downCost.drop 14) 1 40391213 22297531 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk293 : scan (hit4) (downCost.drop 13) 2 58392452 4296292 = false := by
  change scan (hit4) (18001239 :: downCost.drop 14) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 14) 2 58392452 4296292
    (by decide) (by decide) down4Chunk291 down4Chunk292

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk294 : scan (hit4) (downCost.drop 13) 1 41464464 21224280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk295 : scan (hit4) (downCost.drop 12) 2 58392452 4296292 = false := by
  change scan (hit4) (16927988 :: downCost.drop 13) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 13) 2 58392452 4296292
    (by decide) (by decide) down4Chunk293 down4Chunk294

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk296 : scan (hit4) (downCost.drop 12) 1 41700400 20988344 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk297 : scan (hit4) (downCost.drop 11) 2 58392452 4296292 = false := by
  change scan (hit4) (16692052 :: downCost.drop 12) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 12) 2 58392452 4296292
    (by decide) (by decide) down4Chunk295 down4Chunk296

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk298 : scan (hit4) (downCost.drop 11) 1 42194777 20493967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk299 : scan (hit4) (downCost.drop 10) 2 58392452 4296292 = false := by
  change scan (hit4) (16197675 :: downCost.drop 11) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 11) 2 58392452 4296292
    (by decide) (by decide) down4Chunk297 down4Chunk298

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk300 : scan (hit4) (downCost.drop 10) 1 42453530 20235214 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk301 : scan (hit4) (downCost.drop 9) 2 58392452 4296292 = false := by
  change scan (hit4) (15938922 :: downCost.drop 10) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 10) 2 58392452 4296292
    (by decide) (by decide) down4Chunk299 down4Chunk300

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk302 : scan (hit4) (downCost.drop 9) 1 44178031 18510713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk303 : scan (hit4) (downCost.drop 8) 2 58392452 4296292 = false := by
  change scan (hit4) (14214421 :: downCost.drop 9) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 9) 2 58392452 4296292
    (by decide) (by decide) down4Chunk301 down4Chunk302

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk304 : scan (hit4) (downCost.drop 8) 1 46223256 16465488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk305 : scan (hit4) (downCost.drop 7) 2 58392452 4296292 = false := by
  change scan (hit4) (12169196 :: downCost.drop 8) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 8) 2 58392452 4296292
    (by decide) (by decide) down4Chunk303 down4Chunk304

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk306 : scan (hit4) (downCost.drop 7) 1 46982691 15706053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk307 : scan (hit4) (downCost.drop 6) 2 58392452 4296292 = false := by
  change scan (hit4) (11409761 :: downCost.drop 7) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 7) 2 58392452 4296292
    (by decide) (by decide) down4Chunk305 down4Chunk306

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk308 : scan (hit4) (downCost.drop 6) 1 47377777 15310967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk309 : scan (hit4) (downCost.drop 5) 2 58392452 4296292 = false := by
  change scan (hit4) (11014675 :: downCost.drop 6) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 6) 2 58392452 4296292
    (by decide) (by decide) down4Chunk307 down4Chunk308

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk310 : scan (hit4) (downCost.drop 5) 1 48199598 14489146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk311 : scan (hit4) (downCost.drop 4) 2 58392452 4296292 = false := by
  change scan (hit4) (10192854 :: downCost.drop 5) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 5) 2 58392452 4296292
    (by decide) (by decide) down4Chunk309 down4Chunk310

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk312 : scan (hit4) (downCost.drop 4) 1 49514236 13174508 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk313 : scan (hit4) (downCost.drop 3) 2 58392452 4296292 = false := by
  change scan (hit4) (8878216 :: downCost.drop 4) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 4) 2 58392452 4296292
    (by decide) (by decide) down4Chunk311 down4Chunk312

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk314 : scan (hit4) (downCost.drop 3) 1 49975044 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk315 : scan (hit4) (downCost.drop 2) 2 58392452 4296292 = false := by
  change scan (hit4) (8417408 :: downCost.drop 3) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 3) 2 58392452 4296292
    (by decide) (by decide) down4Chunk313 down4Chunk314

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk316 : scan (hit4) (downCost.drop 2) 1 52457225 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk317 : scan (hit4) (downCost.drop 1) 2 58392452 4296292 = false := by
  change scan (hit4) (5935227 :: downCost.drop 2) 2 58392452 4296292 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 2) 2 58392452 4296292
    (by decide) (by decide) down4Chunk315 down4Chunk316

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 62688744 0 = false := by
  change scan (hit4) (4296292 :: downCost.drop 1) 3 62688744 0 = false
  exact scan_reassemble (hit4) 4296292 (downCost.drop 1) 3 62688744 0
    (by decide) (by decide) down4Chunk282 down4Chunk317

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 241599926 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 241599926 80739393 3 4 18648927 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([4296292,5935227,8417408] : List ℕ).toFinset downCost.toFinset 3 8417408 18648927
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := SparseExchangePoints.answer
