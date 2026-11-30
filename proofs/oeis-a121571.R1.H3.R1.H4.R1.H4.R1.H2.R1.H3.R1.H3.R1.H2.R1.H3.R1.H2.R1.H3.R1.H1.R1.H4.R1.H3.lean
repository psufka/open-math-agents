import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 247939684+81807997 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 30936202 then (if q < 25221974 then (if q < 23112276 then (if q < 22140207 then (if q < 21666969 then (if q < 21421337 then (if q < 21343158 then (if q < 21264509 then (if q < 21237032 then (q == 21236389) else (if q < 21255897 then (q == 21237032) else (q == 21255897))) else (if q < 21281284 then (if q < 21273747 then (q == 21264509) else (q == 21273747)) else (if q < 21308559 then (q == 21281284) else (q == 21308559)))) else (if q < 21348032 then (if q < 21345823 then (q == 21343158) else (if q < 21346466 then (q == 21345823) else (q == 21346466))) else (if q < 21377276 then (if q < 21376633 then (q == 21348032) else (q == 21376633)) else (if q < 21392672 then (q == 21377276) else (q == 21392672))))) else (if q < 21574802 then (if q < 21464436 then (if q < 21453052 then (q == 21421337) else (if q < 21457466 then (q == 21453052) else (q == 21457466))) else (if q < 21520750 then (if q < 21488276 then (q == 21464436) else (q == 21488276)) else (if q < 21546137 then (q == 21520750) else (q == 21546137)))) else (if q < 21639733 then (if q < 21617901 then (if q < 21604273 then (q == 21574802) else (q == 21604273)) else (if q < 21639090 then (q == 21617901) else (q == 21639090))) else (if q < 21653393 then (if q < 21649798 then (q == 21639733) else (q == 21649798)) else (if q < 21664359 then (q == 21653393) else (q == 21664359)))))) else (if q < 21913968 then (if q < 21762827 then (if q < 21717980 then (if q < 21674881 then (q == 21666969) else (if q < 21713707 then (q == 21674881) else (q == 21713707))) else (if q < 21750733 then (if q < 21744517 then (q == 21717980) else (q == 21744517)) else (if q < 21760503 then (q == 21750733) else (q == 21760503)))) else (if q < 21783583 then (if q < 21776002 then (q == 21762827) else (if q < 21778612 then (q == 21776002) else (q == 21778612))) else (if q < 21803263 then (if q < 21793637 then (q == 21783583) else (q == 21793637)) else (if q < 21888581 then (q == 21803263) else (q == 21888581))))) else (if q < 22039824 then (if q < 22000441 then (if q < 21983924 then (q == 21913968) else (if q < 21986534 then (q == 21983924) else (q == 21986534))) else (if q < 22014703 then (if q < 22006974 then (q == 22000441) else (q == 22006974)) else (if q < 22022746 then (q == 22014703) else (q == 22022746)))) else (if q < 22109143 then (if q < 22093358 then (if q < 22056094 then (q == 22039824) else (q == 22056094)) else (if q < 22095968 then (q == 22093358) else (q == 22095968))) else (if q < 22124168 then (if q < 22124137 then (q == 22109143) else (q == 22124137)) else (if q < 22126778 then (q == 22124168) else (q == 22126778))))))) else (if q < 22642866 then (if q < 22365384 then (if q < 22248777 then (if q < 22176211 then (if q < 22150824 then (q == 22140207) else (if q < 22154947 then (q == 22150824) else (q == 22154947))) else (if q < 22232628 then (if q < 22211971 then (q == 22176211) else (q == 22211971)) else (if q < 22240165 then (q == 22232628) else (q == 22240165)))) else (if q < 22342062 then (if q < 22268285 then (q == 22248777) else (if q < 22293672 then (q == 22268285) else (q == 22293672))) else (if q < 22351808 then (if q < 22349599 then (q == 22342062) else (q == 22349599)) else (if q < 22358211 then (q == 22351808) else (q == 22358211))))) else (if q < 22414504 then (if q < 22380409 then (if q < 22365436 then (q == 22365384) else (if q < 22372872 then (q == 22365436) else (q == 22372872))) else (if q < 22389021 then (if q < 22386625 then (q == 22380409) else (q == 22386625)) else (if q < 22389235 then (q == 22389021) else (q == 22389235)))) else (if q < 22465515 then (if q < 22442673 then (if q < 22417404 then (q == 22414504) else (q == 22417404)) else (if q < 22461242 then (q == 22442673) else (q == 22461242))) else (if q < 22575736 then (if q < 22492052 then (q == 22465515) else (q == 22492052)) else (if q < 22635329 then (q == 22575736) else (q == 22635329)))))) else (if q < 22871672 then (if q < 22762238 then (if q < 22684949 then (if q < 22651478 then (q == 22642866) else (if q < 22676747 then (q == 22651478) else (q == 22676747))) else (if q < 22747976 then (if q < 22729201 then (q == 22684949) else (q == 22729201)) else (if q < 22754509 then (q == 22747976) else (q == 22754509)))) else (if q < 22789326 then (if q < 22772891 then (if q < 22770281 then (q == 22762238) else (q == 22770281)) else (if q < 22786716 then (q == 22772891) else (q == 22786716))) else (if q < 22825193 then (if q < 22794383 then (q == 22789326) else (q == 22794383)) else (if q < 22869254 then (q == 22825193) else (q == 22869254))))) else (if q < 22982283 then (if q < 22900969 then (if q < 22872849 then (q == 22871672) else (if q < 22898359 then (q == 22872849) else (q == 22898359))) else (if q < 22923746 then (if q < 22902482 then (q == 22900969) else (q == 22902482)) else (if q < 22926356 then (q == 22923746) else (q == 22926356)))) else (if q < 23026522 then (if q < 23013093 then (if q < 22996312 then (q == 22982283) else (q == 22996312)) else (if q < 23022719 then (q == 23013093) else (q == 23022719))) else (if q < 23101310 then (if q < 23087650 then (q == 23026522) else (q == 23087650)) else (if q < 23105746 then (q == 23101310) else (q == 23105746)))))))) else (if q < 24215768 then (if q < 23616789 then (if q < 23399013 then (if q < 23231500 then (if q < 23136556 then (if q < 23112919 then (q == 23112276) else (if q < 23122798 then (q == 23112919) else (q == 23122798))) else (if q < 23179987 then (if q < 23164939 then (q == 23136556) else (q == 23164939)) else (if q < 23210744 then (q == 23179987) else (q == 23210744)))) else (if q < 23275550 then (if q < 23241554 then (q == 23231500) else (if q < 23252553 then (q == 23241554) else (q == 23252553))) else (if q < 23361987 then (if q < 23359663 then (q == 23275550) else (q == 23359663)) else (if q < 23392797 then (q == 23361987) else (q == 23392797))))) else (if q < 23536861 then (if q < 23449783 then (if q < 23431841 then (q == 23399013) else (if q < 23436952 then (q == 23431841) else (q == 23436952))) else (if q < 23504011 then (if q < 23487741 then (q == 23449783) else (q == 23487741)) else (if q < 23513128 then (q == 23504011) else (q == 23513128)))) else (if q < 23572085 then (if q < 23559217 then (if q < 23541275 then (q == 23536861) else (q == 23541275)) else (if q < 23565030 then (q == 23559217) else (q == 23565030))) else (if q < 23590027 then (if q < 23588124 then (q == 23572085) else (q == 23588124)) else (if q < 23590417 then (q == 23590027) else (q == 23590417)))))) else (if q < 23859811 then (if q < 23770254 then (if q < 23688082 then (if q < 23620384 then (q == 23616789) else (if q < 23655254 then (q == 23620384) else (q == 23655254))) else (if q < 23741589 then (if q < 23729818 then (q == 23688082) else (q == 23729818)) else (if q < 23760628 then (q == 23741589) else (q == 23760628)))) else (if q < 23799104 then (if q < 23776024 then (q == 23770254) else (if q < 23797516 then (q == 23776024) else (q == 23797516))) else (if q < 23834542 then (if q < 23828326 then (q == 23799104) else (q == 23828326)) else (if q < 23852484 then (q == 23834542) else (q == 23852484))))) else (if q < 23994671 then (if q < 23882627 then (if q < 23862421 then (q == 23859811) else (if q < 23870333 then (q == 23862421) else (q == 23870333))) else (if q < 23929489 then (if q < 23885237 then (q == 23882627) else (q == 23885237)) else (if q < 23992061 then (q == 23929489) else (q == 23992061)))) else (if q < 24090783 then (if q < 24023085 then (if q < 24022871 then (q == 23994671) else (q == 24022871)) else (if q < 24025481 then (q == 24023085) else (q == 24025481))) else (if q < 24107198 then (if q < 24106555 then (q == 24090783) else (q == 24106555)) else (if q < 24124664 then (q == 24107198) else (q == 24124664))))))) else (if q < 24840714 then (if q < 24523559 then (if q < 24287938 then (if q < 24235276 then (if q < 24218198 then (q == 24215768) else (if q < 24234633 then (q == 24218198) else (q == 24234633))) else (if q < 24260663 then (if q < 24260020 then (q == 24235276) else (q == 24260020)) else (if q < 24285328 then (q == 24260663) else (q == 24285328)))) else (if q < 24371663 then (if q < 24325202 then (q == 24287938) else (if q < 24356012 then (q == 24325202) else (q == 24356012))) else (if q < 24444229 then (if q < 24435617 then (q == 24371663) else (q == 24435617)) else (if q < 24474439 then (q == 24444229) else (q == 24474439))))) else (if q < 24632772 then (if q < 24575861 then (if q < 24545051 then (q == 24523559) else (if q < 24553663 then (q == 24545051) else (q == 24553663))) else (if q < 24618469 then (if q < 24584473 then (q == 24575861) else (q == 24584473)) else (if q < 24627904 then (q == 24618469) else (q == 24627904)))) else (if q < 24742206 then (if q < 24677024 then (if q < 24643738 then (q == 24632772) else (q == 24643738)) else (if q < 24700470 then (q == 24677024) else (q == 24700470))) else (if q < 24809904 then (if q < 24773016 then (q == 24742206) else (q == 24773016)) else (if q < 24838318 then (q == 24809904) else (q == 24838318)))))) else (if q < 25007555 then (if q < 24884869 then (if q < 24854601 then (if q < 24846930 then (q == 24840714) else (if q < 24854090 then (q == 24846930) else (q == 24854090))) else (if q < 24872199 then (if q < 24856700 then (q == 24854601) else (q == 24856700)) else (if q < 24874202 then (q == 24872199) else (q == 24874202)))) else (if q < 24982168 then (if q < 24963303 then (if q < 24897700 then (q == 24884869) else (q == 24897700)) else (if q < 24964035 then (q == 24963303) else (q == 24964035))) else (if q < 24994845 then (if q < 24984778 then (q == 24982168) else (q == 24984778)) else (if q < 25007134 then (q == 24994845) else (q == 25007134))))) else (if q < 25102794 then (if q < 25037944 then (if q < 25010165 then (q == 25007555) else (if q < 25035473 then (q == 25010165) else (q == 25035473))) else (if q < 25068301 then (if q < 25038334 then (q == 25037944) else (q == 25038334)) else (if q < 25072737 then (q == 25068301) else (q == 25072737)))) else (if q < 25118943 then (if q < 25103547 then (if q < 25103171 then (q == 25102794) else (q == 25103171)) else (if q < 25110331 then (q == 25103547) else (q == 25110331))) else (if q < 25208545 then (if q < 25177735 then (q == 25118943) else (q == 25177735)) else (if q < 25219544 then (q == 25208545) else (q == 25219544))))))))) else (if q < 27502938 then (if q < 26319949 then (if q < 25785479 then (if q < 25448005 then (if q < 25325670 then (if q < 25257302 then (if q < 25247021 then (q == 25221974) else (if q < 25256259 then (q == 25247021) else (q == 25256259))) else (if q < 25272408 then (if q < 25263796 then (q == 25257302) else (q == 25263796)) else (if q < 25300401 then (q == 25272408) else (q == 25300401)))) else (if q < 25359788 then (if q < 25328978 then (q == 25325670) else (if q < 25330544 then (q == 25328978) else (q == 25330544))) else (if q < 25375439 then (if q < 25366004 then (q == 25359788) else (q == 25366004)) else (if q < 25439978 then (q == 25375439) else (q == 25439978))))) else (if q < 25622245 then (if q < 25555115 then (if q < 25470788 then (q == 25448005) else (if q < 25471002 then (q == 25470788) else (q == 25471002))) else (if q < 25588249 then (if q < 25557439 then (q == 25555115) else (q == 25557439)) else (if q < 25621737 then (q == 25588249) else (q == 25621737)))) else (if q < 25733245 then (if q < 25645235 then (if q < 25632404 then (q == 25622245) else (q == 25632404)) else (if q < 25708580 then (q == 25645235) else (q == 25708580))) else (if q < 25754669 then (if q < 25743015 then (q == 25733245) else (q == 25743015)) else (if q < 25766095 then (q == 25754669) else (q == 25766095)))))) else (if q < 26078079 then (if q < 25969046 then (if q < 25866478 then (if q < 25785869 then (q == 25785479) else (if q < 25850706 then (q == 25785869) else (q == 25850706))) else (if q < 25896480 then (if q < 25886590 then (q == 25866478) else (q == 25886590)) else (if q < 25966436 then (q == 25896480) else (q == 25966436)))) else (if q < 25996559 then (if q < 25971476 then (q == 25969046) else (if q < 25994556 then (q == 25971476) else (q == 25994556))) else (if q < 26047936 then (if q < 26019943 then (q == 25996559) else (q == 26019943)) else (if q < 26075870 then (q == 26047936) else (q == 26075870))))) else (if q < 26124941 then (if q < 26091655 then (if q < 26078480 then (q == 26078079) else (if q < 26080689 then (q == 26078480) else (q == 26080689))) else (if q < 26109290 then (if q < 26106680 then (q == 26091655) else (q == 26106680)) else (if q < 26122719 then (q == 26109290) else (q == 26122719)))) else (if q < 26220933 then (if q < 26190123 then (if q < 26187513 then (q == 26124941) else (q == 26187513)) else (if q < 26218323 then (q == 26190123) else (q == 26218323))) else (if q < 26302007 then (if q < 26276184 then (q == 26220933) else (q == 26276184)) else (if q < 26302518 then (q == 26302007) else (q == 26302518))))))) else (if q < 26826015 then (if q < 26558248 then (if q < 26455472 then (if q < 26411220 then (if q < 26369137 then (q == 26319949) else (if q < 26371747 then (q == 26369137) else (q == 26371747))) else (if q < 26442762 then (if q < 26411952 then (q == 26411220) else (q == 26411952)) else (if q < 26448027 then (q == 26442762) else (q == 26448027)))) else (if q < 26483390 then (if q < 26473414 then (q == 26455472) else (if q < 26480780 then (q == 26473414) else (q == 26480780))) else (if q < 26520654 then (if q < 26490550 then (q == 26483390) else (q == 26490550)) else (if q < 26551464 then (q == 26520654) else (q == 26551464))))) else (if q < 26730488 then (if q < 26667461 then (if q < 26634125 then (q == 26558248) else (if q < 26644015 then (q == 26634125) else (q == 26644015))) else (if q < 26711713 then (if q < 26705219 then (q == 26667461) else (q == 26705219)) else (if q < 26716581 then (q == 26711713) else (q == 26716581)))) else (if q < 26755403 then (if q < 26744750 then (if q < 26744094 then (q == 26730488) else (q == 26744094)) else (if q < 26752793 then (q == 26744750) else (q == 26752793))) else (if q < 26807705 then (if q < 26776895 then (q == 26755403) else (q == 26776895)) else (if q < 26813921 then (q == 26807705) else (q == 26813921)))))) else (if q < 27119282 then (if q < 26978824 then (if q < 26856825 then (if q < 26839190 then (q == 26826015) else (if q < 26854184 then (q == 26839190) else (q == 26854184))) else (if q < 26906258 then (if q < 26884994 then (q == 26856825) else (q == 26884994)) else (if q < 26908868 then (q == 26906258) else (q == 26908868)))) else (if q < 27070162 then (if q < 27050053 then (if q < 27008947 then (q == 26978824) else (q == 27008947)) else (if q < 27069654 then (q == 27050053) else (q == 27069654))) else (if q < 27088258 then (if q < 27085934 then (q == 27070162) else (q == 27085934)) else (if q < 27119068 then (q == 27088258) else (q == 27119068))))) else (if q < 27305783 then (if q < 27190297 then (if q < 27147451 then (q == 27119282) else (if q < 27159487 then (q == 27147451) else (q == 27159487))) else (if q < 27220897 then (if q < 27214012 then (q == 27190297) else (q == 27214012)) else (if q < 27239399 then (q == 27220897) else (q == 27239399)))) else (if q < 27414996 then (if q < 27381525 then (if q < 27314395 then (q == 27305783) else (q == 27314395)) else (if q < 27414353 then (q == 27381525) else (q == 27414353))) else (if q < 27459248 then (if q < 27452754 then (q == 27414996) else (q == 27452754)) else (if q < 27467860 then (q == 27459248) else (q == 27467860)))))))) else (if q < 29092756 then (if q < 28243175 then (if q < 27852845 then (if q < 27724101 then (if q < 27554597 then (if q < 27523787 then (q == 27502938) else (if q < 27524430 then (q == 27523787) else (q == 27524430))) else (if q < 27570636 then (if q < 27555240 then (q == 27554597) else (q == 27555240)) else (if q < 27656403 then (q == 27570636) else (q == 27656403)))) else (if q < 27767866 then (if q < 27724767 then (q == 27724101) else (if q < 27756482 then (q == 27724767) else (q == 27756482))) else (if q < 27817697 then (if q < 27817054 then (q == 27767866) else (q == 27817054)) else (if q < 27833469 then (q == 27817697) else (q == 27833469))))) else (if q < 27986934 then (if q < 27921331 then (if q < 27853581 then (q == 27852845) else (if q < 27878232 then (q == 27853581) else (q == 27878232))) else (if q < 27961547 then (if q < 27938467 then (q == 27921331) else (q == 27938467)) else (if q < 27970399 then (q == 27961547) else (q == 27970399)))) else (if q < 28161888 then (if q < 28089710 then (if q < 28082042 then (q == 27986934) else (q == 28082042)) else (if q < 28091932 then (q == 28089710) else (q == 28091932))) else (if q < 28192011 then (if q < 28164498 then (q == 28161888) else (q == 28164498)) else (if q < 28200710 then (q == 28192011) else (q == 28200710)))))) else (if q < 28601116 then (if q < 28354175 then (if q < 28302132 then (if q < 28271322 then (q == 28243175) else (if q < 28273932 then (q == 28271322) else (q == 28273932))) else (if q < 28318171 then (if q < 28304742 then (q == 28302132) else (q == 28304742)) else (if q < 28343254 then (q == 28318171) else (q == 28343254)))) else (if q < 28536175 then (if q < 28471636 then (if q < 28426741 then (q == 28354175) else (q == 28426741)) else (if q < 28515401 then (q == 28471636) else (q == 28515401))) else (if q < 28566985 then (if q < 28564589 then (q == 28536175) else (q == 28564589)) else (if q < 28567199 then (q == 28566985) else (q == 28567199))))) else (if q < 28945815 then (if q < 28717934 then (if q < 28668814 then (q == 28601116) else (if q < 28668866 then (q == 28668814) else (q == 28668866))) else (if q < 28836602 then (if q < 28829442 then (q == 28717934) else (q == 28829442)) else (if q < 28839212 then (q == 28836602) else (q == 28839212)))) else (if q < 28990067 then (if q < 28950855 then (if q < 28948245 then (q == 28945815) else (q == 28948245)) else (if q < 28975938 then (q == 28950855) else (q == 28975938))) else (if q < 29055249 then (if q < 28992677 then (q == 28990067) else (q == 28992677)) else (if q < 29086059 then (q == 29055249) else (q == 29086059))))))) else (if q < 29791171 then (if q < 29416349 then (if q < 29281386 then (if q < 29172684 then (if q < 29101710 then (q == 29092756) else (if q < 29104320 then (q == 29101710) else (q == 29104320))) else (if q < 29176279 then (if q < 29174276 then (q == 29172684) else (q == 29174276)) else (if q < 29204399 then (q == 29176279) else (q == 29204399)))) else (if q < 29314520 then (if q < 29283710 then (q == 29281386) else (if q < 29285713 then (q == 29283710) else (q == 29285713))) else (if q < 29326149 then (if q < 29316523 then (q == 29314520) else (q == 29316523)) else (if q < 29348516 then (q == 29326149) else (q == 29348516))))) else (if q < 29614916 then (if q < 29576977 then (if q < 29434851 then (q == 29416349) else (if q < 29537627 then (q == 29434851) else (q == 29537627))) else (if q < 29586747 then (if q < 29578980 then (q == 29576977) else (q == 29578980)) else (if q < 29604249 then (q == 29586747) else (q == 29604249)))) else (if q < 29737181 then (if q < 29691092 then (if q < 29627747 then (q == 29614916) else (q == 29627747)) else (if q < 29723473 then (q == 29691092) else (q == 29723473))) else (if q < 29767991 then (if q < 29740212 then (q == 29737181) else (q == 29740212)) else (if q < 29768381 then (q == 29767991) else (q == 29768381)))))) else (if q < 30285162 then (if q < 30030448 then (if q < 29920219 then (if q < 29840291 then (q == 29791171) else (if q < 29848990 then (q == 29840291) else (q == 29848990))) else (if q < 29937390 then (if q < 29923814 then (q == 29920219) else (q == 29923814)) else (if q < 30002455 then (q == 29937390) else (q == 30002455)))) else (if q < 30073684 then (if q < 30049033 then (if q < 30033248 then (q == 30030448) else (q == 30033248)) else (if q < 30064058 then (q == 30049033) else (q == 30064058))) else (if q < 30188667 then (if q < 30165851 then (q == 30073684) else (q == 30165851)) else (if q < 30284519 then (q == 30188667) else (q == 30284519))))) else (if q < 30503166 then (if q < 30328911 then (if q < 30298101 then (q == 30285162) else (if q < 30326515 then (q == 30298101) else (q == 30326515))) else (if q < 30437984 then (if q < 30393732 then (q == 30328911) else (q == 30393732)) else (if q < 30438627 then (q == 30437984) else (q == 30438627)))) else (if q < 30616637 then (if q < 30538706 then (if q < 30533976 then (q == 30503166) else (q == 30533976)) else (if q < 30591368 then (q == 30538706) else (q == 30591368))) else (if q < 30726606 then (if q < 30684925 then (q == 30616637) else (q == 30684925)) else (if q < 30796433 then (q == 30726606) else (q == 30796433)))))))))) else (if q < 38010633 then (if q < 34393140 then (if q < 32558359 then (if q < 31663218 then (if q < 31185519 then (if q < 31052166 then (if q < 31032054 then (if q < 30947168 then (q == 30936202) else (if q < 30949778 then (q == 30947168) else (q == 30949778))) else (if q < 31034664 then (if q < 31032565 then (q == 31032054) else (q == 31032565)) else (if q < 31045636 then (q == 31034664) else (q == 31045636)))) else (if q < 31141267 then (if q < 31059747 then (q == 31052166) else (if q < 31076446 then (q == 31059747) else (q == 31076446))) else (if q < 31171390 then (if q < 31141999 then (q == 31141267) else (q == 31141999)) else (if q < 31172809 then (q == 31171390) else (q == 31172809))))) else (if q < 31371731 then (if q < 31281511 then (if q < 31188129 then (q == 31185519) else (if q < 31250701 then (q == 31188129) else (q == 31250701))) else (if q < 31296907 then (if q < 31288208 then (q == 31281511) else (q == 31288208)) else (if q < 31338903 then (q == 31296907) else (q == 31338903)))) else (if q < 31511975 then (if q < 31450372 then (if q < 31435266 then (q == 31371731) else (q == 31435266)) else (if q < 31481165 then (q == 31450372) else (q == 31481165))) else (if q < 31543968 then (if q < 31522974 then (q == 31511975) else (q == 31522974)) else (if q < 31632408 then (q == 31543968) else (q == 31632408)))))) else (if q < 32132842 then (if q < 31925675 then (if q < 31774432 then (if q < 31697313 then (q == 31663218) else (if q < 31738994 then (q == 31697313) else (q == 31738994))) else (if q < 31807282 then (if q < 31799701 then (q == 31774432) else (q == 31799701)) else (if q < 31815981 then (q == 31807282) else (q == 31815981)))) else (if q < 32046445 then (if q < 31969446 then (q == 31925675) else (if q < 32044442 then (q == 31969446) else (q == 32044442))) else (if q < 32069525 then (if q < 32064554 then (q == 32046445) else (q == 32064554)) else (if q < 32072135 then (q == 32069525) else (q == 32072135))))) else (if q < 32295902 then (if q < 32197907 then (if q < 32155658 then (q == 32132842) else (if q < 32174523 then (q == 32155658) else (q == 32174523))) else (if q < 32265092 then (if q < 32199910 then (q == 32197907) else (q == 32199910)) else (if q < 32272476 then (q == 32265092) else (q == 32272476)))) else (if q < 32412720 then (if q < 32384119 then (if q < 32381910 then (q == 32295902) else (q == 32381910)) else (if q < 32395085 then (q == 32384119) else (q == 32395085))) else (if q < 32497913 then (if q < 32493553 then (q == 32412720) else (q == 32493553)) else (if q < 32524363 then (q == 32497913) else (q == 32524363))))))) else (if q < 33398861 then (if q < 33020011 then (if q < 32812089 then (if q < 32675177 then (if q < 32583628 then (q == 32558359) else (if q < 32651378 then (q == 32583628) else (q == 32651378))) else (if q < 32786820 then (if q < 32700446 then (q == 32675177) else (q == 32700446)) else (if q < 32793980 then (q == 32786820) else (q == 32793980)))) else (if q < 32922058 then (if q < 32819670 then (q == 32812089) else (if q < 32903193 then (q == 32819670) else (q == 32903193))) else (if q < 32970891 then (if q < 32947445 then (q == 32922058) else (q == 32947445)) else (if q < 33012627 then (q == 32970891) else (q == 33012627))))) else (if q < 33145230 then (if q < 33080325 then (if q < 33043437 then (q == 33020011) else (if q < 33058833 then (q == 33043437) else (q == 33058833))) else (if q < 33129445 then (if q < 33111135 then (q == 33080325) else (q == 33111135)) else (if q < 33142620 then (q == 33129445) else (q == 33142620)))) else (if q < 33255199 then (if q < 33186911 then (if q < 33160255 then (q == 33145230) else (q == 33160255)) else (if q < 33212298 then (q == 33186911) else (q == 33212298))) else (if q < 33305894 then (if q < 33263898 then (q == 33255199) else (q == 33263898)) else (if q < 33373592 then (q == 33305894) else (q == 33373592)))))) else (if q < 34015760 then (if q < 33822803 then (if q < 33517442 then (if q < 33417363 then (q == 33398861) else (if q < 33422712 then (q == 33417363) else (q == 33422712))) else (if q < 33718426 then (if q < 33705985 then (q == 33517442) else (q == 33705985)) else (if q < 33806368 then (q == 33718426) else (q == 33806368)))) else (if q < 33906326 then (if q < 33858670 then (if q < 33827860 then (q == 33822803) else (q == 33827860)) else (if q < 33902731 then (q == 33858670) else (q == 33902731))) else (if q < 33959833 then (if q < 33934446 then (q == 33906326) else (q == 33934446)) else (if q < 34011433 then (q == 33959833) else (q == 34011433))))) else (if q < 34239467 then (if q < 34056196 then (if q < 34031545 then (q == 34015760) else (if q < 34046570 then (q == 34031545) else (q == 34046570))) else (if q < 34148363 then (if q < 34121127 then (q == 34056196) else (q == 34121127)) else (if q < 34164898 then (q == 34148363) else (q == 34164898)))) else (if q < 34309027 then (if q < 34264977 then (if q < 34241897 then (q == 34239467) else (q == 34241897)) else (if q < 34267587 then (q == 34264977) else (q == 34267587))) else (if q < 34351110 then (if q < 34348901 then (q == 34309027) else (q == 34348901)) else (if q < 34379711 then (q == 34351110) else (q == 34379711)))))))) else (if q < 36211212 then (if q < 35296107 then (if q < 34895898 then (if q < 34577362 then (if q < 34467928 then (if q < 34395362 then (q == 34393140) else (if q < 34460544 then (q == 34395362) else (q == 34460544))) else (if q < 34521218 then (if q < 34491354 then (q == 34467928) else (q == 34491354)) else (if q < 34546605 then (q == 34521218) else (q == 34546605)))) else (if q < 34667437 then (if q < 34608172 then (q == 34577362) else (if q < 34642168 then (q == 34608172) else (q == 34642168))) else (if q < 34779080 then (if q < 34753811 then (q == 34667437) else (q == 34753811)) else (if q < 34870629 then (q == 34779080) else (q == 34870629))))) else (if q < 35127246 then (if q < 35025824 then (if q < 34918714 then (q == 34895898) else (if q < 34987002 then (q == 34918714) else (q == 34987002))) else (if q < 35058958 then (if q < 35028148 then (q == 35025824) else (q == 35028148)) else (if q < 35096436 then (q == 35058958) else (q == 35096436)))) else (if q < 35249245 then (if q < 35153902 then (if q < 35142642 then (q == 35127246) else (q == 35142642)) else (if q < 35179289 then (q == 35153902) else (q == 35179289))) else (if q < 35254285 then (if q < 35251855 then (q == 35249245) else (q == 35251855)) else (if q < 35270720 then (q == 35254285) else (q == 35270720)))))) else (if q < 35756944 then (if q < 35392099 then (if q < 35358679 then (if q < 35321415 then (q == 35296107) else (if q < 35354243 then (q == 35321415) else (q == 35354243))) else (if q < 35389489 then (if q < 35361289 then (q == 35358679) else (q == 35361289)) else (if q < 35389703 then (q == 35389489) else (q == 35389703)))) else (if q < 35494487 then (if q < 35407750 then (q == 35392099) else (if q < 35463677 then (q == 35407750) else (q == 35463677))) else (if q < 35654556 then (if q < 35651946 then (q == 35494487) else (q == 35651946)) else (if q < 35679825 then (q == 35654556) else (q == 35679825))))) else (if q < 35994522 then (if q < 35841057 then (if q < 35773359 then (q == 35756944) else (if q < 35789794 then (q == 35773359) else (q == 35789794))) else (if q < 35901437 then (if q < 35890177 then (q == 35841057) else (q == 35890177)) else (if q < 35926824 then (q == 35901437) else (q == 35926824)))) else (if q < 36101778 then (if q < 36018255 then (if q < 35999390 then (q == 35994522) else (q == 35999390)) else (if q < 36043642 then (q == 36018255) else (q == 36043642))) else (if q < 36115354 then (if q < 36108824 then (q == 36101778) else (q == 36108824)) else (if q < 36139634 then (q == 36115354) else (q == 36139634))))))) else (if q < 37125132 then (if q < 36776492 then (if q < 36506875 then (if q < 36402091 then (if q < 36242022 then (q == 36211212) else (if q < 36366631 then (q == 36242022) else (q == 36366631))) else (if q < 36476065 then (if q < 36434919 then (q == 36402091) else (q == 36434919)) else (if q < 36504479 then (q == 36476065) else (q == 36504479)))) else (if q < 36588592 then (if q < 36544353 then (q == 36506875) else (if q < 36575163 then (q == 36544353) else (q == 36575163))) else (if q < 36742057 then (if q < 36697162 then (q == 36588592) else (q == 36697162)) else (if q < 36769332 then (q == 36742057) else (q == 36769332))))) else (if q < 36929957 then (if q < 36837406 then (if q < 36802182 then (q == 36776492) else (if q < 36806596 then (q == 36802182) else (q == 36806596))) else (if q < 36862889 then (if q < 36837620 then (q == 36837406) else (q == 36837620)) else (if q < 36885705 then (q == 36862889) else (q == 36885705)))) else (if q < 37099863 then (if q < 37002523 then (if q < 36995139 then (q == 36929957) else (q == 36995139)) else (if q < 37025949 then (q == 37002523) else (q == 37025949))) else (if q < 37111957 then (if q < 37109633 then (q == 37099863) else (q == 37109633)) else (if q < 37114166 then (q == 37111957) else (q == 37114166)))))) else (if q < 37516867 then (if q < 37263098 then (if q < 37221276 then (if q < 37127742 then (q == 37125132) else (if q < 37142767 then (q == 37127742) else (q == 37142767))) else (if q < 37237711 then (if q < 37223600 then (q == 37221276) else (q == 37223600)) else (if q < 37254410 then (q == 37237711) else (q == 37254410)))) else (if q < 37405224 then (if q < 37338094 then (if q < 37288406 then (q == 37263098) else (q == 37288406)) else (if q < 37374741 then (q == 37338094) else (q == 37374741))) else (if q < 37447307 then (if q < 37444697 then (q == 37405224) else (q == 37444697)) else (if q < 37491559 then (q == 37447307) else (q == 37491559))))) else (if q < 37810372 then (if q < 37584941 then (if q < 37554131 then (q == 37516867) else (if q < 37556741 then (q == 37554131) else (q == 37556741))) else (if q < 37700938 then (if q < 37587551 then (q == 37584941) else (q == 37587551)) else (if q < 37788880 then (q == 37700938) else (q == 37788880)))) else (if q < 37857168 then (if q < 37847398 then (if q < 37841182 then (q == 37810372) else (q == 37841182)) else (if q < 37850008 then (q == 37847398) else (q == 37850008))) else (if q < 37942345 then (if q < 37875277 then (q == 37857168) else (q == 37875277)) else (if q < 37985246 then (q == 37942345) else (q == 37985246))))))))) else (if q < 44453450 then (if q < 40470938 then (if q < 39197975 then (if q < 38559874 then (if q < 38272876 then (if q < 38122021 then (if q < 38103639 then (q == 38010633) else (if q < 38119411 then (q == 38103639) else (q == 38119411))) else (if q < 38247489 then (if q < 38224409 then (q == 38122021) else (q == 38224409)) else (if q < 38250099 then (q == 38247489) else (q == 38250099)))) else (if q < 38377874 then (if q < 38275486 then (q == 38272876) else (if q < 38333622 then (q == 38275486) else (q == 38333622))) else (if q < 38450440 then (if q < 38443056 then (q == 38377874) else (q == 38443056)) else (if q < 38473866 then (q == 38450440) else (q == 38473866))))) else (if q < 38971944 then (if q < 38853141 then (if q < 38590684 then (q == 38559874) else (if q < 38736323 then (q == 38590684) else (q == 38736323))) else (if q < 38887058 then (if q < 38869556 then (q == 38853141) else (q == 38869556)) else (if q < 38969514 then (q == 38887058) else (q == 38969514)))) else (if q < 39081157 then (if q < 39023021 then (if q < 38997634 then (q == 38971944) else (q == 38997634)) else (if q < 39078948 then (q == 39023021) else (q == 39078948))) else (if q < 39125409 then (if q < 39109758 then (q == 39081157) else (q == 39109758)) else (if q < 39190591 then (q == 39125409) else (q == 39190591)))))) else (if q < 39872689 then (if q < 39390262 then (if q < 39305085 then (if q < 39221401 then (q == 39197975) else (if q < 39236797 then (q == 39221401) else (q == 39236797))) else (if q < 39338219 then (if q < 39307409 then (q == 39305085) else (q == 39307409)) else (if q < 39372215 then (q == 39338219) else (q == 39372215)))) else (if q < 39567328 then (if q < 39458550 then (q == 39390262) else (if q < 39483858 then (q == 39458550) else (q == 39483858))) else (if q < 39720793 then (if q < 39600676 then (q == 39567328) else (q == 39600676)) else (if q < 39755871 then (q == 39720793) else (q == 39755871))))) else (if q < 40122146 then (if q < 39984332 then (if q < 39909336 then (q == 39872689) else (if q < 39981902 then (q == 39909336) else (q == 39981902))) else (if q < 40026154 then (if q < 40009415 then (q == 39984332) else (q == 40009415)) else (if q < 40091336 then (q == 40026154) else (q == 40091336)))) else (if q < 40334975 then (if q < 40314863 then (if q < 40137797 then (q == 40122146) else (q == 40137797)) else (if q < 40317473 then (q == 40314863) else (q == 40317473))) else (if q < 40417431 then (if q < 40384603 then (q == 40334975) else (q == 40384603)) else (if q < 40468328 then (q == 40417431) else (q == 40468328))))))) else (if q < 42068141 then (if q < 41427209 then (if q < 41082510 then (if q < 40571104 then (if q < 40526865 then (q == 40470938) else (if q < 40557675 then (q == 40526865) else (q == 40557675))) else (if q < 40820132 then (if q < 40724569 then (q == 40571104) else (q == 40724569)) else (if q < 40970867 then (q == 40820132) else (q == 40970867)))) else (if q < 41274400 then (if q < 41164966 then (q == 41082510) else (if q < 41203788 then (q == 41164966) else (q == 41203788))) else (if q < 41320606 then (if q < 41305210 then (q == 41274400) else (q == 41305210)) else (if q < 41357253 then (q == 41320606) else (q == 41357253))))) else (if q < 41567667 then (if q < 41474071 then (if q < 41429819 then (q == 41427209) else (if q < 41457332 then (q == 41429819) else (q == 41457332))) else (if q < 41539253 then (if q < 41536643 then (q == 41474071) else (q == 41536643)) else (if q < 41567453 then (q == 41539253) else (q == 41567453)))) else (if q < 41839680 then (if q < 41829910 then (if q < 41570063 then (q == 41567667) else (q == 41570063)) else (if q < 41832520 then (q == 41829910) else (q == 41832520))) else (if q < 41983255 then (if q < 41951323 then (q == 41839680) else (q == 41951323)) else (if q < 41993145 then (q == 41983255) else (q == 41993145)))))) else (if q < 43287597 then (if q < 42317598 then (if q < 42177354 then (if q < 42093224 then (q == 42068141) else (if q < 42104788 then (q == 42093224) else (q == 42104788))) else (if q < 42221606 then (if q < 42204867 then (q == 42177354) else (q == 42204867)) else (if q < 42286788 then (q == 42221606) else (q == 42286788)))) else (if q < 43005533 then (if q < 42580055 then (if q < 42418784 then (q == 42317598) else (q == 42418784)) else (if q < 42852068 then (q == 42580055) else (q == 42852068))) else (if q < 43166319 then (if q < 43105612 then (q == 43005533) else (q == 43105612)) else (if q < 43189135 then (q == 43166319) else (q == 43189135))))) else (if q < 43950246 then (if q < 43431172 then (if q < 43298569 then (q == 43287597) else (if q < 43329379 then (q == 43298569) else (q == 43329379))) else (if q < 43541141 then (if q < 43441062 then (q == 43431172) else (q == 43441062)) else (if q < 43591836 then (q == 43541141) else (q == 43591836)))) else (if q < 44288676 then (if q < 44178707 then (if q < 44035132 then (q == 43950246) else (q == 44035132)) else (if q < 44188597 then (q == 44178707) else (q == 44188597))) else (if q < 44299985 then (if q < 44297375 then (q == 44288676) else (q == 44297375)) else (if q < 44450840 then (q == 44299985) else (q == 44450840)))))))) else (if q < 49155498 then (if q < 46720861 then (if q < 45398163 then (if q < 45065022 then (if q < 44746486 then (if q < 44553529 then (q == 44453450) else (if q < 44637052 then (q == 44553529) else (q == 44637052))) else (if q < 45039753 then (if q < 44777296 then (q == 44746486) else (q == 44777296)) else (if q < 45047520 then (q == 45039753) else (q == 45047520)))) else (if q < 45272944 then (if q < 45072603 then (q == 45065022) else (if q < 45200985 then (q == 45072603) else (q == 45200985))) else (if q < 45382378 then (if q < 45301064 then (q == 45272944) else (q == 45301064)) else (if q < 45384587 then (q == 45382378) else (q == 45384587))))) else (if q < 46145698 then (if q < 45524831 then (if q < 45413188 then (q == 45398163) else (if q < 45494021 then (q == 45413188) else (q == 45494021))) else (if q < 45787288 then (if q < 45675645 then (q == 45524831) else (q == 45675645)) else (if q < 46059301 then (q == 45787288) else (q == 46059301)))) else (if q < 46394766 then (if q < 46212766 then (if q < 46187379 then (q == 46145698) else (q == 46187379)) else (if q < 46285332 then (q == 46212766) else (q == 46285332))) else (if q < 46520520 then (if q < 46425576 then (q == 46394766) else (q == 46425576)) else (if q < 46688033 then (q == 46520520) else (q == 46688033)))))) else (if q < 48135950 then (if q < 47507218 then (if q < 47123562 then (if q < 46830295 then (q == 46720861) else (if q < 46861105 then (q == 46830295) else (q == 46861105))) else (if q < 47268055 then (if q < 47148831 then (q == 47123562) else (q == 47148831)) else (if q < 47468396 then (q == 47268055) else (q == 47468396)))) else (if q < 47733249 then (if q < 47608640 then (if q < 47577830 then (q == 47507218) else (q == 47577830)) else (if q < 47660683 then (q == 47608640) else (q == 47660683))) else (if q < 47871097 then (if q < 47842683 then (q == 47733249) else (q == 47842683)) else (if q < 47873493 then (q == 47871097) else (q == 47873493))))) else (if q < 48361757 then (if q < 48252323 then (if q < 48143110 then (q == 48135950) else (if q < 48161219 then (q == 48143110) else (q == 48161219))) else (if q < 48271188 then (if q < 48254753 then (q == 48252323) else (q == 48254753)) else (if q < 48296575 then (q == 48271188) else (q == 48296575)))) else (if q < 48590218 then (if q < 48408218 then (if q < 48392567 then (q == 48361757) else (q == 48392567)) else (if q < 48480784 then (q == 48408218) else (q == 48480784))) else (if q < 48655024 then (if q < 48621028 then (q == 48590218) else (q == 48621028)) else (if q < 48883485 then (q == 48655024) else (q == 48883485))))))) else (if q < 51591152 then (if q < 50338562 then (if q < 49700240 then (if q < 49367099 then (if q < 49283576 then (q == 49155498) else (if q < 49308963 then (q == 49283576) else (q == 49308963))) else (if q < 49507343 then (if q < 49476533 then (q == 49367099) else (q == 49476533)) else (if q < 49591027 then (q == 49507343) else (q == 49591027)))) else (if q < 49809674 then (if q < 49744492 then (q == 49700240) else (if q < 49769800 then (q == 49744492) else (q == 49769800))) else (if q < 50102941 then (if q < 49840484 then (q == 49809674) else (q == 49840484)) else (if q < 50128210 then (q == 50102941) else (q == 50128210))))) else (if q < 50850476 then (if q < 50557209 then (if q < 50447775 then (q == 50338562) else (if q < 50492027 then (q == 50447775) else (q == 50492027))) else (if q < 50603415 then (if q < 50588019 then (q == 50557209) else (q == 50588019)) else (if q < 50756880 then (q == 50603415) else (q == 50756880)))) else (if q < 51350950 then (if q < 51250567 then (if q < 51122489 then (q == 50850476) else (q == 51122489)) else (if q < 51275954 then (q == 51250567) else (q == 51275954))) else (if q < 51504415 then (if q < 51450908 then (q == 51350950) else (q == 51450908)) else (if q < 51560342 then (q == 51504415) else (q == 51560342)))))) else (if q < 54539721 then (if q < 52603540 then (if q < 52390730 then (if q < 51853609 then (q == 51591152) else (if q < 52237265 then (q == 51853609) else (q == 52237265))) else (if q < 52570406 then (if q < 52463296 then (q == 52390730) else (q == 52463296)) else (if q < 52572730 then (q == 52570406) else (q == 52572730)))) else (if q < 53471406 then (if q < 52865997 then (if q < 52723871 then (q == 52603540) else (q == 52723871)) else (if q < 53317941 then (q == 52865997) else (q == 53317941))) else (if q < 54430287 then (if q < 54321074 then (q == 53471406) else (q == 54321074)) else (if q < 54474539 then (q == 54430287) else (q == 54474539))))) else (if q < 57453918 then (if q < 55333462 then (if q < 54570531 then (q == 54539721) else (if q < 54832988 then (q == 54570531) else (q == 54832988))) else (if q < 56431640 then (if q < 55486927 then (q == 55333462) else (q == 55486927)) else (if q < 57300453 then (q == 56431640) else (q == 57300453)))) else (if q < 60873961 then (if q < 60733717 then (if q < 57553997 then (q == 57453918) else (q == 57553997)) else (if q < 60843151 then (q == 60733717) else (q == 60843151))) else (if q < 63603883 then (if q < 61136418 then (q == 60873961) else (q == 61136418)) else (if q < 63757348 then (q == 63603883) else (q == 63757348)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 247939684 21207529 hit4) (upCost.drop 0) 4 60600468 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 14) 2 63757348 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 14) 1 44225395 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 13) 2 63757348 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 63757348 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 63757348 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 13) 1 44524914 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 12) 2 63757348 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 63757348 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 63757348 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 12) 1 45016367 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 11) 2 63757348 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 63757348 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 63757348 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 11) 1 45561703 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 10) 2 63757348 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 63757348 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 63757348 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 10) 1 45756109 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 9) 2 63757348 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 63757348 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 63757348 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 9) 1 46829360 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 8) 2 63757348 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 63757348 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 63757348 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 8) 1 47065296 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 7) 2 63757348 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 63757348 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 63757348 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 7) 1 47559673 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 6) 2 63757348 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 63757348 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 63757348 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 6) 1 47818426 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 5) 2 63757348 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 63757348 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 63757348 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 5) 1 49542927 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 4) 2 63757348 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 63757348 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 63757348 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 4) 1 51588152 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 3) 2 63757348 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 63757348 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 63757348 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 3) 1 52347587 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 2) 2 63757348 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 63757348 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 63757348 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 2) 1 52742673 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 1) 2 63757348 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 63757348 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 63757348 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 1) 1 53564494 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 63757348 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 2 63757348 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 2 63757348 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247939684 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247939684 81807997 2 4 21207529 18050649 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := SparseExchangePoints.answer
