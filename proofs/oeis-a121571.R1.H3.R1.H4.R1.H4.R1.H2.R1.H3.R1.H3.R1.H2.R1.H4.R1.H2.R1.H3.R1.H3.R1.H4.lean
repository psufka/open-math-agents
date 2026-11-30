import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 241599926+105421557 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 42063500 then (if q < 35306382 then (if q < 32695745 then (if q < 31509160 then (if q < 30762268 then (if q < 30388193 then (if q < 30238492 then (if q < 30124014 then (if q < 30092921 then (q == 30092022) else (if q < 30095531 then (q == 30092921) else (q == 30095531))) else (if q < 30131551 then (q == 30124014) else (if q < 30174993 then (q == 30131551) else (q == 30174993)))) else (if q < 30308294 then (if q < 30243194 then (q == 30238492) else (if q < 30294112 then (q == 30243194) else (q == 30294112))) else (if q < 30310904 then (q == 30308294) else (if q < 30328781 then (q == 30310904) else (q == 30328781))))) else (if q < 30518223 then (if q < 30425163 then (if q < 30397325 then (q == 30388193) else (if q < 30413292 then (q == 30397325) else (q == 30413292))) else (if q < 30438922 then (q == 30425163) else (if q < 30440424 then (q == 30438922) else (q == 30440424)))) else (if q < 30643088 then (if q < 30568124 then (q == 30518223) else (if q < 30573725 then (q == 30568124) else (q == 30573725))) else (if q < 30654465 then (if q < 30653624 then (q == 30643088) else (q == 30653624)) else (if q < 30761625 then (q == 30654465) else (q == 30761625)))))) else (if q < 31172698 then (if q < 30874451 then (if q < 30823722 then (if q < 30780466 then (q == 30762268) else (if q < 30783076 then (q == 30780466) else (q == 30783076))) else (if q < 30832276 then (q == 30823722) else (if q < 30871549 then (q == 30832276) else (q == 30871549)))) else (if q < 31041647 then (if q < 30879086 then (q == 30874451) else (if q < 30940978 then (q == 30879086) else (q == 30940978))) else (if q < 31076316 then (if q < 31057796 then (q == 31041647) else (q == 31057796)) else (if q < 31107312 then (q == 31076316) else (q == 31107312))))) else (if q < 31306500 then (if q < 31247828 then (if q < 31175506 then (q == 31172698) else (if q < 31197219 then (q == 31175506) else (q == 31197219))) else (if q < 31274508 then (q == 31247828) else (if q < 31287149 then (q == 31274508) else (q == 31287149)))) else (if q < 31341169 then (if q < 31314037 then (q == 31306500) else (if q < 31325237 then (q == 31314037) else (q == 31325237))) else (if q < 31425680 then (if q < 31403967 then (q == 31341169) else (q == 31403967)) else (if q < 31457948 then (q == 31425680) else (q == 31457948))))))) else (if q < 32016041 then (if q < 31774013 then (if q < 31607649 then (if q < 31530611 then (if q < 31511267 then (q == 31509160) else (if q < 31511770 then (q == 31511267) else (q == 31511770))) else (if q < 31539939 then (q == 31530611) else (if q < 31579811 then (q == 31539939) else (q == 31579811)))) else (if q < 31680455 then (if q < 31622910 then (q == 31607649) else (if q < 31658378 then (q == 31622910) else (q == 31658378))) else (if q < 31750610 then (if q < 31733599 then (q == 31680455) else (q == 31733599)) else (if q < 31756211 then (q == 31750610) else (q == 31756211))))) else (if q < 31854847 then (if q < 31836110 then (if q < 31777558 then (q == 31774013) else (if q < 31825574 then (q == 31777558) else (q == 31825574))) else (if q < 31842301 then (q == 31836110) else (if q < 31845242 then (q == 31842301) else (q == 31845242)))) else (if q < 31923041 then (if q < 31886839 then (q == 31854847) else (if q < 31894376 then (q == 31886839) else (q == 31894376))) else (if q < 31944754 then (if q < 31944111 then (q == 31923041) else (q == 31944111)) else (if q < 31966140 then (q == 31944754) else (q == 31966140)))))) else (if q < 32258802 then (if q < 32109716 then (if q < 32088704 then (if q < 32054035 then (q == 32016041) else (if q < 32061572 then (q == 32054035) else (q == 32061572))) else (if q < 32091005 then (q == 32088704) else (if q < 32098542 then (q == 32091005) else (q == 32098542)))) else (if q < 32187894 then (if q < 32175831 then (q == 32109716) else (if q < 32185284 then (q == 32175831) else (q == 32185284))) else (if q < 32210185 then (if q < 32205483 then (q == 32187894) else (q == 32205483)) else (if q < 32228383 then (q == 32210185) else (q == 32228383))))) else (if q < 32521548 then (if q < 32355184 then (if q < 32287474 then (q == 32258802) else (if q < 32327003 then (q == 32287474) else (q == 32327003))) else (if q < 32405913 then (q == 32355184) else (if q < 32481134 then (q == 32405913) else (q == 32481134)))) else (if q < 32524450 then (if q < 32523655 then (q == 32521548) else (if q < 32524233 then (q == 32523655) else (q == 32524233))) else (if q < 32691646 then (if q < 32620615 then (q == 32524450) else (q == 32620615)) else (if q < 32694256 then (q == 32691646) else (q == 32694256)))))))) else (if q < 33861367 then (if q < 33281028 then (if q < 32957077 then (if q < 32838540 then (if q < 32763576 then (if q < 32722425 then (q == 32695745) else (if q < 32745987 then (q == 32722425) else (q == 32745987))) else (if q < 32773154 then (q == 32763576) else (if q < 32780691 then (q == 32773154) else (q == 32780691)))) else (if q < 32862941 then (if q < 32846077 then (q == 32838540) else (if q < 32854689 then (q == 32846077) else (q == 32854689))) else (if q < 32935429 then (if q < 32916085 then (q == 32862941) else (q == 32916085)) else (if q < 32956499 then (q == 32935429) else (q == 32956499))))) else (if q < 33108320 then (if q < 32978528 then (if q < 32975019 then (q == 32957077) else (if q < 32975918 then (q == 32975019) else (q == 32975918))) else (if q < 33024787 then (q == 32978528) else (if q < 33027728 then (q == 33024787) else (q == 33027728)))) else (if q < 33191121 then (if q < 33110930 then (q == 33108320) else (if q < 33188219 then (q == 33110930) else (q == 33188219))) else (if q < 33271190 then (if q < 33198527 then (q == 33191121) else (q == 33198527)) else (if q < 33273491 then (q == 33271190) else (q == 33273491)))))) else (if q < 33536621 then (if q < 33409046 then (if q < 33358317 then (if q < 33302764 then (q == 33281028) else (if q < 33308160 then (q == 33302764) else (q == 33308160))) else (if q < 33370958 then (q == 33358317) else (if q < 33392671 then (q == 33370958) else (q == 33392671)))) else (if q < 33493522 then (if q < 33443280 then (q == 33409046) else (if q < 33469960 then (q == 33443280) else (q == 33469960))) else (if q < 33520689 then (if q < 33509489 then (q == 33493522) else (q == 33509489)) else (if q < 33528226 then (q == 33520689) else (q == 33528226))))) else (if q < 33706719 then (if q < 33633201 then (if q < 33536838 then (q == 33536621) else (if q < 33623748 then (q == 33536838) else (q == 33623748))) else (if q < 33663620 then (q == 33633201) else (if q < 33704034 then (q == 33663620) else (q == 33704034)))) else (if q < 33803101 then (if q < 33741004 then (q == 33706719) else (if q < 33793079 then (q == 33741004) else (q == 33793079))) else (if q < 33857822 then (if q < 33853830 then (q == 33803101) else (q == 33853830)) else (if q < 33858465 then (q == 33857822) else (q == 33858465))))))) else (if q < 34490646 then (if q < 34157505 then (if q < 33990309 then (if q < 33938656 then (if q < 33928473 then (q == 33861367) else (if q < 33929051 then (q == 33928473) else (q == 33929051))) else (if q < 33946062 then (q == 33938656) else (if q < 33969465 then (q == 33946062) else (q == 33969465)))) else (if q < 34037175 then (if q < 34021026 then (q == 33990309) else (if q < 34028563 then (q == 34021026) else (q == 34028563))) else (if q < 34123610 then (if q < 34055695 then (q == 34037175) else (q == 34055695)) else (if q < 34139563 then (q == 34123610) else (q == 34139563))))) else (if q < 34371283 then (if q < 34293416 then (if q < 34203509 then (q == 34157505) else (if q < 34290806 then (q == 34203509) else (q == 34290806))) else (if q < 34293994 then (q == 34293416) else (if q < 34370705 then (q == 34293994) else (q == 34370705)))) else (if q < 34383346 then (if q < 34379837 then (q == 34371283) else (if q < 34380736 then (q == 34379837) else (q == 34380736))) else (if q < 34422936 then (if q < 34421434 then (q == 34383346) else (q == 34421434)) else (if q < 34488539 then (q == 34422936) else (q == 34488539)))))) else (if q < 34923490 then (if q < 34712978 then (if q < 34605357 then (if q < 34540614 then (q == 34490646) else (if q < 34556237 then (q == 34540614) else (q == 34556237))) else (if q < 34636136 then (q == 34605357) else (if q < 34676008 then (q == 34636136) else (q == 34676008)))) else (if q < 34806234 then (if q < 34719107 then (q == 34712978) else (if q < 34737844 then (q == 34719107) else (q == 34737844))) else (if q < 34871145 then (if q < 34856963 then (q == 34806234) else (q == 34856963)) else (if q < 34873755 then (q == 34871145) else (q == 34873755))))) else (if q < 35058828 then (if q < 34976143 then (if q < 34941439 then (q == 34923490) else (if q < 34951044 then (q == 34941439) else (q == 34951044))) else (if q < 35040308 then (q == 34976143) else (if q < 35040951 then (q == 35040308) else (q == 35040951)))) else (if q < 35155210 then (if q < 35111537 then (q == 35058828) else (if q < 35151951 then (q == 35111537) else (q == 35151951))) else (if q < 35238181 then (if q < 35170471 then (q == 35155210) else (q == 35170471)) else (if q < 35303772 then (q == 35238181) else (q == 35303772))))))))) else (if q < 38226471 then (if q < 36616886 then (if q < 35988531 then (if q < 35620647 then (if q < 35503612 then (if q < 35395127 then (if q < 35383671 then (q == 35306382) else (if q < 35386573 then (q == 35383671) else (q == 35386573))) else (if q < 35460513 then (q == 35395127) else (if q < 35476480 then (q == 35460513) else (q == 35476480)))) else (if q < 35562323 then (if q < 35503829 then (q == 35503612) else (if q < 35553769 then (q == 35503829) else (q == 35553769))) else (if q < 35604498 then (q == 35562323) else (if q < 35605422 then (q == 35604498) else (q == 35605422))))) else (if q < 35824813 then (if q < 35760070 then (if q < 35671025 then (q == 35620647) else (if q < 35738723 then (q == 35671025) else (q == 35738723))) else (if q < 35787843 then (q == 35760070) else (if q < 35818622 then (q == 35787843) else (q == 35818622)))) else (if q < 35869351 then (if q < 35827754 then (q == 35824813) else (if q < 35837359 then (q == 35827754) else (q == 35837359))) else (if q < 35895464 then (if q < 35876888 then (q == 35869351) else (q == 35876888)) else (if q < 35936456 then (q == 35895464) else (q == 35936456)))))) else (if q < 36352957 then (if q < 36170500 then (if q < 36074118 then (if q < 36053274 then (q == 35988531) else (if q < 36071216 then (q == 36053274) else (q == 36071216))) else (if q < 36123925 then (q == 36074118) else (if q < 36142662 then (q == 36123925) else (q == 36142662)))) else (if q < 36313461 then (if q < 36185761 then (q == 36170500) else (if q < 36241314 then (q == 36185761) else (q == 36241314))) else (if q < 36319062 then (if q < 36318163 then (q == 36313461) else (q == 36318163)) else (if q < 36337696 then (q == 36319062) else (q == 36337696))))) else (if q < 36506745 then (if q < 36463646 then (if q < 36388425 then (q == 36352957) else (if q < 36398961 then (q == 36388425) else (q == 36398961))) else (if q < 36486258 then (q == 36463646) else (if q < 36488868 then (q == 36486258) else (q == 36488868)))) else (if q < 36566157 then (if q < 36506962 then (q == 36506745) else (if q < 36507605 then (q == 36506962) else (q == 36507605))) else (if q < 36575289 then (if q < 36572348 then (q == 36566157) else (q == 36572348)) else (if q < 36603127 then (q == 36575289) else (q == 36603127))))))) else (if q < 37519133 then (if q < 37086506 then (if q < 36837201 then (if q < 36686098 then (if q < 36624423 then (q == 36616886) else (if q < 36642999 then (q == 36624423) else (q == 36642999))) else (if q < 36746088 then (q == 36686098) else (if q < 36821653 then (q == 36746088) else (q == 36821653)))) else (if q < 36946518 then (if q < 36908430 then (q == 36837201) else (if q < 36918035 then (q == 36908430) else (q == 36918035))) else (if q < 37010240 then (if q < 37007299 then (q == 36946518) else (q == 37007299)) else (if q < 37065698 then (q == 37010240) else (q == 37065698))))) else (if q < 37257107 then (if q < 37253702 then (if q < 37118942 then (q == 37086506) else (if q < 37235760 then (q == 37118942) else (q == 37235760))) else (if q < 37254280 then (q == 37253702) else (if q < 37254497 then (q == 37254280) else (q == 37254497)))) else (if q < 37425792 then (if q < 37285276 then (q == 37257107) else (if q < 37350662 then (q == 37285276) else (q == 37350662))) else (if q < 37478936 then (if q < 37476034 then (q == 37425792) else (q == 37476034)) else (if q < 37500649 then (q == 37478936) else (q == 37500649)))))) else (if q < 37836342 then (if q < 37689231 then (if q < 37587638 then (if q < 37519350 then (q == 37519133) else (if q < 37584736 then (q == 37519350) else (q == 37584736))) else (if q < 37590579 then (q == 37587638) else (if q < 37646132 then (q == 37590579) else (q == 37646132)))) else (if q < 37761378 then (if q < 37754834 then (q == 37689231) else (if q < 37757775 then (q == 37754834) else (q == 37757775))) else (if q < 37815200 then (if q < 37785613 then (q == 37761378) else (q == 37785613)) else (if q < 37834041 then (q == 37815200) else (q == 37834041))))) else (if q < 38019687 then (if q < 37921168 then (if q < 37843879 then (q == 37836342) else (if q < 37911563 then (q == 37843879) else (q == 37911563))) else (if q < 37928574 then (q == 37921168) else (if q < 37955522 then (q == 37928574) else (q == 37955522)))) else (if q < 38038207 then (if q < 38020265 then (q == 38019687) else (if q < 38032811 then (q == 38020265) else (q == 38032811))) else (if q < 38090916 then (if q < 38072340 then (q == 38038207) else (q == 38072340)) else (if q < 38129004 then (q == 38090916) else (q == 38129004)))))))) else (if q < 39841584 then (if q < 38997686 then (if q < 38583877 then (if q < 38394435 then (if q < 38266885 then (if q < 38248184 then (q == 38226471) else (if q < 38266668 then (q == 38248184) else (q == 38266668))) else (if q < 38269570 then (q == 38266885) else (if q < 38365952 then (q == 38269570) else (q == 38365952)))) else (if q < 38491324 then (if q < 38401972 then (q == 38394435) else (if q < 38436766 then (q == 38401972) else (q == 38436766))) else (if q < 38513615 then (if q < 38508913 then (q == 38491324) else (q == 38508913)) else (if q < 38533148 then (q == 38513615) else (q == 38533148))))) else (if q < 38702414 then (if q < 38658520 then (if q < 38591414 then (q == 38583877) else (if q < 38600026 then (q == 38591414) else (q == 38600026))) else (if q < 38659098 then (q == 38658520) else (if q < 38701619 then (q == 38659098) else (q == 38701619)))) else (if q < 38853657 then (if q < 38720356 then (q == 38702414) else (if q < 38767222 then (q == 38720356) else (q == 38767222))) else (if q < 38923951 then (if q < 38856267 then (q == 38853657) else (q == 38856267)) else (if q < 38933556 then (q == 38923951) else (q == 38933556)))))) else (if q < 39449154 then (if q < 39202751 then (if q < 39094049 then (if q < 39032653 then (q == 38997686) else (if q < 39053497 then (q == 39032653) else (q == 39053497))) else (if q < 39141970 then (q == 39094049) else (if q < 39149507 then (q == 39141970) else (q == 39149507)))) else (if q < 39281958 then (if q < 39220693 then (q == 39202751) else (if q < 39238859 then (q == 39220693) else (q == 39238859))) else (if q < 39414360 then (if q < 39369085 then (q == 39281958) else (q == 39369085)) else (if q < 39443025 then (q == 39414360) else (q == 39443025))))) else (if q < 39603802 then (if q < 39576921 then (if q < 39486124 then (q == 39449154) else (if q < 39486341 then (q == 39486124) else (q == 39486341))) else (if q < 39584458 then (q == 39576921) else (if q < 39603159 then (q == 39584458) else (q == 39603159)))) else (if q < 39696101 then (if q < 39671486 then (q == 39603802) else (if q < 39674388 then (q == 39671486) else (q == 39674388))) else (if q < 39782191 then (if q < 39714802 then (q == 39696101) else (q == 39714802)) else (if q < 39801032 then (q == 39782191) else (q == 39801032))))))) else (if q < 40890942 then (if q < 40331993 then (if q < 40161895 then (if q < 40106437 then (if q < 40039331 then (q == 39841584) else (if q < 40044434 then (q == 40039331) else (q == 40044434))) else (if q < 40116620 then (q == 40106437) else (if q < 40125174 then (q == 40116620) else (q == 40125174)))) else (if q < 40233659 then (if q < 40168273 then (q == 40161895) else (if q < 40215139 then (q == 40168273) else (q == 40215139))) else (if q < 40301574 then (if q < 40233876 then (q == 40233659) else (q == 40233876)) else (if q < 40324456 then (q == 40301574) else (q == 40324456))))) else (if q < 40625511 then (if q < 40458315 then (if q < 40350694 then (q == 40331993) else (if q < 40381473 then (q == 40350694) else (q == 40381473))) else (if q < 40596846 then (q == 40458315) else (if q < 40597424 then (q == 40596846) else (q == 40597424)))) else (if q < 40791969 then (if q < 40668610 then (q == 40625511) else (if q < 40686776 then (q == 40668610) else (q == 40686776))) else (if q < 40804165 then (if q < 40794579 then (q == 40791969) else (q == 40794579)) else (if q < 40853972 then (q == 40804165) else (q == 40853972)))))) else (if q < 41416145 then (if q < 41051719 then (if q < 40964677 then (if q < 40900547 then (q == 40890942) else (if q < 40915808 then (q == 40900547) else (q == 40915808))) else (if q < 41048210 then (q == 40964677) else (if q < 41049109 then (q == 41048210) else (q == 41049109)))) else (if q < 41226920 then (if q < 41129008 then (q == 41051719) else (if q < 41205850 then (q == 41129008) else (q == 41205850))) else (if q < 41344381 then (if q < 41248949 then (q == 41226920) else (q == 41248949)) else (if q < 41381351 then (q == 41344381) else (q == 41381351))))) else (if q < 41681793 then (if q < 41573091 then (if q < 41458640 then (q == 41416145) else (if q < 41570150 then (q == 41458640) else (q == 41570150))) else (if q < 41609812 then (q == 41573091) else (if q < 41638477 then (q == 41609812) else (q == 41638477)))) else (if q < 41798611 then (if q < 41779910 then (q == 41681793) else (if q < 41797712 then (q == 41779910) else (q == 41797712))) else (if q < 41974455 then (if q < 41816553 then (q == 41798611) else (q == 41816553)) else (if q < 41977065 then (q == 41974455) else (q == 41977065)))))))))) else (if q < 51967735 then (if q < 46290108 then (if q < 44060874 then (if q < 42980198 then (if q < 42496127 then (if q < 42239886 then (if q < 42128886 then (if q < 42073428 then (q == 42063500) else (if q < 42128243 then (q == 42073428) else (q == 42128243))) else (if q < 42208983 then (q == 42128886) else (if q < 42230696 then (q == 42208983) else (q == 42230696)))) else (if q < 42320626 then (if q < 42252082 then (q == 42239886) else (if q < 42317685 then (q == 42252082) else (q == 42317685))) else (if q < 42348464 then (q == 42320626) else (if q < 42491425 then (q == 42348464) else (q == 42491425))))) else (if q < 42691855 then (if q < 42582538 then (if q < 42545247 then (q == 42496127) else (if q < 42563837 then (q == 42545247) else (q == 42563837))) else (if q < 42641126 then (q == 42582538) else (if q < 42653767 then (q == 42641126) else (q == 42653767)))) else (if q < 42820963 then (if q < 42792298 then (q == 42691855) else (if q < 42811035 then (q == 42792298) else (q == 42811035))) else (if q < 42878388 then (if q < 42875778 then (q == 42820963) else (q == 42875778)) else (if q < 42906557 then (q == 42878388) else (q == 42906557)))))) else (if q < 43560537 then (if q < 43221371 then (if q < 43124482 then (if q < 42999617 then (q == 42980198) else (if q < 43095999 then (q == 42999617) else (q == 43095999))) else (if q < 43132019 then (q == 43124482) else (if q < 43140631 then (q == 43132019) else (q == 43140631)))) else (if q < 43310729 then (if q < 43243662 then (q == 43221371) else (if q < 43264470 then (q == 43243662) else (q == 43264470))) else (if q < 43330073 then (if q < 43311372 then (q == 43310729) else (q == 43311372)) else (if q < 43422372 then (q == 43330073) else (q == 43422372))))) else (if q < 43764703 then (if q < 43656900 then (if q < 43576803 then (q == 43560537) else (if q < 43654092 then (q == 43576803) else (q == 43654092))) else (if q < 43678613 then (q == 43656900) else (if q < 43727733 then (q == 43678613) else (q == 43727733)))) else (if q < 43888166 then (if q < 43765602 then (q == 43764703) else (if q < 43783544 then (q == 43765602) else (q == 43783544))) else (if q < 44012005 then (if q < 43993164 then (q == 43888166) else (q == 43993164)) else (if q < 44058264 then (q == 44012005) else (q == 44058264))))))) else (if q < 45159697 then (if q < 44512238 then (if q < 44306968 then (if q < 44144407 then (if q < 44089043 then (q == 44060874) else (if q < 44139772 then (q == 44089043) else (q == 44139772))) else (if q < 44147309 then (q == 44144407) else (if q < 44258952 then (q == 44147309) else (q == 44258952)))) else (if q < 44323695 then (if q < 44314505 then (q == 44306968) else (if q < 44323117 then (q == 44314505) else (q == 44323117))) else (if q < 44404435 then (if q < 44341637 then (q == 44323695) else (q == 44341637)) else (if q < 44426148 then (q == 44404435) else (q == 44426148))))) else (if q < 44777990 then (if q < 44759289 then (if q < 44579936 then (q == 44512238) else (if q < 44669288 then (q == 44579936) else (q == 44669288))) else (if q < 44774481 then (q == 44759289) else (if q < 44777091 then (q == 44774481) else (q == 44777091)))) else (if q < 44894844 then (if q < 44836578 then (q == 44777990) else (if q < 44887307 then (q == 44836578) else (q == 44887307))) else (if q < 45070652 then (if q < 44947189 then (q == 44894844) else (q == 44947189)) else (if q < 45107622 then (q == 45070652) else (q == 45107622)))))) else (if q < 45694724 then (if q < 45336083 then (if q < 45231461 then (if q < 45175650 then (q == 45159697) else (if q < 45188362 then (q == 45175650) else (q == 45188362))) else (if q < 45326893 then (q == 45231461) else (if q < 45327471 then (q == 45326893) else (q == 45327471)))) else (if q < 45524123 then (if q < 45416823 then (q == 45336083) else (if q < 45506181 then (q == 45416823) else (q == 45506181))) else (if q < 45527528 then (if q < 45524626 then (q == 45524123) else (q == 45524626)) else (if q < 45592324 then (q == 45527528) else (q == 45592324))))) else (if q < 45907232 then (if q < 45789554 then (if q < 45746455 then (q == 45694724) else (if q < 45762422 then (q == 45746455) else (q == 45762422))) else (if q < 45789771 then (q == 45789554) else (if q < 45855157 then (q == 45789771) else (q == 45855157)))) else (if q < 45960155 then (if q < 45956967 then (q == 45907232) else (if q < 45959577 then (q == 45956967) else (q == 45959577))) else (if q < 46111398 then (if q < 45978996 then (q == 45960155) else (q == 45978996)) else (if q < 46222398 then (q == 46111398) else (q == 46222398)))))))) else (if q < 48741801 then (if q < 47383814 then (if q < 46860900 then (if q < 46537306 then (if q < 46509957 then (if q < 46339859 then (q == 46290108) else (if q < 46342761 then (q == 46339859) else (q == 46342761))) else (if q < 46518569 then (q == 46509957) else (if q < 46537089 then (q == 46518569) else (q == 46537089)))) else (if q < 46707112 then (if q < 46539916 then (q == 46537306) else (if q < 46636279 then (q == 46539916) else (q == 46636279))) else (if q < 46793547 then (if q < 46774810 then (q == 46707112) else (q == 46774810)) else (if q < 46858290 then (q == 46793547) else (q == 46858290))))) else (if q < 47126688 then (if q < 46972040 then (if q < 46928941 then (q == 46860900) else (if q < 46969933 then (q == 46928941) else (q == 46969933))) else (if q < 46972543 then (q == 46972040) else (if q < 47037643 then (q == 46972543) else (q == 47037643)))) else (if q < 47203977 then (if q < 47142641 then (q == 47126688) else (if q < 47194372 then (q == 47142641) else (q == 47194372))) else (if q < 47303074 then (if q < 47293884 then (q == 47203977) else (q == 47293884)) else (if q < 47355149 then (q == 47303074) else (q == 47355149)))))) else (if q < 48040776 then (if q < 47636604 then (if q < 47543049 then (if q < 47404884 then (q == 47383814) else (if q < 47522345 then (q == 47404884) else (q == 47522345))) else (if q < 47559315 then (q == 47543049) else (if q < 47608435 then (q == 47559315) else (q == 47608435)))) else (if q < 47873580 then (if q < 47719575 then (q == 47636604) else (if q < 47870678 then (q == 47719575) else (q == 47870678))) else (if q < 47941907 then (if q < 47874223 then (q == 47873580) else (q == 47874223)) else (if q < 47985223 then (q == 47941907) else (q == 47985223))))) else (if q < 48306207 then (if q < 48155029 then (if q < 48043386 then (q == 48040776) else (if q < 48152419 then (q == 48043386) else (q == 48152419))) else (if q < 48241464 then (q == 48155029) else (if q < 48290584 then (q == 48241464) else (q == 48290584)))) else (if q < 48485560 then (if q < 48306850 then (q == 48306207) else (if q < 48376858 then (q == 48306850) else (q == 48376858))) else (if q < 48623725 then (if q < 48621115 then (q == 48485560) else (q == 48621115)) else (if q < 48651894 then (q == 48623725) else (q == 48651894))))))) else (if q < 50238838 then (if q < 49399429 then (if q < 48988999 then (if q < 48869819 then (if q < 48790921 then (q == 48741801) else (if q < 48819090 then (q == 48790921) else (q == 48819090))) else (if q < 48877356 then (q == 48869819) else (if q < 48885968 then (q == 48877356) else (q == 48885968)))) else (if q < 49056352 then (if q < 49053164 then (q == 48988999) else (if q < 49053742 then (q == 49053164) else (q == 49053742))) else (if q < 49318595 then (if q < 49124393 then (q == 49056352) else (q == 49124393)) else (if q < 49322140 then (q == 49318595) else (q == 49322140))))) else (if q < 49837669 then (if q < 49510040 then (if q < 49488693 then (q == 49399429) else (if q < 49489336 then (q == 49488693) else (q == 49489336))) else (if q < 49633503 then (q == 49510040) else (if q < 49738501 then (q == 49633503) else (q == 49738501)))) else (if q < 50068133 then (if q < 49889744 then (q == 49837669) else (if q < 50066130 then (q == 49889744) else (q == 50066130))) else (if q < 50086974 then (if q < 50069032 then (q == 50068133) else (q == 50069032)) else (if q < 50236228 then (q == 50086974) else (q == 50236228)))))) else (if q < 51248616 then (if q < 50522428 then (if q < 50501081 then (if q < 50257575 then (q == 50238838) else (if q < 50325273 then (q == 50257575) else (q == 50325273))) else (if q < 50519601 then (q == 50501081) else (if q < 50519818 then (q == 50519601) else (q == 50519818)))) else (if q < 51020155 then (if q < 50815668 then (q == 50522428) else (if q < 50852959 then (q == 50815668) else (q == 50852959))) else (if q < 51080521 then (if q < 51072808 then (q == 51020155) else (q == 51072808)) else (if q < 51081420 then (q == 51080521) else (q == 51081420))))) else (if q < 51534891 then (if q < 51285586 then (if q < 51250619 then (q == 51248616) else (if q < 51269963 then (q == 51250619) else (q == 51269963))) else (if q < 51337661 then (q == 51285586) else (if q < 51491792 then (q == 51337661) else (q == 51491792)))) else (if q < 51705492 then (if q < 51600494 then (q == 51534891) else (if q < 51702087 then (q == 51600494) else (q == 51702087))) else (if q < 51856735 then (if q < 51828056 then (q == 51705492) else (q == 51828056)) else (if q < 51924419 then (q == 51856735) else (q == 51924419))))))))) else (if q < 59775278 then (if q < 55813470 then (if q < 53597314 then (if q < 52717880 then (if q < 52282426 then (if q < 52085196 then (if q < 51998154 then (q == 51967735) else (if q < 52033121 then (q == 51998154) else (q == 52033121))) else (if q < 52263007 then (q == 52085196) else (if q < 52263585 then (q == 52263007) else (q == 52263585)))) else (if q < 52603627 then (if q < 52414828 then (q == 52282426) else (if q < 52468072 then (q == 52414828) else (q == 52468072))) else (if q < 52606237 then (q == 52603627) else (if q < 52715270 then (q == 52606237) else (q == 52715270))))) else (if q < 53164330 then (if q < 53047512 then (if q < 52939709 then (q == 52717880) else (if q < 53010542 then (q == 52939709) else (q == 53010542))) else (if q < 53048411 then (q == 53047512) else (if q < 53106905 then (q == 53048411) else (q == 53106905)))) else (if q < 53304652 then (if q < 53215607 then (q == 53164330) else (if q < 53275973 then (q == 53215607) else (q == 53275973))) else (if q < 53381941 then (if q < 53353772 then (q == 53304652) else (q == 53353772)) else (if q < 53446071 then (q == 53381941) else (q == 53446071)))))) else (if q < 54799079 then (if q < 54051544 then (if q < 53795047 then (if q < 53616015 then (q == 53597314) else (if q < 53687244 then (q == 53616015) else (q == 53687244))) else (if q < 53862745 then (q == 53795047) else (if q < 53911865 then (q == 53862745) else (q == 53911865)))) else (if q < 54346816 then (if q < 54052187 then (q == 54051544) else (if q < 54229998 then (q == 54052187) else (q == 54229998))) else (if q < 54610280 then (if q < 54458459 then (q == 54346816) else (q == 54458459)) else (if q < 54798180 then (q == 54610280) else (q == 54798180))))) else (if q < 55131321 then (if q < 55045231 then (if q < 54801689 then (q == 54799079) else (if q < 54977533 then (q == 54801689) else (q == 54977533))) else (if q < 55063932 then (q == 55045231) else (if q < 55094351 then (q == 55063932) else (q == 55094351)))) else (if q < 55583006 then (if q < 55242964 then (q == 55131321) else (if q < 55359782 then (q == 55242964) else (q == 55359782))) else (if q < 55810568 then (if q < 55792766 then (q == 55583006) else (q == 55792766)) else (if q < 55811467 then (q == 55810568) else (q == 55811467))))))) else (if q < 57778458 then (if q < 56993054 then (if q < 56264938 then (if q < 56141099 then (if q < 55878856 then (q == 55813470) else (if q < 55980666 then (q == 55878856) else (q == 55980666))) else (if q < 56143709 then (q == 56141099) else (if q < 56246097 then (q == 56143709) else (q == 56246097)))) else (if q < 56542268 then (if q < 56313807 then (q == 56264938) else (if q < 56425450 then (q == 56313807) else (q == 56425450))) else (if q < 56825858 then (if q < 56561005 then (q == 56542268) else (q == 56561005)) else (if q < 56891244 then (q == 56825858) else (q == 56891244))))) else (if q < 57326195 then (if q < 57061342 then (if q < 56993632 then (q == 56993054) else (if q < 57030923 then (q == 56993632) else (q == 57030923))) else (if q < 57258485 then (q == 57061342) else (if q < 57323585 then (q == 57258485) else (q == 57323585)))) else (if q < 57573393 then (if q < 57326773 then (q == 57326195) else (if q < 57428583 then (q == 57326773) else (q == 57428583))) else (if q < 57669756 then (if q < 57589016 then (q == 57573393) else (q == 57589016)) else (if q < 57777559 then (q == 57669756) else (q == 57777559)))))) else (if q < 58792849 then (if q < 58176118 then (if q < 58008922 then (if q < 57894377 then (q == 57778458) else (if q < 58006020 then (q == 57894377) else (q == 58006020))) else (if q < 58073730 then (q == 58008922) else (if q < 58160165 then (q == 58073730) else (q == 58160165)))) else (if q < 58440971 then (if q < 58336551 then (q == 58176118) else (if q < 58339161 then (q == 58336551) else (q == 58339161))) else (if q < 58592792 then (if q < 58509259 then (q == 58440971) else (q == 58509259)) else (if q < 58771502 then (q == 58592792) else (q == 58771502))))) else (if q < 59225476 then (if q < 59021310 then (if q < 58909667 then (q == 58792849) else (if q < 58960045 then (q == 58909667) else (q == 58960045))) else (if q < 59076863 then (q == 59021310) else (if q < 59188506 then (q == 59076863) else (q == 59188506)))) else (if q < 59521647 then (if q < 59342294 then (q == 59225476) else (if q < 59519037 then (q == 59342294) else (q == 59519037))) else (if q < 59608082 then (if q < 59540384 then (q == 59521647) else (q == 59540384)) else (if q < 59657202 then (q == 59608082) else (q == 59657202)))))))) else (if q < 66619093 then (if q < 62636581 then (if q < 61155497 then (if q < 60524780 then (if q < 60089829 then (if q < 59861368 then (q == 59775278) else (if q < 59973011 then (q == 59861368) else (q == 59973011))) else (if q < 60355617 then (q == 60089829) else (if q < 60407962 then (q == 60355617) else (q == 60407962)))) else (if q < 60876658 then (if q < 60543517 then (q == 60524780) else (if q < 60873756 then (q == 60543517) else (q == 60873756))) else (if q < 61043854 then (if q < 60988301 then (q == 60876658) else (q == 60988301)) else (if q < 61105119 then (q == 61043854) else (q == 61105119))))) else (if q < 61889046 then (if q < 61555905 then (if q < 61272315 then (q == 61155497) else (if q < 61309285 then (q == 61272315) else (q == 61309285))) else (if q < 61624193 then (q == 61555905) else (if q < 61886436 then (q == 61624193) else (q == 61886436)))) else (if q < 62056820 then (if q < 61991434 then (q == 61889046) else (if q < 62056242 then (q == 61991434) else (q == 62056242))) else (if q < 62321673 then (if q < 62319063 then (q == 62056820) else (q == 62319063)) else (if q < 62491771 then (q == 62321673) else (q == 62491771)))))) else (if q < 64081888 then (if q < 63334353 then (if q < 63069208 then (if q < 62738969 then (q == 62636581) else (if q < 63003822 then (q == 62738969) else (q == 63003822))) else (if q < 63072110 then (q == 63069208) else (if q < 63239306 then (q == 63072110) else (q == 63239306)))) else (if q < 63522896 then (if q < 63501549 then (q == 63334353) else (if q < 63504159 then (q == 63501549) else (q == 63504159))) else (if q < 63751357 then (if q < 63639714 then (q == 63522896) else (q == 63639714)) else (if q < 64080989 then (q == 63751357) else (q == 64080989))))) else (if q < 65263475 then (if q < 64338129 then (if q < 64084498 then (q == 64081888) else (if q < 64251694 then (q == 64084498) else (q == 64251694))) else (if q < 64970813 then (q == 64338129) else (if q < 65087631 then (q == 64970813) else (q == 65087631)))) else (if q < 65718348 then (if q < 65528906 then (q == 65263475) else (if q < 65606705 then (q == 65528906) else (q == 65606705))) else (if q < 66164798 then (if q < 65835166 then (q == 65718348) else (q == 65835166)) else (if q < 66276441 then (q == 66164798) else (q == 66276441))))))) else (if q < 71441439 then (if q < 68795201 then (if q < 67612715 then (if q < 67177186 then (if q < 66711392 then (q == 66619093) else (if q < 67054622 then (q == 66711392) else (q == 67054622))) else (if q < 67347284 then (q == 67177186) else (if q < 67458927 then (q == 67347284) else (q == 67458927)))) else (if q < 68067010 then (if q < 67802157 then (q == 67612715) else (if q < 68064400 then (q == 67802157) else (q == 68064400))) else (if q < 68360250 then (if q < 68359672 then (q == 68067010) else (q == 68359672)) else (if q < 68625103 then (q == 68360250) else (q == 68625103))))) else (if q < 69826326 then (if q < 69372638 then (if q < 68814545 then (q == 68795201) else (if q < 69144177 then (q == 68814545) else (q == 69144177))) else (if q < 69542736 then (q == 69372638) else (if q < 69807589 then (q == 69542736) else (q == 69807589)))) else (if q < 70555124 then (if q < 70258953 then (q == 69826326) else (if q < 70326663 then (q == 70258953) else (q == 70326663))) else (if q < 71274243 then (if q < 70592094 then (q == 70555124) else (q == 70592094)) else (if q < 71339629 then (q == 71274243) else (q == 71339629)))))) else (if q < 74889514 then (if q < 72922523 then (if q < 72021778 then (if q < 71774580 then (q == 71441439) else (if q < 71910135 then (q == 71774580) else (q == 71910135))) else (if q < 72342762 then (q == 72021778) else (if q < 72522115 then (q == 72342762) else (q == 72522115)))) else (if q < 73525248 then (if q < 73355150 then (q == 72922523) else (if q < 73358052 then (q == 73355150) else (q == 73358052))) else (if q < 74370440 then (if q < 74105587 then (q == 73525248) else (q == 74105587)) else (if q < 74537636 then (q == 74370440) else (q == 74537636))))) else (if q < 77084966 then (if q < 76004290 then (if q < 75117975 then (q == 74889514) else (if q < 75322141 then (q == 75117975) else (q == 75322141))) else (if q < 76337431 then (q == 76004290) else (if q < 76504627 then (q == 76337431) else (q == 76504627)))) else (if q < 81067478 then (if q < 78088099 then (q == 77084966) else (if q < 79100487 then (q == 78088099) else (q == 79100487))) else (if q < 82808057 then (if q < 81625571 then (q == 81067478) else (q == 81625571)) else (if q < 87370908 then (q == 82808057) else (q == 87370908)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 241599926 30085745 hit4) (upCost.drop 0) 4 75335812 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 34) 3 87370908 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 34) 2 64981619 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 33) 3 87370908 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 34) 3 87370908 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 34) 3 87370908 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 33) 2 65003538 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 32) 3 87370908 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 33) 3 87370908 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 33) 3 87370908 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 32) 2 65015982 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 31) 3 87370908 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 32) 3 87370908 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 32) 3 87370908 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 31) 2 65059948 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 30) 3 87370908 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 31) 3 87370908 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 31) 3 87370908 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 30) 2 65095399 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 29) 3 87370908 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 30) 3 87370908 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 30) 3 87370908 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 29) 2 65159082 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 28) 3 87370908 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 29) 3 87370908 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 29) 3 87370908 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 28) 2 65266528 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 27) 3 87370908 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 28) 3 87370908 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 28) 3 87370908 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 27) 2 65331241 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 26) 3 87370908 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 27) 3 87370908 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 27) 3 87370908 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 26) 2 65366618 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 25) 3 87370908 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 26) 3 87370908 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 26) 3 87370908 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 25) 2 65443821 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 24) 3 87370908 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 25) 3 87370908 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 25) 3 87370908 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 24) 2 65485815 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 23) 3 87370908 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 24) 3 87370908 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 24) 3 87370908 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 23) 2 65577020 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 22) 3 87370908 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 23) 3 87370908 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 23) 3 87370908 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 22) 2 65981592 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 21) 3 87370908 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 22) 3 87370908 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 22) 3 87370908 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 21) 2 66124739 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 20) 3 87370908 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 21) 3 87370908 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 21) 3 87370908 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 20) 2 66365470 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 19) 3 87370908 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 20) 3 87370908 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 20) 3 87370908 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 19) 2 66453077 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 18) 3 87370908 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 19) 3 87370908 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 19) 3 87370908 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 18) 2 66951341 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 17) 3 87370908 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 18) 3 87370908 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 18) 3 87370908 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 17) 2 67063846 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 16) 3 87370908 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 17) 3 87370908 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 17) 3 87370908 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 16) 2 67429211 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 15) 3 87370908 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 16) 3 87370908 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 16) 3 87370908 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 15) 2 67838955 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 14) 3 87370908 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 3 87370908 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 3 87370908 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 15) 2 68138474 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 15) 1 48606521 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 14) 2 68138474 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 68138474 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 68138474 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 13) 3 87370908 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 3 87370908 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 3 87370908 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 15) 2 68629927 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 15) 1 49097974 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 14) 2 68629927 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 68629927 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 68629927 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 14) 1 49397493 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 13) 2 68629927 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 68629927 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 68629927 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 12) 3 87370908 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 3 87370908 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 3 87370908 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 15) 2 69175263 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 15) 1 49643310 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 14) 2 69175263 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 69175263 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 69175263 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 14) 1 49942829 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 13) 2 69175263 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 69175263 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 69175263 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 13) 1 50434282 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 12) 2 69175263 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 69175263 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 69175263 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 11) 3 87370908 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 3 87370908 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 3 87370908 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 15) 2 69369669 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 15) 1 49837716 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 14) 2 69369669 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 69369669 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 69369669 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 14) 1 50137235 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 13) 2 69369669 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 69369669 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 69369669 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 13) 1 50628688 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 12) 2 69369669 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 69369669 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 69369669 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 12) 1 51174024 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 11) 2 69369669 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 69369669 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 69369669 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 10) 3 87370908 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 3 87370908 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 3 87370908 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 15) 2 70442920 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 15) 1 50910967 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 14) 2 70442920 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 70442920 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 70442920 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 14) 1 51210486 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 13) 2 70442920 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 70442920 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 70442920 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 13) 1 51701939 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 12) 2 70442920 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 70442920 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 70442920 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 12) 1 52247275 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 11) 2 70442920 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 70442920 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 70442920 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 11) 1 52441681 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 10) 2 70442920 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 70442920 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 70442920 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 9) 3 87370908 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 3 87370908 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 3 87370908 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 15) 2 70678856 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 15) 1 51146903 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 14) 2 70678856 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 70678856 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 70678856 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 14) 1 51446422 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 13) 2 70678856 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 70678856 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 70678856 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 13) 1 51937875 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 12) 2 70678856 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 70678856 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 70678856 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 12) 1 52483211 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 11) 2 70678856 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 70678856 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 70678856 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 11) 1 52677617 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 10) 2 70678856 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 70678856 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 70678856 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 10) 1 53750868 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 9) 2 70678856 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 70678856 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 70678856 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 8) 3 87370908 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 3 87370908 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 3 87370908 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 15) 2 71173233 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 15) 1 51641280 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 14) 2 71173233 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 71173233 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 71173233 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 14) 1 51940799 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 13) 2 71173233 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 71173233 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 71173233 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 13) 1 52432252 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 12) 2 71173233 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 71173233 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 71173233 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 12) 1 52977588 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 11) 2 71173233 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 71173233 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 71173233 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 11) 1 53171994 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 10) 2 71173233 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 71173233 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 71173233 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 10) 1 54245245 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 9) 2 71173233 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 71173233 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 71173233 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 9) 1 54481181 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 8) 2 71173233 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 71173233 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 71173233 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 7) 3 87370908 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 3 87370908 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 3 87370908 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 15) 2 71431986 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 15) 1 51900033 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 14) 2 71431986 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 71431986 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 71431986 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 14) 1 52199552 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 13) 2 71431986 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 71431986 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 71431986 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 13) 1 52691005 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 12) 2 71431986 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 71431986 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 71431986 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 12) 1 53236341 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 11) 2 71431986 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 71431986 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 71431986 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 11) 1 53430747 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 10) 2 71431986 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 71431986 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 71431986 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 10) 1 54503998 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 9) 2 71431986 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 71431986 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 71431986 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 9) 1 54739934 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 8) 2 71431986 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 71431986 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 71431986 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 8) 1 55234311 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 7) 2 71431986 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 71431986 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 71431986 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 6) 3 87370908 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 3 87370908 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 3 87370908 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 15) 2 73156487 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 15) 1 53624534 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 14) 2 73156487 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 73156487 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 73156487 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 14) 1 53924053 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 13) 2 73156487 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 73156487 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 73156487 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 13) 1 54415506 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 12) 2 73156487 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 73156487 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 73156487 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 12) 1 54960842 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 11) 2 73156487 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 73156487 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 73156487 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 11) 1 55155248 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 10) 2 73156487 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 73156487 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 73156487 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 10) 1 56228499 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 9) 2 73156487 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 73156487 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 73156487 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 9) 1 56464435 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 8) 2 73156487 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 73156487 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 73156487 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 8) 1 56958812 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 7) 2 73156487 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 73156487 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 73156487 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 7) 1 57217565 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 6) 2 73156487 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 73156487 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 73156487 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 5) 3 87370908 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 3 87370908 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 3 87370908 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 15) 2 75201712 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 15) 1 55669759 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 14) 2 75201712 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 75201712 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 75201712 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 14) 1 55969278 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 13) 2 75201712 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 75201712 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 75201712 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 13) 1 56460731 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 12) 2 75201712 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 75201712 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 75201712 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 12) 1 57006067 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 11) 2 75201712 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 75201712 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 75201712 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 11) 1 57200473 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 10) 2 75201712 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 75201712 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 75201712 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 10) 1 58273724 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 9) 2 75201712 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 75201712 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 75201712 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 9) 1 58509660 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 8) 2 75201712 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 75201712 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 75201712 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 8) 1 59004037 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 7) 2 75201712 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 75201712 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 75201712 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 7) 1 59262790 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 6) 2 75201712 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 75201712 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 75201712 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 6) 1 60987291 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 5) 2 75201712 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 75201712 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 75201712 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 4) 3 87370908 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 3 87370908 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 3 87370908 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 15) 2 75961147 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 15) 1 56429194 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 14) 2 75961147 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 75961147 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 75961147 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 14) 1 56728713 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 13) 2 75961147 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 75961147 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 75961147 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 13) 1 57220166 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 12) 2 75961147 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 75961147 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 75961147 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 12) 1 57765502 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 11) 2 75961147 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 75961147 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 75961147 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 11) 1 57959908 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 10) 2 75961147 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 75961147 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 75961147 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 10) 1 59033159 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 9) 2 75961147 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 75961147 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 75961147 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 9) 1 59269095 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 8) 2 75961147 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 75961147 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 75961147 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 8) 1 59763472 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 7) 2 75961147 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 75961147 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 75961147 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 7) 1 60022225 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 6) 2 75961147 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 75961147 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 75961147 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 6) 1 61746726 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 5) 2 75961147 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 75961147 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 75961147 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 5) 1 63791951 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 4) 2 75961147 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 75961147 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 75961147 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 3) 3 87370908 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 3 87370908 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 3 87370908 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 15) 2 76356233 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 15) 1 56824280 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 14) 2 76356233 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 76356233 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 14) 1 57123799 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 13) 2 76356233 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 76356233 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 13) 1 57615252 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 12) 2 76356233 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 76356233 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 12) 1 58160588 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 11) 2 76356233 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 76356233 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 11) 1 58354994 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 10) 2 76356233 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 76356233 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 10) 1 59428245 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 9) 2 76356233 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 76356233 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 9) 1 59664181 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 8) 2 76356233 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 76356233 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 8) 1 60158558 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 7) 2 76356233 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 76356233 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 7) 1 60417311 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 6) 2 76356233 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 76356233 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 6) 1 62141812 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 5) 2 76356233 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 76356233 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 5) 1 64187037 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 4) 2 76356233 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 76356233 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 4) 1 64946472 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 3) 2 76356233 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 76356233 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 76356233 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 2) 3 87370908 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 3 87370908 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 3 87370908 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 15) 2 77178054 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 15) 1 57646101 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 14) 2 77178054 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 77178054 10192854
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 14) 1 57945620 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 13) 2 77178054 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 77178054 10192854
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 13) 1 58437073 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 12) 2 77178054 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 77178054 10192854
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 12) 1 58982409 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 11) 2 77178054 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 77178054 10192854
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 11) 1 59176815 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 10) 2 77178054 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 77178054 10192854
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 10) 1 60250066 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 9) 2 77178054 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 77178054 10192854
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 9) 1 60486002 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 8) 2 77178054 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 77178054 10192854
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 8) 1 60980379 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 7) 2 77178054 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 77178054 10192854
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 7) 1 61239132 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 6) 2 77178054 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 77178054 10192854
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 6) 1 62963633 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 5) 2 77178054 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 77178054 10192854
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 5) 1 65008858 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 4) 2 77178054 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 77178054 10192854
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 4) 1 65768293 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 3) 2 77178054 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 77178054 10192854
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 3) 1 66163379 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 2) 2 77178054 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 77178054 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 77178054 10192854
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk248 : scan (hit4) (downCost.drop 1) 3 87370908 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 3 87370908 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 3 87370908 0
    (by decide) (by decide) down4Chunk220 down4Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk249 : scan (hit4) (downCost.drop 15) 2 78492692 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk250 : scan (hit4) (downCost.drop 15) 1 58960739 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk251 : scan (hit4) (downCost.drop 14) 2 78492692 8878216 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 78492692 8878216
    (by decide) (by decide) down4Chunk249 down4Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk252 : scan (hit4) (downCost.drop 14) 1 59260258 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk253 : scan (hit4) (downCost.drop 13) 2 78492692 8878216 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 78492692 8878216
    (by decide) (by decide) down4Chunk251 down4Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk254 : scan (hit4) (downCost.drop 13) 1 59751711 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk255 : scan (hit4) (downCost.drop 12) 2 78492692 8878216 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 78492692 8878216
    (by decide) (by decide) down4Chunk253 down4Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk256 : scan (hit4) (downCost.drop 12) 1 60297047 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk257 : scan (hit4) (downCost.drop 11) 2 78492692 8878216 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 78492692 8878216
    (by decide) (by decide) down4Chunk255 down4Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk258 : scan (hit4) (downCost.drop 11) 1 60491453 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk259 : scan (hit4) (downCost.drop 10) 2 78492692 8878216 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 78492692 8878216
    (by decide) (by decide) down4Chunk257 down4Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk260 : scan (hit4) (downCost.drop 10) 1 61564704 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk261 : scan (hit4) (downCost.drop 9) 2 78492692 8878216 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 78492692 8878216
    (by decide) (by decide) down4Chunk259 down4Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk262 : scan (hit4) (downCost.drop 9) 1 61800640 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk263 : scan (hit4) (downCost.drop 8) 2 78492692 8878216 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 78492692 8878216
    (by decide) (by decide) down4Chunk261 down4Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk264 : scan (hit4) (downCost.drop 8) 1 62295017 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk265 : scan (hit4) (downCost.drop 7) 2 78492692 8878216 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 78492692 8878216
    (by decide) (by decide) down4Chunk263 down4Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk266 : scan (hit4) (downCost.drop 7) 1 62553770 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk267 : scan (hit4) (downCost.drop 6) 2 78492692 8878216 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 78492692 8878216
    (by decide) (by decide) down4Chunk265 down4Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk268 : scan (hit4) (downCost.drop 6) 1 64278271 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk269 : scan (hit4) (downCost.drop 5) 2 78492692 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 78492692 8878216
    (by decide) (by decide) down4Chunk267 down4Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk270 : scan (hit4) (downCost.drop 5) 1 66323496 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk271 : scan (hit4) (downCost.drop 4) 2 78492692 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 78492692 8878216
    (by decide) (by decide) down4Chunk269 down4Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk272 : scan (hit4) (downCost.drop 4) 1 67082931 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk273 : scan (hit4) (downCost.drop 3) 2 78492692 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 78492692 8878216
    (by decide) (by decide) down4Chunk271 down4Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk274 : scan (hit4) (downCost.drop 3) 1 67478017 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk275 : scan (hit4) (downCost.drop 2) 2 78492692 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 78492692 8878216
    (by decide) (by decide) down4Chunk273 down4Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk276 : scan (hit4) (downCost.drop 2) 1 68299838 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk277 : scan (hit4) (downCost.drop 1) 2 78492692 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 78492692 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 78492692 8878216
    (by decide) (by decide) down4Chunk275 down4Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 87370908 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 3 87370908 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 3 87370908 0
    (by decide) (by decide) down4Chunk248 down4Chunk277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 241599926 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 241599926 105421557 3 4 30085745 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := SparseExchangePoints.answer
