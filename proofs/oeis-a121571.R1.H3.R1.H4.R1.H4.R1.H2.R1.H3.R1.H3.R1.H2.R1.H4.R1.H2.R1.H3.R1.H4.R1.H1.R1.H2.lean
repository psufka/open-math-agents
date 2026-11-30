import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def hit4 (q : ℕ) : Bool := (if q < 31051678 then (if q < 24365372 then (if q < 21768869 then (if q < 20398483 then (if q < 19731688 then (if q < 19474548 then (if q < 19200563 then (if q < 19141975 then (if q < 19115737 then (q == 19074405) else (if q < 19123274 then (q == 19115737) else (q == 19123274))) else (if q < 19144916 then (q == 19141975) else (if q < 19170144 then (q == 19144916) else (q == 19170144)))) else (if q < 19315715 then (if q < 19251292 then (q == 19200563) else (if q < 19252216 then (q == 19251292) else (q == 19252216))) else (if q < 19465416 then (if q < 19385517 then (q == 19315715) else (q == 19385517)) else (if q < 19465994 then (q == 19465416) else (q == 19465994))))) else (if q < 19642643 then (if q < 19583250 then (if q < 19475447 then (q == 19474548) else (if q < 19516145 then (q == 19475447) else (q == 19516145))) else (if q < 19595446 then (q == 19583250) else (if q < 19635325 then (q == 19595446) else (q == 19635325)))) else (if q < 19683341 then (if q < 19645253 then (q == 19642643) else (if q < 19663990 then (q == 19645253) else (q == 19663990))) else (if q < 19700068 then (if q < 19683919 then (q == 19683341) else (q == 19683919)) else (if q < 19707089 then (q == 19700068) else (q == 19707089)))))) else (if q < 20063250 then (if q < 19840390 then (if q < 19823907 then (if q < 19780808 then (q == 19731688) else (if q < 19802521 then (q == 19780808) else (q == 19802521))) else (if q < 19834789 then (q == 19823907) else (if q < 19839491 then (q == 19834789) else (q == 19839491)))) else (if q < 19920289 then (if q < 19916780 then (q == 19840390) else (if q < 19917679 then (q == 19916780) else (q == 19917679))) else (if q < 19956309 then (if q < 19948772 then (q == 19920289) else (q == 19948772)) else (if q < 19999751 then (q == 19956309) else (q == 19999751))))) else (if q < 20222083 then (if q < 20133052 then (if q < 20067952 then (q == 20063250) else (if q < 20118870 then (q == 20067952) else (q == 20118870))) else (if q < 20153539 then (if q < 20135662 then (q == 20133052) else (q == 20135662)) else (if q < 20212951 then (q == 20153539) else (q == 20212951)))) else (if q < 20263680 then (if q < 20238050 then (q == 20222083) else (if q < 20249921 then (q == 20238050) else (q == 20249921))) else (if q < 20342981 then (if q < 20265182 then (q == 20263680) else (q == 20265182)) else (if q < 20392882 then (q == 20342981) else (q == 20392882))))))) else (if q < 21165927 then (if q < 20765736 then (if q < 20605224 then (if q < 20479223 then (if q < 20467846 then (q == 20398483) else (if q < 20478382 then (q == 20467846) else (q == 20478382))) else (if q < 20586383 then (q == 20479223) else (if q < 20587026 then (q == 20586383) else (q == 20587026)))) else (if q < 20657034 then (if q < 20607834 then (q == 20605224) else (if q < 20648480 then (q == 20607834) else (q == 20648480))) else (if q < 20699209 then (if q < 20696307 then (q == 20657034) else (q == 20696307)) else (if q < 20703844 then (q == 20699209) else (q == 20703844))))) else (if q < 21021977 then (if q < 20901074 then (if q < 20866405 then (q == 20765736) else (if q < 20882554 then (q == 20866405) else (q == 20882554))) else (if q < 20997456 then (if q < 20932070 then (q == 20901074) else (q == 20932070)) else (if q < 21000264 then (q == 20997456) else (q == 21000264)))) else (if q < 21111907 then (if q < 21072586 then (q == 21021977) else (if q < 21099266 then (q == 21072586) else (q == 21099266))) else (if q < 21138795 then (if q < 21131258 then (q == 21111907) else (q == 21131258)) else (if q < 21149995 then (q == 21138795) else (q == 21149995)))))) else (if q < 21505213 then (if q < 21336528 then (if q < 21282706 then (if q < 21228725 then (q == 21165927) else (if q < 21250438 then (q == 21228725) else (q == 21250438))) else (if q < 21333918 then (q == 21282706) else (if q < 21336025 then (q == 21333918) else (q == 21336025)))) else (if q < 21404569 then (if q < 21355369 then (q == 21336528) else (if q < 21364697 then (q == 21355369) else (q == 21364697))) else (if q < 21447668 then (if q < 21432407 then (q == 21404569) else (q == 21432407)) else (if q < 21483136 then (q == 21447668) else (q == 21483136))))) else (if q < 21660868 then (if q < 21580969 then (if q < 21558357 then (q == 21505213) else (if q < 21575368 then (q == 21558357) else (q == 21575368))) else (if q < 21602316 then (if q < 21598771 then (q == 21580969) else (q == 21598771)) else (if q < 21650332 then (q == 21602316) else (q == 21650332)))) else (if q < 21679605 then (if q < 21667059 then (q == 21660868) else (if q < 21670000 then (q == 21667059) else (q == 21670000))) else (if q < 21719134 then (if q < 21711597 then (q == 21679605) else (q == 21711597)) else (if q < 21747799 then (q == 21719134) else (q == 21747799)))))))) else (if q < 23098249 then (if q < 22516404 then (if q < 22030241 then (if q < 21913462 then (if q < 21840799 then (if q < 21769512 then (q == 21768869) else (if q < 21790898 then (q == 21769512) else (q == 21790898))) else (if q < 21878793 then (q == 21840799) else (if q < 21886330 then (q == 21878793) else (q == 21886330)))) else (if q < 21934474 then (if q < 21915763 then (q == 21913462) else (if q < 21923300 then (q == 21915763) else (q == 21923300))) else (if q < 22010042 then (if q < 22000589 then (q == 21934474) else (q == 22000589)) else (if q < 22012652 then (q == 22010042) else (q == 22012652))))) else (if q < 22230671 then (if q < 22083560 then (if q < 22034943 then (q == 22030241) else (if q < 22053141 then (q == 22034943) else (q == 22053141))) else (if q < 22151761 then (if q < 22112232 then (q == 22083560) else (q == 22112232)) else (if q < 22179942 then (q == 22151761) else (q == 22179942)))) else (if q < 22348413 then (if q < 22305892 then (q == 22230671) else (if q < 22346306 then (q == 22305892) else (q == 22346306))) else (if q < 22349208 then (if q < 22348991 then (q == 22348413) else (q == 22348991)) else (if q < 22445373 then (q == 22349208) else (q == 22445373)))))) else (if q < 22760187 then (if q < 22597912 then (if q < 22547183 then (if q < 22519014 then (q == 22516404) else (if q < 22520503 then (q == 22519014) else (q == 22520503))) else (if q < 22570745 then (q == 22547183) else (if q < 22588334 then (q == 22570745) else (q == 22588334)))) else (if q < 22670835 then (if q < 22605449 then (q == 22597912) else (if q < 22663298 then (q == 22605449) else (q == 22663298))) else (if q < 22687699 then (if q < 22679447 then (q == 22670835) else (q == 22679447)) else (if q < 22740843 then (q == 22687699) else (q == 22740843))))) else (if q < 22852486 then (if q < 22799777 then (if q < 22781257 then (q == 22760187) else (if q < 22781835 then (q == 22781257) else (q == 22781835))) else (if q < 22803286 then (if q < 22800676 then (q == 22799777) else (q == 22800676)) else (if q < 22849545 then (q == 22803286) else (q == 22849545)))) else (if q < 23012977 then (if q < 22933078 then (q == 22852486) else (if q < 22935688 then (q == 22933078) else (q == 22935688))) else (if q < 23023285 then (if q < 23015879 then (q == 23012977) else (q == 23015879)) else (if q < 23095948 then (q == 23023285) else (q == 23095948))))))) else (if q < 23686125 then (if q < 23352984 then (if q < 23217429 then (if q < 23132918 then (if q < 23105786 then (q == 23098249) else (if q < 23127522 then (q == 23105786) else (q == 23127522))) else (if q < 23183075 then (q == 23132918) else (if q < 23195716 then (q == 23183075) else (q == 23195716)))) else (if q < 23294718 then (if q < 23233804 then (q == 23217429) else (if q < 23268038 then (q == 23233804) else (q == 23268038))) else (if q < 23334247 then (if q < 23318280 then (q == 23294718) else (q == 23318280)) else (if q < 23345447 then (q == 23334247) else (q == 23345447))))) else (if q < 23531477 then (if q < 23448506 then (if q < 23361379 then (q == 23352984) else (if q < 23361596 then (q == 23361379) else (q == 23361596))) else (if q < 23488378 then (if q < 23457959 then (q == 23448506) else (q == 23457959)) else (if q < 23528792 then (q == 23488378) else (q == 23528792)))) else (if q < 23627859 then (if q < 23565762 then (q == 23531477) else (if q < 23617837 then (q == 23565762) else (q == 23617837))) else (if q < 23682580 then (if q < 23678588 then (q == 23627859) else (q == 23678588)) else (if q < 23683223 then (q == 23682580) else (q == 23683223)))))) else (if q < 23982263 then (if q < 23815067 then (if q < 23763414 then (if q < 23753231 then (q == 23686125) else (if q < 23753809 then (q == 23753231) else (q == 23753809))) else (if q < 23770820 then (q == 23763414) else (if q < 23794223 then (q == 23770820) else (q == 23794223)))) else (if q < 23861933 then (if q < 23845784 then (q == 23815067) else (if q < 23853321 then (q == 23845784) else (q == 23853321))) else (if q < 23948368 then (if q < 23880453 then (q == 23861933) else (q == 23880453)) else (if q < 23964321 then (q == 23948368) else (q == 23964321))))) else (if q < 24204595 then (if q < 24118174 then (if q < 24028267 then (q == 23982263) else (if q < 24115564 then (q == 24028267) else (q == 24115564))) else (if q < 24195463 then (if q < 24118752 then (q == 24118174) else (q == 24118752)) else (if q < 24196041 then (q == 24195463) else (q == 24196041)))) else (if q < 24246192 then (if q < 24205494 then (q == 24204595) else (if q < 24208104 then (q == 24205494) else (q == 24208104))) else (if q < 24313297 then (if q < 24247694 then (q == 24246192) else (q == 24247694)) else (if q < 24315404 then (q == 24313297) else (q == 24315404))))))))) else (if q < 27470890 then (if q < 25898876 then (if q < 25208429 then (if q < 24766197 then (if q < 24543865 then (if q < 24460894 then (if q < 24380995 then (q == 24365372) else (if q < 24430115 then (q == 24380995) else (q == 24430115))) else (if q < 24500766 then (q == 24460894) else (if q < 24537736 then (q == 24500766) else (q == 24537736)))) else (if q < 24681721 then (if q < 24562602 then (q == 24543865) else (if q < 24630992 then (q == 24562602) else (q == 24630992))) else (if q < 24698513 then (if q < 24695903 then (q == 24681721) else (q == 24695903)) else (if q < 24748248 then (q == 24698513) else (q == 24748248))))) else (if q < 24936295 then (if q < 24865066 then (if q < 24775802 then (q == 24766197) else (if q < 24800901 then (q == 24775802) else (q == 24800901))) else (if q < 24865709 then (q == 24865066) else (if q < 24883586 then (q == 24865709) else (q == 24883586)))) else (if q < 24995229 then (if q < 24976709 then (q == 24936295) else (if q < 24979968 then (q == 24976709) else (q == 24979968))) else (if q < 25128530 then (if q < 25062939 then (q == 24995229) else (q == 25062939)) else (if q < 25131140 then (q == 25128530) else (q == 25131140)))))) else (if q < 25563481 then (if q < 25328587 then (if q < 25285271 then (if q < 25211331 then (q == 25208429) else (if q < 25219885 then (q == 25211331) else (q == 25219885))) else (if q < 25301238 then (q == 25285271) else (if q < 25328370 then (q == 25301238) else (q == 25328370)))) else (if q < 25429256 then (if q < 25378527 then (q == 25328587) else (if q < 25387081 then (q == 25378527) else (q == 25387081))) else (if q < 25445405 then (if q < 25430180 then (q == 25429256) else (q == 25430180)) else (if q < 25495783 then (q == 25445405) else (q == 25495783))))) else (if q < 25694109 then (if q < 25643380 then (if q < 25584828 then (q == 25563481) else (if q < 25612601 then (q == 25584828) else (q == 25612601))) else (if q < 25652512 then (if q < 25649571 then (q == 25643380) else (q == 25649571)) else (if q < 25662117 then (q == 25652512) else (q == 25662117)))) else (if q < 25761214 then (if q < 25701646 then (q == 25694109) else (if q < 25720222 then (q == 25701646) else (q == 25720222))) else (if q < 25878032 then (if q < 25813289 then (q == 25761214) else (q == 25813289)) else (if q < 25895974 then (q == 25878032) else (q == 25895974))))))) else (if q < 26570846 then (if q < 26288404 then (if q < 26138219 then (if q < 25995258 then (if q < 25948683 then (q == 25898876) else (if q < 25967420 then (q == 25948683) else (q == 25967420))) else (if q < 26010519 then (q == 25995258) else (if q < 26066072 then (q == 26010519) else (q == 26066072)))) else (if q < 26162454 then (if q < 26142921 then (q == 26138219) else (if q < 26143820 then (q == 26142921) else (q == 26143820))) else (if q < 26213183 then (if q < 26177715 then (q == 26162454) else (q == 26177715)) else (if q < 26223719 then (q == 26213183) else (q == 26223719))))) else (if q < 26397106 then (if q < 26331503 then (if q < 26311016 then (q == 26288404) else (if q < 26313626 then (q == 26311016) else (q == 26313626))) else (if q < 26332363 then (if q < 26331720 then (q == 26331503) else (q == 26331720)) else (if q < 26390915 then (q == 26332363) else (q == 26390915)))) else (if q < 26441644 then (if q < 26400047 then (q == 26397106) else (if q < 26427885 then (q == 26400047) else (q == 26427885))) else (if q < 26467757 then (if q < 26449181 then (q == 26441644) else (q == 26449181)) else (if q < 26510856 then (q == 26467757) else (q == 26510856)))))) else (if q < 27079038 then (if q < 26832057 then (if q < 26733188 then (if q < 26646411 then (q == 26570846) else (if q < 26661959 then (q == 26646411) else (q == 26661959))) else (if q < 26742793 then (q == 26733188) else (if q < 26771276 then (q == 26742793) else (q == 26771276)))) else (if q < 26911264 then (if q < 26834998 then (q == 26832057) else (if q < 26890456 then (q == 26834998) else (q == 26890456))) else (if q < 27060518 then (if q < 26943700 then (q == 26911264) else (q == 26943700)) else (if q < 27078460 then (q == 27060518) else (q == 27078460))))) else (if q < 27303694 then (if q < 27110034 then (if q < 27079255 then (q == 27079038) else (if q < 27081865 then (q == 27079255) else (q == 27081865))) else (if q < 27250550 then (if q < 27175420 then (q == 27110034) else (q == 27175420)) else (if q < 27300792 then (q == 27250550) else (q == 27300792)))) else (if q < 27344108 then (if q < 27325407 then (q == 27303694) else (if q < 27343891 then (q == 27325407) else (q == 27343891))) else (if q < 27412396 then (if q < 27409494 then (q == 27344108) else (q == 27409494)) else (if q < 27415337 then (q == 27412396) else (q == 27415337)))))))) else (if q < 29045451 then (if q < 28219193 then (if q < 27780280 then (if q < 27639958 then (if q < 27582533 then (if q < 27513989 then (q == 27470890) else (if q < 27579592 then (q == 27513989) else (q == 27579592))) else (if q < 27586136 then (q == 27582533) else (if q < 27610371 then (q == 27586136) else (q == 27610371)))) else (if q < 27668637 then (if q < 27658799 then (q == 27639958) else (if q < 27661100 then (q == 27658799) else (q == 27661100))) else (if q < 27745926 then (if q < 27736321 then (q == 27668637) else (q == 27736321)) else (if q < 27753332 then (q == 27745926) else (q == 27753332))))) else (if q < 27953762 then (if q < 27857569 then (if q < 27844445 then (q == 27780280) else (if q < 27845023 then (q == 27844445) else (q == 27845023))) else (if q < 27897098 then (if q < 27862965 then (q == 27857569) else (q == 27862965)) else (if q < 27915674 then (q == 27897098) else (q == 27915674)))) else (if q < 28091426 then (if q < 28051229 then (q == 27953762) else (if q < 28072942 then (q == 28051229) else (q == 28072942))) else (if q < 28094328 then (if q < 28091643 then (q == 28091426) else (q == 28091643)) else (if q < 28190710 then (q == 28094328) else (q == 28190710)))))) else (if q < 28527172 then (if q < 28357906 then (if q < 28316082 then (if q < 28226730 then (q == 28219193) else (if q < 28261524 then (q == 28226730) else (q == 28261524))) else (if q < 28333671 then (q == 28316082) else (if q < 28338373 then (q == 28333671) else (q == 28338373)))) else (if q < 28424784 then (if q < 28408635 then (q == 28357906) else (if q < 28416172 then (q == 28408635) else (q == 28416172))) else (if q < 28483856 then (if q < 28483278 then (q == 28424784) else (q == 28483278)) else (if q < 28526377 then (q == 28483856) else (q == 28526377))))) else (if q < 28822444 then (if q < 28678415 then (if q < 28545114 then (q == 28527172) else (if q < 28591980 then (q == 28545114) else (q == 28591980))) else (if q < 28748709 then (if q < 28681025 then (q == 28678415) else (q == 28681025)) else (if q < 28758314 then (q == 28748709) else (q == 28758314)))) else (if q < 28918807 then (if q < 28857411 then (q == 28822444) else (if q < 28878255 then (q == 28857411) else (q == 28878255))) else (if q < 28974265 then (if q < 28966728 then (q == 28918807) else (q == 28966728)) else (if q < 29027509 then (q == 28974265) else (q == 29027509))))))) else (if q < 30039897 then (if q < 29496244 then (if q < 29273912 then (if q < 29193843 then (if q < 29063617 then (q == 29045451) else (if q < 29106716 then (q == 29063617) else (q == 29106716))) else (if q < 29239118 then (q == 29193843) else (if q < 29267783 then (q == 29239118) else (q == 29267783)))) else (if q < 29401679 then (if q < 29310882 then (q == 29273912) else (if q < 29311099 then (q == 29310882) else (q == 29311099))) else (if q < 29427917 then (if q < 29409216 then (q == 29401679) else (q == 29409216)) else (if q < 29428560 then (q == 29427917) else (q == 29428560))))) else (if q < 29864089 then (if q < 29539560 then (if q < 29499146 then (q == 29496244) else (if q < 29520859 then (q == 29499146) else (q == 29520859))) else (if q < 29625790 then (if q < 29606949 then (q == 29539560) else (q == 29606949)) else (if q < 29666342 then (q == 29625790) else (q == 29666342)))) else (if q < 29941378 then (if q < 29869192 then (q == 29864089) else (if q < 29931195 then (q == 29869192) else (q == 29931195))) else (if q < 29986653 then (if q < 29949932 then (q == 29941378) else (q == 29949932)) else (if q < 29993031 then (q == 29986653) else (q == 29993031)))))) else (if q < 30511534 then (if q < 30175452 then (if q < 30126332 then (if q < 30058417 then (q == 30039897) else (if q < 30058634 then (q == 30058417) else (q == 30058634))) else (if q < 30149214 then (q == 30126332) else (if q < 30156751 then (q == 30149214) else (q == 30156751)))) else (if q < 30421604 then (if q < 30206231 then (q == 30175452) else (if q < 30283073 then (q == 30206231) else (q == 30283073))) else (if q < 30450269 then (if q < 30422182 then (q == 30421604) else (q == 30422182)) else (if q < 30493368 then (q == 30450269) else (q == 30493368))))) else (if q < 30740566 then (if q < 30628923 then (if q < 30616727 then (q == 30511534) else (if q < 30619337 then (q == 30616727) else (q == 30619337))) else (if q < 30715700 then (if q < 30678730 then (q == 30628923) else (q == 30678730)) else (if q < 30725305 then (q == 30715700) else (q == 30725305)))) else (if q < 30873867 then (if q < 30789435 then (q == 30740566) else (if q < 30872968 then (q == 30789435) else (q == 30872968))) else (if q < 30953766 then (if q < 30876477 then (q == 30873867) else (q == 30876477)) else (if q < 31030608 then (q == 30953766) else (q == 31030608)))))))))) else (if q < 41162419 then (if q < 35519482 then (if q < 33154831 then (if q < 32145384 then (if q < 31623369 then (if q < 31394908 then (if q < 31206109 then (if q < 31073707 then (q == 31051678) else (if q < 31169139 then (q == 31073707) else (q == 31169139))) else (if q < 31240903 then (q == 31206109) else (if q < 31283398 then (q == 31240903) else (q == 31283398)))) else (if q < 31463235 then (if q < 31397849 then (q == 31394908) else (if q < 31434570 then (q == 31397849) else (q == 31434570))) else (if q < 31604668 then (if q < 31506551 then (q == 31463235) else (q == 31506551)) else (if q < 31622470 then (q == 31604668) else (q == 31622470))))) else (if q < 31953001 then (if q < 31801823 then (if q < 31641311 then (q == 31623369) else (if q < 31799213 then (q == 31641311) else (q == 31799213))) else (if q < 31888258 then (q == 31801823) else (if q < 31898186 then (q == 31888258) else (q == 31898186)))) else (if q < 32055454 then (if q < 31953644 then (q == 31953001) else (if q < 32033741 then (q == 31953644) else (q == 32033741))) else (if q < 32076840 then (if q < 32064644 then (q == 32055454) else (q == 32064644)) else (if q < 32142443 then (q == 32076840) else (q == 32142443)))))) else (if q < 32700536 then (if q < 32407296 then (if q < 32320885 then (if q < 32173222 then (q == 32145384) else (if q < 32316183 then (q == 32173222) else (q == 32316183))) else (if q < 32370005 then (q == 32320885) else (if q < 32388595 then (q == 32370005) else (q == 32388595)))) else (if q < 32516613 then (if q < 32465884 then (q == 32407296) else (if q < 32478525 then (q == 32465884) else (q == 32478525))) else (if q < 32635793 then (if q < 32617056 then (q == 32516613) else (q == 32617056)) else (if q < 32645721 then (q == 32635793) else (q == 32645721))))) else (if q < 32956777 then (if q < 32804956 then (if q < 32703146 then (q == 32700536) else (if q < 32731315 then (q == 32703146) else (q == 32731315))) else (if q < 32920757 then (if q < 32824375 then (q == 32804956) else (q == 32824375)) else (if q < 32949240 then (q == 32920757) else (q == 32949240)))) else (if q < 33068420 then (if q < 32965389 then (q == 32956777) else (if q < 33046129 then (q == 32965389) else (q == 33046129))) else (if q < 33135487 then (if q < 33089228 then (q == 33068420) else (q == 33089228)) else (if q < 33136130 then (q == 33135487) else (q == 33136130))))))) else (if q < 34250906 then (if q < 33836763 then (if q < 33503371 then (if q < 33401561 then (if q < 33247130 then (q == 33154831) else (if q < 33385295 then (q == 33247130) else (q == 33385295))) else (if q < 33478850 then (q == 33401561) else (if q < 33481658 then (q == 33478850) else (q == 33481658)))) else (if q < 33590360 then (if q < 33552491 then (q == 33503371) else (if q < 33589461 then (q == 33552491) else (q == 33589461))) else (if q < 33712924 then (if q < 33608302 then (q == 33590360) else (q == 33608302)) else (if q < 33817922 then (q == 33712924) else (q == 33817922))))) else (if q < 34083710 then (if q < 33913801 then (if q < 33883022 then (q == 33836763) else (if q < 33885632 then (q == 33883022) else (q == 33885632))) else (if q < 33969165 then (if q < 33964530 then (q == 33913801) else (q == 33964530)) else (if q < 33972067 then (q == 33969165) else (q == 33972067)))) else (if q < 34147875 then (if q < 34131726 then (q == 34083710) else (if q < 34139263 then (q == 34131726) else (q == 34139263))) else (if q < 34166395 then (if q < 34148453 then (q == 34147875) else (q == 34148453)) else (if q < 34229193 then (q == 34166395) else (q == 34229193)))))) else (if q < 34932380 then (if q < 34601849 then (if q < 34494046 then (if q < 34336996 then (q == 34250906) else (if q < 34404694 then (q == 34336996) else (q == 34404694))) else (if q < 34584047 then (q == 34494046) else (if q < 34599239 then (q == 34584047) else (q == 34599239)))) else (if q < 34712065 then (if q < 34602748 then (q == 34601849) else (if q < 34661336 then (q == 34602748) else (q == 34661336))) else (if q < 34771947 then (if q < 34719602 then (q == 34712065) else (q == 34719602)) else (if q < 34895410 then (q == 34771947) else (q == 34895410))))) else (if q < 35160841 then (if q < 35013120 then (if q < 34984455 then (q == 34932380) else (if q < 35000408 then (q == 34984455) else (q == 35000408))) else (if q < 35151651 then (if q < 35056219 then (q == 35013120) else (q == 35056219)) else (if q < 35152229 then (q == 35151651) else (q == 35152229)))) else (if q < 35348881 then (if q < 35241581 then (q == 35160841) else (if q < 35330939 then (q == 35241581) else (q == 35330939))) else (if q < 35352286 then (if q < 35349384 then (q == 35348881) else (q == 35349384)) else (if q < 35417082 then (q == 35352286) else (q == 35417082)))))))) else (if q < 37977177 then (if q < 36753699 then (if q < 36114866 then (if q < 35731990 then (if q < 35614312 then (if q < 35571213 then (q == 35519482) else (if q < 35587180 then (q == 35571213) else (q == 35587180))) else (if q < 35614529 then (q == 35614312) else (if q < 35679915 then (q == 35614529) else (q == 35679915)))) else (if q < 35784913 then (if q < 35781725 then (q == 35731990) else (if q < 35784335 then (q == 35781725) else (q == 35784335))) else (if q < 35936156 then (if q < 35803754 then (q == 35784913) else (q == 35803754)) else (if q < 36047156 then (q == 35936156) else (q == 36047156))))) else (if q < 36364674 then (if q < 36334715 then (if q < 36164617 then (q == 36114866) else (if q < 36167519 then (q == 36164617) else (q == 36167519))) else (if q < 36361847 then (if q < 36343327 then (q == 36334715) else (q == 36343327)) else (if q < 36362064 then (q == 36361847) else (q == 36362064)))) else (if q < 36599568 then (if q < 36461037 then (q == 36364674) else (if q < 36531870 then (q == 36461037) else (q == 36531870))) else (if q < 36683048 then (if q < 36618305 then (q == 36599568) else (q == 36618305)) else (if q < 36685658 then (q == 36683048) else (q == 36685658)))))) else (if q < 37229642 then (if q < 36967399 then (if q < 36797301 then (if q < 36794691 then (q == 36753699) else (if q < 36796798 then (q == 36794691) else (q == 36796798))) else (if q < 36862401 then (q == 36797301) else (if q < 36951446 then (q == 36862401) else (q == 36951446)))) else (if q < 37118642 then (if q < 37019130 then (q == 36967399) else (if q < 37028735 then (q == 37019130) else (q == 37028735))) else (if q < 37179907 then (if q < 37127832 then (q == 37118642) else (q == 37127832)) else (if q < 37208572 then (q == 37179907) else (q == 37208572))))) else (if q < 37695436 then (if q < 37384073 then (if q < 37347103 then (q == 37229642) else (if q < 37367807 then (q == 37347103) else (q == 37367807))) else (if q < 37461362 then (if q < 37433193 then (q == 37384073) else (q == 37433193)) else (if q < 37544333 then (q == 37461362) else (q == 37544333)))) else (if q < 37766665 then (if q < 37698338 then (q == 37695436) else (if q < 37698981 then (q == 37698338) else (q == 37698981))) else (if q < 37865534 then (if q < 37809981 then (q == 37766665) else (q == 37809981)) else (if q < 37868144 then (q == 37865534) else (q == 37868144))))))) else (if q < 39334798 then (if q < 38643848 then (if q < 38201616 then (if q < 38115342 then (if q < 37979787 then (q == 37977177) else (if q < 38066222 then (q == 37979787) else (q == 38066222))) else (if q < 38130965 then (q == 38115342) else (if q < 38131608 then (q == 38130965) else (q == 38131608)))) else (if q < 38448483 then (if q < 38310318 then (q == 38201616) else (if q < 38445873 then (q == 38310318) else (q == 38445873))) else (if q < 38566559 then (if q < 38476652 then (q == 38448483) else (q == 38476652)) else (if q < 38615679 then (q == 38566559) else (q == 38615679))))) else (if q < 38881110 then (if q < 38710726 then (if q < 38694577 then (q == 38643848) else (if q < 38702114 then (q == 38694577) else (q == 38702114))) else (if q < 38877922 then (if q < 38813757 then (q == 38710726) else (q == 38813757)) else (if q < 38878500 then (q == 38877922) else (q == 38878500)))) else (if q < 39146898 then (if q < 38949151 then (q == 38881110) else (if q < 39143353 then (q == 38949151) else (q == 39143353))) else (if q < 39313451 then (if q < 39224187 then (q == 39146898) else (q == 39224187)) else (if q < 39314094 then (q == 39313451) else (q == 39314094)))))) else (if q < 40325839 then (if q < 39892891 then (if q < 39662427 then (if q < 39458261 then (q == 39334798) else (if q < 39563259 then (q == 39458261) else (q == 39563259))) else (if q < 39714502 then (q == 39662427) else (if q < 39890888 then (q == 39714502) else (q == 39890888)))) else (if q < 40060986 then (if q < 39893790 then (q == 39892891) else (if q < 39911732 then (q == 39893790) else (q == 39911732))) else (if q < 40082333 then (if q < 40063596 then (q == 40060986) else (q == 40063596)) else (if q < 40150031 then (q == 40082333) else (q == 40150031))))) else (if q < 40897566 then (if q < 40347186 then (if q < 40344359 then (q == 40325839) else (if q < 40344576 then (q == 40344359) else (q == 40344576))) else (if q < 40677717 then (if q < 40640426 then (q == 40347186) else (q == 40640426)) else (if q < 40844913 then (q == 40677717) else (q == 40844913)))) else (if q < 41073374 then (if q < 40905279 then (q == 40897566) else (if q < 40906178 then (q == 40905279) else (q == 40906178))) else (if q < 41094721 then (if q < 41075377 then (q == 41073374) else (q == 41075377)) else (if q < 41110344 then (q == 41094721) else (q == 41110344))))))))) else (if q < 49346405 then (if q < 45067722 then (if q < 42989088 then (if q < 42087765 then (if q < 41652814 then (if q < 41425252 then (if q < 41316550 then (q == 41162419) else (if q < 41359649 then (q == 41316550) else (q == 41359649))) else (if q < 41526845 then (q == 41425252) else (if q < 41530250 then (q == 41526845) else (q == 41530250)))) else (if q < 41792493 then (if q < 41681493 then (q == 41652814) else (if q < 41749177 then (q == 41681493) else (q == 41749177))) else (if q < 41857879 then (if q < 41822912 then (q == 41792493) else (q == 41822912)) else (if q < 41909954 then (q == 41857879) else (q == 41909954))))) else (if q < 42540028 then (if q < 42239586 then (if q < 42088343 then (q == 42087765) else (if q < 42107184 then (q == 42088343) else (q == 42107184))) else (if q < 42428385 then (if q < 42292830 then (q == 42239586) else (q == 42292830)) else (if q < 42430995 then (q == 42428385) else (q == 42430995)))) else (if q < 42835300 then (if q < 42542638 then (q == 42540028) else (if q < 42764467 then (q == 42542638) else (q == 42764467))) else (if q < 42873169 then (if q < 42872270 then (q == 42835300) else (q == 42872270)) else (if q < 42931663 then (q == 42873169) else (q == 42931663)))))) else (if q < 43876302 then (if q < 43270829 then (if q < 43129410 then (if q < 43040365 then (q == 42989088) else (if q < 43100731 then (q == 43040365) else (q == 43100731))) else (if q < 43178530 then (q == 43129410) else (if q < 43206699 then (q == 43178530) else (q == 43206699)))) else (if q < 43512002 then (if q < 43422072 then (q == 43270829) else (if q < 43440773 then (q == 43422072) else (q == 43440773))) else (if q < 43687503 then (if q < 43619805 then (q == 43512002) else (q == 43619805)) else (if q < 43736623 then (q == 43687503) else (q == 43736623))))) else (if q < 44623837 then (if q < 44171574 then (if q < 43876945 then (q == 43876302) else (if q < 44054756 then (q == 43876945) else (q == 44054756))) else (if q < 44435038 then (if q < 44283217 then (q == 44171574) else (q == 44283217)) else (if q < 44622938 then (q == 44435038) else (q == 44622938)))) else (if q < 44869989 then (if q < 44626447 then (q == 44623837) else (if q < 44802291 then (q == 44626447) else (q == 44802291))) else (if q < 44919109 then (if q < 44888690 then (q == 44869989) else (q == 44888690)) else (if q < 44956079 then (q == 44919109) else (q == 44956079))))))) else (if q < 47253341 then (if q < 46138565 then (if q < 45638228 then (if q < 45617524 then (if q < 45184540 then (q == 45067722) else (if q < 45407764 then (q == 45184540) else (q == 45407764))) else (if q < 45635326 then (q == 45617524) else (if q < 45636225 then (q == 45635326) else (q == 45636225)))) else (if q < 45965857 then (if q < 45703614 then (q == 45638228) else (if q < 45805424 then (q == 45703614) else (q == 45805424))) else (if q < 46070855 then (if q < 45968467 then (q == 45965857) else (q == 45968467)) else (if q < 46089696 then (q == 46070855) else (q == 46089696))))) else (if q < 46818390 then (if q < 46385763 then (if q < 46250208 then (q == 46138565) else (if q < 46367026 then (q == 46250208) else (q == 46367026))) else (if q < 46716002 then (if q < 46650616 then (q == 46385763) else (q == 46650616)) else (if q < 46817812 then (q == 46716002) else (q == 46817812)))) else (if q < 47083243 then (if q < 46855681 then (q == 46818390) else (if q < 46886100 then (q == 46855681) else (q == 46886100))) else (if q < 47150953 then (if q < 47148343 then (q == 47083243) else (q == 47148343)) else (if q < 47151531 then (q == 47150953) else (q == 47151531)))))) else (if q < 48163919 then (if q < 47719135 then (if q < 47494514 then (if q < 47398151 then (q == 47253341) else (if q < 47413774 then (q == 47398151) else (q == 47413774))) else (if q < 47602317 then (q == 47494514) else (if q < 47603216 then (q == 47602317) else (q == 47603216)))) else (if q < 47898488 then (if q < 47830778 then (q == 47719135) else (if q < 47833680 then (q == 47830778) else (q == 47833680))) else (if q < 48000876 then (if q < 47984923 then (q == 47898488) else (q == 47984923)) else (if q < 48161309 then (q == 48000876) else (q == 48161309))))) else (if q < 48784803 then (if q < 48417550 then (if q < 48265729 then (q == 48163919) else (if q < 48334017 then (q == 48265729) else (q == 48334017))) else (if q < 48617607 then (if q < 48596260 then (q == 48417550) else (q == 48596260)) else (if q < 48734425 then (q == 48617607) else (q == 48734425)))) else (if q < 49013264 then (if q < 48846068 then (q == 48784803) else (if q < 48901621 then (q == 48846068) else (q == 48901621))) else (if q < 49167052 then (if q < 49050234 then (q == 49013264) else (q == 49050234)) else (if q < 49343795 then (q == 49167052) else (q == 49343795)))))))) else (if q < 55989556 then (if q < 52143821 then (if q < 50701416 then (if q < 49797769 then (if q < 49481960 then (if q < 49365142 then (q == 49346405) else (if q < 49432840 then (q == 49365142) else (q == 49432840))) else (if q < 49600036 then (q == 49481960) else (if q < 49686126 then (q == 49600036) else (q == 49686126)))) else (if q < 50232720 then (if q < 49914587 then (q == 49797769) else (if q < 50180375 then (q == 49914587) else (q == 50180375))) else (if q < 50368275 then (if q < 50349538 then (q == 50232720) else (q == 50349538)) else (if q < 50698514 then (q == 50368275) else (q == 50698514))))) else (if q < 51380663 then (if q < 50929877 then (if q < 50813059 then (q == 50701416) else (if q < 50868612 then (q == 50813059) else (q == 50868612))) else (if q < 51097073 then (if q < 50980255 then (q == 50929877) else (q == 50980255)) else (if q < 51134043 then (q == 51097073) else (q == 51134043)))) else (if q < 51713804 then (if q < 51448951 then (q == 51380663) else (if q < 51711194 then (q == 51448951) else (q == 51711194))) else (if q < 51881000 then (if q < 51816192 then (q == 51713804) else (q == 51816192)) else (if q < 51881578 then (q == 51881000) else (q == 51881578)))))) else (if q < 53464472 then (if q < 52893966 then (if q < 52461339 then (if q < 52146431 then (q == 52143821) else (if q < 52316529 then (q == 52146431) else (q == 52316529))) else (if q < 52563727 then (q == 52461339) else (if q < 52828580 then (q == 52563727) else (q == 52828580)))) else (if q < 53159111 then (if q < 52896868 then (q == 52893966) else (if q < 53064064 then (q == 52896868) else (q == 53064064))) else (if q < 53328917 then (if q < 53326307 then (q == 53159111) else (q == 53326307)) else (if q < 53347654 then (q == 53328917) else (q == 53347654))))) else (if q < 54795571 then (if q < 53906646 then (if q < 53576115 then (q == 53464472) else (if q < 53905747 then (q == 53576115) else (q == 53905747))) else (if q < 54076452 then (if q < 53909256 then (q == 53906646) else (q == 53909256)) else (if q < 54162887 then (q == 54076452) else (q == 54162887)))) else (if q < 55353664 then (if q < 54912389 then (q == 54795571) else (if q < 55088233 then (q == 54912389) else (q == 55088233))) else (if q < 55543106 then (if q < 55431463 then (q == 55353664) else (q == 55431463)) else (if q < 55659924 then (q == 55543106) else (q == 55659924))))))) else (if q < 61164387 then (if q < 58185008 then (if q < 57172042 then (if q < 56536150 then (if q < 56101199 then (q == 55989556) else (if q < 56443851 then (q == 56101199) else (q == 56443851))) else (if q < 56879380 then (q == 56536150) else (if q < 57001944 then (q == 56879380) else (q == 57001944)))) else (if q < 57626915 then (if q < 57283685 then (q == 57172042) else (if q < 57437473 then (q == 57283685) else (q == 57437473))) else (if q < 57891768 then (if q < 57889158 then (q == 57626915) else (q == 57889158)) else (if q < 58184430 then (q == 57891768) else (q == 58184430))))) else (if q < 59632347 then (if q < 58639303 then (if q < 58449861 then (q == 58185008) else (if q < 58619959 then (q == 58449861) else (q == 58619959))) else (if q < 59197396 then (if q < 58968935 then (q == 58639303) else (q == 58968935)) else (if q < 59367494 then (q == 59197396) else (q == 59367494)))) else (if q < 60151421 then (if q < 59651084 then (q == 59632347) else (if q < 60083711 then (q == 59651084) else (q == 60083711))) else (if q < 60416852 then (if q < 60379882 then (q == 60151421) else (q == 60379882)) else (if q < 61099001 then (q == 60416852) else (q == 61099001)))))) else (if q < 64362394 then (if q < 62346873 then (if q < 61734893 then (if q < 61266197 then (q == 61164387) else (if q < 61599338 then (q == 61266197) else (q == 61599338))) else (if q < 61846536 then (q == 61734893) else (if q < 62167520 then (q == 61846536) else (q == 62167520)))) else (if q < 63182810 then (if q < 62747281 then (q == 62346873) else (if q < 63179908 then (q == 62747281) else (q == 63179908))) else (if q < 63930345 then (if q < 63350006 then (q == 63182810) else (q == 63350006)) else (if q < 64195198 then (q == 63930345) else (q == 64195198))))) else (if q < 66909724 then (if q < 65146899 then (if q < 64714272 then (q == 64362394) else (if q < 64942733 then (q == 64714272) else (q == 64942733))) else (if q < 66162189 then (if q < 65829048 then (q == 65146899) else (q == 65829048)) else (if q < 66329385 then (q == 66162189) else (q == 66329385)))) else (if q < 70892236 then (if q < 67912857 then (q == 66909724) else (if q < 68925245 then (q == 67912857) else (q == 68925245))) else (if q < 72632815 then (if q < 71450329 then (q == 70892236) else (q == 71450329)) else (if q < 77195666 then (q == 72632815) else (q == 77195666)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 251775168 19071070 hit4) (upCost.drop 0) 4 76175245 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 15) 2 77195666 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 15) 1 57663713 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 14) 2 77195666 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 77195666 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 77195666 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 14) 1 57963232 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 13) 2 77195666 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 77195666 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 77195666 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 1 58454685 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 12) 2 77195666 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 77195666 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 77195666 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 1 59000021 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 2 77195666 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 77195666 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 77195666 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 11) 1 59194427 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 10) 2 77195666 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 77195666 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 77195666 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 10) 1 60267678 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 9) 2 77195666 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 77195666 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 77195666 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 9) 1 60503614 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 8) 2 77195666 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 77195666 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 77195666 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 8) 1 60997991 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 7) 2 77195666 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 77195666 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 77195666 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 7) 1 61256744 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 6) 2 77195666 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 77195666 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 77195666 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 6) 1 62981245 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 5) 2 77195666 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 77195666 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 77195666 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 5) 1 65026470 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 4) 2 77195666 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 77195666 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 77195666 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 4) 1 65785905 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 3) 2 77195666 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 77195666 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 77195666 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 3) 1 66180991 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 2) 2 77195666 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 77195666 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 77195666 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 2) 1 67002812 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 1) 2 77195666 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 77195666 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 77195666 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 1) 1 68317450 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 77195666 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 2 77195666 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 2 77195666 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 251775168 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 251775168 95246315 2 4 19071070 18050649 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := SparseExchangePoints.answer
