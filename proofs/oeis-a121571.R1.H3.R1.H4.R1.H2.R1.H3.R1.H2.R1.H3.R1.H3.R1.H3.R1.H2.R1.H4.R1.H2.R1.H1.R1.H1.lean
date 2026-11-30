import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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


private def downCost : List ℕ := [460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893]
private def queries : List ℕ := [203558415,203755684,204189487,204214524,204726258,204770821,205531130,206271853,206357657,206365193,208123027,208281705,208467305,208477302,209077266,209337036,210005376,210661485,211546880,212989424,214166731,214914266]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+74792972 := by decide +kernel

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
private def hit6Block0 (q : ℕ) : Bool := (if q < 17703650 then (if q < 17562858 then (if q < 17469271 then (if q < 17417462 then (if q < 17388795 then (q == 17382743) else (if q < 17391644 then (q == 17388795) else (q == 17391644))) else (if q < 17423633 then (q == 17417462) else (if q < 17424998 then (q == 17423633) else (q == 17424998)))) else (if q < 17510191 then (if q < 17483070 then (q == 17469271) else (if q < 17500727 then (q == 17483070) else (q == 17500727))) else (if q < 17519462 then (q == 17510191) else (if q < 17548466 then (q == 17519462) else (q == 17548466))))) else (if q < 17660199 then (if q < 17598613 then (if q < 17574395 then (q == 17562858) else (if q < 17584392 then (q == 17574395) else (q == 17584392))) else (if q < 17598657 then (q == 17598613) else (if q < 17604208 then (q == 17598657) else (q == 17604208)))) else (if q < 17695608 then (if q < 17667735 then (q == 17660199) else (if q < 17683403 then (q == 17667735) else (q == 17683403))) else (if q < 17697118 then (q == 17695608) else (if q < 17697795 then (q == 17697118) else (q == 17697795)))))) else (if q < 17858383 then (if q < 17747923 then (if q < 17712298 then (if q < 17707460 then (q == 17703650) else (if q < 17711246 then (q == 17707460) else (q == 17711246))) else (if q < 17725072 then (q == 17712298) else (if q < 17745799 then (q == 17725072) else (q == 17745799)))) else (if q < 17779188 then (if q < 17751172 then (q == 17747923) else (if q < 17765962 then (q == 17751172) else (q == 17765962))) else (if q < 17832565 then (q == 17779188) else (if q < 17841510 then (q == 17832565) else (q == 17841510))))) else (if q < 17981515 then (if q < 17937866 then (if q < 17860009 then (q == 17858383) else (if q < 17913448 then (q == 17860009) else (q == 17913448))) else (if q < 17940532 then (q == 17937866) else (if q < 17944623 then (q == 17940532) else (q == 17944623)))) else (if q < 18034989 then (if q < 18010898 then (q == 17981515) else (if q < 18025732 then (q == 18010898) else (q == 18025732))) else (if q < 18037963 then (q == 18034989) else (if q < 18038852 then (q == 18037963) else (q == 18038852)))))))
private def hit6Block1 (q : ℕ) : Bool := (if q < 18320735 then (if q < 18166300 then (if q < 18123466 then (if q < 18112699 then (if q < 18072126 then (q == 18049798) else (if q < 18092291 then (q == 18072126) else (q == 18092291))) else (if q < 18114002 then (q == 18112699) else (if q < 18119375 then (q == 18114002) else (q == 18119375)))) else (if q < 18139179 then (if q < 18125380 then (q == 18123466) else (if q < 18133463 then (q == 18125380) else (q == 18133463))) else (if q < 18141263 then (q == 18139179) else (if q < 18141892 then (q == 18141263) else (q == 18141892))))) else (if q < 18257726 then (if q < 18209270 then (if q < 18175571 then (q == 18166300) else (if q < 18184356 then (q == 18175571) else (q == 18184356))) else (if q < 18216806 then (q == 18209270) else (if q < 18250969 then (q == 18216806) else (q == 18250969)))) else (if q < 18267723 then (if q < 18260317 then (q == 18257726) else (if q < 18266997 then (q == 18260317) else (q == 18266997))) else (if q < 18271666 then (q == 18267723) else (if q < 18310393 then (q == 18271666) else (q == 18310393)))))) else (if q < 18537607 then (if q < 18446566 then (if q < 18435297 then (if q < 18351743 then (q == 18320735) else (if q < 18404032 then (q == 18351743) else (q == 18404032))) else (if q < 18436569 then (q == 18435297) else (if q < 18444126 then (q == 18436569) else (q == 18444126)))) else (if q < 18472607 then (if q < 18454995 then (q == 18446566) else (if q < 18465795 then (q == 18454995) else (q == 18465795))) else (if q < 18495458 then (q == 18472607) else (if q < 18526723 then (q == 18495458) else (q == 18526723))))) else (if q < 18580100 then (if q < 18559135 then (if q < 18543774 then (q == 18537607) else (if q < 18551599 then (q == 18543774) else (q == 18551599))) else (if q < 18569557 then (q == 18559135) else (if q < 18575695 then (q == 18569557) else (q == 18575695)))) else (if q < 18600732 then (if q < 18593975 then (q == 18580100) else (if q < 18596641 then (q == 18593975) else (q == 18596641))) else (if q < 18678034 then (q == 18600732) else (if q < 18685401 then (q == 18678034) else (q == 18685401)))))))
private def hit6Block2 (q : ℕ) : Bool := (if q < 18964341 then (if q < 18836712 then (if q < 18754538 then (if q < 18722597 then (if q < 18694072 then (q == 18686536) else (if q < 18705907 then (q == 18694072) else (q == 18705907))) else (if q < 18728235 then (q == 18722597) else (if q < 18733427 then (q == 18728235) else (q == 18733427)))) else (if q < 18789572 then (if q < 18775712 then (q == 18754538) else (if q < 18779575 then (q == 18775712) else (q == 18779575))) else (if q < 18797333 then (q == 18789572) else (if q < 18798001 then (q == 18797333) else (q == 18798001))))) else (if q < 18872915 then (if q < 18867687 then (if q < 18861516 then (q == 18836712) else (if q < 18865379 then (q == 18861516) else (q == 18865379))) else (if q < 18869052 then (q == 18867687) else (if q < 18871001 then (q == 18869052) else (q == 18871001)))) else (if q < 18913835 then (if q < 18880998 then (q == 18872915) else (if q < 18888798 then (q == 18880998) else (q == 18888798))) else (if q < 18923106 then (q == 18913835) else (if q < 18923832 then (q == 18923106) else (q == 18923832)))))) else (if q < 19140339 then (if q < 19027730 then (if q < 19007852 then (if q < 18993197 then (q == 18964341) else (if q < 19005402 then (q == 18993197) else (q == 19005402))) else (if q < 19014532 then (q == 19007852) else (if q < 19022312 then (q == 19014532) else (q == 19022312)))) else (if q < 19112466 then (if q < 19032309 then (q == 19027730) else (if q < 19046530 then (q == 19032309) else (q == 19046530))) else (if q < 19127457 then (q == 19112466) else (if q < 19139662 then (q == 19127457) else (q == 19139662))))) else (if q < 19213330 then (if q < 19157029 then (if q < 19145712 then (q == 19140339) else (if q < 19151567 then (q == 19145712) else (q == 19151567))) else (if q < 19182832 then (q == 19157029) else (if q < 19193716 then (q == 19182832) else (q == 19193716)))) else (if q < 19231804 then (if q < 19223327 then (q == 19213330) else (if q < 19227105 then (q == 19223327) else (q == 19227105))) else (if q < 19256841 then (q == 19231804) else (if q < 19284054 then (q == 19256841) else (q == 19284054)))))))
private def hit6Block3 (q : ℕ) : Bool := (if q < 19620450 then (if q < 19448973 then (if q < 19341510 then (if q < 19306670 then (if q < 19299134 then (q == 19291309) else (if q < 19306300 then (q == 19299134) else (q == 19306300))) else (if q < 19320692 then (q == 19306670) else (if q < 19335872 then (q == 19320692) else (q == 19335872)))) else (if q < 19389536 then (if q < 19350181 then (q == 19341510) else (if q < 19383076 then (q == 19350181) else (q == 19383076))) else (if q < 19392540 then (q == 19389536) else (if q < 19425569 then (q == 19392540) else (q == 19425569))))) else (if q < 19527110 then (if q < 19480962 then (if q < 19453442 then (q == 19448973) else (if q < 19470132 then (q == 19453442) else (q == 19470132))) else (if q < 19482906 then (q == 19480962) else (if q < 19523796 then (q == 19482906) else (q == 19523796)))) else (if q < 19579467 then (if q < 19537107 then (q == 19527110) else (if q < 19561919 then (q == 19537107) else (q == 19561919))) else (if q < 19584247 then (q == 19579467) else (if q < 19589809 then (q == 19584247) else (q == 19589809)))))) else (if q < 19783566 then (if q < 19740732 then (if q < 19661537 then (if q < 19632273 then (q == 19620450) else (if q < 19649306 then (q == 19632273) else (q == 19649306))) else (if q < 19670641 then (q == 19661537) else (if q < 19714914 then (q == 19670641) else (q == 19714914)))) else (if q < 19768575 then (if q < 19752937 then (q == 19740732) else (if q < 19758310 then (q == 19752937) else (q == 19758310))) else (if q < 19769847 then (q == 19768575) else (if q < 19779844 then (q == 19769847) else (q == 19779844))))) else (if q < 19892043 then (if q < 19813138 then (if q < 19795797 then (q == 19783566) else (if q < 19808501 then (q == 19795797) else (q == 19808501))) else (if q < 19823291 then (q == 19813138) else (if q < 19883214 then (q == 19823291) else (q == 19883214)))) else (if q < 19974640 then (if q < 19893247 then (q == 19892043) else (if q < 19917338 then (q == 19893247) else (q == 19917338))) else (if q < 20023612 then (q == 19974640) else (if q < 20038844 then (q == 20023612) else (q == 20038844)))))))
private def hit6Block4 (q : ℕ) : Bool := (if q < 20451906 then (if q < 20235576 then (if q < 20137071 then (if q < 20083061 then (if q < 20048649 then (q == 20039185) else (if q < 20068227 then (q == 20048649) else (q == 20068227))) else (if q < 20096181 then (q == 20083061) else (if q < 20133318 then (q == 20096181) else (q == 20133318)))) else (if q < 20196508 then (if q < 20140075 then (q == 20137071) else (if q < 20182709 then (q == 20140075) else (q == 20182709))) else (if q < 20223629 then (q == 20196508) else (if q < 20230441 then (q == 20223629) else (q == 20230441))))) else (if q < 20328915 then (if q < 20316969 then (if q < 20245918 then (q == 20235576) else (if q < 20309433 then (q == 20245918) else (q == 20309433))) else (if q < 20317646 then (q == 20316969) else (if q < 20318918 then (q == 20317646) else (q == 20318918)))) else (if q < 20379808 then (if q < 20337344 then (q == 20328915) else (if q < 20371023 then (q == 20337344) else (q == 20371023))) else (if q < 20396841 then (q == 20379808) else (if q < 20409072 then (q == 20396841) else (q == 20409072)))))) else (if q < 20653970 then (if q < 20588256 then (if q < 20475647 then (if q < 20461361 then (q == 20451906) else (if q < 20462449 then (q == 20461361) else (q == 20462449))) else (if q < 20560383 then (q == 20475647) else (if q < 20573447 then (q == 20560383) else (q == 20573447)))) else (if q < 20626886 then (if q < 20604946 then (q == 20588256) else (if q < 20610584 then (q == 20604946) else (q == 20610584))) else (if q < 20630749 then (q == 20626886) else (if q < 20639578 then (q == 20630749) else (q == 20639578))))) else (if q < 20722175 then (if q < 20671244 then (if q < 20658061 then (q == 20653970) else (if q < 20661247 then (q == 20658061) else (q == 20661247))) else (if q < 20679721 then (q == 20671244) else (if q < 20704758 then (q == 20679721) else (q == 20704758)))) else (if q < 20751401 then (if q < 20739226 then (q == 20722175) else (if q < 20743865 then (q == 20739226) else (q == 20743865))) else (if q < 20763236 then (q == 20751401) else (if q < 20771147 then (q == 20763236) else (q == 20771147)))))))
private def hit6Block5 (q : ℕ) : Bool := (if q < 21216492 then (if q < 20985024 then (if q < 20928879 then (if q < 20806181 then (if q < 20789427 then (q == 20785564) else (if q < 20796184 then (q == 20789427) else (q == 20796184))) else (if q < 20836904 then (q == 20806181) else (if q < 20922708 then (q == 20836904) else (q == 20922708)))) else (if q < 20973755 then (if q < 20930244 then (q == 20928879) else (if q < 20971164 then (q == 20930244) else (q == 20971164))) else (if q < 20975027 then (q == 20973755) else (if q < 20981161 then (q == 20975027) else (q == 20981161))))) else (if q < 21108015 then (if q < 21056968 then (if q < 20993453 then (q == 20985024) else (if q < 21022011 then (q == 20993453) else (q == 21022011))) else (if q < 21064504 then (q == 21056968) else (if q < 21065181 then (q == 21064504) else (q == 21065181)))) else (if q < 21200854 then (if q < 21118558 then (q == 21108015) else (if q < 21188649 then (q == 21118558) else (q == 21188649))) else (if q < 21203041 then (q == 21200854) else (if q < 21208896 then (q == 21203041) else (q == 21208896)))))) else (if q < 21399974 then (if q < 21314170 then (if q < 21261055 then (if q < 21223182 then (q == 21216492) else (if q < 21251045 then (q == 21223182) else (q == 21251045))) else (if q < 21271208 then (q == 21261055) else (if q < 21307918 then (q == 21271208) else (q == 21307918)))) else (if q < 21352481 then (if q < 21335791 then (q == 21314170) else (if q < 21337301 then (q == 21335791) else (q == 21337301))) else (if q < 21365255 then (q == 21352481) else (if q < 21378284 then (q == 21365255) else (q == 21378284))))) else (if q < 21452293 then (if q < 21408782 then (if q < 21406145 then (q == 21399974) else (if q < 21407510 then (q == 21406145) else (q == 21407510))) else (if q < 21418779 then (q == 21408782) else (if q < 21427256 then (q == 21418779) else (q == 21427256)))) else (if q < 21516144 then (if q < 21486761 then (q == 21452293) else (if q < 21510771 then (q == 21486761) else (q == 21510771))) else (if q < 21530978 then (q == 21516144) else (if q < 21581125 then (q == 21530978) else (q == 21581125)))))))
private def hit6Block6 (q : ℕ) : Bool := (if q < 22233481 then (if q < 21964027 then (if q < 21840895 then (if q < 21678120 then (if q < 21665915 then (q == 21584988) else (if q < 21677779 then (q == 21665915) else (q == 21677779))) else (if q < 21721290 then (q == 21678120) else (if q < 21765563 then (q == 21721290) else (q == 21765563)))) else (if q < 21859150 then (if q < 21844758 then (q == 21840895) else (if q < 21856989 then (q == 21844758) else (q == 21856989))) else (if q < 21940543 then (q == 21859150) else (if q < 21950576 then (q == 21940543) else (q == 21950576))))) else (if q < 22096514 then (if q < 22018743 then (if q < 21993410 then (q == 21964027) else (if q < 22008590 then (q == 21993410) else (q == 22008590))) else (if q < 22021364 then (q == 22018743) else (if q < 22074803 then (q == 22021364) else (q == 22074803)))) else (if q < 22112790 then (if q < 22101887 then (q == 22096514) else (if q < 22105978 then (q == 22101887) else (q == 22105978))) else (if q < 22191782 then (q == 22112790) else (if q < 22199318 then (q == 22191782) else (q == 22199318)))))) else (if q < 22645585 then (if q < 22419081 then (if q < 22303247 then (if q < 22278513 then (q == 22233481) else (if q < 22292905 then (q == 22278513) else (q == 22292905))) else (if q < 22334255 then (q == 22303247) else (if q < 22378161 then (q == 22334255) else (q == 22378161)))) else (if q < 22509235 then (if q < 22428352 then (q == 22419081) else (if q < 22429078 then (q == 22428352) else (q == 22429078))) else (if q < 22513098 then (q == 22509235) else (if q < 22606685 then (q == 22513098) else (q == 22606685))))) else (if q < 22779845 then (if q < 22737050 then (if q < 22667913 then (q == 22645585) else (if q < 22688078 then (q == 22667913) else (q == 22688078))) else (if q < 22762087 then (q == 22737050) else (if q < 22768899 then (q == 22762087) else (q == 22768899)))) else (if q < 22847891 then (if q < 22822338 then (q == 22779845) else (if q < 22846756 then (q == 22822338) else (q == 22846756))) else (if q < 22849422 then (q == 22847891) else (if q < 22853513 then (q == 22849422) else (q == 22853513)))))))
private def hit6Block7 (q : ℕ) : Bool := (if q < 23398493 then (if q < 23165344 then (if q < 22990364 then (if q < 22946853 then (if q < 22863510 then (q == 22855427) else (if q < 22939317 then (q == 22863510) else (q == 22939317))) else (if q < 22958688 then (q == 22946853) else (if q < 22981016 then (q == 22958688) else (q == 22981016)))) else (if q < 23042353 then (if q < 23029042 then (q == 22990364) else (if q < 23032356 then (q == 23029042) else (q == 23032356))) else (if q < 23050782 then (q == 23042353) else (if q < 23125696 then (q == 23050782) else (q == 23125696))))) else (if q < 23273821 then (if q < 23175887 then (if q < 23166616 then (q == 23165344) else (if q < 23169207 then (q == 23166616) else (q == 23169207))) else (if q < 23176613 then (q == 23175887) else (if q < 23260633 then (q == 23176613) else (q == 23260633)))) else (if q < 23318384 then (if q < 23288812 then (q == 23273821) else (if q < 23301694 then (q == 23288812) else (q == 23301694))) else (if q < 23324022 then (q == 23318384) else (if q < 23393120 then (q == 23324022) else (q == 23393120)))))) else (if q < 23735449 then (if q < 23519619 then (if q < 23463474 then (if q < 23435613 then (q == 23398493) else (if q < 23435954 then (q == 23435613) else (q == 23435954))) else (if q < 23484585 then (q == 23463474) else (if q < 23509622 then (q == 23484585) else (q == 23509622)))) else (if q < 23602962 then (if q < 23544431 then (q == 23519619) else (if q < 23595426 then (q == 23544431) else (q == 23595426))) else (if q < 23642317 then (q == 23602962) else (if q < 23723244 then (q == 23642317) else (q == 23723244))))) else (if q < 23957152 then (if q < 23822892 then (if q < 23740822 then (q == 23735449) else (if q < 23776577 then (q == 23740822) else (q == 23776577))) else (if q < 23875759 then (q == 23822892) else (if q < 23902087 then (q == 23875759) else (q == 23902087)))) else (if q < 24049229 then (if q < 24021356 then (q == 23957152) else (if q < 24036347 then (q == 24021356) else (q == 24036347))) else (if q < 24050739 then (q == 24049229) else (if q < 24054602 then (q == 24050739) else (q == 24054602)))))))
private def hit6Block8 (q : ℕ) : Bool := (if q < 24911391 then (if q < 24498699 then (if q < 24301430 then (if q < 24119583 then (if q < 24078693 then (q == 24065919) else (if q < 24115830 then (q == 24078693) else (q == 24115830))) else (if q < 24135995 then (q == 24119583) else (if q < 24291966 then (q == 24135995) else (q == 24291966)))) else (if q < 24391584 then (if q < 24311427 then (q == 24301430) else (if q < 24379353 then (q == 24311427) else (q == 24379353))) else (if q < 24479001 then (q == 24391584) else (if q < 24488357 then (q == 24479001) else (q == 24488357))))) else (if q < 24819416 then (if q < 24704687 then (if q < 24570427 then (q == 24498699) else (if q < 24613261 then (q == 24570427) else (q == 24613261))) else (if q < 24721738 then (q == 24704687) else (if q < 24771939 then (q == 24721738) else (q == 24771939)))) else (if q < 24863365 then (if q < 24826228 then (q == 24819416) else (if q < 24841037 then (q == 24826228) else (q == 24841037))) else (if q < 24883530 then (q == 24863365) else (if q < 24905220 then (q == 24883530) else (q == 24905220)))))) else (if q < 25318303 then (if q < 25048965 then (if q < 24957539 then (if q < 24912756 then (q == 24911391) else (if q < 24932502 then (q == 24912756) else (q == 24932502))) else (if q < 24967536 then (q == 24957539) else (if q < 25047693 then (q == 24967536) else (q == 25047693)))) else (if q < 25183366 then (if q < 25058962 then (q == 25048965) else (if q < 25171161 then (q == 25058962) else (q == 25171161))) else (if q < 25226536 then (q == 25183366) else (if q < 25317962 then (q == 25226536) else (q == 25317962))))) else (if q < 25513836 then (if q < 25493283 then (if q < 25360796 then (q == 25318303) else (if q < 25469273 then (q == 25360796) else (q == 25469273))) else (if q < 25497146 then (q == 25493283) else (if q < 25498656 then (q == 25497146) else (q == 25498656)))) else (if q < 25567500 then (if q < 25519474 then (q == 25513836) else (if q < 25566951 then (q == 25519474) else (q == 25566951))) else (if q < 25652755 then (q == 25567500) else (if q < 25658926 then (q == 25652755) else (q == 25658926)))))))
private def hit6Block9 (q : ℕ) : Bool := (if q < 26829268 then (if q < 26216808 then (if q < 25918696 then (if q < 25715071 then (if q < 25703802 then (q == 25660291) else (if q < 25705074 then (q == 25703802) else (q == 25705074))) else (if q < 25827270 then (q == 25715071) else (if q < 25839501 then (q == 25827270) else (q == 25839501)))) else (if q < 25974071 then (if q < 25930901 then (q == 25918696) else (if q < 25933088 then (q == 25930901) else (q == 25933088))) else (if q < 26018344 then (q == 25974071) else (if q < 26111931 then (q == 26018344) else (q == 26111931))))) else (if q < 26574805 then (if q < 26315035 then (if q < 26246191 then (q == 26216808) else (if q < 26274145 then (q == 26246191) else (q == 26274145))) else (if q < 26360673 then (q == 26315035) else (if q < 26495610 then (q == 26360673) else (q == 26495610)))) else (if q < 26670590 then (if q < 26587036 then (q == 26574805) else (if q < 26589197 then (q == 26587036) else (q == 26589197))) else (if q < 26674453 then (q == 26670590) else (if q < 26765879 then (q == 26674453) else (q == 26765879)))))) else (if q < 27554475 then (if q < 27151719 then (if q < 27024865 then (if q < 26941200 then (q == 26829268) else (if q < 27014868 then (q == 26941200) else (q == 27014868))) else (if q < 27100672 then (q == 27024865) else (if q < 27108208 then (q == 27100672) else (q == 27108208)))) else (if q < 27381005 then (if q < 27243145 then (q == 27151719) else (if q < 27375632 then (q == 27243145) else (q == 27375632))) else (if q < 27418125 then (q == 27381005) else (if q < 27421988 then (q == 27418125) else (q == 27421988))))) else (if q < 27855743 then (if q < 27688735 then (if q < 27576803 then (q == 27554475) else (if q < 27624829 then (q == 27576803) else (q == 27624829))) else (if q < 27762403 then (q == 27688735) else (if q < 27772400 then (q == 27762403) else (q == 27772400)))) else (if q < 28031741 then (if q < 27884599 then (q == 27855743) else (if q < 27899254 then (q == 27884599) else (q == 27899254))) else (if q < 28037114 then (q == 28031741) else (if q < 28118507 then (q == 28037114) else (q == 28118507)))))))
private def hit6Block10 (q : ℕ) : Bool := (if q < 30000856 then (if q < 29209048 then (if q < 28731782 then (if q < 28552939 then (if q < 28372364 then (q == 28128540) else (q == 28372364)) else (if q < 28632134 then (q == 28552939) else (q == 28632134))) else (if q < 28823549 then (if q < 28784649 then (q == 28731782) else (q == 28784649)) else (if q < 28866042 then (q == 28823549) else (if q < 29024720 then (q == 28866042) else (q == 29024720))))) else (if q < 29479658 then (if q < 29220317 then (if q < 29210320 then (q == 29209048) else (q == 29210320)) else (if q < 29300474 then (q == 29220317) else (if q < 29479317 then (q == 29300474) else (q == 29479317)))) else (if q < 29613577 then (if q < 29571084 then (q == 29479658) else (q == 29571084)) else (if q < 29820281 then (q == 29613577) else (if q < 29956583 then (q == 29820281) else (q == 29956583)))))) else (if q < 31536987 then (if q < 30656965 then (if q < 30094443 then (if q < 30080051 then (q == 30000856) else (q == 30080051)) else (if q < 30227193 then (q == 30094443) else (q == 30227193))) else (if q < 30841978 then (if q < 30748391 then (q == 30656965) else (q == 30748391)) else (if q < 31404500 then (q == 30841978) else (if q < 31495926 then (q == 31404500) else (q == 31495926))))) else (if q < 33461829 then (if q < 32284522 then (if q < 32152035 then (q == 31536987) else (q == 32152035)) else (if q < 32289895 then (q == 32284522) else (if q < 32714294 then (q == 32289895) else (q == 32714294)))) else (if q < 34209364 then (if q < 33732439 then (q == 33461829) else (q == 33732439)) else (if q < 34909746 then (q == 34209364) else (if q < 35657281 then (q == 34909746) else (q == 35657281)))))))
private def hit6 (q : ℕ) : Bool := (if q < 20785564 then (if q < 18686536 then (if q < 18049798 then hit6Block0 q else hit6Block1 q) else (if q < 19291309 then hit6Block2 q else (if q < 20039185 then hit6Block3 q else hit6Block4 q))) else (if q < 24065919 then (if q < 21584988 then hit6Block5 q else (if q < 22855427 then hit6Block6 q else hit6Block7 q)) else (if q < 25660291 then hit6Block8 q else (if q < 28128540 then hit6Block9 q else hit6Block10 q))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 140121294 17374675 hit6) (upCost.drop 0) 6 57418297 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan hit6 (downCost.drop 2) 6 35657281 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan hit6 (downCost.drop 3) 5 33881835 1775446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan hit6 (downCost.drop 4) 4 31284568 4372713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan hit6 (downCost.drop 5) 3 28292215 7365066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan hit6 (downCost.drop 5) 2 24540427 11116854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan hit6 (downCost.drop 4) 3 28292215 7365066 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 3 28292215 7365066 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 3 28292215 7365066
    (by decide) (by decide) down6Chunk3 down6Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan hit6 (downCost.drop 3) 4 31284568 4372713 = false := by
  change scan hit6 (2992353 :: downCost.drop 4) 4 31284568 4372713 = false
  exact scan_reassemble hit6 2992353 (downCost.drop 4) 4 31284568 4372713
    (by decide) (by decide) down6Chunk2 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan hit6 (downCost.drop 2) 5 33881835 1775446 = false := by
  change scan hit6 (2597267 :: downCost.drop 3) 5 33881835 1775446 = false
  exact scan_reassemble hit6 2597267 (downCost.drop 3) 5 33881835 1775446
    (by decide) (by decide) down6Chunk1 down6Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan hit6 (downCost.drop 1) 6 35657281 0 = false := by
  change scan hit6 (1775446 :: downCost.drop 2) 6 35657281 0 = false
  exact scan_reassemble hit6 1775446 (downCost.drop 2) 6 35657281 0
    (by decide) (by decide) down6Chunk0 down6Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan hit6 (downCost.drop 3) 5 35196473 460808 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan hit6 (downCost.drop 4) 4 32599206 3058075 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan hit6 (downCost.drop 5) 3 29606853 6050428 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan hit6 (downCost.drop 5) 2 25855065 9802216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan hit6 (downCost.drop 4) 3 29606853 6050428 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 3 29606853 6050428 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 3 29606853 6050428
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan hit6 (downCost.drop 3) 4 32599206 3058075 = false := by
  change scan hit6 (2992353 :: downCost.drop 4) 4 32599206 3058075 = false
  exact scan_reassemble hit6 2992353 (downCost.drop 4) 4 32599206 3058075
    (by decide) (by decide) down6Chunk10 down6Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan hit6 (downCost.drop 2) 5 35196473 460808 = false := by
  change scan hit6 (2597267 :: downCost.drop 3) 5 35196473 460808 = false
  exact scan_reassemble hit6 2597267 (downCost.drop 3) 5 35196473 460808
    (by decide) (by decide) down6Chunk9 down6Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan hit6 (downCost.drop 4) 4 33421027 2236254 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan hit6 (downCost.drop 6) 3 30428674 5228607 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan hit6 (downCost.drop 6) 2 24631661 11025620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan hit6 (downCost.drop 5) 3 30428674 5228607 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 3 30428674 5228607 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 3 30428674 5228607
    (by decide) (by decide) down6Chunk17 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan hit6 (downCost.drop 5) 2 26676886 8980395 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan hit6 (downCost.drop 4) 3 30428674 5228607 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 3 30428674 5228607 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 3 30428674 5228607
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan hit6 (downCost.drop 3) 4 33421027 2236254 = false := by
  change scan hit6 (2992353 :: downCost.drop 4) 4 33421027 2236254 = false
  exact scan_reassemble hit6 2992353 (downCost.drop 4) 4 33421027 2236254
    (by decide) (by decide) down6Chunk16 down6Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan hit6 (downCost.drop 6) 3 30823760 4833521 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan hit6 (downCost.drop 6) 2 25026747 10630534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan hit6 (downCost.drop 5) 3 30823760 4833521 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 3 30823760 4833521 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 3 30823760 4833521
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan hit6 (downCost.drop 5) 2 27071972 8585309 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan hit6 (downCost.drop 4) 3 30823760 4833521 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 3 30823760 4833521 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 3 30823760 4833521
    (by decide) (by decide) down6Chunk25 down6Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan hit6 (downCost.drop 9) 2 27831407 7825874 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan hit6 (downCost.drop 9) 1 19556763 16100518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan hit6 (downCost.drop 8) 2 27831407 7825874 = false := by
  change scan hit6 (8274644 :: downCost.drop 9) 2 27831407 7825874 = false
  exact scan_reassemble hit6 8274644 (downCost.drop 9) 2 27831407 7825874
    (by decide) (by decide) down6Chunk28 down6Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan hit6 (downCost.drop 8) 1 20051140 15606141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan hit6 (downCost.drop 7) 2 27831407 7825874 = false := by
  change scan hit6 (7780267 :: downCost.drop 8) 2 27831407 7825874 = false
  exact scan_reassemble hit6 7780267 (downCost.drop 8) 2 27831407 7825874
    (by decide) (by decide) down6Chunk30 down6Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan hit6 (downCost.drop 7) 1 20309893 15347388 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan hit6 (downCost.drop 6) 2 27831407 7825874 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 2 27831407 7825874 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 2 27831407 7825874
    (by decide) (by decide) down6Chunk32 down6Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan hit6 (downCost.drop 6) 1 22034394 13622887 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan hit6 (downCost.drop 5) 2 27831407 7825874 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 2 27831407 7825874 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 2 27831407 7825874
    (by decide) (by decide) down6Chunk34 down6Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan hit6 (downCost.drop 5) 1 24079619 11577662 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan hit6 (downCost.drop 4) 2 27831407 7825874 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 2 27831407 7825874 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 2 27831407 7825874
    (by decide) (by decide) down6Chunk36 down6Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan hit6 (downCost.drop 3) 3 30823760 4833521 = false := by
  change scan hit6 (2992353 :: downCost.drop 4) 3 30823760 4833521 = false
  exact scan_reassemble hit6 2992353 (downCost.drop 4) 3 30823760 4833521
    (by decide) (by decide) down6Chunk27 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan hit6 (downCost.drop 2) 4 33421027 2236254 = false := by
  change scan hit6 (2597267 :: downCost.drop 3) 4 33421027 2236254 = false
  exact scan_reassemble hit6 2597267 (downCost.drop 3) 4 33421027 2236254
    (by decide) (by decide) down6Chunk22 down6Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan hit6 (downCost.drop 1) 5 35196473 460808 = false := by
  change scan hit6 (1775446 :: downCost.drop 2) 5 35196473 460808 = false
  exact scan_reassemble hit6 1775446 (downCost.drop 2) 5 35196473 460808
    (by decide) (by decide) down6Chunk15 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan hit6 (downCost.drop 0) 6 35657281 0 = false := by
  change scan hit6 (460808 :: downCost.drop 1) 6 35657281 0 = false
  exact scan_reassemble hit6 460808 (downCost.drop 1) 6 35657281 0
    (by decide) (by decide) down6Chunk8 down6Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=6) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 74792972 6 6 17374675 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([460808,1775446,2597267,2992353,3751788,5797013] : List ℕ).toFinset downCost.toFinset 6 5797013 17374675
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408,10474737] : List ℕ).toFinset upCost.toFinset 6 10474737 39135691
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up6
  · simpa only [List.drop_zero] using down6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := SparseExchangePoints.answer
