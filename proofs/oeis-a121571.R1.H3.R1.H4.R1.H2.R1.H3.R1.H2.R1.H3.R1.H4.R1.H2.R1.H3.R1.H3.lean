import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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



private def downCost : List ℕ := [2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893,75601084,81352677,89446643,93681496,102539710,114367759,116837373,129723944,132411344,140699922,146417781,155289836,167685426,174132387,177419440,184122539,205290708,220315550,228111025,244283731,252667298,265623175,292945058,297686297,342869855,358969263,387004331,404566435,422699094,428872213,447784652,480643305,501181736,522353146,529553166,551588596,574287245,589794634,597662289,646494914,689374140,698194471,716083718,743546803,771777435,781360657,840713652,861216957,892660769,935894595,992089751,1038811605,1099480304,1149872922,1188775279,1228644767,1255769566,1311348856,1354215641,1383365542]
private def queries : List ℕ := [216570283,220883324]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 141896740+78986584 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 22219526 then (if q < 15013370 then (if q < 11969839 then (if q < 10583551 then (if q < 9879385 then (if q < 9687941 then (if q < 9523109 then (if q < 9428215 then (if q < 9401735 then (if q < 9376733 then (q == 9360956) else (q == 9376733)) else (if q < 9410076 then (q == 9401735) else (if q < 9425160 then (q == 9410076) else (q == 9425160)))) else (if q < 9483822 then (if q < 9461995 then (q == 9428215) else (if q < 9468198 then (q == 9461995) else (q == 9468198))) else (if q < 9509048 then (q == 9483822) else (if q < 9518553 then (q == 9509048) else (q == 9518553))))) else (if q < 9619470 then (if q < 9578813 then (if q < 9570035 then (q == 9523109) else (q == 9570035)) else (if q < 9583369 then (q == 9578813) else (if q < 9603195 then (q == 9583369) else (q == 9603195)))) else (if q < 9663455 then (if q < 9658802 then (q == 9619470) else (if q < 9661461 then (q == 9658802) else (q == 9661461))) else (if q < 9667279 then (q == 9663455) else (if q < 9684028 then (q == 9667279) else (q == 9684028)))))) else (if q < 9779350 then (if q < 9721721 then (if q < 9690458 then (if q < 9690456 then (q == 9687941) else (q == 9690456)) else (if q < 9691485 then (q == 9690458) else (if q < 9719062 then (q == 9691485) else (q == 9719062)))) else (if q < 9743122 then (if q < 9738132 then (q == 9721721) else (if q < 9741676 then (q == 9738132) else (q == 9741676))) else (if q < 9754881 then (q == 9743122) else (if q < 9775098 then (q == 9754881) else (q == 9775098))))) else (if q < 9827764 then (if q < 9810488 then (if q < 9793739 then (q == 9779350) else (q == 9793739)) else (if q < 9818965 then (q == 9810488) else (if q < 9819125 then (q == 9818965) else (q == 9819125)))) else (if q < 9853587 then (if q < 9836838 then (q == 9827764) else (if q < 9848687 then (q == 9836838) else (q == 9848687))) else (if q < 9865436 then (q == 9853587) else (if q < 9865438 then (q == 9865436) else (q == 9865438))))))) else (if q < 10209530 then (if q < 10019734 then (if q < 9962476 then (if q < 9902216 then (if q < 9891916 then (q == 9879385) else (q == 9891916)) else (if q < 9927442 then (q == 9902216) else (if q < 9952794 then (q == 9927442) else (q == 9952794)))) else (if q < 10000375 then (if q < 9974231 then (q == 9962476) else (if q < 10000373 then (q == 9974231) else (q == 10000373))) else (if q < 10002985 then (q == 10000375) else (if q < 10017124 then (q == 10002985) else (q == 10017124))))) else (if q < 10109879 then (if q < 10057844 then (if q < 10020987 then (q == 10019734) else (q == 10020987)) else (if q < 10071178 then (q == 10057844) else (if q < 10108491 then (q == 10071178) else (q == 10108491)))) else (if q < 10179218 then (if q < 10136333 then (q == 10109879) else (if q < 10174662 then (q == 10136333) else (q == 10174662))) else (if q < 10195967 then (q == 10179218) else (if q < 10196593 then (q == 10195967) else (q == 10196593)))))) else (if q < 10437993 then (if q < 10326348 then (if q < 10275579 then (if q < 10216968 then (q == 10209530) else (q == 10216968)) else (if q < 10277228 then (q == 10275579) else (if q < 10317570 then (q == 10277228) else (q == 10317570)))) else (if q < 10410990 then (if q < 10330904 then (q == 10326348) else (if q < 10333514 then (q == 10330904) else (q == 10333514))) else (if q < 10435459 then (q == 10410990) else (if q < 10435902 then (q == 10435459) else (q == 10435902))))) else (if q < 10475234 then (if q < 10452208 then (if q < 10440603 then (q == 10437993) else (q == 10440603)) else (if q < 10466597 then (q == 10452208) else (if q < 10471868 then (q == 10466597) else (q == 10471868)))) else (if q < 10526885 then (if q < 10488568 then (q == 10475234) else (if q < 10509696 then (q == 10488568) else (q == 10509696))) else (if q < 10558325 then (q == 10526885) else (if q < 10575074 then (q == 10558325) else (q == 10575074)))))))) else (if q < 11391506 then (if q < 10928090 then (if q < 10735397 then (if q < 10629532 then (if q < 10612973 then (if q < 10587145 then (q == 10583551) else (q == 10587145)) else (if q < 10615583 then (q == 10612973) else (if q < 10626920 then (q == 10615583) else (q == 10626920)))) else (if q < 10700329 then (if q < 10673233 then (q == 10629532) else (if q < 10675843 then (q == 10673233) else (q == 10675843))) else (if q < 10710011 then (q == 10700329) else (if q < 10718648 then (q == 10710011) else (q == 10718648))))) else (if q < 10767269 then (if q < 10750520 then (if q < 10741175 then (q == 10735397) else (q == 10741175)) else (if q < 10753110 then (q == 10750520) else (if q < 10765988 then (q == 10753110) else (q == 10765988)))) else (if q < 10857993 then (if q < 10792442 then (q == 10767269) else (if q < 10831513 then (q == 10792442) else (q == 10831513))) else (if q < 10873077 then (q == 10857993) else (if q < 10891773 then (q == 10873077) else (q == 10891773)))))) else (if q < 11199743 then (if q < 11109378 then (if q < 10960061 then (if q < 10944128 then (q == 10928090) else (q == 10944128)) else (if q < 10997735 then (q == 10960061) else (if q < 11024763 then (q == 10997735) else (q == 11024763)))) else (if q < 11169638 then (if q < 11159569 then (q == 11109378) else (if q < 11162044 then (q == 11159569) else (q == 11162044))) else (if q < 11182994 then (q == 11169638) else (if q < 11186049 then (q == 11182994) else (q == 11186049))))) else (if q < 11258405 then (if q < 11219829 then (if q < 11202798 then (q == 11199743) else (q == 11202798)) else (if q < 11222304 then (q == 11219829) else (if q < 11241656 then (q == 11222304) else (q == 11241656)))) else (if q < 11336647 then (if q < 11266882 then (q == 11258405) else (if q < 11276387 then (q == 11266882) else (q == 11276387))) else (if q < 11350547 then (q == 11336647) else (if q < 11377067 then (q == 11350547) else (q == 11377067))))))) else (if q < 11731036 then (if q < 11545804 then (if q < 11452384 then (if q < 11423378 then (if q < 11418285 then (q == 11391506) else (q == 11418285)) else (if q < 11448290 then (q == 11423378) else (if q < 11448292 then (q == 11448290) else (q == 11448292)))) else (if q < 11487622 then (if q < 11465041 then (q == 11452384) else (if q < 11485544 then (q == 11465041) else (q == 11485544))) else (if q < 11500956 then (q == 11487622) else (if q < 11541151 then (q == 11500956) else (q == 11541151))))) else (if q < 11639308 then (if q < 11566377 then (if q < 11549628 then (q == 11545804) else (q == 11549628)) else (if q < 11586644 then (q == 11566377) else (if q < 11601411 then (q == 11586644) else (q == 11601411)))) else (if q < 11653844 then (if q < 11639310 then (q == 11639308) else (if q < 11641920 then (q == 11639310) else (q == 11641920))) else (if q < 11657447 then (q == 11653844) else (if q < 11710113 then (q == 11657447) else (q == 11710113)))))) else (if q < 11818153 then (if q < 11748814 then (if q < 11745270 then (if q < 11732065 then (q == 11731036) else (q == 11732065)) else (if q < 11747785 then (q == 11745270) else (if q < 11747787 then (q == 11747785) else (q == 11747787)))) else (if q < 11778821 then (if q < 11765487 then (q == 11748814) else (if q < 11774265 then (q == 11765487) else (q == 11774265))) else (if q < 11805530 then (q == 11778821) else (if q < 11815678 then (q == 11805530) else (q == 11815678))))) else (if q < 11917173 then (if q < 11858907 then (if q < 11832427 then (q == 11818153) else (q == 11832427)) else (if q < 11894167 then (q == 11858907) else (if q < 11914514 then (q == 11894167) else (q == 11914514)))) else (if q < 11949245 then (if q < 11919785 then (q == 11917173) else (if q < 11932496 then (q == 11919785) else (q == 11932496))) else (if q < 11954427 then (q == 11949245) else (if q < 11967364 then (q == 11954427) else (q == 11967364))))))))) else (if q < 13505621 then (if q < 12648337 then (if q < 12226080 then (if q < 12121150 then (if q < 12060890 then (if q < 11974802 then (if q < 11972449 then (q == 11969839) else (q == 11972449)) else (if q < 12010123 then (q == 11974802) else (if q < 12035062 then (q == 12010123) else (q == 12035062)))) else (if q < 12074837 then (if q < 12061567 then (q == 12060890) else (if q < 12074394 then (q == 12061567) else (q == 12074394))) else (if q < 12078316 then (q == 12074837) else (if q < 12084182 then (q == 12078316) else (q == 12084182))))) else (if q < 12197260 then (if q < 12157928 then (if q < 12141653 then (q == 12121150) else (q == 12141653)) else (if q < 12165820 then (q == 12157928) else (if q < 12195827 then (q == 12165820) else (q == 12195827)))) else (if q < 12212576 then (if q < 12198437 then (q == 12197260) else (if q < 12199919 then (q == 12198437) else (q == 12199919))) else (if q < 12215186 then (q == 12212576) else (if q < 12222486 then (q == 12215186) else (q == 12222486)))))) else (if q < 12403896 then (if q < 12348946 then (if q < 12317808 then (if q < 12293339 then (q == 12226080) else (q == 12293339)) else (if q < 12332908 then (q == 12317808) else (if q < 12334557 then (q == 12332908) else (q == 12334557)))) else (if q < 12392045 then (if q < 12357583 then (q == 12348946) else (if q < 12389455 then (q == 12357583) else (q == 12389455))) else (if q < 12401379 then (q == 12392045) else (if q < 12403894 then (q == 12401379) else (q == 12403894))))) else (if q < 12550276 then (if q < 12493231 then (if q < 12404923 then (q == 12403896) else (q == 12404923)) else (if q < 12495322 then (q == 12493231) else (if q < 12497932 then (q == 12495322) else (q == 12497932)))) else (if q < 12567025 then (if q < 12555582 then (q == 12550276) else (if q < 12558192 then (q == 12555582) else (q == 12558192))) else (if q < 12630911 then (q == 12567025) else (if q < 12647660 then (q == 12630911) else (q == 12647660))))))) else (if q < 13087227 then (if q < 12824984 then (if q < 12757658 then (if q < 12667320 then (if q < 12666232 then (q == 12648337) else (q == 12666232)) else (if q < 12701962 then (q == 12667320) else (if q < 12734425 then (q == 12701962) else (q == 12734425)))) else (if q < 12810439 then (if q < 12782597 then (q == 12757658) else (if q < 12798504 then (q == 12782597) else (q == 12798504))) else (if q < 12817918 then (q == 12810439) else (if q < 12821929 then (q == 12817918) else (q == 12821929))))) else (if q < 12930406 then (if q < 12868685 then (if q < 12858764 then (q == 12824984) else (q == 12858764)) else (if q < 12871295 then (q == 12868685) else (if q < 12915322 then (q == 12871295) else (q == 12915322)))) else (if q < 13065343 then (if q < 12975582 then (q == 12930406) else (if q < 12990666 then (q == 12975582) else (q == 12990666))) else (if q < 13082092 then (q == 13065343) else (if q < 13087225 then (q == 13082092) else (q == 13087225)))))) else (if q < 13305727 then (if q < 13210218 then (if q < 13151431 then (if q < 13149340 then (q == 13087227) else (q == 13149340)) else (if q < 13154041 then (q == 13151431) else (if q < 13193187 then (q == 13154041) else (q == 13193187)))) else (if q < 13253447 then (if q < 13226967 then (q == 13210218) else (if q < 13243378 then (q == 13226967) else (q == 13243378))) else (if q < 13298985 then (q == 13253447) else (if q < 13303638 then (q == 13298985) else (q == 13303638))))) else (if q < 13415281 then (if q < 13359245 then (if q < 13324211 then (q == 13305727) else (q == 13324211)) else (if q < 13369971 then (q == 13359245) else (if q < 13413767 then (q == 13369971) else (q == 13413767)))) else (if q < 13466548 then (if q < 13417756 then (q == 13415281) else (if q < 13454613 then (q == 13417756) else (q == 13454613))) else (if q < 13467947 then (q == 13466548) else (if q < 13505619 then (q == 13467947) else (q == 13505619)))))))) else (if q < 14161730 then (if q < 13837372 then (if q < 13700502 then (if q < 13613737 then (if q < 13536193 then (if q < 13532099 then (q == 13505621) else (q == 13532099)) else (if q < 13571431 then (q == 13536193) else (if q < 13606299 then (q == 13571431) else (q == 13606299)))) else (if q < 13670453 then (if q < 13643973 then (q == 13613737) else (if q < 13647836 then (q == 13643973) else (q == 13647836))) else (if q < 13673997 then (q == 13670453) else (if q < 13698027 then (q == 13673997) else (q == 13698027))))) else (if q < 13796863 then (if q < 13723117 then (if q < 13714776 then (q == 13700502) else (q == 13714776)) else (if q < 13738201 then (q == 13723117) else (if q < 13741256 then (q == 13738201) else (q == 13741256)))) else (if q < 13831594 then (if q < 13814845 then (q == 13796863) else (if q < 13822816 then (q == 13814845) else (q == 13822816))) else (if q < 13834762 then (q == 13831594) else (if q < 13836150 then (q == 13834762) else (q == 13836150)))))) else (if q < 13977114 then (if q < 13943239 then (if q < 13883076 then (if q < 13849296 then (q == 13837372) else (q == 13849296)) else (if q < 13899487 then (q == 13883076) else (if q < 13916236 then (q == 13899487) else (q == 13916236)))) else (if q < 13957753 then (if q < 13955094 then (q == 13943239) else (if q < 13956743 then (q == 13955094) else (q == 13956743))) else (if q < 13971843 then (q == 13957753) else (if q < 13974502 then (q == 13971843) else (q == 13974502))))) else (if q < 14092391 then (if q < 14000982 then (if q < 13980320 then (q == 13977114) else (q == 13980320)) else (if q < 14003499 then (q == 14000982) else (if q < 14051173 then (q == 14003499) else (q == 14051173)))) else (if q < 14132166 then (if q < 14106780 then (q == 14092391) else (if q < 14115417 then (q == 14106780) else (q == 14115417))) else (if q < 14149879 then (q == 14132166) else (if q < 14161728 then (q == 14149879) else (q == 14161728))))))) else (if q < 14599348 then (if q < 14313416 then (if q < 14255766 then (if q < 14205575 then (if q < 14178479 then (q == 14161730) else (q == 14178479)) else (if q < 14215257 then (q == 14205575) else (if q < 14253156 then (q == 14215257) else (q == 14253156)))) else (if q < 14283728 then (if q < 14265835 then (q == 14255766) else (if q < 14269846 then (q == 14265835) else (q == 14269846))) else (if q < 14287272 then (q == 14283728) else (if q < 14300082 then (q == 14287272) else (q == 14300082))))) else (if q < 14449374 then (if q < 14370885 then (if q < 14316026 then (q == 14313416) else (q == 14316026)) else (if q < 14421532 then (q == 14370885) else (if q < 14432625 then (q == 14421532) else (q == 14432625)))) else (if q < 14513260 then (if q < 14487703 then (q == 14449374) else (if q < 14492259 then (q == 14487703) else (q == 14492259))) else (if q < 14530009 then (q == 14513260) else (if q < 14548581 then (q == 14530009) else (q == 14548581)))))) else (if q < 14788275 then (if q < 14704278 then (if q < 14633223 then (if q < 14630611 then (q == 14599348) else (q == 14630611)) else (if q < 14682841 then (q == 14633223) else (if q < 14688240 then (q == 14682841) else (q == 14688240)))) else (if q < 14751034 then (if q < 14724649 then (q == 14704278) else (if q < 14748500 then (q == 14724649) else (q == 14748500))) else (if q < 14753644 then (q == 14751034) else (if q < 14784909 then (q == 14753644) else (q == 14784909))))) else (if q < 14882313 then (if q < 14849153 then (if q < 14839926 then (q == 14788275) else (q == 14839926)) else (if q < 14861684 then (q == 14849153) else (if q < 14871366 then (q == 14861684) else (q == 14871366)))) else (if q < 14926014 then (if q < 14909265 then (q == 14882313) else (if q < 14911875 then (q == 14909265) else (q == 14911875))) else (if q < 14928624 then (q == 14926014) else (if q < 14942573 then (q == 14928624) else (q == 14942573)))))))))) else (if q < 18377883 then (if q < 16550810 then (if q < 15854192 then (if q < 15496035 then (if q < 15294027 then (if q < 15105483 then (if q < 15054216 then (if q < 15031689 then (q == 15013370) else (q == 15031689)) else (if q < 15063561 then (q == 15054216) else (if q < 15091890 then (q == 15063561) else (q == 15091890)))) else (if q < 15144556 then (if q < 15127805 then (q == 15105483) else (if q < 15144554 then (q == 15127805) else (q == 15144554))) else (if q < 15171034 then (q == 15144556) else (if q < 15186118 then (q == 15171034) else (q == 15186118))))) else (if q < 15405670 then (if q < 15310776 then (if q < 15296116 then (q == 15294027) else (q == 15296116)) else (if q < 15336962 then (q == 15310776) else (if q < 15380758 then (q == 15336962) else (q == 15380758)))) else (if q < 15458336 then (if q < 15422419 then (q == 15405670) else (if q < 15453780 then (q == 15422419) else (q == 15453780))) else (if q < 15472610 then (q == 15458336) else (if q < 15475085 then (q == 15472610) else (q == 15475085)))))) else (if q < 15731326 then (if q < 15596688 then (if q < 15538422 then (if q < 15499090 then (q == 15496035) else (q == 15499090)) else (if q < 15554697 then (q == 15538422) else (if q < 15589428 then (q == 15554697) else (q == 15589428)))) else (if q < 15705165 then (if q < 15690108 then (q == 15596688) else (if q < 15701073 then (q == 15690108) else (q == 15701073))) else (if q < 15714577 then (q == 15705165) else (if q < 15727782 then (q == 15714577) else (q == 15727782))))) else (if q < 15781836 then (if q < 15747999 then (if q < 15731645 then (q == 15731326) else (q == 15731645)) else (if q < 15761333 then (q == 15747999) else (if q < 15765425 then (q == 15761333) else (q == 15765425)))) else (if q < 15800665 then (if q < 15798585 then (q == 15781836) else (if q < 15800663 then (q == 15798585) else (q == 15800663))) else (if q < 15837443 then (q == 15800665) else (if q < 15839425 then (q == 15837443) else (q == 15839425))))))) else (if q < 16232826 then (if q < 16044079 then (if q < 15906625 then (if q < 15892091 then (if q < 15862669 then (q == 15854192) else (q == 15862669)) else (if q < 15894701 then (q == 15892091) else (if q < 15899685 then (q == 15894701) else (q == 15899685)))) else (if q < 15966885 then (if q < 15952351 then (q == 15906625) else (if q < 15954961 then (q == 15952351) else (q == 15954961))) else (if q < 16041562 then (q == 15966885) else (if q < 16044077 then (q == 16041562) else (q == 16044077))))) else (if q < 16128719 then (if q < 16058311 then (if q < 16045106 then (q == 16044079) else (q == 16045106)) else (if q < 16060828 then (q == 16058311) else (if q < 16078528 then (q == 16060828) else (q == 16078528)))) else (if q < 16172566 then (if q < 16131194 then (q == 16128719) else (if q < 16152195 then (q == 16131194) else (q == 16152195))) else (if q < 16182431 then (q == 16172566) else (if q < 16207208 then (q == 16182431) else (q == 16207208)))))) else (if q < 16387435 then (if q < 16327175 then (if q < 16287843 then (if q < 16245537 then (q == 16232826) else (q == 16245537)) else (if q < 16306415 then (q == 16287843) else (if q < 16323164 then (q == 16306415) else (q == 16323164)))) else (if q < 16373931 then (if q < 16357182 then (q == 16327175) else (if q < 16361274 then (q == 16357182) else (q == 16361274))) else (if q < 16374608 then (q == 16373931) else (if q < 16383891 then (q == 16374608) else (q == 16383891))))) else (if q < 16508868 then (if q < 16462112 then (if q < 16454694 then (q == 16387435) else (q == 16454694)) else (if q < 16478861 then (q == 16462112) else (if q < 16495534 then (q == 16478861) else (q == 16495534)))) else (if q < 16512960 then (if q < 16510301 then (q == 16508868) else (if q < 16511478 then (q == 16510301) else (q == 16511478))) else (if q < 16515572 then (q == 16512960) else (if q < 16548200 then (q == 16515572) else (q == 16548200)))))))) else (if q < 17506228 then (if q < 17044605 then (if q < 16791614 then (if q < 16670624 then (if q < 16630849 then (if q < 16570589 then (q == 16550810) else (q == 16570589)) else (if q < 16649832 then (q == 16630849) else (if q < 16656677 then (q == 16649832) else (q == 16656677)))) else (if q < 16716937 then (if q < 16702496 then (q == 16670624) else (if q < 16714420 then (q == 16702496) else (q == 16714420))) else (if q < 16740170 then (q == 16716937) else (if q < 16744033 then (q == 16740170) else (q == 16744033))))) else (if q < 16863317 then (if q < 16808363 then (if q < 16794224 then (q == 16791614) else (q == 16794224)) else (if q < 16810973 then (q == 16808363) else (if q < 16828675 then (q == 16810973) else (q == 16828675)))) else (if q < 16943952 then (if q < 16919013 then (q == 16863317) else (if q < 16932962 then (q == 16919013) else (q == 16932962))) else (if q < 16979273 then (q == 16943952) else (if q < 16980361 then (q == 16979273) else (q == 16980361)))))) else (if q < 17243447 then (if q < 17134970 then (if q < 17070699 then (if q < 17053950 then (q == 17044605) else (q == 17053950)) else (if q < 17094796 then (q == 17070699) else (if q < 17111545 then (q == 17094796) else (q == 17111545)))) else (if q < 17211614 then (if q < 17138025 then (q == 17134970) else (if q < 17175699 then (q == 17138025) else (q == 17175699))) else (if q < 17226698 then (q == 17211614) else (if q < 17228363 then (q == 17226698) else (q == 17228363))))) else (if q < 17400268 then (if q < 17340008 then (if q < 17263107 then (q == 17243447) else (q == 17263107)) else (if q < 17378384 then (q == 17340008) else (if q < 17396279 then (q == 17378384) else (q == 17396279)))) else (if q < 17464472 then (if q < 17420771 then (q == 17400268) else (if q < 17462999 then (q == 17420771) else (q == 17462999))) else (if q < 17467082 then (q == 17464472) else (if q < 17489479 then (q == 17467082) else (q == 17489479))))))) else (if q < 17960877 then (if q < 17805328 then (if q < 17680497 then (if q < 17556419 then (if q < 17523259 then (q == 17506228) else (q == 17523259)) else (if q < 17612026 then (q == 17556419) else (if q < 17630348 then (q == 17612026) else (q == 17630348)))) else (if q < 17726808 then (if q < 17683012 then (q == 17680497) else (if q < 17683014 then (q == 17683012) else (q == 17683014))) else (if q < 17767654 then (q == 17726808) else (if q < 17788974 then (q == 17767654) else (q == 17788974))))) else (if q < 17910029 then (if q < 17831808 then (if q < 17818662 then (q == 17805328) else (q == 17818662)) else (if q < 17849234 then (q == 17831808) else (if q < 17884472 then (q == 17849234) else (q == 17884472)))) else (if q < 17940265 then (if q < 17923234 then (q == 17910029) else (if q < 17926778 then (q == 17923234) else (q == 17926778))) else (if q < 17945350 then (q == 17940265) else (if q < 17957014 then (q == 17945350) else (q == 17957014)))))) else (if q < 18188087 then (if q < 18119108 then (if q < 17996117 then (if q < 17983494 then (q == 17960877) else (q == 17983494)) else (if q < 18011068 then (q == 17996117) else (if q < 18013543 then (q == 18011068) else (q == 18013543)))) else (if q < 18147803 then (if q < 18127886 then (q == 18119108) else (if q < 18135857 then (q == 18127886) else (q == 18135857))) else (if q < 18150413 then (q == 18147803) else (if q < 18162337 then (q == 18150413) else (q == 18162337))))) else (if q < 18266240 then (if q < 18212528 then (if q < 18209524 then (q == 18188087) else (q == 18209524)) else (if q < 18239531 then (q == 18212528) else (if q < 18256280 then (q == 18239531) else (q == 18256280)))) else (if q < 18270794 then (if q < 18268135 then (q == 18266240) else (if q < 18269784 then (q == 18268135) else (q == 18269784))) else (if q < 18273406 then (q == 18270794) else (if q < 18290155 then (q == 18273406) else (q == 18290155))))))))) else (if q < 20202917 then (if q < 19388182 then (if q < 18844196 then (if q < 18568807 then (if q < 18445083 then (if q < 18428458 then (if q < 18414511 then (q == 18377883) else (q == 18414511)) else (if q < 18430549 then (q == 18428458) else (if q < 18433159 then (q == 18430549) else (q == 18433159)))) else (if q < 18518616 then (if q < 18474771 then (q == 18445083) else (if q < 18501867 then (q == 18474771) else (q == 18501867))) else (if q < 18552863 then (q == 18518616) else (if q < 18566197 then (q == 18552863) else (q == 18566197))))) else (if q < 18692885 then (if q < 18582887 then (if q < 18579343 then (q == 18568807) else (q == 18579343)) else (if q < 18596769 then (q == 18582887) else (if q < 18613123 then (q == 18596769) else (q == 18613123)))) else (if q < 18745666 then (if q < 18707161 then (q == 18692885) else (if q < 18711024 then (q == 18707161) else (q == 18711024))) else (if q < 18801362 then (q == 18745666) else (if q < 18826301 then (q == 18801362) else (q == 18826301)))))) else (if q < 19037690 then (if q < 18935622 then (if q < 18865633 then (if q < 18861622 then (q == 18844196) else (q == 18861622)) else (if q < 18886004 then (q == 18865633) else (if q < 18912389 then (q == 18886004) else (q == 18912389)))) else (if q < 19001281 then (if q < 18946264 then (q == 18935622) else (if q < 18995882 then (q == 18946264) else (q == 18995882))) else (if q < 19017319 then (q == 19001281) else (if q < 19020941 then (q == 19017319) else (q == 19020941))))) else (if q < 19178605 then (if q < 19128414 then (if q < 19101934 then (q == 19037690) else (q == 19101934)) else (if q < 19162194 then (q == 19128414) else (if q < 19174725 then (q == 19162194) else (q == 19174725)))) else (if q < 19224916 then (if q < 19195354 then (q == 19178605) else (if q < 19222306 then (q == 19195354) else (q == 19222306))) else (if q < 19278628 then (q == 19224916) else (if q < 19363270 then (q == 19278628) else (q == 19363270))))))) else (if q < 19909729 then (if q < 19650003 then (if q < 19457597 then (if q < 19440846 then (if q < 19404931 then (q == 19388182) else (q == 19404931)) else (if q < 19440848 then (q == 19440846) else (if q < 19457471 then (q == 19440848) else (q == 19457471)))) else (if q < 19591731 then (if q < 19546808 then (q == 19457597) else (if q < 19579200 then (q == 19546808) else (q == 19579200))) else (if q < 19607068 then (q == 19591731) else (if q < 19609157 then (q == 19607068) else (q == 19609157))))) else (if q < 19758043 then (if q < 19693799 then (if q < 19687677 then (q == 19650003) else (q == 19687677)) else (if q < 19714157 then (q == 19693799) else (if q < 19718711 then (q == 19714157) else (q == 19718711)))) else (if q < 19851463 then (if q < 19766821 then (q == 19758043) else (if q < 19771377 then (q == 19766821) else (q == 19771377))) else (if q < 19878466 then (q == 19851463) else (if q < 19889137 then (q == 19878466) else (q == 19889137)))))) else (if q < 20053446 then (if q < 20014114 then (if q < 19967358 then (if q < 19912341 then (q == 19909729) else (q == 19912341)) else (if q < 20000780 then (q == 19967358) else (if q < 20001457 then (q == 20000780) else (q == 20001457)))) else (if q < 20027618 then (if q < 20018206 then (q == 20014114) else (if q < 20024074 then (q == 20018206) else (q == 20024074))) else (if q < 20040823 then (q == 20027618) else (if q < 20044686 then (q == 20040823) else (q == 20044686))))) else (if q < 20140802 then (if q < 20094877 then (if q < 20061040 then (q == 20053446) else (q == 20061040)) else (if q < 20113706 then (q == 20094877) else (if q < 20135717 then (q == 20113706) else (q == 20135717)))) else (if q < 20155078 then (if q < 20150484 then (q == 20140802) else (if q < 20152466 then (q == 20150484) else (q == 20152466))) else (if q < 20188383 then (q == 20155078) else (if q < 20190993 then (q == 20188383) else (q == 20190993)))))))) else (if q < 21141716 then (if q < 20696932 then (if q < 20468858 then (if q < 20343786 then (if q < 20207742 then (if q < 20205132 then (q == 20202917) else (q == 20205132)) else (if q < 20219666 then (q == 20207742) else (if q < 20296860 then (q == 20219666) else (q == 20296860)))) else (if q < 20435212 then (if q < 20354603 then (q == 20343786) else (if q < 20357120 then (q == 20354603) else (q == 20357120))) else (if q < 20461692 then (q == 20435212) else (if q < 20465236 then (q == 20461692) else (q == 20465236))))) else (if q < 20623467 then (if q < 20495472 then (if q < 20485607 then (q == 20468858) else (q == 20485607)) else (if q < 20559196 then (q == 20495472) else (if q < 20619456 then (q == 20559196) else (q == 20619456)))) else (if q < 20659876 then (if q < 20636672 then (q == 20623467) else (if q < 20640216 then (q == 20636672) else (q == 20640216))) else (if q < 20670223 then (q == 20659876) else (if q < 20674315 then (q == 20670223) else (q == 20674315)))))) else (if q < 20902613 then (if q < 20811187 then (if q < 20768353 then (if q < 20726545 then (q == 20696932) else (q == 20726545)) else (if q < 20775153 then (q == 20768353) else (if q < 20808575 then (q == 20775153) else (q == 20808575)))) else (if q < 20863851 then (if q < 20828613 then (q == 20811187) else (if q < 20861241 then (q == 20828613) else (q == 20861241))) else (if q < 20883630 then (q == 20863851) else (if q < 20901525 then (q == 20883630) else (q == 20901525))))) else (if q < 21036462 then (if q < 20962873 then (if q < 20952969 then (q == 20902613) else (q == 20952969)) else (if q < 20969718 then (q == 20962873) else (if q < 21027117 then (q == 20969718) else (q == 21027117)))) else (if q < 21091321 then (if q < 21053211 then (q == 21036462) else (if q < 21057074 then (q == 21053211) else (q == 21057074))) else (if q < 21104655 then (q == 21091321) else (if q < 21107265 then (q == 21104655) else (q == 21107265))))))) else (if q < 21663009 then (if q < 21471991 then (if q < 21246003 then (if q < 21215305 then (if q < 21185743 then (q == 21141716) else (q == 21185743)) else (if q < 21232054 then (q == 21215305) else (if q < 21245619 then (q == 21232054) else (q == 21245619)))) else (if q < 21407837 then (if q < 21357646 then (q == 21246003) else (if q < 21366991 then (q == 21357646) else (q == 21366991))) else (if q < 21424462 then (q == 21407837) else (if q < 21445511 then (q == 21424462) else (q == 21445511))))) else (if q < 21558722 then (if q < 21488740 then (if q < 21474080 then (q == 21471991) else (q == 21474080)) else (if q < 21524655 then (q == 21488740) else (if q < 21539739 then (q == 21524655) else (q == 21539739)))) else (if q < 21640392 then (if q < 21576148 then (q == 21558722) else (if q < 21636300 then (q == 21576148) else (q == 21636300))) else (if q < 21649060 then (q == 21640392) else (if q < 21653049 then (q == 21649060) else (q == 21653049)))))) else (if q < 21993538 then (if q < 21776040 then (if q < 21733812 then (if q < 21709320 then (q == 21663009) else (q == 21709320)) else (if q < 21771486 then (q == 21733812) else (if q < 21774652 then (q == 21771486) else (q == 21774652)))) else (if q < 21883129 then (if q < 21802520 then (q == 21776040) else (if q < 21841852 then (q == 21802520) else (q == 21841852))) else (if q < 21935795 then (q == 21883129) else (if q < 21943389 then (q == 21935795) else (q == 21943389))))) else (if q < 22102015 then (if q < 22084589 then (if q < 21996055 then (q == 21993538) else (q == 21996055)) else (if q < 22085266 then (q == 22084589) else (if q < 22101620 then (q == 22085266) else (q == 22101620)))) else (if q < 22144849 then (if q < 22107793 then (q == 22102015) else (if q < 22118369 then (q == 22107793) else (q == 22118369))) else (if q < 22193046 then (q == 22144849) else (if q < 22198131 then (q == 22193046) else (q == 22198131))))))))))) else (if q < 31150881 then (if q < 26397630 then (if q < 24297072 then (if q < 23175130 then (if q < 22727552 then (if q < 22519021 then (if q < 22309158 then (if q < 22236275 then (if q < 22223070 then (q == 22219526) else (q == 22223070)) else (if q < 22253306 then (q == 22236275) else (if q < 22258391 then (q == 22253306) else (q == 22258391)))) else (if q < 22484379 then (if q < 22427595 then (q == 22309158) else (if q < 22432149 then (q == 22427595) else (q == 22432149))) else (if q < 22501128 then (q == 22484379) else (if q < 22505816 then (q == 22501128) else (q == 22505816))))) else (if q < 22579281 then (if q < 22526187 then (if q < 22522565 then (q == 22519021) else (q == 22522565)) else (if q < 22539238 then (q == 22526187) else (if q < 22552572 then (q == 22539238) else (q == 22552572)))) else (if q < 22675397 then (if q < 22586447 then (q == 22579281) else (if q < 22591904 then (q == 22586447) else (q == 22591904))) else (if q < 22690924 then (q == 22675397) else (if q < 22693536 then (q == 22690924) else (q == 22693536)))))) else (if q < 22953262 then (if q < 22814908 then (if q < 22746200 then (if q < 22743590 then (q == 22727552) else (q == 22743590)) else (if q < 22758124 then (q == 22746200) else (if q < 22783874 then (q == 22758124) else (q == 22783874)))) else (if q < 22865904 then (if q < 22849155 then (q == 22814908) else (if q < 22854240 then (q == 22849155) else (q == 22854240))) else (if q < 22868516 then (q == 22865904) else (if q < 22892384 then (q == 22868516) else (q == 22892384))))) else (if q < 23084446 then (if q < 23005926 then (if q < 23003453 then (q == 22953262) else (q == 23003453)) else (if q < 23020202 then (q == 23005926) else (if q < 23024065 then (q == 23020202) else (q == 23024065)))) else (if q < 23110926 then (if q < 23096977 then (q == 23084446) else (if q < 23097654 then (q == 23096977) else (q == 23097654))) else (if q < 23114403 then (q == 23110926) else (if q < 23157237 then (q == 23114403) else (q == 23157237))))))) else (if q < 23740555 then (if q < 23441455 then (if q < 23248663 then (if q < 23182296 then (if q < 23178674 then (q == 23175130) else (q == 23178674)) else (if q < 23199045 then (q == 23182296) else (if q < 23231914 then (q == 23199045) else (q == 23231914)))) else (if q < 23414975 then (if q < 23333982 then (q == 23248663) else (if q < 23398226 then (q == 23333982) else (q == 23398226))) else (if q < 23439983 then (q == 23414975) else (if q < 23441071 then (q == 23439983) else (q == 23441071))))) else (if q < 23616051 then (if q < 23529320 then (if q < 23491646 then (q == 23441455) else (q == 23491646)) else (if q < 23531409 then (q == 23529320) else (if q < 23591669 then (q == 23531409) else (q == 23591669)))) else (if q < 23693629 then (if q < 23640963 then (q == 23616051) else (if q < 23676311 then (q == 23640963) else (q == 23676311))) else (if q < 23701223 then (q == 23693629) else (if q < 23724201 then (q == 23701223) else (q == 23724201)))))) else (if q < 24027198 then (if q < 23859849 then (if q < 23770512 then (if q < 23753889 then (q == 23740555) else (q == 23753889)) else (if q < 23831981 then (q == 23770512) else (if q < 23858461 then (q == 23831981) else (q == 23858461)))) else (if q < 23966938 then (if q < 23892241 then (q == 23859849) else (if q < 23904772 then (q == 23892241) else (q == 23904772))) else (if q < 23983969 then (q == 23966938) else (if q < 24000718 then (q == 23983969) else (q == 24000718))))) else (if q < 24187518 then (if q < 24123314 then (if q < 24071084 then (q == 24027198) else (q == 24071084)) else (if q < 24165122 then (q == 24123314) else (if q < 24185429 then (q == 24165122) else (q == 24185429)))) else (if q < 24225382 then (if q < 24191507 then (q == 24187518) else (if q < 24202178 then (q == 24191507) else (q == 24202178))) else (if q < 24276855 then (q == 24225382) else (if q < 24280399 then (q == 24276855) else (q == 24280399)))))))) else (if q < 25215654 then (if q < 24748253 then (if q < 24501424 then (if q < 24366487 then (if q < 24314498 then (if q < 24313821 then (q == 24297072) else (q == 24313821)) else (if q < 24337115 then (q == 24314498) else (if q < 24349738 then (q == 24337115) else (q == 24349738)))) else (if q < 24453843 then (if q < 24448758 then (q == 24366487) else (if q < 24451370 then (q == 24448758) else (q == 24451370))) else (if q < 24468119 then (q == 24453843) else (if q < 24488090 then (q == 24468119) else (q == 24488090))))) else (if q < 24609901 then (if q < 24515958 then (if q < 24504034 then (q == 24501424) else (q == 24504034)) else (if q < 24541708 then (q == 24515958) else (if q < 24596567 then (q == 24541708) else (q == 24596567)))) else (if q < 24656827 then (if q < 24623047 then (q == 24609901) else (if q < 24642388 then (q == 24623047) else (q == 24642388))) else (if q < 24731504 then (q == 24656827) else (if q < 24736589 then (q == 24731504) else (q == 24736589)))))) else (if q < 24979326 then (if q < 24870849 then (if q < 24774733 then (if q < 24750865 then (q == 24748253) else (q == 24750865)) else (if q < 24781899 then (q == 24774733) else (if q < 24821231 then (q == 24781899) else (q == 24821231)))) else (if q < 24936508 then (if q < 24872237 then (q == 24870849) else (if q < 24932964 then (q == 24872237) else (q == 24932964))) else (if q < 24949713 then (q == 24936508) else (if q < 24972917 then (q == 24949713) else (q == 24972917))))) else (if q < 25081394 then (if q < 25039586 then (if q < 25010591 then (q == 24979326) else (q == 25010591)) else (if q < 25063968 then (q == 25039586) else (if q < 25064645 then (q == 25063968) else (q == 25064645)))) else (if q < 25197817 then (if q < 25124228 then (q == 25081394) else (if q < 25168255 then (q == 25124228) else (q == 25168255))) else (if q < 25198905 then (q == 25197817) else (if q < 25214566 then (q == 25198905) else (q == 25214566))))))) else (if q < 25871763 then (if q < 25528346 then (if q < 25349503 then (if q < 25279898 then (if q < 25266010 then (q == 25215654) else (q == 25266010)) else (if q < 25289243 then (q == 25279898) else (if q < 25340158 then (q == 25289243) else (q == 25340158)))) else (if q < 25482035 then (if q < 25404362 then (q == 25349503) else (if q < 25406974 then (q == 25404362) else (q == 25406974))) else (if q < 25498400 then (q == 25482035) else (if q < 25498784 then (q == 25498400) else (q == 25498784))))) else (if q < 25724772 then (if q < 25622904 then (if q < 25558660 then (q == 25528346) else (q == 25558660)) else (if q < 25635435 then (q == 25622904) else (if q < 25666700 then (q == 25635435) else (q == 25666700)))) else (if q < 25785032 then (if q < 25737503 then (q == 25724772) else (if q < 25758552 then (q == 25737503) else (q == 25758552))) else (if q < 25787121 then (q == 25785032) else (if q < 25824364 then (q == 25787121) else (q == 25824364)))))) else (if q < 26090305 then (if q < 25953433 then (if q < 25936007 then (if q < 25915790 then (q == 25871763) else (q == 25915790)) else (if q < 25945352 then (q == 25936007) else (if q < 25949341 then (q == 25945352) else (q == 25949341)))) else (if q < 26067778 then (if q < 25962101 then (q == 25953433) else (if q < 25976050 then (q == 25962101) else (q == 25976050))) else (if q < 26084527 then (q == 26067778) else (if q < 26087693 then (q == 26084527) else (q == 26087693))))) else (if q < 26196170 then (if q < 26154893 then (if q < 26154509 then (q == 26090305) else (q == 26154509)) else (if q < 26179421 then (q == 26154893) else (if q < 26180643 then (q == 26179421) else (q == 26180643)))) else (if q < 26354401 then (if q < 26232087 then (q == 26196170) else (if q < 26248836 then (q == 26232087) else (q == 26248836))) else (if q < 26370439 then (q == 26354401) else (if q < 26380881 then (q == 26370439) else (q == 26380881))))))))) else (if q < 28662779 then (if q < 27410695 then (if q < 26852279 then (if q < 26680376 then (if q < 26494423 then (if q < 26414661 then (if q < 26398307 then (q == 26397630) else (q == 26398307)) else (if q < 26420834 then (q == 26414661) else (if q < 26458508 then (q == 26420834) else (q == 26458508)))) else (if q < 26511172 then (if q < 26506087 then (q == 26494423) else (if q < 26508699 then (q == 26506087) else (q == 26508699))) else (if q < 26532567 then (q == 26511172) else (if q < 26571899 then (q == 26532567) else (q == 26571899))))) else (if q < 26815313 then (if q < 26737160 then (if q < 26703580 then (q == 26680376) else (q == 26703580)) else (if q < 26740636 then (q == 26737160) else (if q < 26797420 then (q == 26740636) else (q == 26797420)))) else (if q < 26836752 then (if q < 26818857 then (q == 26815313) else (if q < 26832062 then (q == 26818857) else (q == 26832062))) else (if q < 26837840 then (q == 26836752) else (if q < 26839228 then (q == 26837840) else (q == 26839228)))))) else (if q < 27167281 then (if q < 27006577 then (if q < 26928178 then (if q < 26904945 then (q == 26852279) else (q == 26904945)) else (if q < 26946317 then (q == 26928178) else (if q < 26988438 then (q == 26946317) else (q == 26988438)))) else (if q < 27114617 then (if q < 27080166 then (q == 27006577) else (if q < 27096915 then (q == 27080166) else (q == 27096915))) else (if q < 27162196 then (q == 27114617) else (if q < 27164808 then (q == 27162196) else (q == 27164808))))) else (if q < 27316494 then (if q < 27206043 then (if q < 27181557 then (q == 27167281) else (q == 27181557)) else (if q < 27256234 then (q == 27206043) else (if q < 27266303 then (q == 27256234) else (q == 27266303)))) else (if q < 27393269 then (if q < 27363707 then (q == 27316494) else (if q < 27380738 then (q == 27363707) else (q == 27380738))) else (if q < 27397487 then (q == 27393269) else (if q < 27410018 then (q == 27397487) else (q == 27410018))))))) else (if q < 28006670 then (if q < 27753024 then (if q < 27549049 then (if q < 27488171 then (if q < 27423967 then (q == 27410695) else (q == 27423967)) else (if q < 27495337 then (q == 27488171) else (if q < 27544955 then (q == 27495337) else (q == 27544955)))) else (if q < 27692764 then (if q < 27584287 then (q == 27549049) else (if q < 27602426 then (q == 27584287) else (q == 27602426))) else (if q < 27706713 then (q == 27692764) else (if q < 27711267 then (q == 27706713) else (q == 27711267))))) else (if q < 27844450 then (if q < 27818356 then (if q < 27754112 then (q == 27753024) else (q == 27754112)) else (if q < 27827701 then (q == 27818356) else (if q < 27842361 then (q == 27827701) else (q == 27842361)))) else (if q < 27929092 then (if q < 27862152 then (q == 27844450) else (if q < 27912343 then (q == 27862152) else (q == 27912343))) else (if q < 27954004 then (q == 27929092) else (if q < 27993336 then (q == 27954004) else (q == 27993336)))))) else (if q < 28297010 then (if q < 28145022 then (if q < 28037242 then (if q < 28019816 then (q == 28006670) else (q == 28019816)) else (if q < 28053596 then (q == 28037242) else (if q < 28128273 then (q == 28053596) else (q == 28128273)))) else (if q < 28236750 then (if q < 28147634 then (q == 28145022) else (if q < 28171502 then (q == 28147634) else (q == 28171502))) else (if q < 28263230 then (q == 28236750) else (if q < 28279979 then (q == 28263230) else (q == 28279979))))) else (if q < 28461414 then (if q < 28436355 then (if q < 28376095 then (q == 28297010) else (q == 28376095)) else (if q < 28438210 then (q == 28436355) else (if q < 28454248 then (q == 28438210) else (q == 28454248)))) else (if q < 28500559 then (if q < 28478163 then (q == 28461414) else (if q < 28498470 then (q == 28478163) else (q == 28498470))) else (if q < 28589896 then (q == 28500559) else (if q < 28610113 then (q == 28589896) else (q == 28610113)))))))) else (if q < 29811441 then (if q < 29275618 then (if q < 28955429 then (if q < 28803743 then (if q < 28719101 then (if q < 28704151 then (q == 28662779) else (q == 28704151)) else (if q < 28764411 then (q == 28719101) else (if q < 28801131 then (q == 28764411) else (q == 28801131)))) else (if q < 28895169 then (if q < 28854749 then (q == 28803743) else (if q < 28892859 then (q == 28854749) else (q == 28892859))) else (if q < 28909608 then (q == 28895169) else (if q < 28936088 then (q == 28909608) else (q == 28936088))))) else (if q < 29049630 then (if q < 29032204 then (if q < 28996966 then (q == 28955429) else (q == 28996966)) else (if q < 29044545 then (q == 29032204) else (if q < 29047157 then (q == 29044545) else (q == 29047157)))) else (if q < 29171946 then (if q < 29063906 then (q == 29049630) else (if q < 29134272 then (q == 29063906) else (q == 29134272))) else (if q < 29183890 then (q == 29171946) else (if q < 29246005 then (q == 29183890) else (q == 29246005)))))) else (if q < 29510858 then (if q < 29377009 then (if q < 29306883 then (if q < 29292367 then (q == 29275618) else (q == 29292367)) else (if q < 29323632 then (q == 29306883) else (if q < 29360260 then (q == 29323632) else (q == 29360260)))) else (if q < 29464547 then (if q < 29377686 then (q == 29377009) else (if q < 29450598 then (q == 29377686) else (q == 29450598))) else (if q < 29466636 then (q == 29464547) else (if q < 29481296 then (q == 29466636) else (q == 29481296))))) else (if q < 29602284 then (if q < 29551278 then (if q < 29511946 then (q == 29510858) else (q == 29511946)) else (if q < 29576190 then (q == 29551278) else (if q < 29592939 then (q == 29576190) else (q == 29592939)))) else (if q < 29744501 then (if q < 29659755 then (q == 29602284) else (if q < 29720015 then (q == 29659755) else (q == 29720015))) else (if q < 29794692 then (q == 29744501) else (if q < 29795076 then (q == 29794692) else (q == 29795076))))))) else (if q < 30531794 then (if q < 30228831 then (if q < 29948476 then (if q < 29902165 then (if q < 29875685 then (q == 29811441) else (q == 29875685)) else (if q < 29919481 then (q == 29902165) else (if q < 29935945 then (q == 29919481) else (q == 29935945)))) else (if q < 30077145 then (if q < 29979741 then (q == 29948476) else (if q < 30037813 then (q == 29979741) else (q == 30037813))) else (if q < 30137405 then (q == 30077145) else (if q < 30212082 then (q == 30137405) else (q == 30212082))))) else (if q < 30380819 then (if q < 30258393 then (if q < 30249048 then (q == 30228831) else (q == 30249048)) else (if q < 30320559 then (q == 30258393) else (if q < 30343086 then (q == 30320559) else (q == 30343086)))) else (if q < 30476935 then (if q < 30403346 then (q == 30380819) else (if q < 30467550 then (q == 30403346) else (q == 30467550))) else (if q < 30492462 then (q == 30476935) else (if q < 30493684 then (q == 30492462) else (q == 30493684)))))) else (if q < 30914553 then (if q < 30693922 then (if q < 30667442 then (if q < 30545128 then (q == 30531794) else (q == 30545128)) else (if q < 30683480 then (q == 30667442) else (if q < 30686092 then (q == 30683480) else (q == 30686092)))) else (if q < 30807464 then (if q < 30754800 then (q == 30693922) else (if q < 30771549 then (q == 30754800) else (q == 30771549))) else (if q < 30821740 then (q == 30807464) else (if q < 30884940 then (q == 30821740) else (q == 30884940))))) else (if q < 31016621 then (if q < 30976668 then (if q < 30945818 then (q == 30914553) else (q == 30945818)) else (if q < 30993417 then (q == 30976668) else (if q < 30999195 then (q == 30993417) else (q == 30999195)))) else (if q < 31089533 then (if q < 31050201 then (q == 31016621) else (if q < 31054295 then (q == 31050201) else (q == 31054295))) else (if q < 31128354 then (q == 31089533) else (if q < 31149793 then (q == 31128354) else (q == 31149793)))))))))) else (if q < 38215034 then (if q < 34188726 then (if q < 32576271 then (if q < 31801830 then (if q < 31433627 then (if q < 31259358 then (if q < 31224470 then (if q < 31188555 then (q == 31150881) else (q == 31188555)) else (if q < 31241219 then (q == 31224470) else (if q < 31242609 then (q == 31241219) else (q == 31242609)))) else (if q < 31393207 then (if q < 31332947 then (q == 31259358) else (if q < 31367398 then (q == 31332947) else (q == 31367398))) else (if q < 31417589 then (q == 31393207) else (if q < 31427658 then (q == 31417589) else (q == 31427658))))) else (if q < 31633519 then (if q < 31502335 then (if q < 31477849 then (q == 31433627) else (q == 31477849)) else (if q < 31519084 then (q == 31502335) else (if q < 31569275 then (q == 31519084) else (q == 31569275)))) else (if q < 31693779 then (if q < 31659999 then (q == 31633519) else (if q < 31676748 then (q == 31659999) else (q == 31676748))) else (if q < 31706310 then (q == 31693779) else (if q < 31710404 then (q == 31706310) else (q == 31710404)))))) else (if q < 32175193 then (if q < 31959494 then (if q < 31862090 then (if q < 31844664 then (q == 31801830) else (q == 31844664)) else (if q < 31897328 then (q == 31862090) else (if q < 31915467 then (q == 31897328) else (q == 31915467)))) else (if q < 32019754 then (if q < 31989056 then (q == 31959494) else (if q < 32005805 then (q == 31989056) else (q == 32005805))) else (if q < 32131397 then (q == 32019754) else (if q < 32140742 then (q == 32131397) else (q == 32140742))))) else (if q < 32393735 then (if q < 32289628 then (if q < 32225384 then (q == 32175193) else (q == 32225384)) else (if q < 32306377 then (q == 32289628) else (if q < 32332857 then (q == 32306377) else (q == 32332857)))) else (if q < 32457939 then (if q < 32441314 then (q == 32393735) else (if q < 32443926 then (q == 32441314) else (q == 32443926))) else (if q < 32460675 then (q == 32457939) else (if q < 32549791 then (q == 32460675) else (q == 32549791))))))) else (if q < 33360198 then (if q < 33032142 then (if q < 32767289 then (if q < 32672387 then (if q < 32615603 then (q == 32576271) else (q == 32615603)) else (if q < 32689136 then (q == 32672387) else (if q < 32751251 then (q == 32689136) else (q == 32751251)))) else (if q < 32881544 then (if q < 32774455 then (q == 32767289) else (if q < 32812129 then (q == 32774455) else (q == 32812129))) else (if q < 32971882 then (q == 32881544) else (if q < 33017192 then (q == 32971882) else (q == 33017192))))) else (if q < 33205900 then (if q < 33116784 then (if q < 33056524 then (q == 33032142) else (q == 33056524)) else (if q < 33141270 then (q == 33116784) else (if q < 33191461 then (q == 33141270) else (q == 33191461)))) else (if q < 33299938 then (if q < 33208210 then (q == 33205900) else (if q < 33249747 then (q == 33208210) else (q == 33249747))) else (if q < 33310007 then (q == 33299938) else (if q < 33345245 then (q == 33310007) else (q == 33345245)))))) else (if q < 33777588 then (if q < 33619924 then (if q < 33484987 then (if q < 33468238 then (q == 33360198) else (q == 33468238)) else (if q < 33559664 then (q == 33484987) else (if q < 33588659 then (q == 33559664) else (q == 33588659)))) else (if q < 33717328 then (if q < 33627991 then (q == 33619924) else (if q < 33673301 then (q == 33627991) else (q == 33673301))) else (if q < 33727013 then (q == 33717328) else (if q < 33763639 then (q == 33727013) else (q == 33763639))))) else (if q < 33905856 then (if q < 33864319 then (if q < 33779677 then (q == 33777588) else (q == 33779677)) else (if q < 33889231 then (q == 33864319) else (if q < 33901993 then (q == 33889231) else (q == 33901993)))) else (if q < 34057542 then (if q < 33956047 then (q == 33905856) else (if q < 33972796 then (q == 33956047) else (q == 33972796))) else (if q < 34107733 then (q == 34057542) else (if q < 34171977 then (q == 34107733) else (q == 34171977)))))))) else (if q < 35973040 then (if q < 35289709 then (if q < 34729716 then (if q < 34390186 then (if q < 34215773 then (if q < 34215206 then (q == 34188726) else (q == 34215206)) else (if q < 34232522 then (q == 34215773) else (if q < 34373437 then (q == 34232522) else (q == 34373437)))) else (if q < 34633600 then (if q < 34451064 then (q == 34390186) else (if q < 34525123 then (q == 34451064) else (q == 34525123))) else (if q < 34639378 then (q == 34633600) else (if q < 34656127 then (q == 34639378) else (q == 34656127))))) else (if q < 35007581 then (if q < 34844835 then (if q < 34789976 then (q == 34729716) else (q == 34789976)) else (if q < 34938873 then (q == 34844835) else (if q < 34999133 then (q == 34938873) else (q == 34999133)))) else (if q < 35198599 then (if q < 35067841 then (q == 35007581) else (if q < 35107173 then (q == 35067841) else (q == 35107173))) else (if q < 35227594 then (q == 35198599) else (if q < 35258859 then (q == 35227594) else (q == 35258859)))))) else (if q < 35594982 then (if q < 35385825 then (if q < 35349910 then (if q < 35312236 then (q == 35289709) else (q == 35312236)) else (if q < 35350587 then (q == 35349910) else (if q < 35367336 then (q == 35350587) else (q == 35367336)))) else (if q < 35501596 then (if q < 35402574 then (q == 35385825) else (if q < 35484847 then (q == 35402574) else (q == 35484847))) else (if q < 35537511 then (q == 35501596) else (if q < 35555650 then (q == 35537511) else (q == 35555650))))) else (if q < 35746668 then (if q < 35663690 then (if q < 35645988 then (q == 35594982) else (q == 35645988)) else (if q < 35680439 then (q == 35663690) else (if q < 35730630 then (q == 35680439) else (q == 35730630)))) else (if q < 35854708 then (if q < 35784342 then (q == 35746668) else (if q < 35815376 then (q == 35784342) else (q == 35815376))) else (if q < 35946560 then (q == 35854708) else (if q < 35963185 then (q == 35946560) else (q == 35963185))))))) else (if q < 37232259 then (if q < 36646516 then (if q < 36157705 then (if q < 36097445 then (if q < 36023445 then (q == 35973040) else (q == 36023445)) else (if q < 36098122 then (q == 36097445) else (if q < 36114871 then (q == 36098122) else (q == 36114871)))) else (if q < 36302097 then (if q < 36255786 then (q == 36157705) else (if q < 36272535 then (q == 36255786) else (q == 36272535))) else (if q < 36440451 then (q == 36302097) else (if q < 36602669 then (q == 36440451) else (q == 36602669))))) else (if q < 36928644 then (if q < 36706776 then (if q < 36696707 then (q == 36646516) else (q == 36696707)) else (if q < 36756967 then (q == 36706776) else (if q < 36770980 then (q == 36756967) else (q == 36770980)))) else (if q < 37123782 then (if q < 36985428 then (q == 36928644) else (if q < 36989522 then (q == 36985428) else (q == 36989522))) else (if q < 37125170 then (q == 37123782) else (if q < 37194585 then (q == 37125170) else (q == 37194585)))))) else (if q < 37612979 then (if q < 37369565 then (if q < 37284923 then (if q < 37268174 then (q == 37232259) else (q == 37268174)) else (if q < 37302625 then (q == 37284923) else (if q < 37352816 then (q == 37302625) else (q == 37352816)))) else (if q < 37542176 then (if q < 37454311 then (q == 37369565) else (if q < 37504502 then (q == 37454311) else (q == 37504502))) else (if q < 37546039 then (q == 37542176) else (if q < 37562788 then (q == 37546039) else (q == 37562788))))) else (if q < 37888368 then (if q < 37737057 then (if q < 37721019 then (q == 37612979) else (q == 37721019)) else (if q < 37781279 then (q == 37737057) else (if q < 37872705 then (q == 37781279) else (q == 37872705)))) else (if q < 38030369 then (if q < 37941032 then (q == 37888368) else (if q < 37979794 then (q == 37941032) else (q == 37979794))) else (if q < 38040054 then (q == 38030369) else (if q < 38198285 then (q == 38040054) else (q == 38198285))))))))) else (if q < 43959243 then (if q < 40942808 then (if q < 39646202 then (if q < 39042757 then (if q < 38635903 then (if q < 38269088 then (if q < 38218897 then (q == 38215034) else (q == 38218897)) else (if q < 38485018 then (q == 38269088) else (if q < 38528814 then (q == 38485018) else (q == 38528814)))) else (if q < 38764105 then (if q < 38686478 then (q == 38635903) else (if q < 38747356 then (q == 38686478) else (q == 38747356))) else (if q < 38952419 then (q == 38764105) else (if q < 38990093 then (q == 38952419) else (q == 38990093))))) else (if q < 39320622 then (if q < 39184974 then (if q < 39181111 then (q == 39042757) else (q == 39181111)) else (if q < 39235165 then (q == 39184974) else (if q < 39251914 then (q == 39235165) else (q == 39251914)))) else (if q < 39494891 then (if q < 39359954 then (q == 39320622) else (if q < 39420214 then (q == 39359954) else (q == 39420214))) else (if q < 39511640 then (q == 39494891) else (if q < 39603368 then (q == 39511640) else (q == 39603368)))))) else (if q < 40097383 then (if q < 39797888 then (if q < 39663628 then (if q < 39662951 then (q == 39646202) else (q == 39662951)) else (if q < 39698866 then (q == 39663628) else (if q < 39737628 then (q == 39698866) else (q == 39737628)))) else (if q < 39945697 then (if q < 39837220 then (q == 39797888) else (if q < 39908023 then (q == 39837220) else (q == 39908023))) else (if q < 39976731 then (q == 39945697) else (if q < 40080634 then (q == 39976731) else (q == 40080634))))) else (if q < 40410486 then (if q < 40259477 then (if q < 40167749 then (q == 40097383) else (q == 40167749)) else (if q < 40276226 then (q == 40259477) else (if q < 40393737 then (q == 40276226) else (q == 40393737)))) else (if q < 40629028 then (if q < 40411163 then (q == 40410486) else (if q < 40568827 then (q == 40411163) else (q == 40568827))) else (if q < 40693232 then (q == 40629028) else (if q < 40753492 then (q == 40693232) else (q == 40753492))))))) else (if q < 42201409 then (if q < 41615666 then (if q < 41302563 then (if q < 41009748 then (if q < 40959557 then (q == 40942808) else (q == 40959557)) else (if q < 41242303 then (q == 41009748) else (if q < 41285137 then (q == 41242303) else (q == 41285137)))) else (if q < 41528551 then (if q < 41376563 then (q == 41302563) else (if q < 41436823 then (q == 41376563) else (q == 41436823))) else (if q < 41545300 then (q == 41528551) else (if q < 41581215 then (q == 41545300) else (q == 41581215))))) else (if q < 41859080 then (if q < 41703531 then (if q < 41665857 then (q == 41615666) else (q == 41665857)) else (if q < 41719569 then (q == 41703531) else (if q < 41855217 then (q == 41719569) else (q == 41855217)))) else (if q < 42034060 then (if q < 41898412 then (q == 41859080) else (if q < 42032672 then (q == 41898412) else (q == 42032672))) else (if q < 42050098 then (q == 42034060) else (if q < 42141149 then (q == 42050098) else (q == 42141149)))))) else (if q < 43477403 then (if q < 42948944 then (if q < 42292835 then (if q < 42276086 then (q == 42201409) else (q == 42276086)) else (if q < 42451066 then (q == 42292835) else (if q < 42511326 then (q == 42451066) else (q == 42511326)))) else (if q < 43167486 then (if q < 43000137 then (q == 42948944) else (if q < 43060397 then (q == 43000137) else (q == 43060397))) else (if q < 43303134 then (q == 43167486) else (if q < 43342466 then (q == 43303134) else (q == 43342466))))) else (if q < 43656246 then (if q < 43498015 then (if q < 43494152 then (q == 43477403) else (q == 43494152)) else (if q < 43548206 then (q == 43498015) else (if q < 43585880 then (q == 43548206) else (q == 43585880)))) else (if q < 43898983 then (if q < 43672995 then (q == 43656246) else (if q < 43807932 then (q == 43672995) else (q == 43807932))) else (if q < 43915021 then (q == 43898983) else (if q < 43916409 then (q == 43915021) else (q == 43916409)))))))) else (if q < 47969287 then (if q < 45781332 then (if q < 44942069 then (if q < 44258738 then (if q < 44090001 then (if q < 44050669 then (q == 43959243) else (q == 44050669)) else (if q < 44150261 then (q == 44090001) else (if q < 44241989 then (q == 44150261) else (q == 44241989)))) else (if q < 44572518 then (if q < 44333415 then (q == 44258738) else (if q < 44393675 then (q == 44333415) else (q == 44393675))) else (if q < 44706778 then (q == 44572518) else (if q < 44925320 then (q == 44706778) else (q == 44925320))))) else (if q < 45537918 then (if q < 45006273 then (if q < 44989524 then (q == 44942069) else (q == 44989524)) else (if q < 45224815 then (q == 45006273) else (if q < 45255849 then (q == 45224815) else (q == 45255849)))) else (if q < 45598178 then (if q < 45538595 then (q == 45537918) else (if q < 45555344 then (q == 45538595) else (q == 45555344))) else (if q < 45672855 then (q == 45598178) else (if q < 45689604 then (q == 45672855) else (q == 45689604)))))) else (if q < 46628459 then (if q < 46032610 then (if q < 45880924 then (if q < 45841592 then (q == 45781332) else (q == 45841592)) else (if q < 45972350 then (q == 45880924) else (if q < 46016572 then (q == 45972350) else (q == 46016572)))) else (if q < 46437441 then (if q < 46211453 then (q == 46032610) else (if q < 46345713 then (q == 46211453) else (q == 46345713))) else (if q < 46454190 then (q == 46437441) else (if q < 46589127 then (q == 46454190) else (q == 46589127))))) else (if q < 47480527 then (if q < 46982649 then (if q < 46764107 then (q == 46628459) else (q == 46764107)) else (if q < 47313178 then (q == 46982649) else (if q < 47420267 then (q == 47313178) else (q == 47420267)))) else (if q < 47730184 then (if q < 47638758 then (q == 47480527) else (if q < 47655507 then (q == 47638758) else (q == 47655507))) else (if q < 47790444 then (q == 47730184) else (if q < 47898921 then (q == 47790444) else (q == 47898921))))))) else (if q < 50285391 then (if q < 49302565 then (if q < 48403042 then (if q < 48212024 then (if q < 48076376 then (q == 47969287) else (q == 48076376)) else (if q < 48228062 then (q == 48212024) else (if q < 48386293 then (q == 48228062) else (q == 48386293)))) else (if q < 48646456 then (if q < 48494770 then (q == 48403042) else (if q < 48555030 then (q == 48494770) else (q == 48555030))) else (if q < 49178101 then (q == 48646456) else (if q < 49238361 then (q == 49178101) else (q == 49238361))))) else (if q < 49851636 then (if q < 49537856 then (if q < 49521107 then (q == 49302565) else (q == 49521107)) else (if q < 49834210 then (q == 49537856) else (if q < 49850959 then (q == 49834210) else (q == 49850959)))) else (if q < 50133705 then (if q < 49985896 then (q == 49851636) else (if q < 50094373 then (q == 49985896) else (q == 50094373))) else (if q < 50193965 then (q == 50133705) else (if q < 50268642 then (q == 50193965) else (q == 50268642)))))) else (if q < 52807811 then (if q < 51733308 then (if q < 50941500 then (if q < 50750482 then (q == 50285391) else (q == 50750482)) else (if q < 51295690 then (q == 50941500) else (if q < 51716559 then (q == 51295690) else (q == 51716559)))) else (if q < 52043225 then (if q < 51891539 then (q == 51733308) else (if q < 51951799 then (q == 51891539) else (q == 51951799))) else (if q < 52389417 then (q == 52043225) else (if q < 52699334 then (q == 52389417) else (q == 52699334))))) else (if q < 54446746 then (if q < 53834148 then (if q < 53491142 then (q == 52807811) else (if q < 53773888 then (q == 53491142) else (q == 53773888))) else (if q < 54147251 then (q == 53834148) else (if q < 54429997 then (q == 54147251) else (q == 54429997)))) else (if q < 56204580 then (if q < 54581683 then (q == 54446746) else (if q < 56029600 then (q == 54581683) else (q == 56029600))) else (if q < 58086929 then (q == 56204580) else (if q < 58743038 then (q == 58086929) else (q == 58743038))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk0 : scan (rejectedDemand queries 141896740 9341408 hit4) (upCost.drop 1) 4 69645176 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk1 : scan (rejectedDemand queries 141896740 9341408 hit4) (upCost.drop 1) 3 67162995 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 141896740 9341408 hit4) (upCost.drop 0) 4 69645176 0 = false := by
  change scan (rejectedDemand queries 141896740 9341408 hit4) (2482181 :: upCost.drop 1) 4 69645176 0 = false
  exact scan_reassemble (rejectedDemand queries 141896740 9341408 hit4) 2482181 (upCost.drop 1) 4 69645176 0
    (by decide) (by decide) up4Chunk0 up4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 32) 3 58743038 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 32) 2 44771157 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 31) 3 58743038 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 32) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 32) 3 58743038 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 31) 2 44793076 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 30) 3 58743038 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 31) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 31) 3 58743038 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 30) 2 44805520 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 29) 3 58743038 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 30) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 30) 3 58743038 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 29) 2 44849486 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 28) 3 58743038 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 29) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 29) 3 58743038 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 28) 2 44884937 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 27) 3 58743038 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 28) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 28) 3 58743038 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 27) 2 44948620 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 26) 3 58743038 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 27) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 27) 3 58743038 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 26) 2 45056066 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 25) 3 58743038 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 26) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 26) 3 58743038 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 25) 2 45120779 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 24) 3 58743038 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 25) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 25) 3 58743038 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 24) 2 45156156 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 23) 3 58743038 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 24) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 24) 3 58743038 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 23) 2 45233359 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 22) 3 58743038 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 23) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 23) 3 58743038 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 22) 2 45275353 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 21) 3 58743038 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 22) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 22) 3 58743038 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 21) 2 45366558 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 20) 3 58743038 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 21) 3 58743038 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 21) 3 58743038 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 20) 2 45771130 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 19) 3 58743038 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 20) 3 58743038 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 20) 3 58743038 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 19) 2 45914277 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 18) 3 58743038 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 19) 3 58743038 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 19) 3 58743038 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 18) 2 46155008 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 17) 3 58743038 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 18) 3 58743038 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 18) 3 58743038 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 17) 2 46242615 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 16) 3 58743038 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 17) 3 58743038 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 17) 3 58743038 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 16) 2 46740879 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 15) 3 58743038 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 16) 3 58743038 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 16) 3 58743038 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 15) 2 46853384 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 14) 3 58743038 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 15) 3 58743038 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 15) 3 58743038 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 14) 2 47218749 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 13) 3 58743038 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 14) 3 58743038 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 14) 3 58743038 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 13) 2 47628493 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 12) 3 58743038 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 3 58743038 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 3 58743038 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 13) 2 47928012 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 13) 1 36813467 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 12) 2 47928012 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 47928012 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 47928012 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 11) 3 58743038 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 3 58743038 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 3 58743038 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 13) 2 48419465 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 13) 1 37304920 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 12) 2 48419465 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 48419465 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 48419465 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 12) 1 37604439 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 11) 2 48419465 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 2 48419465 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 2 48419465 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 10) 3 58743038 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 11) 3 58743038 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 11) 3 58743038 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 13) 2 48964801 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 13) 1 37850256 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 12) 2 48964801 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 48964801 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 48964801 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 12) 1 38149775 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 11) 2 48964801 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 2 48964801 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 2 48964801 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 11) 1 38641228 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 10) 2 48964801 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 11) 2 48964801 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 11) 2 48964801 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 9) 3 58743038 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 10) 3 58743038 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 10) 3 58743038 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 13) 2 49159207 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 13) 1 38044662 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 12) 2 49159207 9583831 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 49159207 9583831 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 49159207 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 12) 1 38344181 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 11) 2 49159207 9583831 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 2 49159207 9583831 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 2 49159207 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 11) 1 38835634 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 10) 2 49159207 9583831 = false := by
  change scan (hit4) (10323573 :: downCost.drop 11) 2 49159207 9583831 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 11) 2 49159207 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 10) 1 39380970 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 9) 2 49159207 9583831 = false := by
  change scan (hit4) (9778237 :: downCost.drop 10) 2 49159207 9583831 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 10) 2 49159207 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 8) 3 58743038 0 = false := by
  change scan (hit4) (9583831 :: downCost.drop 9) 3 58743038 0 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 9) 3 58743038 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 13) 2 50232458 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 13) 1 39117913 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 12) 2 50232458 8510580 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 50232458 8510580 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 50232458 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 12) 1 39417432 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 11) 2 50232458 8510580 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 2 50232458 8510580 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 2 50232458 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 11) 1 39908885 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 10) 2 50232458 8510580 = false := by
  change scan (hit4) (10323573 :: downCost.drop 11) 2 50232458 8510580 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 11) 2 50232458 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 10) 1 40454221 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 9) 2 50232458 8510580 = false := by
  change scan (hit4) (9778237 :: downCost.drop 10) 2 50232458 8510580 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 10) 2 50232458 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 9) 1 40648627 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 8) 2 50232458 8510580 = false := by
  change scan (hit4) (9583831 :: downCost.drop 9) 2 50232458 8510580 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 9) 2 50232458 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 7) 3 58743038 0 = false := by
  change scan (hit4) (8510580 :: downCost.drop 8) 3 58743038 0 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 8) 3 58743038 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 13) 2 50468394 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 13) 1 39353849 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 12) 2 50468394 8274644 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 50468394 8274644 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 50468394 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 12) 1 39653368 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 11) 2 50468394 8274644 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 2 50468394 8274644 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 2 50468394 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 11) 1 40144821 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 10) 2 50468394 8274644 = false := by
  change scan (hit4) (10323573 :: downCost.drop 11) 2 50468394 8274644 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 11) 2 50468394 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 10) 1 40690157 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 9) 2 50468394 8274644 = false := by
  change scan (hit4) (9778237 :: downCost.drop 10) 2 50468394 8274644 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 10) 2 50468394 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 9) 1 40884563 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 8) 2 50468394 8274644 = false := by
  change scan (hit4) (9583831 :: downCost.drop 9) 2 50468394 8274644 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 9) 2 50468394 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 8) 1 41957814 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 7) 2 50468394 8274644 = false := by
  change scan (hit4) (8510580 :: downCost.drop 8) 2 50468394 8274644 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 8) 2 50468394 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 6) 3 58743038 0 = false := by
  change scan (hit4) (8274644 :: downCost.drop 7) 3 58743038 0 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 7) 3 58743038 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 13) 2 50962771 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 13) 1 39848226 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 12) 2 50962771 7780267 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 50962771 7780267 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 50962771 7780267
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 12) 1 40147745 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 11) 2 50962771 7780267 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 2 50962771 7780267 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 2 50962771 7780267
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 11) 1 40639198 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 10) 2 50962771 7780267 = false := by
  change scan (hit4) (10323573 :: downCost.drop 11) 2 50962771 7780267 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 11) 2 50962771 7780267
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 10) 1 41184534 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 9) 2 50962771 7780267 = false := by
  change scan (hit4) (9778237 :: downCost.drop 10) 2 50962771 7780267 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 10) 2 50962771 7780267
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 9) 1 41378940 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 8) 2 50962771 7780267 = false := by
  change scan (hit4) (9583831 :: downCost.drop 9) 2 50962771 7780267 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 9) 2 50962771 7780267
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 8) 1 42452191 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 7) 2 50962771 7780267 = false := by
  change scan (hit4) (8510580 :: downCost.drop 8) 2 50962771 7780267 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 8) 2 50962771 7780267
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 7) 1 42688127 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 6) 2 50962771 7780267 = false := by
  change scan (hit4) (8274644 :: downCost.drop 7) 2 50962771 7780267 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 7) 2 50962771 7780267
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 5) 3 58743038 0 = false := by
  change scan (hit4) (7780267 :: downCost.drop 6) 3 58743038 0 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 6) 3 58743038 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 13) 2 51221524 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 13) 1 40106979 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 12) 2 51221524 7521514 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 51221524 7521514 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 51221524 7521514
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 12) 1 40406498 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 11) 2 51221524 7521514 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 2 51221524 7521514 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 2 51221524 7521514
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 11) 1 40897951 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 10) 2 51221524 7521514 = false := by
  change scan (hit4) (10323573 :: downCost.drop 11) 2 51221524 7521514 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 11) 2 51221524 7521514
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 10) 1 41443287 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 9) 2 51221524 7521514 = false := by
  change scan (hit4) (9778237 :: downCost.drop 10) 2 51221524 7521514 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 10) 2 51221524 7521514
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 9) 1 41637693 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 8) 2 51221524 7521514 = false := by
  change scan (hit4) (9583831 :: downCost.drop 9) 2 51221524 7521514 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 9) 2 51221524 7521514
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 8) 1 42710944 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 7) 2 51221524 7521514 = false := by
  change scan (hit4) (8510580 :: downCost.drop 8) 2 51221524 7521514 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 8) 2 51221524 7521514
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 7) 1 42946880 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 6) 2 51221524 7521514 = false := by
  change scan (hit4) (8274644 :: downCost.drop 7) 2 51221524 7521514 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 7) 2 51221524 7521514
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 6) 1 43441257 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 5) 2 51221524 7521514 = false := by
  change scan (hit4) (7780267 :: downCost.drop 6) 2 51221524 7521514 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 6) 2 51221524 7521514
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 4) 3 58743038 0 = false := by
  change scan (hit4) (7521514 :: downCost.drop 5) 3 58743038 0 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 5) 3 58743038 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 13) 2 52946025 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 13) 1 41831480 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 12) 2 52946025 5797013 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 52946025 5797013 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 52946025 5797013
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 12) 1 42130999 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 11) 2 52946025 5797013 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 2 52946025 5797013 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 2 52946025 5797013
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 11) 1 42622452 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 10) 2 52946025 5797013 = false := by
  change scan (hit4) (10323573 :: downCost.drop 11) 2 52946025 5797013 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 11) 2 52946025 5797013
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 10) 1 43167788 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 9) 2 52946025 5797013 = false := by
  change scan (hit4) (9778237 :: downCost.drop 10) 2 52946025 5797013 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 10) 2 52946025 5797013
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 9) 1 43362194 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 8) 2 52946025 5797013 = false := by
  change scan (hit4) (9583831 :: downCost.drop 9) 2 52946025 5797013 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 9) 2 52946025 5797013
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 8) 1 44435445 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 7) 2 52946025 5797013 = false := by
  change scan (hit4) (8510580 :: downCost.drop 8) 2 52946025 5797013 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 8) 2 52946025 5797013
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 7) 1 44671381 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 6) 2 52946025 5797013 = false := by
  change scan (hit4) (8274644 :: downCost.drop 7) 2 52946025 5797013 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 7) 2 52946025 5797013
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 6) 1 45165758 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 5) 2 52946025 5797013 = false := by
  change scan (hit4) (7780267 :: downCost.drop 6) 2 52946025 5797013 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 6) 2 52946025 5797013
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 5) 1 45424511 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 4) 2 52946025 5797013 = false := by
  change scan (hit4) (7521514 :: downCost.drop 5) 2 52946025 5797013 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 5) 2 52946025 5797013
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 3) 3 58743038 0 = false := by
  change scan (hit4) (5797013 :: downCost.drop 4) 3 58743038 0 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 4) 3 58743038 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 13) 2 54991250 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 13) 1 43876705 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 12) 2 54991250 3751788 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 54991250 3751788 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 54991250 3751788
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 12) 1 44176224 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 11) 2 54991250 3751788 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 2 54991250 3751788 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 2 54991250 3751788
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 11) 1 44667677 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 10) 2 54991250 3751788 = false := by
  change scan (hit4) (10323573 :: downCost.drop 11) 2 54991250 3751788 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 11) 2 54991250 3751788
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 10) 1 45213013 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 9) 2 54991250 3751788 = false := by
  change scan (hit4) (9778237 :: downCost.drop 10) 2 54991250 3751788 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 10) 2 54991250 3751788
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 9) 1 45407419 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 8) 2 54991250 3751788 = false := by
  change scan (hit4) (9583831 :: downCost.drop 9) 2 54991250 3751788 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 9) 2 54991250 3751788
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 8) 1 46480670 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 7) 2 54991250 3751788 = false := by
  change scan (hit4) (8510580 :: downCost.drop 8) 2 54991250 3751788 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 8) 2 54991250 3751788
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 7) 1 46716606 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 6) 2 54991250 3751788 = false := by
  change scan (hit4) (8274644 :: downCost.drop 7) 2 54991250 3751788 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 7) 2 54991250 3751788
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 6) 1 47210983 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 5) 2 54991250 3751788 = false := by
  change scan (hit4) (7780267 :: downCost.drop 6) 2 54991250 3751788 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 6) 2 54991250 3751788
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 5) 1 47469736 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 4) 2 54991250 3751788 = false := by
  change scan (hit4) (7521514 :: downCost.drop 5) 2 54991250 3751788 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 5) 2 54991250 3751788
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 4) 1 49194237 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 3) 2 54991250 3751788 = false := by
  change scan (hit4) (5797013 :: downCost.drop 4) 2 54991250 3751788 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 4) 2 54991250 3751788
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 2) 3 58743038 0 = false := by
  change scan (hit4) (3751788 :: downCost.drop 3) 3 58743038 0 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 3) 3 58743038 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 13) 2 55750685 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 13) 1 44636140 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 12) 2 55750685 2992353 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 55750685 2992353 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 55750685 2992353
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 12) 1 44935659 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 11) 2 55750685 2992353 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 2 55750685 2992353 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 2 55750685 2992353
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 11) 1 45427112 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 10) 2 55750685 2992353 = false := by
  change scan (hit4) (10323573 :: downCost.drop 11) 2 55750685 2992353 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 11) 2 55750685 2992353
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 10) 1 45972448 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 9) 2 55750685 2992353 = false := by
  change scan (hit4) (9778237 :: downCost.drop 10) 2 55750685 2992353 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 10) 2 55750685 2992353
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 9) 1 46166854 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 8) 2 55750685 2992353 = false := by
  change scan (hit4) (9583831 :: downCost.drop 9) 2 55750685 2992353 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 9) 2 55750685 2992353
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 8) 1 47240105 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 7) 2 55750685 2992353 = false := by
  change scan (hit4) (8510580 :: downCost.drop 8) 2 55750685 2992353 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 8) 2 55750685 2992353
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 7) 1 47476041 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 6) 2 55750685 2992353 = false := by
  change scan (hit4) (8274644 :: downCost.drop 7) 2 55750685 2992353 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 7) 2 55750685 2992353
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 6) 1 47970418 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 5) 2 55750685 2992353 = false := by
  change scan (hit4) (7780267 :: downCost.drop 6) 2 55750685 2992353 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 6) 2 55750685 2992353
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 5) 1 48229171 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 4) 2 55750685 2992353 = false := by
  change scan (hit4) (7521514 :: downCost.drop 5) 2 55750685 2992353 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 5) 2 55750685 2992353
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 4) 1 49953672 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 3) 2 55750685 2992353 = false := by
  change scan (hit4) (5797013 :: downCost.drop 4) 2 55750685 2992353 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 4) 2 55750685 2992353
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 3) 1 51998897 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 2) 2 55750685 2992353 = false := by
  change scan (hit4) (3751788 :: downCost.drop 3) 2 55750685 2992353 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 3) 2 55750685 2992353
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 1) 3 58743038 0 = false := by
  change scan (hit4) (2992353 :: downCost.drop 2) 3 58743038 0 = false
  exact scan_reassemble (hit4) 2992353 (downCost.drop 2) 3 58743038 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 13) 2 56145771 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 13) 1 45031226 13711812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 12) 2 56145771 2597267 = false := by
  change scan (hit4) (11114545 :: downCost.drop 13) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 13) 2 56145771 2597267
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 12) 1 45330745 13412293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 11) 2 56145771 2597267 = false := by
  change scan (hit4) (10815026 :: downCost.drop 12) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 12) 2 56145771 2597267
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 11) 1 45822198 12920840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 10) 2 56145771 2597267 = false := by
  change scan (hit4) (10323573 :: downCost.drop 11) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 11) 2 56145771 2597267
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 10) 1 46367534 12375504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 9) 2 56145771 2597267 = false := by
  change scan (hit4) (9778237 :: downCost.drop 10) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 10) 2 56145771 2597267
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 9) 1 46561940 12181098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 8) 2 56145771 2597267 = false := by
  change scan (hit4) (9583831 :: downCost.drop 9) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 9) 2 56145771 2597267
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 8) 1 47635191 11107847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 7) 2 56145771 2597267 = false := by
  change scan (hit4) (8510580 :: downCost.drop 8) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 8) 2 56145771 2597267
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 7) 1 47871127 10871911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 6) 2 56145771 2597267 = false := by
  change scan (hit4) (8274644 :: downCost.drop 7) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 7) 2 56145771 2597267
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 6) 1 48365504 10377534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 5) 2 56145771 2597267 = false := by
  change scan (hit4) (7780267 :: downCost.drop 6) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 6) 2 56145771 2597267
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 5) 1 48624257 10118781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 4) 2 56145771 2597267 = false := by
  change scan (hit4) (7521514 :: downCost.drop 5) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 5) 2 56145771 2597267
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 4) 1 50348758 8394280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 3) 2 56145771 2597267 = false := by
  change scan (hit4) (5797013 :: downCost.drop 4) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 4) 2 56145771 2597267
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 3) 1 52393983 6349055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 2) 2 56145771 2597267 = false := by
  change scan (hit4) (3751788 :: downCost.drop 3) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 3) 2 56145771 2597267
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 2) 1 53153418 5589620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 1) 2 56145771 2597267 = false := by
  change scan (hit4) (2992353 :: downCost.drop 2) 2 56145771 2597267 = false
  exact scan_reassemble (hit4) 2992353 (downCost.drop 2) 2 56145771 2597267
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 58743038 0 = false := by
  change scan (hit4) (2597267 :: downCost.drop 1) 3 58743038 0 = false
  exact scan_reassemble (hit4) 2597267 (downCost.drop 1) 3 58743038 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 141896740 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 141896740 78986584 3 4 9341408 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([2597267,2992353,3751788] : List ℕ).toFinset downCost.toFinset 3 3751788 9341408
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299] : List ℕ).toFinset upCost.toFinset 4 7761299 20243546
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := SparseExchangePoints.answer
