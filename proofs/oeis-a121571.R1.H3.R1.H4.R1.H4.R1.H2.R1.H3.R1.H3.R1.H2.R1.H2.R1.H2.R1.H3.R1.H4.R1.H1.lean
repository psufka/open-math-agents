import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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



private def downCost : List ℕ := [5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 243357760+78981559 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 31485995 then (if q < 26710581 then (if q < 24703563 then (if q < 23949595 then (if q < 23646976 then (if q < 23443632 then (if q < 23321742 then (if q < 23298503 then (if q < 23255646 then (q == 23237184) else (q == 23255646)) else (if q < 23310971 then (q == 23298503) else (q == 23310971))) else (if q < 23399290 then (if q < 23356191 then (q == 23321742) else (q == 23356191)) else (if q < 23415490 then (q == 23399290) else (if q < 23422614 then (q == 23415490) else (q == 23422614))))) else (if q < 23548715 then (if q < 23464893 then (if q < 23449746 then (q == 23443632) else (q == 23449746)) else (if q < 23517878 then (q == 23464893) else (if q < 23546105 then (q == 23517878) else (q == 23546105)))) else (if q < 23564380 then (if q < 23552334 then (q == 23548715) else (q == 23552334)) else (if q < 23569891 then (q == 23564380) else (if q < 23629034 then (q == 23569891) else (q == 23629034)))))) else (if q < 23832134 then (if q < 23753145 then (if q < 23660358 then (if q < 23657748 then (q == 23646976) else (q == 23657748)) else (if q < 23672713 then (q == 23660358) else (if q < 23721134 then (q == 23672713) else (q == 23721134)))) else (if q < 23782731 then (if q < 23755755 then (q == 23753145) else (q == 23755755)) else (if q < 23808575 then (q == 23782731) else (if q < 23817577 then (q == 23808575) else (q == 23817577))))) else (if q < 23882187 then (if q < 23842514 then (if q < 23839904 then (q == 23832134) else (q == 23839904)) else (if q < 23851019 then (q == 23842514) else (if q < 23857695 then (q == 23851019) else (q == 23857695)))) else (if q < 23885864 then (if q < 23885275 then (q == 23882187) else (q == 23885275)) else (if q < 23888330 then (q == 23885864) else (if q < 23943115 then (q == 23888330) else (q == 23943115))))))) else (if q < 24418623 then (if q < 24113262 then (if q < 24009386 then (if q < 23990889 then (if q < 23957634 then (q == 23949595) else (q == 23957634)) else (if q < 23999909 then (q == 23990889) else (if q < 24005148 then (q == 23999909) else (q == 24005148)))) else (if q < 24079820 then (if q < 24069277 then (q == 24009386) else (q == 24069277)) else (if q < 24082430 then (q == 24079820) else (if q < 24104757 then (q == 24082430) else (q == 24104757))))) else (if q < 24247130 then (if q < 24119938 then (if q < 24116791 then (q == 24113262) else (q == 24116791)) else (if q < 24146825 then (q == 24119938) else (if q < 24191167 then (q == 24146825) else (q == 24191167)))) else (if q < 24301805 then (if q < 24296250 then (q == 24247130) else (q == 24296250)) else (if q < 24324419 then (q == 24301805) else (if q < 24412961 then (q == 24324419) else (q == 24412961)))))) else (if q < 24582279 then (if q < 24555467 then (if q < 24468026 then (if q < 24420248 then (q == 24418623) else (q == 24420248)) else (if q < 24470636 then (q == 24468026) else (if q < 24530266 then (q == 24470636) else (q == 24530266)))) else (if q < 24558493 then (if q < 24556110 then (q == 24555467) else (q == 24556110)) else (if q < 24579007 then (q == 24558493) else (if q < 24579669 then (q == 24579007) else (q == 24579669))))) else (if q < 24641422 then (if q < 24629722 then (if q < 24623831 then (q == 24582279) else (q == 24623831)) else (if q < 24632810 then (q == 24629722) else (if q < 24635865 then (q == 24632810) else (q == 24635865)))) else (if q < 24682491 then (if q < 24642070 then (q == 24641422) else (q == 24642070)) else (if q < 24685101 then (q == 24682491) else (if q < 24690650 then (q == 24685101) else (q == 24690650)))))))) else (if q < 25591395 then (if q < 25117038 then (if q < 24863407 then (if q < 24804108 then (if q < 24752683 then (if q < 24747444 then (q == 24703563) else (q == 24747444)) else (if q < 24758888 then (q == 24752683) else (q == 24758888))) else (if q < 24852292 then (if q < 24829965 then (q == 24804108) else (q == 24829965)) else (if q < 24854295 then (q == 24852292) else (if q < 24860797 then (q == 24854295) else (q == 24860797))))) else (if q < 24994665 then (if q < 24912810 then (if q < 24897663 then (q == 24863407) else (q == 24897663)) else (if q < 24970022 then (q == 24912810) else (if q < 24994022 then (q == 24970022) else (q == 24994022)))) else (if q < 25012297 then (if q < 25009687 then (q == 24994665) else (q == 25009687)) else (if q < 25051794 then (q == 25012297) else (if q < 25094893 then (q == 25051794) else (q == 25094893)))))) else (if q < 25389605 then (if q < 25265494 then (if q < 25169051 then (if q < 25160496 then (q == 25117038) else (q == 25160496)) else (if q < 25218171 then (q == 25169051) else (if q < 25246340 then (q == 25218171) else (q == 25246340)))) else (if q < 25303002 then (if q < 25277962 then (q == 25265494) else (q == 25277962)) else (if q < 25305612 then (q == 25303002) else (if q < 25305763 then (q == 25305612) else (q == 25305763))))) else (if q < 25480414 then (if q < 25416737 then (if q < 25405551 then (q == 25389605) else (q == 25405551)) else (if q < 25432636 then (q == 25416737) else (if q < 25451098 then (q == 25432636) else (q == 25451098)))) else (if q < 25527737 then (if q < 25506423 then (q == 25480414) else (q == 25506423)) else (if q < 25551643 then (q == 25527737) else (if q < 25567855 then (q == 25551643) else (q == 25567855))))))) else (if q < 26163629 then (if q < 25866683 then (if q < 25744167 then (if q < 25638998 then (if q < 25601830 then (q == 25591395) else (q == 25601830)) else (if q < 25645198 then (q == 25638998) else (if q < 25741557 then (q == 25645198) else (q == 25741557)))) else (if q < 25759832 then (if q < 25749722 then (q == 25744167) else (q == 25749722)) else (if q < 25842428 then (q == 25759832) else (if q < 25866540 then (q == 25842428) else (q == 25866540))))) else (if q < 26026924 then (if q < 25916586 then (if q < 25915943 then (q == 25866683) else (q == 25915943)) else (if q < 25972139 then (q == 25916586) else (if q < 26006410 then (q == 25972139) else (q == 26006410)))) else (if q < 26083782 then (if q < 26071748 then (q == 26026924) else (q == 26071748)) else (if q < 26086929 then (q == 26083782) else (if q < 26153086 then (q == 26086929) else (q == 26153086)))))) else (if q < 26444417 then (if q < 26290350 then (if q < 26200600 then (if q < 26166239 then (q == 26163629) else (q == 26166239)) else (if q < 26275272 then (q == 26200600) else (if q < 26277882 then (q == 26275272) else (q == 26277882)))) else (if q < 26317393 then (if q < 26315390 then (q == 26290350) else (q == 26315390)) else (if q < 26385614 then (q == 26317393) else (if q < 26417939 then (q == 26385614) else (q == 26417939))))) else (if q < 26614075 then (if q < 26499711 then (if q < 26497257 then (q == 26444417) else (q == 26497257)) else (if q < 26525484 then (q == 26499711) else (if q < 26608413 then (q == 26525484) else (q == 26608413)))) else (if q < 26651386 then (if q < 26614218 then (q == 26614075) else (q == 26614218)) else (if q < 26663478 then (q == 26651386) else (if q < 26666088 then (q == 26663478) else (q == 26666088))))))))) else (if q < 28845919 then (if q < 27768336 then (if q < 27086915 then (if q < 26864654 then (if q < 26755948 then (if q < 26725879 then (if q < 26719674 then (q == 26710581) else (q == 26719674)) else (if q < 26753945 then (q == 26725879) else (q == 26753945))) else (if q < 26771613 then (if q < 26768861 then (q == 26755948) else (q == 26768861)) else (if q < 26774459 then (q == 26771613) else (if q < 26819283 then (q == 26774459) else (q == 26819283))))) else (if q < 26981917 then (if q < 26928331 then (if q < 26913774 then (q == 26864654) else (q == 26913774)) else (if q < 26937013 then (q == 26928331) else (if q < 26941943 then (q == 26937013) else (q == 26941943)))) else (if q < 27039312 then (if q < 26984527 then (q == 26981917) else (q == 26984527)) else (if q < 27049747 then (q == 27039312) else (if q < 27064928 then (q == 27049747) else (q == 27064928)))))) else (if q < 27503483 then (if q < 27247246 then (if q < 27176017 then (if q < 27165474 then (q == 27086915) else (q == 27165474)) else (if q < 27200990 then (q == 27176017) else (if q < 27207416 then (q == 27200990) else (q == 27207416)))) else (if q < 27398002 then (if q < 27329781 then (q == 27247246) else (q == 27329781)) else (if q < 27447405 then (q == 27398002) else (if q < 27473414 then (q == 27447405) else (q == 27473414))))) else (if q < 27675866 then (if q < 27558386 then (if q < 27534846 then (q == 27503483) else (q == 27534846)) else (if q < 27611546 then (q == 27558386) else (if q < 27612189 then (q == 27611546) else (q == 27612189)))) else (if q < 27732062 then (if q < 27677869 then (q == 27675866) else (q == 27677869)) else (if q < 27735657 then (q == 27732062) else (if q < 27738267 then (q == 27735657) else (q == 27738267))))))) else (if q < 28425404 then (if q < 28077316 then (if q < 27892334 then (if q < 27833531 then (if q < 27786847 then (q == 27768336) else (q == 27786847)) else (if q < 27833674 then (q == 27833531) else (if q < 27834450 then (q == 27833674) else (q == 27834450)))) else (if q < 27973401 then (if q < 27950492 then (q == 27892334) else (q == 27950492)) else (if q < 28051789 then (q == 27973401) else (if q < 28062135 then (q == 28051789) else (q == 28062135))))) else (if q < 28219530 then (if q < 28129337 then (if q < 28099303 then (q == 28077316) else (q == 28099303)) else (if q < 28167591 then (q == 28129337) else (if q < 28173679 then (q == 28167591) else (q == 28173679)))) else (if q < 28359081 then (if q < 28282381 then (q == 28219530) else (q == 28282381)) else (if q < 28361691 then (q == 28359081) else (if q < 28384930 then (q == 28361691) else (q == 28384930)))))) else (if q < 28623934 then (if q < 28528226 then (if q < 28485802 then (if q < 28429834 then (q == 28425404) else (q == 28429834)) else (if q < 28512845 then (q == 28485802) else (if q < 28515871 then (q == 28512845) else (q == 28515871)))) else (if q < 28581209 then (if q < 28581066 then (q == 28528226) else (q == 28581066)) else (if q < 28612234 then (q == 28581209) else (if q < 28618377 then (q == 28612234) else (q == 28618377))))) else (if q < 28690257 then (if q < 28648907 then (if q < 28639869 then (q == 28623934) else (q == 28639869)) else (if q < 28664088 then (q == 28648907) else (if q < 28673162 then (q == 28664088) else (q == 28673162)))) else (if q < 28720936 then (if q < 28698027 then (q == 28690257) else (q == 28698027)) else (if q < 28735195 then (q == 28720936) else (if q < 28843309 then (q == 28735195) else (q == 28843309)))))))) else (if q < 30112005 then (if q < 29497583 then (if q < 29143008 then (if q < 28951400 then (if q < 28855422 then (if q < 28846838 then (q == 28845919) else (q == 28846838)) else (if q < 28895322 then (q == 28855422) else (q == 28895322))) else (if q < 29006303 then (if q < 28967065 then (q == 28951400) else (q == 28967065)) else (if q < 29102643 then (q == 29006303) else (if q < 29132465 then (q == 29102643) else (q == 29132465))))) else (if q < 29373472 then (if q < 29179979 then (if q < 29177369 then (q == 29143008) else (q == 29177369)) else (if q < 29296772 then (q == 29179979) else (if q < 29371469 then (q == 29296772) else (q == 29371469)))) else (if q < 29413590 then (if q < 29396442 then (q == 29373472) else (q == 29396442)) else (if q < 29433610 then (q == 29413590) else (if q < 29437792 then (q == 29433610) else (q == 29437792)))))) else (if q < 29852145 then (if q < 29593454 then (if q < 29534155 then (if q < 29525233 then (q == 29497583) else (q == 29525233)) else (if q < 29540614 then (q == 29534155) else (if q < 29584342 then (q == 29540614) else (q == 29584342)))) else (if q < 29735327 then (if q < 29642857 then (q == 29593454) else (q == 29642857)) else (if q < 29753838 then (q == 29735327) else (if q < 29824940 then (q == 29753838) else (q == 29824940))))) else (if q < 29976143 then (if q < 29873321 then (if q < 29867810 then (q == 29852145) else (q == 29867810)) else (if q < 29917483 then (q == 29873321) else (if q < 29963788 then (q == 29917483) else (q == 29963788)))) else (if q < 30029126 then (if q < 30024564 then (q == 29976143) else (q == 30024564)) else (if q < 30044307 then (q == 30029126) else (if q < 30066294 then (q == 30044307) else (q == 30066294))))))) else (if q < 30813829 then (if q < 30590925 then (if q < 30183112 then (if q < 30135598 then (if q < 30121007 then (q == 30112005) else (q == 30121007)) else (if q < 30145944 then (q == 30135598) else (if q < 30161125 then (q == 30145944) else (q == 30161125)))) else (if q < 30385860 then (if q < 30303339 then (q == 30183112) else (q == 30303339)) else (if q < 30482862 then (q == 30385860) else (if q < 30550560 then (q == 30482862) else (q == 30550560))))) else (if q < 30665018 then (if q < 30599680 then (if q < 30596730 then (q == 30590925) else (q == 30596730)) else (if q < 30605235 then (q == 30599680) else (if q < 30657248 then (q == 30605235) else (q == 30657248)))) else (if q < 30723678 then (if q < 30702186 then (q == 30665018) else (q == 30702186)) else (if q < 30756971 then (q == 30723678) else (if q < 30774066 then (q == 30756971) else (q == 30774066)))))) else (if q < 31050874 then (if q < 30930647 then (if q < 30885709 then (if q < 30859540 then (q == 30813829) else (q == 30859540)) else (if q < 30927261 then (q == 30885709) else (if q < 30929871 then (q == 30927261) else (q == 30929871)))) else (if q < 30988531 then (if q < 30945500 then (q == 30930647) else (q == 30945500)) else (if q < 31032259 then (q == 30988531) else (if q < 31047440 then (q == 31032259) else (q == 31047440))))) else (if q < 31315727 then (if q < 31147986 then (if q < 31133395 then (q == 31050874) else (q == 31133395)) else (if q < 31229758 then (q == 31147986) else (if q < 31298095 then (q == 31229758) else (q == 31298095)))) else (if q < 31380581 then (if q < 31338460 then (q == 31315727) else (q == 31338460)) else (if q < 31404783 then (q == 31380581) else (if q < 31472481 then (q == 31404783) else (q == 31472481)))))))))) else (if q < 36894355 then (if q < 33910026 then (if q < 32680539 then (if q < 32053152 then (if q < 31714574 then (if q < 31568924 then (if q < 31507605 then (if q < 31492224 then (q == 31485995) else (q == 31492224)) else (if q < 31521601 then (q == 31507605) else (q == 31521601))) else (if q < 31609042 then (if q < 31581392 then (q == 31568924) else (q == 31581392)) else (if q < 31677406 then (q == 31609042) else (if q < 31693035 then (q == 31677406) else (q == 31693035))))) else (if q < 31819136 then (if q < 31736066 then (if q < 31720167 then (q == 31714574) else (q == 31720167)) else (if q < 31769359 then (q == 31736066) else (if q < 31779794 then (q == 31769359) else (q == 31779794)))) else (if q < 31930779 then (if q < 31834801 then (q == 31819136) else (q == 31834801)) else (if q < 32044647 then (q == 31930779) else (if q < 32047597 then (q == 32044647) else (q == 32047597)))))) else (if q < 32392969 then (if q < 32150103 then (if q < 32063262 then (if q < 32059828 then (q == 32053152) else (q == 32059828)) else (if q < 32112935 then (q == 32063262) else (if q < 32128116 then (q == 32112935) else (q == 32128116)))) else (if q < 32352851 then (if q < 32220016 then (q == 32150103) else (q == 32220016)) else (if q < 32375178 then (q == 32352851) else (if q < 32390359 then (q == 32375178) else (q == 32390359))))) else (if q < 32563721 then (if q < 32469669 then (if q < 32407916 then (q == 32392969) else (q == 32407916)) else (if q < 32495357 then (q == 32469669) else (if q < 32498383 then (q == 32495357) else (q == 32498383)))) else (if q < 32581312 then (if q < 32566671 then (q == 32563721) else (q == 32566671)) else (if q < 32593780 then (q == 32581312) else (if q < 32622381 then (q == 32593780) else (q == 32622381))))))) else (if q < 33162491 then (if q < 32949577 then (if q < 32828914 then (if q < 32741057 then (if q < 32689044 then (q == 32680539) else (q == 32689044)) else (if q < 32792182 then (q == 32741057) else (if q < 32800687 then (q == 32792182) else (q == 32800687)))) else (if q < 32852700 then (if q < 32831524 then (q == 32828914) else (q == 32831524)) else (if q < 32897638 then (q == 32852700) else (if q < 32933912 then (q == 32897638) else (q == 32933912))))) else (if q < 33114977 then (if q < 32969518 then (if q < 32955522 then (q == 32949577) else (q == 32955522)) else (if q < 33029309 then (q == 32969518) else (if q < 33100386 then (q == 33029309) else (q == 33100386)))) else (if q < 33125323 then (if q < 33122713 then (q == 33114977) else (q == 33122713)) else (if q < 33140504 then (q == 33125323) else (if q < 33159881 then (q == 33140504) else (q == 33159881)))))) else (if q < 33579059 then (if q < 33378954 then (if q < 33217204 then (if q < 33168084 then (q == 33162491) else (q == 33168084)) else (if q < 33242892 then (q == 33217204) else (if q < 33282718 then (q == 33242892) else (q == 33282718)))) else (if q < 33488592 then (if q < 33420304 then (q == 33378954) else (q == 33420304)) else (if q < 33507745 then (q == 33488592) else (if q < 33576033 then (q == 33507745) else (q == 33576033))))) else (if q < 33750835 then (if q < 33701432 then (if q < 33681447 then (q == 33579059) else (q == 33681447)) else (if q < 33703057 then (q == 33701432) else (if q < 33736350 then (q == 33703057) else (q == 33736350)))) else (if q < 33776844 then (if q < 33753445 then (q == 33750835) else (q == 33753445)) else (if q < 33838276 then (q == 33776844) else (if q < 33855833 then (q == 33838276) else (q == 33855833)))))))) else (if q < 35149349 then (if q < 34582192 then (if q < 34128456 then (if q < 34014588 then (if q < 33946300 then (if q < 33915619 then (q == 33910026) else (q == 33915619)) else (if q < 34011638 then (q == 33946300) else (q == 34011638))) else (if q < 34030253 then (if q < 34026819 then (q == 34014588) else (q == 34026819)) else (if q < 34041697 then (q == 34030253) else (if q < 34103519 then (q == 34041697) else (q == 34103519))))) else (if q < 34436660 then (if q < 34143637 then (if q < 34136961 then (q == 34128456) else (q == 34136961)) else (if q < 34255280 then (q == 34143637) else (if q < 34276831 then (q == 34255280) else (q == 34276831)))) else (if q < 34500980 then (if q < 34465374 then (q == 34436660) else (q == 34465374)) else (if q < 34548303 then (q == 34500980) else (if q < 34560771 then (q == 34548303) else (q == 34560771)))))) else (if q < 34842052 then (if q < 34665121 then (if q < 34588421 then (if q < 34585811 then (q == 34582192) else (q == 34585811)) else (if q < 34603368 then (q == 34588421) else (if q < 34647530 then (q == 34603368) else (q == 34647530)))) else (if q < 34706190 then (if q < 34693835 then (q == 34665121) else (q == 34693835)) else (if q < 34759173 then (q == 34706190) else (if q < 34789232 then (q == 34759173) else (q == 34789232))))) else (if q < 34936509 then (if q < 34875991 then (if q < 34868221 then (q == 34842052) else (q == 34868221)) else (if q < 34884496 then (q == 34875991) else (if q < 34921807 then (q == 34884496) else (q == 34921807)))) else (if q < 35026976 then (if q < 35024366 then (q == 34936509) else (q == 35024366)) else (if q < 35033386 then (q == 35026976) else (if q < 35115907 then (q == 35033386) else (q == 35115907))))))) else (if q < 36008688 then (if q < 35591554 then (if q < 35446438 then (if q < 35198752 then (if q < 35184195 then (q == 35149349) else (q == 35184195)) else (if q < 35280607 then (q == 35198752) else (if q < 35387295 then (q == 35280607) else (q == 35387295)))) else (if q < 35474736 then (if q < 35449048 then (q == 35446438) else (q == 35449048)) else (if q < 35504113 then (q == 35474736) else (if q < 35551436 then (q == 35504113) else (q == 35551436))))) else (if q < 35718578 then (if q < 35659918 then (if q < 35615756 then (q == 35591554) else (q == 35615756)) else (if q < 35668423 then (q == 35659918) else (if q < 35675547 then (q == 35668423) else (q == 35675547)))) else (if q < 35913291 then (if q < 35896884 then (q == 35718578) else (q == 35896884)) else (if q < 35946287 then (q == 35913291) else (if q < 35948897 then (q == 35946287) else (q == 35948897)))))) else (if q < 36369724 then (if q < 36196583 then (if q < 36045774 then (if q < 36030109 then (q == 36008688) else (q == 36030109)) else (if q < 36095447 then (q == 36045774) else (if q < 36110628 then (q == 36095447) else (q == 36110628)))) else (if q < 36222271 then (if q < 36202528 then (q == 36196583) else (q == 36202528)) else (if q < 36298971 then (q == 36222271) else (if q < 36339089 then (q == 36298971) else (q == 36339089))))) else (if q < 36756223 then (if q < 36563824 then (if q < 36549183 then (q == 36369724) else (q == 36549183)) else (if q < 36632112 then (q == 36563824) else (if q < 36660826 then (q == 36632112) else (q == 36660826)))) else (if q < 36783199 then (if q < 36777644 then (q == 36756223) else (q == 36777644)) else (if q < 36835212 then (q == 36783199) else (if q < 36842982 then (q == 36835212) else (q == 36842982))))))))) else (if q < 42852613 then (if q < 39009488 then (if q < 37759356 then (if q < 37199716 then (if q < 37105225 then (if q < 37005616 then (if q < 36952030 then (q == 36894355) else (q == 36952030)) else (if q < 37082898 then (q == 37005616) else (q == 37082898))) else (if q < 37116340 then (if q < 37107835 then (q == 37105225) else (q == 37107835)) else (if q < 37117259 then (q == 37116340) else (if q < 37123016 then (q == 37117259) else (q == 37123016))))) else (if q < 37582747 then (if q < 37471104 then (if q < 37311359 then (q == 37199716) else (q == 37311359)) else (if q < 37558545 then (q == 37471104) else (if q < 37561571 then (q == 37558545) else (q == 37561571)))) else (if q < 37644500 then (if q < 37641890 then (q == 37582747) else (q == 37641890)) else (if q < 37685569 then (q == 37644500) else (if q < 37699565 then (q == 37685569) else (q == 37699565)))))) else (if q < 38530815 then (if q < 38012765 then (if q < 37863875 then (if q < 37855370 then (q == 37759356) else (q == 37855370)) else (if q < 37898131 then (q == 37863875) else (if q < 37997100 then (q == 37898131) else (q == 37997100)))) else (if q < 38306080 then (if q < 38018004 then (q == 38012765) else (q == 38018004)) else (if q < 38453533 then (q == 38306080) else (if q < 38483492 then (q == 38453533) else (q == 38483492))))) else (if q < 38771744 then (if q < 38570933 then (if q < 38568323 then (q == 38530815) else (q == 38568323)) else (if q < 38647633 then (q == 38570933) else (if q < 38744635 then (q == 38647633) else (q == 38744635)))) else (if q < 38867151 then (if q < 38867008 then (q == 38771744) else (q == 38867008)) else (if q < 38919021 then (q == 38867151) else (if q < 39006878 then (q == 38919021) else (q == 39006878))))))) else (if q < 40678944 then (if q < 39879396 then (if q < 39395168 then (if q < 39201068 then (if q < 39166707 then (q == 39009488) else (q == 39166707)) else (if q < 39278350 then (q == 39201068) else (if q < 39318468 then (q == 39278350) else (q == 39318468)))) else (if q < 39465921 then (if q < 39418407 then (q == 39395168) else (q == 39418407)) else (if q < 39666556 then (q == 39465921) else (if q < 39757023 then (q == 39666556) else (q == 39757023))))) else (if q < 40179095 then (if q < 39931409 then (if q < 39928799 then (q == 39879396) else (q == 39928799)) else (if q < 39984995 then (q == 39931409) else (if q < 40039780 then (q == 39984995) else (q == 40039780)))) else (if q < 40315068 then (if q < 40213456 then (q == 40179095) else (q == 40213456)) else (if q < 40330249 then (q == 40315068) else (if q < 40614624 then (q == 40330249) else (q == 40614624)))))) else (if q < 41690725 then (if q < 41099771 then (if q < 40768804 then (if q < 40738735 then (q == 40678944) else (q == 40738735)) else (if q < 40950960 then (q == 40768804) else (if q < 41062603 then (q == 40950960) else (q == 41062603)))) else (if q < 41432912 then (if q < 41362159 then (q == 41099771) else (q == 41362159)) else (if q < 41624402 then (q == 41432912) else (if q < 41627012 then (q == 41624402) else (q == 41627012))))) else (if q < 42216721 then (if q < 41846387 then (if q < 41778166 then (q == 41690725) else (q == 41778166)) else (if q < 41963348 then (q == 41846387) else (if q < 42180447 then (q == 41963348) else (q == 42180447)))) else (if q < 42398877 then (if q < 42374547 then (q == 42216721) else (q == 42374547)) else (if q < 42414058 then (q == 42398877) else (if q < 42525701 then (q == 42414058) else (q == 42525701)))))))) else (if q < 46841354 then (if q < 44834245 then (if q < 43865001 then (if q < 43386328 then (if q < 43138642 then (if q < 42964256 then (q == 42852613) else (q == 42964256)) else (if q < 43146412 then (q == 43138642) else (if q < 43183580 then (q == 43146412) else (q == 43183580)))) else (if q < 43426446 then (if q < 43411265 then (q == 43386328) else (q == 43411265)) else (if q < 43774534 then (q == 43426446) else (if q < 43861975 then (q == 43774534) else (q == 43861975))))) else (if q < 44195968 then (if q < 43930339 then (if q < 43886177 then (q == 43865001) else (q == 43886177)) else (if q < 43988999 then (q == 43930339) else (if q < 44158800 then (q == 43988999) else (q == 44158800)))) else (if q < 44316195 then (if q < 44300530 then (q == 44195968) else (q == 44300530)) else (if q < 44609510 then (q == 44316195) else (if q < 44786922 then (q == 44609510) else (q == 44786922)))))) else (if q < 45621898 then (if q < 45312918 then (if q < 45045115 then (if q < 44874363 then (q == 44834245) else (q == 44874363)) else (if q < 45048065 then (q == 45045115) else (if q < 45222451 then (q == 45048065) else (q == 45222451)))) else (if q < 45393437 then (if q < 45378256 then (q == 45312918) else (q == 45378256)) else (if q < 45470137 then (q == 45393437) else (if q < 45581780 then (q == 45470137) else (q == 45581780))))) else (if q < 46162959 then (if q < 45969986 then (if q < 45831992 then (q == 45621898) else (q == 45831992)) else (if q < 46060453 then (q == 45969986) else (if q < 46125791 then (q == 46060453) else (q == 46125791)))) else (if q < 46482525 then (if q < 46234839 then (q == 46162959) else (q == 46234839)) else (if q < 46508213 then (q == 46482525) else (if q < 46753913 then (q == 46508213) else (q == 46753913))))))) else (if q < 49564292 then (if q < 47930442 then (if q < 47128924 then (if q < 46946768 then (if q < 46918054 then (q == 46841354) else (q == 46918054)) else (if q < 46982374 then (q == 46946768) else (if q < 47042165 then (q == 46982374) else (q == 47042165)))) else (if q < 47588889 then (if q < 47279909 then (q == 47128924) else (q == 47279909)) else (if q < 47665589 then (q == 47588889) else (if q < 47868689 then (q == 47665589) else (q == 47868689))))) else (if q < 48449516 then (if q < 48141312 then (if q < 48027444 then (q == 47930442) else (q == 48027444)) else (if q < 48149817 then (q == 48141312) else (if q < 48201830 then (q == 48149817) else (q == 48201830)))) else (if q < 48677977 then (if q < 48592022 then (q == 48449516) else (q == 48592022)) else (if q < 48949365 then (q == 48677977) else (if q < 49030577 then (q == 48949365) else (q == 49030577)))))) else (if q < 52009956 then (if q < 50108303 then (if q < 49897433 then (if q < 49604410 then (q == 49564292) else (q == 49604410)) else (if q < 49952498 then (q == 49897433) else (if q < 50042965 then (q == 49952498) else (q == 50042965)))) else (if q < 50964886 then (if q < 50644968 then (q == 50108303) else (q == 50644968)) else (if q < 51571401 then (q == 50964886) else (if q < 51648101 then (q == 51571401) else (q == 51648101))))) else (if q < 56411733 then (if q < 52660489 then (if q < 52466389 then (q == 52009956) else (q == 52466389)) else (if q < 52931877 then (q == 52660489) else (if q < 54627480 then (q == 52931877) else (q == 54627480)))) else (if q < 58313386 then (if q < 57874831 then (q == 56411733) else (q == 57874831)) else (if q < 59235307 then (q == 58313386) else (if q < 60930910 then (q == 59235307) else (q == 60930910)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 243357760 23230851 hit4) (upCost.drop 0) 4 55750708 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 12) 3 60930910 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 12) 2 44002922 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 11) 3 60930910 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 3 60930910 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 3 60930910 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 11) 2 44238858 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 10) 3 60930910 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 3 60930910 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 3 60930910 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 12) 2 44733235 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 12) 1 27805247 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 11) 2 44733235 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 44733235 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 44733235 16197675
    (by decide) (by decide) down4Chunk5 down4Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 1 28041183 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 10) 2 44733235 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 44733235 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 44733235 16197675
    (by decide) (by decide) down4Chunk7 down4Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 9) 3 60930910 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 3 60930910 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 3 60930910 0
    (by decide) (by decide) down4Chunk4 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 17) 2 44991988 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 17) 1 25460035 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 16) 2 44991988 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 44991988 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 44991988 15938922
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 16) 1 25759554 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 15) 2 44991988 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 44991988 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 44991988 15938922
    (by decide) (by decide) down4Chunk13 down4Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 15) 1 26251007 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 14) 2 44991988 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 44991988 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 44991988 15938922
    (by decide) (by decide) down4Chunk15 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 14) 1 26796343 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 13) 2 44991988 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 44991988 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 44991988 15938922
    (by decide) (by decide) down4Chunk17 down4Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 13) 1 26990749 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 12) 2 44991988 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 44991988 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 44991988 15938922
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 12) 1 28064000 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 11) 2 44991988 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 44991988 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 44991988 15938922
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 11) 1 28299936 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 10) 2 44991988 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 44991988 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 44991988 15938922
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 10) 1 28794313 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 9) 2 44991988 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 44991988 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 44991988 15938922
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 8) 3 60930910 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 3 60930910 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 3 60930910 0
    (by decide) (by decide) down4Chunk10 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 17) 2 46716489 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 17) 1 27184536 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 16) 2 46716489 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 46716489 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 46716489 14214421
    (by decide) (by decide) down4Chunk29 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 16) 1 27484055 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 15) 2 46716489 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 46716489 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 46716489 14214421
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 15) 1 27975508 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 14) 2 46716489 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 46716489 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 46716489 14214421
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 14) 1 28520844 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 13) 2 46716489 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 46716489 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 46716489 14214421
    (by decide) (by decide) down4Chunk35 down4Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 13) 1 28715250 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 12) 2 46716489 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 46716489 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 46716489 14214421
    (by decide) (by decide) down4Chunk37 down4Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 12) 1 29788501 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 11) 2 46716489 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 46716489 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 46716489 14214421
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 11) 1 30024437 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 10) 2 46716489 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 46716489 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 46716489 14214421
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 10) 1 30518814 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 9) 2 46716489 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 46716489 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 46716489 14214421
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 9) 1 30777567 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 8) 2 46716489 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 46716489 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 46716489 14214421
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 7) 3 60930910 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 3 60930910 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 3 60930910 0
    (by decide) (by decide) down4Chunk28 down4Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 17) 2 48761714 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 17) 1 29229761 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 16) 2 48761714 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 48761714 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 48761714 12169196
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 16) 1 29529280 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 15) 2 48761714 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 48761714 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 48761714 12169196
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 15) 1 30020733 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 14) 2 48761714 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 48761714 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 48761714 12169196
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 14) 1 30566069 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 13) 2 48761714 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 48761714 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 48761714 12169196
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 13) 1 30760475 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 12) 2 48761714 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 48761714 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 48761714 12169196
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 12) 1 31833726 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 11) 2 48761714 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 48761714 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 48761714 12169196
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 11) 1 32069662 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 10) 2 48761714 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 48761714 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 48761714 12169196
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 10) 1 32564039 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 9) 2 48761714 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 48761714 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 48761714 12169196
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 9) 1 32822792 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 8) 2 48761714 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 48761714 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 48761714 12169196
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 8) 1 34547293 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 7) 2 48761714 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 48761714 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 48761714 12169196
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 6) 3 60930910 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 3 60930910 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 3 60930910 0
    (by decide) (by decide) down4Chunk48 down4Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 17) 2 49521149 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 17) 1 29989196 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 16) 2 49521149 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 49521149 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 49521149 11409761
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 16) 1 30288715 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 15) 2 49521149 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 49521149 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 49521149 11409761
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 15) 1 30780168 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 14) 2 49521149 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 49521149 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 49521149 11409761
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 14) 1 31325504 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 13) 2 49521149 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 49521149 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 49521149 11409761
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 13) 1 31519910 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 12) 2 49521149 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 49521149 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 49521149 11409761
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 12) 1 32593161 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 11) 2 49521149 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 49521149 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 49521149 11409761
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 11) 1 32829097 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 10) 2 49521149 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 49521149 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 49521149 11409761
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 10) 1 33323474 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 9) 2 49521149 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 49521149 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 49521149 11409761
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 9) 1 33582227 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 8) 2 49521149 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 49521149 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 49521149 11409761
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 8) 1 35306728 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 7) 2 49521149 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 49521149 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 49521149 11409761
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 7) 1 37351953 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 6) 2 49521149 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 49521149 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 49521149 11409761
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 5) 3 60930910 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 3 60930910 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 3 60930910 0
    (by decide) (by decide) down4Chunk70 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 17) 2 49916235 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 17) 1 30384282 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 16) 2 49916235 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 49916235 11014675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 16) 1 30683801 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 15) 2 49916235 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 49916235 11014675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 15) 1 31175254 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 14) 2 49916235 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 49916235 11014675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 14) 1 31720590 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 13) 2 49916235 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 49916235 11014675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 13) 1 31914996 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 12) 2 49916235 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 49916235 11014675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 12) 1 32988247 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 11) 2 49916235 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 49916235 11014675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 11) 1 33224183 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 10) 2 49916235 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 49916235 11014675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 10) 1 33718560 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 9) 2 49916235 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 49916235 11014675
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 9) 1 33977313 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 8) 2 49916235 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 49916235 11014675
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 8) 1 35701814 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 7) 2 49916235 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 49916235 11014675
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 7) 1 37747039 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 6) 2 49916235 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 49916235 11014675
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 6) 1 38506474 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 5) 2 49916235 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 49916235 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 49916235 11014675
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 4) 3 60930910 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 3 60930910 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 3 60930910 0
    (by decide) (by decide) down4Chunk94 down4Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 17) 2 50738056 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 17) 1 31206103 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 16) 2 50738056 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 50738056 10192854
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 16) 1 31505622 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 15) 2 50738056 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 50738056 10192854
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 15) 1 31997075 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 14) 2 50738056 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 50738056 10192854
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 14) 1 32542411 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 13) 2 50738056 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 50738056 10192854
    (by decide) (by decide) down4Chunk127 down4Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 13) 1 32736817 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 12) 2 50738056 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 50738056 10192854
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 12) 1 33810068 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 11) 2 50738056 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 50738056 10192854
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 11) 1 34046004 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 10) 2 50738056 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 50738056 10192854
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 10) 1 34540381 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 9) 2 50738056 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 50738056 10192854
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 9) 1 34799134 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 8) 2 50738056 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 50738056 10192854
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 8) 1 36523635 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 7) 2 50738056 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 50738056 10192854
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 7) 1 38568860 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 6) 2 50738056 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 50738056 10192854
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 6) 1 39328295 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 5) 2 50738056 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 50738056 10192854
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 5) 1 39723381 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 4) 2 50738056 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 2 50738056 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 2 50738056 10192854
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 3) 3 60930910 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 4) 3 60930910 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 4) 3 60930910 0
    (by decide) (by decide) down4Chunk120 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 17) 2 52052694 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 17) 1 32520741 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 16) 2 52052694 8878216 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 52052694 8878216
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 16) 1 32820260 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 15) 2 52052694 8878216 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 52052694 8878216
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 15) 1 33311713 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 14) 2 52052694 8878216 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 52052694 8878216
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 14) 1 33857049 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 13) 2 52052694 8878216 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 52052694 8878216
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 13) 1 34051455 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 12) 2 52052694 8878216 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 52052694 8878216
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 12) 1 35124706 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 11) 2 52052694 8878216 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 52052694 8878216
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 11) 1 35360642 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 10) 2 52052694 8878216 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 52052694 8878216
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 10) 1 35855019 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 9) 2 52052694 8878216 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 52052694 8878216
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 9) 1 36113772 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 8) 2 52052694 8878216 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 52052694 8878216
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 8) 1 37838273 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 7) 2 52052694 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 52052694 8878216
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 7) 1 39883498 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 6) 2 52052694 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 52052694 8878216
    (by decide) (by decide) down4Chunk169 down4Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 6) 1 40642933 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 5) 2 52052694 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 52052694 8878216
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 5) 1 41038019 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 4) 2 52052694 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 2 52052694 8878216
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 4) 1 41859840 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 3) 2 52052694 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 4) 2 52052694 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 4) 2 52052694 8878216
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 2) 3 60930910 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 3) 3 60930910 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 3) 3 60930910 0
    (by decide) (by decide) down4Chunk148 down4Chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 17) 2 52513502 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 17) 1 32981549 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 16) 2 52513502 8417408 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 52513502 8417408
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 16) 1 33281068 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 15) 2 52513502 8417408 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 52513502 8417408
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 15) 1 33772521 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 14) 2 52513502 8417408 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 52513502 8417408
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 14) 1 34317857 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 13) 2 52513502 8417408 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 52513502 8417408
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 13) 1 34512263 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 12) 2 52513502 8417408 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 52513502 8417408
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 12) 1 35585514 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 11) 2 52513502 8417408 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 52513502 8417408
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 11) 1 35821450 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 10) 2 52513502 8417408 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 52513502 8417408
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 10) 1 36315827 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 9) 2 52513502 8417408 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 52513502 8417408
    (by decide) (by decide) down4Chunk193 down4Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 9) 1 36574580 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 8) 2 52513502 8417408 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 52513502 8417408
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 8) 1 38299081 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 7) 2 52513502 8417408 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 52513502 8417408
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 7) 1 40344306 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 6) 2 52513502 8417408 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 52513502 8417408
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 6) 1 41103741 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 5) 2 52513502 8417408 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 52513502 8417408
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 5) 1 41498827 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 4) 2 52513502 8417408 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 2 52513502 8417408
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 4) 1 42320648 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 3) 2 52513502 8417408 = false := by
  change scan (hit4) (10192854 :: downCost.drop 4) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 4) 2 52513502 8417408
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 3) 1 43635286 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 2) 2 52513502 8417408 = false := by
  change scan (hit4) (8878216 :: downCost.drop 3) 2 52513502 8417408 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 3) 2 52513502 8417408
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 1) 3 60930910 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 2) 3 60930910 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 2) 3 60930910 0
    (by decide) (by decide) down4Chunk178 down4Chunk209

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 17) 2 54995683 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 17) 1 35463730 25467180 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 16) 2 54995683 5935227 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 54995683 5935227
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 16) 1 35763249 25167661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 15) 2 54995683 5935227 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 54995683 5935227
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 15) 1 36254702 24676208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 14) 2 54995683 5935227 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 54995683 5935227
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 14) 1 36800038 24130872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 13) 2 54995683 5935227 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 54995683 5935227
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 13) 1 36994444 23936466 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 12) 2 54995683 5935227 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 54995683 5935227
    (by decide) (by decide) down4Chunk219 down4Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 12) 1 38067695 22863215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 11) 2 54995683 5935227 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 54995683 5935227
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 11) 1 38303631 22627279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 10) 2 54995683 5935227 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 54995683 5935227
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 10) 1 38798008 22132902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 9) 2 54995683 5935227 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 54995683 5935227
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 9) 1 39056761 21874149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 8) 2 54995683 5935227 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 54995683 5935227
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 8) 1 40781262 20149648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 7) 2 54995683 5935227 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 54995683 5935227
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 7) 1 42826487 18104423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 6) 2 54995683 5935227 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 54995683 5935227
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 6) 1 43585922 17344988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 5) 2 54995683 5935227 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 54995683 5935227
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 5) 1 43981008 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 4) 2 54995683 5935227 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 2 54995683 5935227
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 4) 1 44802829 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 3) 2 54995683 5935227 = false := by
  change scan (hit4) (10192854 :: downCost.drop 4) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 4) 2 54995683 5935227
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 3) 1 46117467 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 2) 2 54995683 5935227 = false := by
  change scan (hit4) (8878216 :: downCost.drop 3) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 3) 2 54995683 5935227
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 2) 1 46578275 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 1) 2 54995683 5935227 = false := by
  change scan (hit4) (8417408 :: downCost.drop 2) 2 54995683 5935227 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 2) 2 54995683 5935227
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 60930910 0 = false := by
  change scan (hit4) (5935227 :: downCost.drop 1) 3 60930910 0 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 1) 3 60930910 0
    (by decide) (by decide) down4Chunk210 down4Chunk243

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 243357760 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 243357760 78981559 3 4 23230851 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([5935227,8417408,8878216] : List ℕ).toFinset downCost.toFinset 3 8878216 23230851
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := SparseExchangePoints.answer
