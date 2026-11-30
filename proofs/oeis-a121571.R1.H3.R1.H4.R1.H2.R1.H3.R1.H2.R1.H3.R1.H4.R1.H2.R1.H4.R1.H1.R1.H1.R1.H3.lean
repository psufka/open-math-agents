import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 142718561+78164763 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 20555463 then (if q < 16167745 then (if q < 14231788 then (if q < 13410418 then (if q < 13014077 then (if q < 12824717 then (if q < 12737560 then (if q < 12662499 then (if q < 12595683 then (q == 12563291) else (if q < 12602623 then (q == 12595683) else (q == 12602623))) else (if q < 12687411 then (if q < 12662883 then (q == 12662499) else (q == 12662883)) else (if q < 12704160 then (q == 12687411) else (q == 12704160)))) else (if q < 12754309 then (if q < 12740075 then (q == 12737560) else (if q < 12740077 then (q == 12740075) else (q == 12740077))) else (if q < 12774526 then (if q < 12756826 then (q == 12754309) else (q == 12756826)) else (if q < 12783871 then (q == 12774526) else (q == 12783871))))) else (if q < 12905620 then (if q < 12868564 then (if q < 12846037 then (q == 12824717) else (if q < 12862391 then (q == 12846037) else (q == 12862391))) else (if q < 12888871 then (if q < 12878429 then (q == 12868564) else (q == 12878429)) else (if q < 12890960 then (q == 12888871) else (q == 12890960)))) else (if q < 12980297 then (if q < 12928824 then (if q < 12906297 then (q == 12905620) else (q == 12906297)) else (if q < 12941535 then (q == 12928824) else (q == 12941535))) else (if q < 12993028 then (if q < 12983841 then (q == 12980297) else (q == 12983841)) else (if q < 13002413 then (q == 12993028) else (q == 13002413)))))) else (if q < 13207476 then (if q < 13070606 then (if q < 13040557 then (if q < 13017940 then (q == 13014077) else (if q < 13019162 then (q == 13017940) else (q == 13019162))) else (if q < 13057272 then (if q < 13053180 then (q == 13040557) else (q == 13053180)) else (if q < 13069929 then (q == 13057272) else (q == 13069929)))) else (if q < 13188366 then (if q < 13079889 then (q == 13070606) else (if q < 13150692 then (q == 13079889) else (q == 13150692))) else (if q < 13192920 then (if q < 13191532 then (q == 13188366) else (q == 13191532)) else (if q < 13204866 then (q == 13192920) else (q == 13204866))))) else (if q < 13313343 then (if q < 13219400 then (if q < 13208958 then (q == 13207476) else (if q < 13211570 then (q == 13208958) else (q == 13211570))) else (if q < 13266587 then (if q < 13245150 then (q == 13219400) else (q == 13245150)) else (if q < 13300009 then (q == 13266587) else (q == 13300009)))) else (if q < 13345830 then (if q < 13326847 then (if q < 13323303 then (q == 13313343) else (q == 13323303)) else (if q < 13340052 then (q == 13326847) else (q == 13340052))) else (if q < 13352675 then (if q < 13347218 then (q == 13345830) else (q == 13347218)) else (if q < 13360269 then (q == 13352675) else (q == 13360269))))))) else (if q < 13784836 then (if q < 13575679 then (if q < 13487612 then (if q < 13436168 then (if q < 13412935 then (q == 13410418) else (if q < 13434946 then (q == 13412935) else (q == 13434946))) else (if q < 13451695 then (if q < 13440031 then (q == 13436168) else (q == 13440031)) else (if q < 13454307 then (q == 13451695) else (q == 13454307)))) else (if q < 13504361 then (if q < 13490222 then (q == 13487612) else (if q < 13502146 then (q == 13490222) else (q == 13502146))) else (if q < 13518895 then (if q < 13506971 then (q == 13504361) else (q == 13506971)) else (if q < 13524673 then (q == 13518895) else (q == 13524673))))) else (if q < 13670186 then (if q < 13636406 then (if q < 13609926 then (q == 13575679) else (if q < 13615011 then (q == 13609926) else (q == 13615011))) else (if q < 13653155 then (if q < 13639950 then (q == 13636406) else (q == 13639950)) else (if q < 13653832 then (q == 13653155) else (q == 13653832)))) else (if q < 13749948 then (if q < 13676359 then (if q < 13675271 then (q == 13670186) else (q == 13675271)) else (if q < 13714033 then (q == 13676359) else (q == 13714033))) else (if q < 13766697 then (if q < 13764224 then (q == 13749948) else (q == 13764224)) else (if q < 13768087 then (q == 13766697) else (q == 13768087)))))) else (if q < 14003327 then (if q < 13935901 then (if q < 13901259 then (if q < 13858425 then (q == 13784836) else (if q < 13871697 then (q == 13858425) else (q == 13871697))) else (if q < 13918685 then (if q < 13918008 then (q == 13901259) else (q == 13918008)) else (if q < 13922696 then (q == 13918685) else (q == 13922696)))) else (if q < 13959105 then (if q < 13939445 then (q == 13935901) else (if q < 13943067 then (q == 13939445) else (q == 13943067))) else (if q < 13992685 then (if q < 13969452 then (q == 13959105) else (q == 13969452)) else (if q < 13996161 then (q == 13992685) else (q == 13996161))))) else (if q < 14158997 then (if q < 14092277 then (if q < 14052945 then (q == 14003327) else (if q < 14074382 then (q == 14052945) else (q == 14074382))) else (if q < 14107804 then (if q < 14094753 then (q == 14092277) else (q == 14094753)) else (if q < 14110416 then (q == 14107804) else (q == 14110416)))) else (if q < 14200754 then (if q < 14163080 then (if q < 14160470 then (q == 14158997) else (q == 14160470)) else (if q < 14185477 then (q == 14163080) else (q == 14185477))) else (if q < 14202226 then (if q < 14201842 then (q == 14200754) else (q == 14201842)) else (if q < 14219257 then (q == 14202226) else (q == 14219257)))))))) else (if q < 15209529 then (if q < 14750862 then (if q < 14514534 then (if q < 14420333 then (if q < 14326346 then (if q < 14252417 then (q == 14231788) else (if q < 14262102 then (q == 14252417) else (q == 14262102))) else (if q < 14352440 then (if q < 14335691 then (q == 14326346) else (q == 14335691)) else (if q < 14370142 then (q == 14352440) else (q == 14370142)))) else (if q < 14440945 then (if q < 14422806 then (q == 14420333) else (if q < 14437082 then (q == 14422806) else (q == 14437082))) else (if q < 14484972 then (if q < 14461994 then (q == 14440945) else (q == 14461994)) else (if q < 14501326 then (q == 14484972) else (q == 14501326))))) else (if q < 14648794 then (if q < 14531283 then (if q < 14514660 then (q == 14514534) else (if q < 14527806 then (q == 14514660) else (q == 14527806))) else (if q < 14619232 then (if q < 14545232 then (q == 14531283) else (q == 14545232)) else (if q < 14636263 then (q == 14619232) else (q == 14636263)))) else (if q < 14666220 then (if q < 14656875 then (if q < 14653012 then (q == 14648794) else (q == 14653012)) else (if q < 14665543 then (q == 14656875) else (q == 14665543))) else (if q < 14707066 then (if q < 14679492 then (q == 14666220) else (q == 14679492)) else (if q < 14744740 then (q == 14707066) else (q == 14744740)))))) else (if q < 14962238 then (if q < 14858335 then (if q < 14815106 then (if q < 14771220 then (q == 14750862) else (if q < 14787969 then (q == 14771220) else (q == 14787969))) else (if q < 14831855 then (if q < 14823884 then (q == 14815106) else (q == 14823884)) else (if q < 14857951 then (q == 14831855) else (q == 14857951)))) else (if q < 14935529 then (if q < 14884085 then (q == 14858335) else (if q < 14908526 then (q == 14884085) else (q == 14908526))) else (if q < 14948289 then (if q < 14946200 then (q == 14935529) else (q == 14946200)) else (if q < 14952278 then (q == 14948289) else (q == 14952278))))) else (if q < 15075269 then (if q < 14986153 then (if q < 14966792 then (q == 14962238) else (if q < 14969404 then (q == 14966792) else (q == 14969404))) else (if q < 15057843 then (if q < 15008549 then (q == 14986153) else (q == 15008549)) else (if q < 15073881 then (q == 15057843) else (q == 15073881)))) else (if q < 15118103 then (if q < 15101749 then (if q < 15097886 then (q == 15075269) else (q == 15097886)) else (if q < 15110509 then (q == 15101749) else (q == 15110509))) else (if q < 15170769 then (if q < 15141081 then (q == 15118103) else (q == 15141081)) else (if q < 15197865 then (q == 15170769) else (q == 15197865))))))) else (if q < 15691880 then (if q < 15417598 then (if q < 15276729 then (if q < 15248861 then (if q < 15212141 then (q == 15209529) else (if q < 15214614 then (q == 15212141) else (q == 15214614))) else (if q < 15264805 then (if q < 15262195 then (q == 15248861) else (q == 15262195)) else (if q < 15275341 then (q == 15264805) else (q == 15275341)))) else (if q < 15383818 then (if q < 15292767 then (q == 15276729) else (if q < 15309121 then (q == 15292767) else (q == 15309121))) else (if q < 15403159 then (if q < 15400849 then (q == 15383818) else (q == 15400849)) else (if q < 15407022 then (q == 15403159) else (q == 15407022))))) else (if q < 15540194 then (if q < 15497360 then (if q < 15444078 then (q == 15417598) else (if q < 15492275 then (q == 15444078) else (q == 15492275))) else (if q < 15522299 then (if q < 15518755 then (q == 15497360) else (q == 15518755)) else (if q < 15535504 then (q == 15522299) else (q == 15535504)))) else (if q < 15582002 then (if q < 15552535 then (if q < 15542670 then (q == 15540194) else (q == 15542670)) else (if q < 15557620 then (q == 15552535) else (q == 15557620))) else (if q < 15631620 then (if q < 15608387 then (q == 15582002) else (q == 15608387)) else (if q < 15642262 then (q == 15631620) else (q == 15642262)))))) else (if q < 15918304 then (if q < 15783608 then (if q < 15716939 then (if q < 15693735 then (q == 15691880) else (if q < 15697279 then (q == 15693735) else (q == 15697279))) else (if q < 15733688 then (if q < 15731378 then (q == 15716939) else (q == 15731378)) else (if q < 15753995 then (q == 15733688) else (q == 15753995)))) else (if q < 15868250 then (if q < 15825416 then (if q < 15800357 then (q == 15783608) else (q == 15800357)) else (if q < 15865638 then (q == 15825416) else (q == 15865638))) else (if q < 15884999 then (if q < 15870723 then (q == 15868250) else (q == 15870723)) else (if q < 15885676 then (q == 15884999) else (q == 15885676))))) else (if q < 16059268 then (if q < 15959676 then (if q < 15920914 then (q == 15918304) else (if q < 15958588 then (q == 15920914) else (q == 15958588))) else (if q < 16019936 then (if q < 15974626 then (q == 15959676) else (q == 15974626)) else (if q < 16026781 then (q == 16019936) else (q == 16026781)))) else (if q < 16114137 then (if q < 16100929 then (if q < 16084180 then (q == 16059268) else (q == 16084180)) else (if q < 16110274 then (q == 16100929) else (q == 16110274))) else (if q < 16153469 then (if q < 16148384 then (q == 16114137) else (q == 16148384)) else (if q < 16165133 then (q == 16153469) else (q == 16165133))))))))) else (if q < 18184738 then (if q < 17181605 then (if q < 16706123 then (if q < 16410155 then (if q < 16302682 then (if q < 16242806 then (if q < 16191613 then (q == 16167745) else (if q < 16198779 then (q == 16191613) else (q == 16198779))) else (if q < 16287729 then (if q < 16252491 then (q == 16242806) else (q == 16252491)) else (if q < 16289117 then (q == 16287729) else (q == 16289117)))) else (if q < 16319431 then (if q < 16303066 then (q == 16302682) else (if q < 16305155 then (q == 16303066) else (q == 16305155))) else (if q < 16389797 then (if q < 16383675 then (q == 16319431) else (q == 16383675)) else (if q < 16396206 then (q == 16389797) else (q == 16396206))))) else (if q < 16545803 then (if q < 16456466 then (if q < 16414709 then (q == 16410155) else (if q < 16427471 then (q == 16414709) else (q == 16427471))) else (if q < 16498274 then (if q < 16481525 then (q == 16456466) else (q == 16481525)) else (if q < 16531143 then (q == 16498274) else (q == 16531143)))) else (if q < 16632534 then (if q < 16585135 then (if q < 16547892 then (q == 16545803) else (q == 16547892)) else (if q < 16615785 then (q == 16585135) else (q == 16615785))) else (if q < 16696778 then (if q < 16633211 then (q == 16632534) else (q == 16633211)) else (if q < 16697455 then (q == 16696778) else (q == 16697455)))))) else (if q < 16915280 then (if q < 16766383 then (if q < 16720072 then (if q < 16710112 then (q == 16706123) else (if q < 16714204 then (q == 16710112) else (q == 16714204))) else (if q < 16740684 then (if q < 16736821 then (q == 16720072) else (q == 16736821)) else (if q < 16757038 then (q == 16740684) else (q == 16757038)))) else (if q < 16831715 then (if q < 16790875 then (q == 16766383) else (if q < 16828549 then (q == 16790875) else (q == 16828549))) else (if q < 16851076 then (if q < 16848464 then (q == 16831715) else (q == 16848464)) else (if q < 16898915 then (q == 16851076) else (q == 16898915))))) else (if q < 17050601 then (if q < 16975540 then (if q < 16915664 then (q == 16915280) else (if q < 16940192 then (q == 16915664) else (q == 16940192))) else (if q < 17000452 then (if q < 16992858 then (q == 16975540) else (q == 16992858)) else (if q < 17039784 then (q == 17000452) else (q == 17039784)))) else (if q < 17157690 then (if q < 17131210 then (if q < 17053118 then (q == 17050601) else (q == 17053118)) else (if q < 17141652 then (q == 17131210) else (q == 17141652))) else (if q < 17164856 then (if q < 17159078 then (q == 17157690) else (q == 17159078)) else (if q < 17175432 then (q == 17164856) else (q == 17175432))))))) else (if q < 17732460 then (if q < 17501407 then (if q < 17332670 then (if q < 17204001 then (if q < 17191470 then (q == 17181605) else (if q < 17201912 then (q == 17191470) else (q == 17201912))) else (if q < 17293338 then (if q < 17255194 then (q == 17204001) else (q == 17255194)) else (if q < 17315454 then (q == 17293338) else (q == 17315454)))) else (if q < 17392930 then (if q < 17366221 then (q == 17332670) else (if q < 17370313 then (q == 17366221) else (q == 17370313))) else (if q < 17464351 then (if q < 17422543 then (q == 17392930) else (q == 17422543)) else (if q < 17484658 then (q == 17464351) else (q == 17484658))))) else (if q < 17596301 then (if q < 17524611 then (if q < 17504573 then (q == 17501407) else (if q < 17507185 then (q == 17504573) else (q == 17507185))) else (if q < 17576084 then (if q < 17558191 then (q == 17524611) else (q == 17558191)) else (if q < 17579628 then (q == 17576084) else (q == 17579628)))) else (if q < 17636344 then (if q < 17598611 then (if q < 17597523 then (q == 17596301) else (q == 17597523)) else (if q < 17613050 then (q == 17598611) else (q == 17613050))) else (if q < 17658871 then (if q < 17648967 then (q == 17636344) else (q == 17648967)) else (if q < 17665716 then (q == 17658871) else (q == 17665716)))))) else (if q < 17925579 then (if q < 17800653 then (if q < 17750599 then (if q < 17747987 then (q == 17732460) else (if q < 17749209 then (q == 17747987) else (q == 17749209))) else (if q < 17767348 then (if q < 17753072 then (q == 17750599) else (q == 17753072)) else (if q < 17787319 then (q == 17767348) else (q == 17787319)))) else (if q < 17840937 then (if q < 17815187 then (if q < 17803263 then (q == 17800653) else (q == 17803263)) else (if q < 17837714 then (q == 17815187) else (q == 17837714))) else (if q < 17911303 then (if q < 17875388 then (q == 17840937) else (q == 17875388)) else (if q < 17922967 then (q == 17911303) else (q == 17922967))))) else (if q < 18077265 then (if q < 17949447 then (if q < 17928052 then (q == 17925579) else (if q < 17941617 then (q == 17928052) else (q == 17941617))) else (if q < 18027074 then (if q < 18010325 then (q == 17949447) else (q == 18010325)) else (if q < 18062989 then (q == 18027074) else (q == 18062989)))) else (if q < 18154040 then (if q < 18120460 then (if q < 18081128 then (q == 18077265) else (q == 18081128)) else (if q < 18141509 then (q == 18120460) else (q == 18141509))) else (if q < 18170078 then (if q < 18167989 then (q == 18154040) else (q == 18167989)) else (if q < 18171466 then (q == 18170078) else (q == 18171466)))))))) else (if q < 19282445 then (if q < 18780587 then (if q < 18467484 then (if q < 18272146 then (if q < 18235737 then (if q < 18214300 then (q == 18184738) else (if q < 18232193 then (q == 18214300) else (q == 18232193))) else (if q < 18254720 then (if q < 18248942 then (q == 18235737) else (q == 18248942)) else (if q < 18256108 then (q == 18254720) else (q == 18256108)))) else (if q < 18345058 then (if q < 18305726 then (q == 18272146) else (if q < 18309820 then (q == 18305726) else (q == 18309820))) else (if q < 18405318 then (if q < 18363197 then (q == 18345058) else (q == 18363197)) else (if q < 18423457 then (q == 18405318) else (q == 18423457))))) else (if q < 18579127 then (if q < 18498134 then (if q < 18472038 then (q == 18467484) else (if q < 18497046 then (q == 18472038) else (q == 18497046))) else (if q < 18513795 then (if q < 18498518 then (q == 18498134) else (q == 18498518)) else (if q < 18514883 then (q == 18513795) else (q == 18514883)))) else (if q < 18648732 then (if q < 18622923 then (if q < 18588472 then (q == 18579127) else (q == 18588472)) else (if q < 18639387 then (q == 18622923) else (q == 18639387))) else (if q < 18683183 then (if q < 18673114 then (q == 18648732) else (q == 18673114)) else (if q < 18733374 then (q == 18683183) else (q == 18733374)))))) else (if q < 19057781 then (if q < 18889044 then (if q < 18798013 then (if q < 18781264 then (q == 18780587) else (if q < 18797618 then (q == 18781264) else (q == 18797618))) else (if q < 18827575 then (if q < 18814367 then (q == 18798013) else (q == 18814367)) else (if q < 18840847 then (q == 18827575) else (q == 18840847)))) else (if q < 18949304 then (if q < 18915524 then (q == 18889044) else (if q < 18932273 then (q == 18915524) else (q == 18932273))) else (if q < 18965929 then (if q < 18961835 then (q == 18949304) else (q == 18961835)) else (if q < 19024001 then (q == 18965929) else (q == 19024001))))) else (if q < 19215019 then (if q < 19128147 then (if q < 19084261 then (q == 19057781) else (if q < 19123593 then (q == 19084261) else (q == 19123593))) else (if q < 19180377 then (if q < 19170992 then (q == 19128147) else (q == 19170992)) else (if q < 19197126 then (q == 19180377) else (q == 19197126)))) else (if q < 19248570 then (if q < 19235236 then (if q < 19222185 then (q == 19215019) else (q == 19222185)) else (if q < 19244581 then (q == 19235236) else (q == 19244581))) else (if q < 19261330 then (if q < 19259241 then (q == 19248570) else (q == 19259241)) else (if q < 19275279 then (q == 19261330) else (q == 19275279))))))) else (if q < 19871128 then (if q < 19653630 then (if q < 19510906 then (if q < 19389534 then (if q < 19370884 then (q == 19282445) else (if q < 19386922 then (q == 19370884) else (q == 19386922))) else (if q < 19454122 then (if q < 19423550 then (q == 19389534) else (q == 19423550)) else (if q < 19479872 then (q == 19454122) else (q == 19479872)))) else (if q < 19561902 then (if q < 19525182 then (q == 19510906) else (if q < 19545153 then (q == 19525182) else (q == 19545153))) else (if q < 19588382 then (if q < 19564514 then (q == 19561902) else (q == 19564514)) else (if q < 19649260 then (q == 19588382) else (q == 19649260))))) else (if q < 19757737 then (if q < 19699451 then (if q < 19680110 then (q == 19653630) else (if q < 19696859 then (q == 19680110) else (q == 19696859))) else (if q < 19716200 then (if q < 19713890 then (q == 19699451) else (q == 19713890)) else (if q < 19720063 then (q == 19716200) else (q == 19720063)))) else (if q < 19807928 then (if q < 19793652 then (if q < 19792975 then (q == 19757737) else (q == 19792975)) else (if q < 19805316 then (q == 19793652) else (q == 19805316))) else (if q < 19831796 then (if q < 19810401 then (q == 19807928) else (q == 19810401)) else (if q < 19853235 then (q == 19831796) else (q == 19853235)))))) else (if q < 20225318 then (if q < 20036389 then (if q < 19927912 then (if q < 19878294 then (q == 19871128) else (if q < 19895043 then (q == 19878294) else (q == 19895043))) else (if q < 20006776 then (if q < 19944661 then (q == 19927912) else (q == 19944661)) else (if q < 20029980 then (q == 20006776) else (q == 20029980)))) else (if q < 20135981 then (if q < 20096649 then (if q < 20067654 then (q == 20036389) else (q == 20067654)) else (if q < 20121031 then (q == 20096649) else (q == 20121031))) else (if q < 20138457 then (if q < 20137069 then (q == 20135981) else (q == 20137069)) else (if q < 20181291 then (q == 20138457) else (q == 20181291))))) else (if q < 20372309 then (if q < 20272717 then (if q < 20227407 then (q == 20225318) else (if q < 20271629 then (q == 20227407) else (q == 20271629))) else (if q < 20312049 then (if q < 20287667 then (q == 20272717) else (q == 20287667)) else (if q < 20336961 then (q == 20312049) else (q == 20336961)))) else (if q < 20464037 then (if q < 20413846 then (if q < 20397221 then (q == 20372309) else (q == 20397221)) else (if q < 20461425 then (q == 20413846) else (q == 20461425))) else (if q < 20480786 then (if q < 20466510 then (q == 20464037) else (q == 20466510)) else (if q < 20505272 then (q == 20480786) else (q == 20505272)))))))))) else (if q < 26767467 then (if q < 23202085 then (if q < 21889125 then (if q < 21164117 then (if q < 20844184 then (if q < 20692498 then (if q < 20600770 then (if q < 20555847 then (q == 20555463) else (if q < 20565532 then (q == 20555847) else (q == 20565532))) else (if q < 20662936 then (if q < 20615723 then (q == 20600770) else (q == 20615723)) else (if q < 20679967 then (q == 20662936) else (q == 20679967)))) else (if q < 20723196 then (if q < 20696716 then (q == 20692498) else (if q < 20709247 then (q == 20696716) else (q == 20709247))) else (if q < 20740512 then (if q < 20723763 then (q == 20723196) else (q == 20723763)) else (if q < 20794566 then (q == 20740512) else (q == 20794566))))) else (if q < 21009819 then (if q < 20898176 then (if q < 20881427 then (q == 20844184) else (if q < 20883516 then (q == 20881427) else (q == 20883516))) else (if q < 20972853 then (if q < 20928826 then (q == 20898176) else (q == 20928826)) else (if q < 20993070 then (q == 20972853) else (q == 20993070)))) else (if q < 21141590 then (if q < 21019164 then (if q < 21010496 then (q == 21009819) else (q == 21010496)) else (if q < 21033113 then (q == 21019164) else (q == 21033113))) else (if q < 21147368 then (if q < 21144756 then (q == 21141590) else (q == 21144756)) else (if q < 21161381 then (q == 21147368) else (q == 21161381)))))) else (if q < 21470731 then (if q < 21305899 then (if q < 21228321 then (if q < 21211572 then (q == 21164117) else (if q < 21211956 then (q == 21211572) else (q == 21211956))) else (if q < 21253233 then (if q < 21237706 then (q == 21228321) else (q == 21237706)) else (if q < 21292565 then (q == 21253233) else (q == 21292565)))) else (if q < 21427502 then (if q < 21319045 then (q == 21305899) else (if q < 21352825 then (q == 21319045) else (q == 21352825))) else (if q < 21446863 then (if q < 21444251 then (q == 21427502) else (q == 21444251)) else (if q < 21454693 then (q == 21446863) else (q == 21454693))))) else (if q < 21706589 then (if q < 21568235 then (if q < 21477897 then (q == 21470731) else (if q < 21515571 then (q == 21477897) else (q == 21515571))) else (if q < 21645711 then (if q < 21628962 then (q == 21568235) else (q == 21628962)) else (if q < 21675324 then (q == 21645711) else (q == 21675324)))) else (if q < 21760643 then (if q < 21737439 then (if q < 21735584 then (q == 21706589) else (q == 21735584)) else (if q < 21759966 then (q == 21737439) else (q == 21759966))) else (if q < 21797699 then (if q < 21777392 then (q == 21760643) else (q == 21777392)) else (if q < 21820226 then (q == 21797699) else (q == 21820226))))))) else (if q < 22481030 then (if q < 22171680 then (if q < 21985241 then (if q < 21909342 then (if q < 21893815 then (q == 21889125) else (if q < 21894903 then (q == 21893815) else (q == 21894903))) else (if q < 21911652 then (if q < 21910564 then (q == 21909342) else (q == 21910564)) else (if q < 21962008 then (q == 21911652) else (q == 21962008)))) else (if q < 22063640 then (if q < 22003380 then (q == 21985241) else (if q < 22045501 then (q == 22003380) else (q == 22045501))) else (if q < 22102972 then (if q < 22100360 then (q == 22063640) else (q == 22100360)) else (if q < 22153978 then (q == 22102972) else (q == 22153978))))) else (if q < 22323366 then (if q < 22224344 then (if q < 22188429 then (q == 22171680) else (if q < 22194398 then (q == 22188429) else (q == 22194398))) else (if q < 22254658 then (if q < 22238620 then (q == 22224344) else (q == 22238620)) else (if q < 22263106 then (q == 22254658) else (q == 22263106)))) else (if q < 22433501 then (if q < 22362698 then (if q < 22331433 then (q == 22323366) else (q == 22331433)) else (if q < 22420770 then (q == 22362698) else (q == 22420770))) else (if q < 22467081 then (if q < 22454550 then (q == 22433501) else (q == 22454550)) else (if q < 22471175 then (q == 22467081) else (q == 22471175)))))) else (if q < 22810087 then (if q < 22641350 then (if q < 22567761 then (if q < 22483119 then (q == 22481030) else (if q < 22545234 then (q == 22483119) else (q == 22545234))) else (if q < 22606112 then (if q < 22605435 then (q == 22567761) else (q == 22605435)) else (if q < 22622861 then (q == 22606112) else (q == 22622861)))) else (if q < 22676238 then (if q < 22658099 then (q == 22641350) else (if q < 22659489 then (q == 22658099) else (q == 22659489))) else (if q < 22763776 then (if q < 22749827 then (q == 22676238) else (q == 22749827)) else (if q < 22780525 then (q == 22763776) else (q == 22780525))))) else (if q < 22935964 then (if q < 22875419 then (if q < 22811175 then (q == 22810087) else (if q < 22850507 then (q == 22811175) else (q == 22850507))) else (if q < 22901513 then (if q < 22892168 then (q == 22875419) else (q == 22892168)) else (if q < 22919215 then (q == 22901513) else (q == 22919215)))) else (if q < 23093628 then (if q < 23050399 then (if q < 22986155 then (q == 22935964) else (q == 22986155)) else (if q < 23076879 then (q == 23050399) else (q == 23076879))) else (if q < 23110659 then (if q < 23094305 then (q == 23093628) else (q == 23094305)) else (if q < 23154506 then (q == 23110659) else (q == 23154506)))))))) else (if q < 24777078 then (if q < 24054029 then (if q < 23557622 then (if q < 23433158 then (if q < 23228565 then (if q < 23204697 then (q == 23202085) else (if q < 23218710 then (q == 23204697) else (q == 23218710))) else (if q < 23337042 then (if q < 23278970 then (q == 23228565) else (q == 23278970)) else (if q < 23376374 then (q == 23337042) else (q == 23376374)))) else (if q < 23511311 then (if q < 23436634 then (q == 23433158) else (if q < 23493418 then (q == 23436634) else (q == 23493418))) else (if q < 23535226 then (if q < 23528060 then (q == 23511311) else (q == 23528060)) else (if q < 23548277 then (q == 23535226) else (q == 23548277))))) else (if q < 23860806 then (if q < 23776164 then (if q < 23642315 then (q == 23557622) else (if q < 23702575 then (q == 23642315) else (q == 23702575))) else (if q < 23810615 then (if q < 23792913 then (q == 23776164) else (q == 23792913)) else (if q < 23858194 then (q == 23810615) else (q == 23858194)))) else (if q < 23962301 then (if q < 23902041 then (if q < 23877555 then (q == 23860806) else (q == 23877555)) else (if q < 23952232 then (q == 23902041) else (q == 23952232))) else (if q < 23993151 then (if q < 23966671 then (q == 23962301) else (q == 23966671)) else (if q < 24012492 then (q == 23993151) else (q == 24012492)))))) else (if q < 24388762 then (if q < 24191335 then (if q < 24106016 then (if q < 24070778 then (q == 24054029) else (if q < 24089267 then (q == 24070778) else (q == 24089267))) else (if q < 24120969 then (if q < 24106693 then (q == 24106016) else (q == 24106693)) else (if q < 24184169 then (q == 24120969) else (q == 24184169)))) else (if q < 24245047 then (if q < 24229009 then (q == 24191335) else (if q < 24240953 then (q == 24229009) else (q == 24240953))) else (if q < 24349430 then (if q < 24298424 then (q == 24245047) else (q == 24298424)) else (if q < 24380695 then (q == 24349430) else (q == 24380695))))) else (if q < 24540448 then (if q < 24450110 then (if q < 24434072 then (q == 24388762) else (if q < 24449022 then (q == 24434072) else (q == 24449022))) else (if q < 24523699 then (if q < 24487784 then (q == 24450110) else (q == 24487784)) else (if q < 24538359 then (q == 24523699) else (q == 24538359)))) else (if q < 24650002 then (if q < 24608341 then (if q < 24558150 then (q == 24540448) else (q == 24558150)) else (if q < 24625090 then (q == 24608341) else (q == 24625090))) else (if q < 24716818 then (if q < 24666627 then (q == 24650002) else (q == 24666627)) else (if q < 24726887 then (q == 24716818) else (q == 24726887))))))) else (if q < 25828612 then (if q < 25196557 then (if q < 24976544 then (if q < 24868504 then (if q < 24801564 then (q == 24777078) else (if q < 24818313 then (q == 24801564) else (q == 24818313))) else (if q < 24959228 then (if q < 24932748 then (q == 24868504) else (q == 24932748)) else (if q < 24975977 then (q == 24959228) else (q == 24975977)))) else (if q < 25036804 then (if q < 24993008 then (q == 24976544) else (if q < 25005539 then (q == 24993008) else (q == 25005539))) else (if q < 25143893 then (if q < 25134208 then (q == 25036804) else (q == 25134208)) else (if q < 25194468 then (q == 25143893) else (q == 25194468))))) else (if q < 25550747 then (if q < 25400149 then (if q < 25285894 then (q == 25196557) else (if q < 25306111 then (q == 25285894) else (q == 25306111))) else (if q < 25474422 then (if q < 25460409 then (q == 25400149) else (q == 25460409)) else (if q < 25524613 then (q == 25474422) else (q == 25524613)))) else (if q < 25692964 then (if q < 25605606 then (if q < 25588857 then (q == 25550747) else (q == 25588857)) else (if q < 25632086 then (q == 25605606) else (q == 25632086))) else (if q < 25743155 then (if q < 25740543 then (q == 25692964) else (q == 25740543)) else (if q < 25759904 then (q == 25743155) else (q == 25759904)))))) else (if q < 26245618 then (if q < 26050480 then (if q < 25971616 then (if q < 25867944 then (q == 25828612) else (if q < 25942003 then (q == 25867944) else (q == 25942003))) else (if q < 26002881 then (if q < 25988365 then (q == 25971616) else (q == 25988365)) else (if q < 26019630 then (q == 26002881) else (q == 26019630)))) else (if q < 26111358 then (if q < 26073007 then (if q < 26056258 then (q == 26050480) else (q == 26056258)) else (if q < 26073684 then (q == 26073007) else (q == 26073684))) else (if q < 26206856 then (if q < 26146596 then (q == 26111358) else (q == 26146596)) else (if q < 26207944 then (q == 26206856) else (q == 26207944))))) else (if q < 26484721 then (if q < 26355753 then (if q < 26298282 then (q == 26245618) else (if q < 26316421 then (q == 26298282) else (q == 26316421))) else (if q < 26424461 then (if q < 26416013 then (q == 26355753) else (q == 26416013)) else (if q < 26440499 then (q == 26424461) else (q == 26440499)))) else (if q < 26615479 then (if q < 26507439 then (if q < 26490690 then (q == 26484721) else (q == 26490690)) else (if q < 26576147 then (q == 26507439) else (q == 26576147))) else (if q < 26675739 then (if q < 26644474 then (q == 26615479) else (q == 26644474)) else (if q < 26733811 then (q == 26675739) else (q == 26733811))))))))) else (if q < 32376437 then (if q < 28979668 then (if q < 27955356 then (if q < 27232256 then (if q < 26972530 then (if q < 26901727 then (if q < 26784216 then (q == 26767467) else (if q < 26858893 then (q == 26784216) else (q == 26858893))) else (if q < 26919153 then (if q < 26918476 then (q == 26901727) else (q == 26918476)) else (if q < 26954391 then (q == 26919153) else (q == 26954391)))) else (if q < 27076817 then (if q < 27016557 then (q == 26972530) else (if q < 27062868 then (q == 27016557) else (q == 27062868))) else (if q < 27188460 then (if q < 27163548 then (q == 27076817) else (q == 27163548)) else (if q < 27201222 then (q == 27188460) else (q == 27201222))))) else (if q < 27531751 then (if q < 27450798 then (if q < 27363440 then (q == 27232256) else (if q < 27389920 then (q == 27363440) else (q == 27389920))) else (if q < 27515002 then (if q < 27467547 then (q == 27450798) else (q == 27467547)) else (if q < 27517738 then (q == 27515002) else (q == 27517738)))) else (if q < 27750293 then (if q < 27689415 then (if q < 27672666 then (q == 27531751) else (q == 27672666)) else (if q < 27746199 then (q == 27689415) else (q == 27746199))) else (if q < 27884553 then (if q < 27824352 then (q == 27750293) else (q == 27824352)) else (if q < 27938607 then (q == 27884553) else (q == 27938607)))))) else (if q < 28497828 then (if q < 28198333 then (if q < 28089205 then (if q < 28028945 then (q == 27955356) else (if q < 28063396 then (q == 28028945) else (q == 28063396))) else (if q < 28123656 then (if q < 28113587 then (q == 28089205) else (q == 28113587)) else (if q < 28173847 then (q == 28123656) else (q == 28173847)))) else (if q < 28306810 then (if q < 28215082 then (q == 28198333) else (if q < 28265273 then (q == 28215082) else (q == 28265273))) else (if q < 28402308 then (if q < 28367070 then (q == 28306810) else (q == 28367070)) else (if q < 28406402 then (q == 28402308) else (q == 28406402))))) else (if q < 28701803 then (if q < 28558088 then (if q < 28540662 then (q == 28497828) else (if q < 28542050 then (q == 28540662) else (q == 28542050))) else (if q < 28649139 then (if q < 28611465 then (q == 28558088) else (q == 28611465)) else (if q < 28685054 then (q == 28649139) else (q == 28685054)))) else (if q < 28871191 then (if q < 28800825 then (if q < 28784076 then (q == 28701803) else (q == 28784076)) else (if q < 28836740 then (q == 28800825) else (q == 28836740))) else (if q < 28959056 then (if q < 28921382 then (q == 28871191) else (q == 28921382)) else (if q < 28962919 then (q == 28959056) else (q == 28962919))))))) else (if q < 30601854 then (if q < 29995936 then (if q < 29396674 then (if q < 29153937 then (if q < 29029859 then (q == 28979668) else (if q < 29114605 then (q == 29029859) else (q == 29114605))) else (if q < 29272269 then (if q < 29245789 then (q == 29153937) else (q == 29245789)) else (if q < 29289585 then (q == 29272269) else (q == 29289585)))) else (if q < 29508127 then (if q < 29447249 then (q == 29396674) else (if q < 29456934 then (q == 29447249) else (q == 29456934))) else (if q < 29901898 then (if q < 29713190 then (q == 29508127) else (q == 29713190)) else (if q < 29945745 then (q == 29901898) else (q == 29945745))))) else (if q < 30315922 then (if q < 30164236 then (if q < 30006005 then (q == 29995936) else (if q < 30056196 then (q == 30006005) else (q == 30056196))) else (if q < 30255662 then (if q < 30180985 then (q == 30164236) else (q == 30180985)) else (if q < 30284657 then (q == 30255662) else (q == 30284657)))) else (if q < 30424399 then (if q < 30406973 then (if q < 30369299 then (q == 30315922) else (q == 30369299)) else (if q < 30423011 then (q == 30406973) else (q == 30423011))) else (if q < 30558659 then (if q < 30459637 then (q == 30424399) else (q == 30459637)) else (if q < 30597991 then (q == 30558659) else (q == 30597991)))))) else (if q < 31497514 then (if q < 30911771 then (if q < 30737502 then (if q < 30652045 then (q == 30601854) else (if q < 30668794 then (q == 30652045) else (q == 30668794))) else (if q < 30803731 then (if q < 30753540 then (q == 30737502) else (q == 30753540)) else (if q < 30841405 then (q == 30803731) else (q == 30841405)))) else (if q < 31154508 then (if q < 31020248 then (if q < 30928520 then (q == 30911771) else (q == 30928520)) else (if q < 31080508 then (q == 31020248) else (q == 31080508))) else (if q < 31214768 then (if q < 31171934 then (q == 31154508) else (q == 31171934)) else (if q < 31329598 then (q == 31214768) else (q == 31329598))))) else (if q < 32046585 then (if q < 31763839 then (if q < 31514263 then (q == 31497514) else (if q < 31703579 then (q == 31514263) else (q == 31703579))) else (if q < 31985707 then (if q < 31828043 then (q == 31763839) else (q == 31828043)) else (if q < 32045908 then (q == 31985707) else (q == 32045908)))) else (if q < 32251648 then (if q < 32180845 then (if q < 32063334 then (q == 32046585) else (q == 32063334)) else (if q < 32197594 then (q == 32180845) else (q == 32197594))) else (if q < 32341986 then (if q < 32289322 then (q == 32251648) else (q == 32289322)) else (if q < 32359688 then (q == 32341986) else (q == 32359688)))))))) else (if q < 36776632 then (if q < 34477277 then (if q < 33036857 then (if q < 32793443 then (if q < 32511374 then (if q < 32426628 then (q == 32376437) else (if q < 32480340 then (q == 32426628) else (q == 32480340))) else (if q < 32659183 then (if q < 32619851 then (q == 32511374) else (q == 32619851)) else (if q < 32719443 then (q == 32659183) else (q == 32719443)))) else (if q < 32853703 then (if q < 32794120 then (q == 32793443) else (if q < 32810869 then (q == 32794120) else (q == 32810869))) else (if q < 32962180 then (if q < 32945431 then (q == 32853703) else (q == 32945431)) else (if q < 32998095 then (q == 32962180) else (q == 32998095))))) else (if q < 33709715 then (if q < 33272097 then (if q < 33097117 then (q == 33036857) else (if q < 33136449 then (q == 33097117) else (q == 33136449))) else (if q < 33466978 then (if q < 33275960 then (q == 33272097) else (q == 33275960)) else (if q < 33692966 then (q == 33466978) else (q == 33692966)))) else (if q < 34242037 then (if q < 33928257 then (if q < 33821168 then (q == 33709715) else (q == 33821168)) else (if q < 34238174 then (q == 33928257) else (q == 34238174))) else (if q < 34308977 then (if q < 34258786 then (q == 34242037) else (q == 34258786)) else (if q < 34417017 then (q == 34308977) else (q == 34417017)))))) else (if q < 35333289 then (if q < 34911032 then (if q < 34675792 then (if q < 34568703 then (q == 34477277) else (if q < 34584366 then (q == 34568703) else (q == 34584366))) else (if q < 34736052 then (if q < 34720014 then (q == 34675792) else (q == 34720014)) else (if q < 34894283 then (q == 34736052) else (q == 34894283)))) else (if q < 35002760 then (if q < 34914895 then (q == 34911032) else (if q < 34965086 then (q == 34914895) else (q == 34965086))) else (if q < 35224812 then (if q < 35154446 then (q == 35002760) else (q == 35154446)) else (if q < 35331901 then (q == 35224812) else (q == 35331901))))) else (if q < 36342200 then (if q < 35750295 then (if q < 35467549 then (q == 35333289) else (if q < 35686091 then (q == 35467549) else (q == 35686091))) else (if q < 36016620 then (if q < 35810555 then (q == 35750295) else (q == 35810555)) else (if q < 36299366 then (q == 36016620) else (q == 36299366)))) else (if q < 36493886 then (if q < 36359626 then (if q < 36358949 then (q == 36342200) else (q == 36358949)) else (if q < 36433626 then (q == 36359626) else (q == 36433626))) else (if q < 36641695 then (if q < 36602363 then (q == 36493886) else (q == 36602363)) else (if q < 36672729 then (q == 36641695) else (q == 36672729))))))) else (if q < 40281878 then (if q < 38241298 then (if q < 37198212 then (if q < 36972224 then (if q < 36793381 then (q == 36776632) else (if q < 36955475 then (q == 36793381) else (q == 36955475))) else (if q < 37106484 then (if q < 37089735 then (q == 36972224) else (q == 37089735)) else (if q < 37107161 then (q == 37106484) else (q == 37107161)))) else (if q < 37389230 then (if q < 37258472 then (q == 37198212) else (if q < 37349898 then (q == 37258472) else (q == 37349898))) else (if q < 38006007 then (if q < 37449490 then (q == 37389230) else (q == 37449490)) else (if q < 38224549 then (q == 38006007) else (q == 38224549))))) else (if q < 38972084 then (if q < 38555078 then (if q < 38399529 then (q == 38241298) else (if q < 38551215 then (q == 38399529) else (q == 38551215))) else (if q < 38837147 then (if q < 38730058 then (q == 38555078) else (q == 38730058)) else (if q < 38897407 then (q == 38837147) else (q == 38897407)))) else (if q < 39315801 then (if q < 39147064 then (if q < 38988833 then (q == 38972084) else (q == 38988833)) else (if q < 39207324 then (q == 39147064) else (q == 39207324))) else (if q < 39999132 then (if q < 39644942 then (q == 39315801) else (q == 39644942)) else (if q < 40063336 then (q == 39999132) else (q == 40063336)))))) else (if q < 42537590 then (if q < 41029413 then (if q < 40655241 then (if q < 40594981 then (q == 40281878) else (if q < 40612407 then (q == 40594981) else (q == 40612407))) else (if q < 40937987 then (if q < 40746667 then (q == 40655241) else (q == 40746667)) else (if q < 40954736 then (q == 40937987) else (q == 40954736)))) else (if q < 41511253 then (if q < 41268516 then (if q < 41089673 then (q == 41029413) else (q == 41089673)) else (if q < 41402776 then (q == 41268516) else (q == 41402776))) else (if q < 41702271 then (if q < 41685522 then (q == 41511253) else (q == 41685522)) else (if q < 42477330 then (q == 41702271) else (q == 42477330))))) else (if q < 44908022 then (if q < 43150188 then (if q < 42712570 then (q == 42537590) else (if q < 43133439 then (q == 42712570) else (q == 43133439))) else (if q < 43460105 then (if q < 43285125 then (q == 43150188) else (q == 43285125)) else (if q < 44594919 then (q == 43460105) else (q == 44594919)))) else (if q < 45998563 then (if q < 45251028 then (if q < 45190768 then (q == 44908022) else (q == 45190768)) else (if q < 45342454 then (q == 45251028) else (q == 45342454))) else (if q < 47446480 then (if q < 46790371 then (q == 45998563) else (q == 46790371)) else (if q < 49503809 then (q == 47446480) else (q == 49503809)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk0 : scan (rejectedDemand queries 142718561 12541154 hit5) (upCost.drop 1) 5 65623609 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk1 : scan (rejectedDemand queries 142718561 12541154 hit5) (upCost.drop 1) 4 63141428 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 142718561 12541154 hit5) (upCost.drop 0) 5 65623609 0 = false := by
  change scan (rejectedDemand queries 142718561 12541154 hit5) (2482181 :: upCost.drop 1) 5 65623609 0 = false
  exact scan_reassemble (rejectedDemand queries 142718561 12541154 hit5) 2482181 (upCost.drop 1) 5 65623609 0
    (by decide) (by decide) up5Chunk0 up5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 31) 3 49503809 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 31) 2 35531928 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 30) 3 49503809 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 31) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 31) 3 49503809 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 30) 2 35553847 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 29) 3 49503809 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 30) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 30) 3 49503809 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 29) 2 35566291 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 28) 3 49503809 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 29) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 29) 3 49503809 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 28) 2 35610257 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 27) 3 49503809 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 28) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 28) 3 49503809 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 27) 2 35645708 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 26) 3 49503809 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 27) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 27) 3 49503809 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 26) 2 35709391 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 25) 3 49503809 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 26) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 26) 3 49503809 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 25) 2 35816837 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 24) 3 49503809 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 25) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 25) 3 49503809 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 24) 2 35881550 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 23) 3 49503809 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 24) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 24) 3 49503809 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 23) 2 35916927 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 22) 3 49503809 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 23) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 23) 3 49503809 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 22) 2 35994130 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 21) 3 49503809 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 22) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 22) 3 49503809 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 21) 2 36036124 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 20) 3 49503809 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 21) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 21) 3 49503809 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 20) 2 36127329 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 19) 3 49503809 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 20) 3 49503809 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 20) 3 49503809 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 19) 2 36531901 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 18) 3 49503809 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 19) 3 49503809 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 19) 3 49503809 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 18) 2 36675048 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 17) 3 49503809 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 18) 3 49503809 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 18) 3 49503809 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 17) 2 36915779 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 16) 3 49503809 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 17) 3 49503809 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 17) 3 49503809 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 16) 2 37003386 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 15) 3 49503809 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 16) 3 49503809 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 16) 3 49503809 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 15) 2 37501650 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 14) 3 49503809 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 15) 3 49503809 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 15) 3 49503809 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 14) 2 37614155 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 13) 3 49503809 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 14) 3 49503809 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 14) 3 49503809 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 13) 2 37979520 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 12) 3 49503809 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 13) 3 49503809 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 13) 3 49503809 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 12) 2 38389264 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 11) 3 49503809 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 3 49503809 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 3 49503809 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 12) 2 38688783 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 12) 1 27574238 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 11) 2 38688783 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 38688783 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 38688783 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 10) 3 49503809 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 3 49503809 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 3 49503809 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 12) 2 39180236 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 12) 1 28065691 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 11) 2 39180236 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 39180236 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 39180236 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 11) 1 28365210 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 10) 2 39180236 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 39180236 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 39180236 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 9) 3 49503809 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 3 49503809 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 3 49503809 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 12) 2 39725572 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 12) 1 28611027 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 11) 2 39725572 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 39725572 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 39725572 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 11) 1 28910546 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 10) 2 39725572 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 39725572 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 39725572 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 10) 1 29401999 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 9) 2 39725572 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 39725572 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 39725572 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 8) 3 49503809 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 3 49503809 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 3 49503809 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 12) 2 39919978 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 12) 1 28805433 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 11) 2 39919978 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 39919978 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 39919978 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 11) 1 29104952 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 10) 2 39919978 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 39919978 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 39919978 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 10) 1 29596405 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 9) 2 39919978 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 39919978 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 39919978 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 9) 1 30141741 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 8) 2 39919978 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 39919978 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 39919978 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 7) 3 49503809 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 3 49503809 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 3 49503809 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 12) 2 40993229 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 12) 1 29878684 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 11) 2 40993229 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 40993229 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 40993229 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 11) 1 30178203 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 2 40993229 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 40993229 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 40993229 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 10) 1 30669656 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 2 40993229 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 40993229 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 40993229 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 9) 1 31214992 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 8) 2 40993229 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 40993229 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 40993229 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 8) 1 31409398 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 7) 2 40993229 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 40993229 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 40993229 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 6) 3 49503809 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 3 49503809 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 3 49503809 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 12) 2 41229165 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 12) 1 30114620 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 11) 2 41229165 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 41229165 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 41229165 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 11) 1 30414139 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 10) 2 41229165 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 41229165 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 41229165 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 10) 1 30905592 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 9) 2 41229165 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 41229165 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 41229165 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 9) 1 31450928 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 8) 2 41229165 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 41229165 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 41229165 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 8) 1 31645334 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 7) 2 41229165 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 41229165 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 41229165 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 7) 1 32718585 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 6) 2 41229165 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 41229165 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 41229165 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 5) 3 49503809 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 3 49503809 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 3 49503809 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 12) 2 41723542 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 12) 1 30608997 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 11) 2 41723542 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 41723542 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 41723542 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 11) 1 30908516 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 10) 2 41723542 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 41723542 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 41723542 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 10) 1 31399969 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 9) 2 41723542 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 41723542 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 41723542 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 9) 1 31945305 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 8) 2 41723542 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 41723542 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 41723542 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 8) 1 32139711 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 7) 2 41723542 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 41723542 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 41723542 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 7) 1 33212962 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 6) 2 41723542 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 41723542 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 41723542 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 6) 1 33448898 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 5) 2 41723542 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 41723542 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 41723542 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 4) 3 49503809 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 3 49503809 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 3 49503809 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 12) 2 41982295 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 12) 1 30867750 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 11) 2 41982295 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 41982295 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 41982295 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 11) 1 31167269 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 10) 2 41982295 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 41982295 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 41982295 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 10) 1 31658722 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 9) 2 41982295 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 41982295 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 41982295 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 9) 1 32204058 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 8) 2 41982295 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 41982295 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 41982295 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 8) 1 32398464 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 7) 2 41982295 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 41982295 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 41982295 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 7) 1 33471715 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 6) 2 41982295 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 41982295 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 41982295 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 6) 1 33707651 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 5) 2 41982295 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 41982295 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 41982295 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 5) 1 34202028 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 4) 2 41982295 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 41982295 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 41982295 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 3) 3 49503809 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 3 49503809 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 3 49503809 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 12) 2 43706796 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 12) 1 32592251 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 11) 2 43706796 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 43706796 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 43706796 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 11) 1 32891770 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 10) 2 43706796 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 43706796 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 43706796 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 10) 1 33383223 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 9) 2 43706796 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 43706796 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 43706796 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 9) 1 33928559 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 8) 2 43706796 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 43706796 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 43706796 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 8) 1 34122965 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 7) 2 43706796 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 43706796 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 43706796 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 7) 1 35196216 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 6) 2 43706796 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 43706796 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 43706796 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 6) 1 35432152 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 5) 2 43706796 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 43706796 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 43706796 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 5) 1 35926529 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 4) 2 43706796 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 43706796 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 43706796 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 4) 1 36185282 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 3) 2 43706796 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 2 43706796 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 2 43706796 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 2) 3 49503809 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 3) 3 49503809 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 3) 3 49503809 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 12) 2 45752021 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 12) 1 34637476 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 11) 2 45752021 3751788 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 45752021 3751788 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 45752021 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 11) 1 34936995 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 10) 2 45752021 3751788 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 45752021 3751788 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 45752021 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 10) 1 35428448 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 9) 2 45752021 3751788 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 45752021 3751788 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 45752021 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 9) 1 35973784 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 8) 2 45752021 3751788 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 45752021 3751788 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 45752021 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 8) 1 36168190 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 7) 2 45752021 3751788 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 45752021 3751788 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 45752021 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 7) 1 37241441 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 6) 2 45752021 3751788 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 45752021 3751788 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 45752021 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 6) 1 37477377 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 5) 2 45752021 3751788 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 45752021 3751788 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 45752021 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 5) 1 37971754 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 4) 2 45752021 3751788 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 45752021 3751788 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 45752021 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 4) 1 38230507 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 3) 2 45752021 3751788 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 2 45752021 3751788 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 2 45752021 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 3) 1 39955008 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 2) 2 45752021 3751788 = false := by
  change scan (hit5) (5797013 :: downCost.drop 3) 2 45752021 3751788 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 3) 2 45752021 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 1) 3 49503809 0 = false := by
  change scan (hit5) (3751788 :: downCost.drop 2) 3 49503809 0 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 2) 3 49503809 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 12) 2 46511456 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 12) 1 35396911 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 11) 2 46511456 2992353 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 46511456 2992353 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 46511456 2992353
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 11) 1 35696430 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 10) 2 46511456 2992353 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 46511456 2992353 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 46511456 2992353
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 10) 1 36187883 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 9) 2 46511456 2992353 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 46511456 2992353 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 46511456 2992353
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 9) 1 36733219 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 8) 2 46511456 2992353 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 46511456 2992353 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 46511456 2992353
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 8) 1 36927625 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 7) 2 46511456 2992353 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 46511456 2992353 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 46511456 2992353
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 7) 1 38000876 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 6) 2 46511456 2992353 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 46511456 2992353 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 46511456 2992353
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 6) 1 38236812 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 5) 2 46511456 2992353 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 46511456 2992353 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 46511456 2992353
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 5) 1 38731189 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 4) 2 46511456 2992353 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 46511456 2992353 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 46511456 2992353
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 4) 1 38989942 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 3) 2 46511456 2992353 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 2 46511456 2992353 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 2 46511456 2992353
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 3) 1 40714443 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 2) 2 46511456 2992353 = false := by
  change scan (hit5) (5797013 :: downCost.drop 3) 2 46511456 2992353 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 3) 2 46511456 2992353
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 2) 1 42759668 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 1) 2 46511456 2992353 = false := by
  change scan (hit5) (3751788 :: downCost.drop 2) 2 46511456 2992353 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 2) 2 46511456 2992353
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 49503809 0 = false := by
  change scan (hit5) (2992353 :: downCost.drop 1) 3 49503809 0 = false
  exact scan_reassemble (hit5) 2992353 (downCost.drop 1) 3 49503809 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 142718561 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 142718561 78164763 3 5 12541154 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2992353,3751788,5797013] : List ℕ).toFinset downCost.toFinset 3 5797013 12541154
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408] : List ℕ).toFinset upCost.toFinset 5 8417408 28660954
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up5
  · simpa only [List.drop_zero] using down5
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := SparseExchangePoints.answer
