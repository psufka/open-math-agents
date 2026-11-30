import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 142357548+78525776 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 20350007 then (if q < 17401278 then (if q < 16184558 then (if q < 15719769 then (if q < 15475133 then (if q < 15380239 then (if q < 15222575 then (if q < 15205826 then (q == 15172170) else (q == 15205826)) else (if q < 15363490 then (q == 15222575) else (q == 15363490))) else (if q < 15437023 then (if q < 15410889 then (q == 15380239) else (q == 15410889)) else (if q < 15454916 then (q == 15437023) else (q == 15454916)))) else (if q < 15626819 then (if q < 15501227 then (if q < 15491882 then (q == 15475133) else (q == 15491882)) else (if q < 15515176 then (q == 15501227) else (q == 15515176))) else (if q < 15646180 then (if q < 15629431 then (q == 15626819) else (q == 15629431)) else (if q < 15694019 then (q == 15646180) else (q == 15694019))))) else (if q < 15956097 then (if q < 15828279 then (if q < 15801799 then (if q < 15754220 then (q == 15719769) else (q == 15754220)) else (if q < 15804411 then (q == 15801799) else (q == 15804411))) else (if q < 15905906 then (if q < 15889157 then (q == 15828279) else (q == 15889157)) else (if q < 15936756 then (q == 15905906) else (q == 15936756)))) else (if q < 16050298 then (if q < 15997634 then (if q < 15959960 then (q == 15956097) else (q == 15959960)) else (if q < 16032872 then (q == 15997634) else (q == 16032872))) else (if q < 16111025 then (if q < 16093132 then (q == 16050298) else (q == 16093132)) else (if q < 16127774 then (q == 16111025) else (if q < 16134940 then (q == 16127774) else (q == 16134940))))))) else (if q < 16706407 then (if q < 16467304 then (if q < 16375878 then (if q < 16242029 then (if q < 16188652 then (q == 16184558) else (q == 16188652)) else (if q < 16302289 then (q == 16242029) else (q == 16302289))) else (if q < 16392627 then (if q < 16376966 then (q == 16375878) else (q == 16376966)) else (if q < 16393715 then (q == 16392627) else (q == 16393715)))) else (if q < 16562015 then (if q < 16527564 then (if q < 16501755 then (q == 16467304) else (q == 16501755)) else (if q < 16551946 then (q == 16527564) else (q == 16551946))) else (if q < 16653743 then (if q < 16612206 then (q == 16562015) else (q == 16612206)) else (if q < 16670492 then (q == 16653743) else (q == 16670492))))) else (if q < 16949144 then (if q < 16840667 then (if q < 16745169 then (if q < 16720683 then (q == 16706407) else (q == 16720683)) else (if q < 16805429 then (q == 16745169) else (q == 16805429))) else (if q < 16902833 then (if q < 16844761 then (q == 16840667) else (q == 16844761)) else (if q < 16936613 then (q == 16902833) else (q == 16936613)))) else (if q < 17087498 then (if q < 16980409 then (if q < 16963093 then (q == 16949144) else (q == 16963093)) else (if q < 17049824 then (q == 16980409) else (q == 17049824))) else (if q < 17138073 then (if q < 17123413 then (q == 17087498) else (q == 17123413)) else (if q < 17140162 then (q == 17138073) else (if q < 17249716 then (q == 17140162) else (q == 17249716)))))))) else (if q < 18619344 then (if q < 17999863 then (if q < 17636569 then (if q < 17532462 then (if q < 17418027 then (if q < 17404014 then (q == 17401278) else (q == 17404014)) else (if q < 17468218 then (q == 17418027) else (q == 17468218))) else (if q < 17575691 then (if q < 17558942 then (q == 17532462) else (q == 17558942)) else (if q < 17592722 then (q == 17575691) else (q == 17592722)))) else (if q < 17885608 then (if q < 17686760 then (if q < 17684148 then (q == 17636569) else (q == 17684148)) else (if q < 17710628 then (q == 17686760) else (q == 17710628))) else (if q < 17946486 then (if q < 17915221 then (q == 17885608) else (q == 17915221)) else (if q < 17975481 then (q == 17946486) else (q == 17975481))))) else (if q < 18359618 then (if q < 18151549 then (if q < 18060123 then (if q < 18017289 then (q == 17999863) else (q == 18017289)) else (if q < 18150461 then (q == 18060123) else (q == 18150461))) else (if q < 18340257 then (if q < 18292678 then (q == 18151549) else (q == 18292678)) else (if q < 18342869 then (q == 18340257) else (q == 18342869)))) else (if q < 18444364 then (if q < 18428326 then (if q < 18384104 then (q == 18359618) else (q == 18384104)) else (if q < 18434295 then (q == 18428326) else (q == 18434295))) else (if q < 18571330 then (if q < 18494555 then (q == 18444364) else (q == 18494555)) else (if q < 18588079 then (q == 18571330) else (if q < 18602595 then (q == 18588079) else (q == 18602595))))))) else (if q < 19394403 then (if q < 18916135 then (if q < 18807658 then (if q < 18711072 then (if q < 18673398 then (q == 18619344) else (q == 18673398)) else (if q < 18723016 then (q == 18711072) else (q == 18723016))) else (if q < 18862758 then (if q < 18845332 then (q == 18807658) else (q == 18845332)) else (if q < 18897996 then (q == 18862758) else (q == 18897996)))) else (if q < 19107153 then (if q < 19040213 then (if q < 19020422 then (q == 18916135) else (q == 19020422)) else (if q < 19090404 then (q == 19040213) else (q == 19090404))) else (if q < 19175861 then (if q < 19132065 then (q == 19107153) else (q == 19132065)) else (if q < 19333525 then (q == 19175861) else (q == 19333525))))) else (if q < 19942472 then (if q < 19676531 then (if q < 19518867 then (if q < 19458607 then (q == 19394403) else (q == 19458607)) else (if q < 19616271 then (q == 19518867) else (q == 19616271))) else (if q < 19788174 then (if q < 19767957 then (q == 19676531) else (q == 19767957)) else (if q < 19882212 then (q == 19788174) else (q == 19882212)))) else (if q < 20117452 then (if q < 20050512 then (if q < 20032810 then (q == 19942472) else (q == 20032810)) else (if q < 20067261 then (q == 20050512) else (q == 20067261))) else (if q < 20202198 then (if q < 20141938 then (q == 20117452) else (q == 20141938)) else (if q < 20310675 then (q == 20202198) else (if q < 20345913 then (q == 20310675) else (q == 20345913))))))))) else (if q < 24851362 then (if q < 22312904 then (if q < 20966784 then (if q < 20688919 then (if q < 20501693 then (if q < 20484267 then (if q < 20424066 then (q == 20350007) else (q == 20424066)) else (if q < 20484944 then (q == 20484267) else (q == 20484944))) else (if q < 20555070 then (if q < 20538321 then (q == 20501693) else (q == 20538321)) else (if q < 20628659 then (q == 20555070) else (q == 20628659)))) else (if q < 20798047 then (if q < 20727681 then (if q < 20690007 then (q == 20688919) else (q == 20690007)) else (if q < 20780345 then (q == 20727681) else (q == 20780345))) else (if q < 20864987 then (if q < 20814796 then (q == 20798047) else (q == 20814796)) else (if q < 20906524 then (q == 20864987) else (q == 20906524))))) else (if q < 21714319 then (if q < 21215874 then (if q < 21097542 then (if q < 21058210 then (q == 20966784) else (q == 21058210)) else (if q < 21157802 then (q == 21097542) else (q == 21157802))) else (if q < 21400539 then (if q < 21383790 then (q == 21215874) else (q == 21383790)) else (if q < 21436454 then (q == 21400539) else (q == 21436454)))) else (if q < 21949610 then (if q < 21871983 then (if q < 21845503 then (q == 21714319) else (q == 21845503)) else (if q < 21932861 then (q == 21871983) else (q == 21932861))) else (if q < 22107841 then (if q < 21999801 then (q == 21949610) else (q == 21999801)) else (if q < 22228262 then (q == 22107841) else (if q < 22259527 then (q == 22228262) else (q == 22259527))))))) else (if q < 23403445 then (if q < 22747336 then (if q < 22605719 then (if q < 22545459 then (if q < 22366616 then (q == 22312904) else (q == 22366616)) else (if q < 22595650 then (q == 22545459) else (q == 22595650))) else (if q < 22680396 then (if q < 22655910 then (q == 22605719) else (q == 22655910)) else (if q < 22697145 then (q == 22680396) else (q == 22697145)))) else (if q < 23022725 then (if q < 22884371 then (if q < 22855376 then (q == 22747336) else (q == 22855376)) else (if q < 22915636 then (q == 22884371) else (q == 22915636))) else (if q < 23158373 then (if q < 23024113 then (q == 23022725) else (q == 23024113)) else (if q < 23353254 then (q == 23158373) else (q == 23353254))))) else (if q < 24303293 then (if q < 23929312 then (if q < 23707444 then (if q < 23441119 then (q == 23403445) else (q == 23441119)) else (if q < 23771648 then (q == 23707444) else (q == 23771648))) else (if q < 24124450 then (if q < 23990190 then (q == 23929312) else (q == 23990190)) else (if q < 24195253 then (q == 24124450) else (q == 24195253)))) else (if q < 24663048 then (if q < 24454979 then (if q < 24363553 then (q == 24303293) else (q == 24363553)) else (if q < 24646299 then (q == 24454979) else (q == 24646299))) else (if q < 24780559 then (if q < 24737725 then (q == 24663048) else (q == 24737725)) else (if q < 24797308 then (q == 24780559) else (if q < 24797985 then (q == 24797308) else (q == 24797985)))))))) else (if q < 29033340 then (if q < 26679657 then (if q < 25410583 then (if q < 25080054 then (if q < 24941700 then (if q < 24889036 then (q == 24851362) else (q == 24889036)) else (if q < 25040722 then (q == 24941700) else (q == 25040722))) else (if q < 25219565 then (if q < 25111088 then (q == 25080054) else (q == 25111088)) else (if q < 25393834 then (q == 25219565) else (q == 25393834)))) else (if q < 26245902 then (if q < 25696831 then (if q < 25636571 then (q == 25410583) else (q == 25636571)) else (if q < 26185642 then (q == 25696831) else (q == 26185642))) else (if q < 26527971 then (if q < 26420882 then (q == 26245902) else (q == 26420882)) else (if q < 26662908 then (q == 26527971) else (q == 26662908))))) else (if q < 27335766 then (if q < 26908691 then (if q < 26841751 then (if q < 26837888 then (q == 26679657) else (q == 26837888)) else (if q < 26858500 then (q == 26841751) else (q == 26858500))) else (if q < 27168417 then (if q < 26993437 then (q == 26908691) else (q == 26993437)) else (if q < 27275506 then (q == 27168417) else (q == 27275506)))) else (if q < 28437491 then (if q < 28285805 then (if q < 27754160 then (q == 27335766) else (q == 27754160)) else (if q < 28303231 then (q == 28285805) else (q == 28303231))) else (if q < 28720237 then (if q < 28616334 then (q == 28437491) else (q == 28616334)) else (if q < 28899080 then (q == 28720237) else (if q < 28959340 then (q == 28899080) else (q == 28959340))))))) else (if q < 31571798 then (if q < 30168154 then (if q < 29376346 then (if q < 29093600 then (if q < 29050766 then (q == 29033340) else (q == 29050766)) else (if q < 29202077 then (q == 29093600) else (q == 29202077))) else (if q < 29706875 then (if q < 29393095 then (q == 29376346) else (q == 29393095)) else (if q < 29949612 then (q == 29706875) else (q == 29949612)))) else (if q < 30915689 then (if q < 30824263 then (if q < 30498683 then (q == 30168154) else (q == 30498683)) else (if q < 30841012 then (q == 30824263) else (q == 30841012))) else (if q < 31150929 then (if q < 30975949 then (q == 30915689) else (q == 30975949)) else (if q < 31154792 then (q == 31150929) else (q == 31154792))))) else (if q < 33689387 then (if q < 33033278 then (if q < 32598846 then (if q < 31588547 then (q == 31571798) else (q == 31588547)) else (if q < 32881592 then (q == 32598846) else (q == 32881592))) else (if q < 33346381 then (if q < 33212121 then (q == 33033278) else (q == 33212121)) else (if q < 33629127 then (q == 33346381) else (q == 33629127)))) else (if q < 35228730 then (if q < 35077044 then (if q < 34481195 then (q == 33689387) else (q == 34481195)) else (if q < 35137304 then (q == 35077044) else (q == 35137304))) else (if q < 37194633 then (if q < 35884839 then (q == 35228730) else (q == 35884839)) else (if q < 37942168 then (q == 37194633) else (if q < 39390085 then (q == 37942168) else (q == 39390085))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 142357548 15138421 hit6) (upCost.drop 0) 6 63387355 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 4) 4 39390085 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 6) 3 33593072 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 6) 2 25812805 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 5) 3 33593072 5797013 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 3 33593072 5797013 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 3 33593072 5797013
    (by decide) (by decide) down6Chunk1 down6Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 5) 2 26071558 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 4) 3 33593072 5797013 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 3 33593072 5797013 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 3 33593072 5797013
    (by decide) (by decide) down6Chunk3 down6Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 3) 4 39390085 0 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 4 39390085 0 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 4 39390085 0
    (by decide) (by decide) down6Chunk0 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 8) 3 35638297 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 8) 2 27127717 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 7) 3 35638297 3751788 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 3 35638297 3751788 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 3 35638297 3751788
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 7) 2 27363653 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 6) 3 35638297 3751788 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 3 35638297 3751788 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 3 35638297 3751788
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 7) 2 27858030 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 7) 1 19583386 19806699 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 6) 2 27858030 11532055 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 27858030 11532055 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 27858030 11532055
    (by decide) (by decide) down6Chunk12 down6Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 5) 3 35638297 3751788 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 3 35638297 3751788 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 3 35638297 3751788
    (by decide) (by decide) down6Chunk11 down6Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 13) 2 28116783 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 13) 1 17002238 22387847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 12) 2 28116783 11273302 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 28116783 11273302 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 28116783 11273302
    (by decide) (by decide) down6Chunk16 down6Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 12) 1 17301757 22088328 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 11) 2 28116783 11273302 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 28116783 11273302 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 28116783 11273302
    (by decide) (by decide) down6Chunk18 down6Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 11) 1 17793210 21596875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 10) 2 28116783 11273302 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 28116783 11273302 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 28116783 11273302
    (by decide) (by decide) down6Chunk20 down6Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 10) 1 18338546 21051539 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 9) 2 28116783 11273302 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 28116783 11273302 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 28116783 11273302
    (by decide) (by decide) down6Chunk22 down6Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 9) 1 18532952 20857133 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 8) 2 28116783 11273302 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 28116783 11273302 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 28116783 11273302
    (by decide) (by decide) down6Chunk24 down6Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 8) 1 19606203 19783882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 7) 2 28116783 11273302 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 28116783 11273302 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 28116783 11273302
    (by decide) (by decide) down6Chunk26 down6Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 7) 1 19842139 19547946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 6) 2 28116783 11273302 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 28116783 11273302 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 28116783 11273302
    (by decide) (by decide) down6Chunk28 down6Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 6) 1 20336516 19053569 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 5) 2 28116783 11273302 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 28116783 11273302 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 28116783 11273302
    (by decide) (by decide) down6Chunk30 down6Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 4) 3 35638297 3751788 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 3 35638297 3751788 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 3 35638297 3751788
    (by decide) (by decide) down6Chunk15 down6Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 13) 2 29841284 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 13) 1 18726739 20663346 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 12) 2 29841284 9548801 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 29841284 9548801 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 29841284 9548801
    (by decide) (by decide) down6Chunk34 down6Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 12) 1 19026258 20363827 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 11) 2 29841284 9548801 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 29841284 9548801 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 29841284 9548801
    (by decide) (by decide) down6Chunk36 down6Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 11) 1 19517711 19872374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 10) 2 29841284 9548801 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 29841284 9548801 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 29841284 9548801
    (by decide) (by decide) down6Chunk38 down6Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 10) 1 20063047 19327038 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 9) 2 29841284 9548801 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 29841284 9548801 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 29841284 9548801
    (by decide) (by decide) down6Chunk40 down6Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 9) 1 20257453 19132632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 8) 2 29841284 9548801 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 29841284 9548801 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 29841284 9548801
    (by decide) (by decide) down6Chunk42 down6Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 8) 1 21330704 18059381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 7) 2 29841284 9548801 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 29841284 9548801 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 29841284 9548801
    (by decide) (by decide) down6Chunk44 down6Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 7) 1 21566640 17823445 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 6) 2 29841284 9548801 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 29841284 9548801 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 29841284 9548801
    (by decide) (by decide) down6Chunk46 down6Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 6) 1 22061017 17329068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 5) 2 29841284 9548801 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 29841284 9548801 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 29841284 9548801
    (by decide) (by decide) down6Chunk48 down6Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 5) 1 22319770 17070315 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 4) 2 29841284 9548801 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 29841284 9548801 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 29841284 9548801
    (by decide) (by decide) down6Chunk50 down6Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 3) 3 35638297 3751788 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 3 35638297 3751788 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 3 35638297 3751788
    (by decide) (by decide) down6Chunk33 down6Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 2) 4 39390085 0 = false := by
  change scan (hit6) (3751788 :: downCost.drop 3) 4 39390085 0 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 3) 4 39390085 0
    (by decide) (by decide) down6Chunk6 down6Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 9) 3 36397732 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 9) 2 26813901 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 8) 3 36397732 2992353 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 3 36397732 2992353 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 3 36397732 2992353
    (by decide) (by decide) down6Chunk55 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 8) 2 27887152 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 7) 3 36397732 2992353 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 3 36397732 2992353 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 3 36397732 2992353
    (by decide) (by decide) down6Chunk57 down6Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 13) 2 28123088 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 13) 1 17008543 22381542 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 12) 2 28123088 11266997 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 28123088 11266997 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 28123088 11266997
    (by decide) (by decide) down6Chunk60 down6Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 12) 1 17308062 22082023 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 11) 2 28123088 11266997 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 28123088 11266997 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 28123088 11266997
    (by decide) (by decide) down6Chunk62 down6Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 11) 1 17799515 21590570 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 10) 2 28123088 11266997 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 28123088 11266997 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 28123088 11266997
    (by decide) (by decide) down6Chunk64 down6Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 10) 1 18344851 21045234 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 9) 2 28123088 11266997 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 28123088 11266997 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 28123088 11266997
    (by decide) (by decide) down6Chunk66 down6Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 9) 1 18539257 20850828 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 8) 2 28123088 11266997 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 28123088 11266997 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 28123088 11266997
    (by decide) (by decide) down6Chunk68 down6Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 8) 1 19612508 19777577 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 7) 2 28123088 11266997 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 28123088 11266997 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 28123088 11266997
    (by decide) (by decide) down6Chunk70 down6Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 6) 3 36397732 2992353 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 3 36397732 2992353 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 3 36397732 2992353
    (by decide) (by decide) down6Chunk59 down6Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 13) 2 28617465 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 13) 1 17502920 21887165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 12) 2 28617465 10772620 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 28617465 10772620 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 28617465 10772620
    (by decide) (by decide) down6Chunk74 down6Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 12) 1 17802439 21587646 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 11) 2 28617465 10772620 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 28617465 10772620 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 28617465 10772620
    (by decide) (by decide) down6Chunk76 down6Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 11) 1 18293892 21096193 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan (hit6) (downCost.drop 10) 2 28617465 10772620 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 28617465 10772620 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 28617465 10772620
    (by decide) (by decide) down6Chunk78 down6Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan (hit6) (downCost.drop 10) 1 18839228 20550857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan (hit6) (downCost.drop 9) 2 28617465 10772620 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 28617465 10772620 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 28617465 10772620
    (by decide) (by decide) down6Chunk80 down6Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan (hit6) (downCost.drop 9) 1 19033634 20356451 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan (hit6) (downCost.drop 8) 2 28617465 10772620 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 28617465 10772620 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 28617465 10772620
    (by decide) (by decide) down6Chunk82 down6Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan (hit6) (downCost.drop 8) 1 20106885 19283200 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan (hit6) (downCost.drop 7) 2 28617465 10772620 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 28617465 10772620 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 28617465 10772620
    (by decide) (by decide) down6Chunk84 down6Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan (hit6) (downCost.drop 7) 1 20342821 19047264 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan (hit6) (downCost.drop 6) 2 28617465 10772620 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 28617465 10772620 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 28617465 10772620
    (by decide) (by decide) down6Chunk86 down6Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan (hit6) (downCost.drop 5) 3 36397732 2992353 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 3 36397732 2992353 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 3 36397732 2992353
    (by decide) (by decide) down6Chunk73 down6Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan (hit6) (downCost.drop 13) 2 28876218 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan (hit6) (downCost.drop 13) 1 17761673 21628412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan (hit6) (downCost.drop 12) 2 28876218 10513867 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 28876218 10513867 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 28876218 10513867
    (by decide) (by decide) down6Chunk90 down6Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan (hit6) (downCost.drop 12) 1 18061192 21328893 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan (hit6) (downCost.drop 11) 2 28876218 10513867 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 28876218 10513867 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 28876218 10513867
    (by decide) (by decide) down6Chunk92 down6Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan (hit6) (downCost.drop 11) 1 18552645 20837440 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan (hit6) (downCost.drop 10) 2 28876218 10513867 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 28876218 10513867 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 28876218 10513867
    (by decide) (by decide) down6Chunk94 down6Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan (hit6) (downCost.drop 10) 1 19097981 20292104 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan (hit6) (downCost.drop 9) 2 28876218 10513867 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 28876218 10513867 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 28876218 10513867
    (by decide) (by decide) down6Chunk96 down6Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan (hit6) (downCost.drop 9) 1 19292387 20097698 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk100 : scan (hit6) (downCost.drop 8) 2 28876218 10513867 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 28876218 10513867 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 28876218 10513867
    (by decide) (by decide) down6Chunk98 down6Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk101 : scan (hit6) (downCost.drop 8) 1 20365638 19024447 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk102 : scan (hit6) (downCost.drop 7) 2 28876218 10513867 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 28876218 10513867 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 28876218 10513867
    (by decide) (by decide) down6Chunk100 down6Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk103 : scan (hit6) (downCost.drop 7) 1 20601574 18788511 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk104 : scan (hit6) (downCost.drop 6) 2 28876218 10513867 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 28876218 10513867 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 28876218 10513867
    (by decide) (by decide) down6Chunk102 down6Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk105 : scan (hit6) (downCost.drop 6) 1 21095951 18294134 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk106 : scan (hit6) (downCost.drop 5) 2 28876218 10513867 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 28876218 10513867 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 28876218 10513867
    (by decide) (by decide) down6Chunk104 down6Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk107 : scan (hit6) (downCost.drop 4) 3 36397732 2992353 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 3 36397732 2992353 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 3 36397732 2992353
    (by decide) (by decide) down6Chunk89 down6Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk108 : scan (hit6) (downCost.drop 13) 2 30600719 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk109 : scan (hit6) (downCost.drop 13) 1 19486174 19903911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk110 : scan (hit6) (downCost.drop 12) 2 30600719 8789366 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 30600719 8789366 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 30600719 8789366
    (by decide) (by decide) down6Chunk108 down6Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk111 : scan (hit6) (downCost.drop 12) 1 19785693 19604392 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk112 : scan (hit6) (downCost.drop 11) 2 30600719 8789366 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 30600719 8789366 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 30600719 8789366
    (by decide) (by decide) down6Chunk110 down6Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk113 : scan (hit6) (downCost.drop 11) 1 20277146 19112939 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk114 : scan (hit6) (downCost.drop 10) 2 30600719 8789366 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 30600719 8789366 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 30600719 8789366
    (by decide) (by decide) down6Chunk112 down6Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk115 : scan (hit6) (downCost.drop 10) 1 20822482 18567603 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk116 : scan (hit6) (downCost.drop 9) 2 30600719 8789366 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 30600719 8789366 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 30600719 8789366
    (by decide) (by decide) down6Chunk114 down6Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk117 : scan (hit6) (downCost.drop 9) 1 21016888 18373197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk118 : scan (hit6) (downCost.drop 8) 2 30600719 8789366 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 30600719 8789366 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 30600719 8789366
    (by decide) (by decide) down6Chunk116 down6Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk119 : scan (hit6) (downCost.drop 8) 1 22090139 17299946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk120 : scan (hit6) (downCost.drop 7) 2 30600719 8789366 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 30600719 8789366 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 30600719 8789366
    (by decide) (by decide) down6Chunk118 down6Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk121 : scan (hit6) (downCost.drop 7) 1 22326075 17064010 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk122 : scan (hit6) (downCost.drop 6) 2 30600719 8789366 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 30600719 8789366 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 30600719 8789366
    (by decide) (by decide) down6Chunk120 down6Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk123 : scan (hit6) (downCost.drop 6) 1 22820452 16569633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk124 : scan (hit6) (downCost.drop 5) 2 30600719 8789366 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 30600719 8789366 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 30600719 8789366
    (by decide) (by decide) down6Chunk122 down6Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk125 : scan (hit6) (downCost.drop 5) 1 23079205 16310880 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk126 : scan (hit6) (downCost.drop 4) 2 30600719 8789366 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 30600719 8789366 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 30600719 8789366
    (by decide) (by decide) down6Chunk124 down6Chunk125

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk127 : scan (hit6) (downCost.drop 3) 3 36397732 2992353 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 3 36397732 2992353 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 3 36397732 2992353
    (by decide) (by decide) down6Chunk107 down6Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk128 : scan (hit6) (downCost.drop 13) 2 32645944 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk129 : scan (hit6) (downCost.drop 13) 1 21531399 17858686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk130 : scan (hit6) (downCost.drop 12) 2 32645944 6744141 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 32645944 6744141 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 32645944 6744141
    (by decide) (by decide) down6Chunk128 down6Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk131 : scan (hit6) (downCost.drop 12) 1 21830918 17559167 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk132 : scan (hit6) (downCost.drop 11) 2 32645944 6744141 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 32645944 6744141 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 32645944 6744141
    (by decide) (by decide) down6Chunk130 down6Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk133 : scan (hit6) (downCost.drop 11) 1 22322371 17067714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk134 : scan (hit6) (downCost.drop 10) 2 32645944 6744141 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 32645944 6744141 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 32645944 6744141
    (by decide) (by decide) down6Chunk132 down6Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk135 : scan (hit6) (downCost.drop 10) 1 22867707 16522378 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk136 : scan (hit6) (downCost.drop 9) 2 32645944 6744141 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 32645944 6744141 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 32645944 6744141
    (by decide) (by decide) down6Chunk134 down6Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk137 : scan (hit6) (downCost.drop 9) 1 23062113 16327972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk138 : scan (hit6) (downCost.drop 8) 2 32645944 6744141 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 32645944 6744141 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 32645944 6744141
    (by decide) (by decide) down6Chunk136 down6Chunk137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk139 : scan (hit6) (downCost.drop 8) 1 24135364 15254721 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk140 : scan (hit6) (downCost.drop 7) 2 32645944 6744141 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 32645944 6744141 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 32645944 6744141
    (by decide) (by decide) down6Chunk138 down6Chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk141 : scan (hit6) (downCost.drop 7) 1 24371300 15018785 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk142 : scan (hit6) (downCost.drop 6) 2 32645944 6744141 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 32645944 6744141 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 32645944 6744141
    (by decide) (by decide) down6Chunk140 down6Chunk141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk143 : scan (hit6) (downCost.drop 6) 1 24865677 14524408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk144 : scan (hit6) (downCost.drop 5) 2 32645944 6744141 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 32645944 6744141 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 32645944 6744141
    (by decide) (by decide) down6Chunk142 down6Chunk143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk145 : scan (hit6) (downCost.drop 5) 1 25124430 14265655 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk146 : scan (hit6) (downCost.drop 4) 2 32645944 6744141 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 32645944 6744141 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 32645944 6744141
    (by decide) (by decide) down6Chunk144 down6Chunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk147 : scan (hit6) (downCost.drop 4) 1 26848931 12541154 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk148 : scan (hit6) (downCost.drop 3) 2 32645944 6744141 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 2 32645944 6744141 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 2 32645944 6744141
    (by decide) (by decide) down6Chunk146 down6Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk149 : scan (hit6) (downCost.drop 2) 3 36397732 2992353 = false := by
  change scan (hit6) (3751788 :: downCost.drop 3) 3 36397732 2992353 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 3) 3 36397732 2992353
    (by decide) (by decide) down6Chunk127 down6Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk150 : scan (hit6) (downCost.drop 1) 4 39390085 0 = false := by
  change scan (hit6) (2992353 :: downCost.drop 2) 4 39390085 0 = false
  exact scan_reassemble (hit6) 2992353 (downCost.drop 2) 4 39390085 0
    (by decide) (by decide) down6Chunk54 down6Chunk149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk151 : scan (hit6) (downCost.drop 10) 3 36792818 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk152 : scan (hit6) (downCost.drop 10) 2 27014581 12375504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk153 : scan (hit6) (downCost.drop 9) 3 36792818 2597267 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 3 36792818 2597267 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 3 36792818 2597267
    (by decide) (by decide) down6Chunk151 down6Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk154 : scan (hit6) (downCost.drop 9) 2 27208987 12181098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk155 : scan (hit6) (downCost.drop 8) 3 36792818 2597267 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 3 36792818 2597267 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 3 36792818 2597267
    (by decide) (by decide) down6Chunk153 down6Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk156 : scan (hit6) (downCost.drop 13) 2 28282238 11107847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk157 : scan (hit6) (downCost.drop 13) 1 17167693 22222392 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk158 : scan (hit6) (downCost.drop 12) 2 28282238 11107847 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 28282238 11107847 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 28282238 11107847
    (by decide) (by decide) down6Chunk156 down6Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk159 : scan (hit6) (downCost.drop 12) 1 17467212 21922873 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk160 : scan (hit6) (downCost.drop 11) 2 28282238 11107847 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 28282238 11107847 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 28282238 11107847
    (by decide) (by decide) down6Chunk158 down6Chunk159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk161 : scan (hit6) (downCost.drop 11) 1 17958665 21431420 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk162 : scan (hit6) (downCost.drop 10) 2 28282238 11107847 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 28282238 11107847 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 28282238 11107847
    (by decide) (by decide) down6Chunk160 down6Chunk161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk163 : scan (hit6) (downCost.drop 10) 1 18504001 20886084 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk164 : scan (hit6) (downCost.drop 9) 2 28282238 11107847 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 28282238 11107847 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 28282238 11107847
    (by decide) (by decide) down6Chunk162 down6Chunk163

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk165 : scan (hit6) (downCost.drop 9) 1 18698407 20691678 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk166 : scan (hit6) (downCost.drop 8) 2 28282238 11107847 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 28282238 11107847 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 28282238 11107847
    (by decide) (by decide) down6Chunk164 down6Chunk165

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk167 : scan (hit6) (downCost.drop 7) 3 36792818 2597267 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 3 36792818 2597267 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 3 36792818 2597267
    (by decide) (by decide) down6Chunk155 down6Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk168 : scan (hit6) (downCost.drop 13) 2 28518174 10871911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk169 : scan (hit6) (downCost.drop 13) 1 17403629 21986456 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk170 : scan (hit6) (downCost.drop 12) 2 28518174 10871911 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 28518174 10871911 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 28518174 10871911
    (by decide) (by decide) down6Chunk168 down6Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk171 : scan (hit6) (downCost.drop 12) 1 17703148 21686937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk172 : scan (hit6) (downCost.drop 11) 2 28518174 10871911 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 28518174 10871911 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 28518174 10871911
    (by decide) (by decide) down6Chunk170 down6Chunk171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk173 : scan (hit6) (downCost.drop 11) 1 18194601 21195484 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk174 : scan (hit6) (downCost.drop 10) 2 28518174 10871911 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 28518174 10871911 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 28518174 10871911
    (by decide) (by decide) down6Chunk172 down6Chunk173

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk175 : scan (hit6) (downCost.drop 10) 1 18739937 20650148 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk176 : scan (hit6) (downCost.drop 9) 2 28518174 10871911 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 28518174 10871911 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 28518174 10871911
    (by decide) (by decide) down6Chunk174 down6Chunk175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk177 : scan (hit6) (downCost.drop 9) 1 18934343 20455742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk178 : scan (hit6) (downCost.drop 8) 2 28518174 10871911 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 28518174 10871911 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 28518174 10871911
    (by decide) (by decide) down6Chunk176 down6Chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk179 : scan (hit6) (downCost.drop 8) 1 20007594 19382491 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk180 : scan (hit6) (downCost.drop 7) 2 28518174 10871911 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 28518174 10871911 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 28518174 10871911
    (by decide) (by decide) down6Chunk178 down6Chunk179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk181 : scan (hit6) (downCost.drop 6) 3 36792818 2597267 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 3 36792818 2597267 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 3 36792818 2597267
    (by decide) (by decide) down6Chunk167 down6Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk182 : scan (hit6) (downCost.drop 13) 2 29012551 10377534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk183 : scan (hit6) (downCost.drop 13) 1 17898006 21492079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk184 : scan (hit6) (downCost.drop 12) 2 29012551 10377534 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 29012551 10377534 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 29012551 10377534
    (by decide) (by decide) down6Chunk182 down6Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk185 : scan (hit6) (downCost.drop 12) 1 18197525 21192560 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk186 : scan (hit6) (downCost.drop 11) 2 29012551 10377534 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 29012551 10377534 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 29012551 10377534
    (by decide) (by decide) down6Chunk184 down6Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk187 : scan (hit6) (downCost.drop 11) 1 18688978 20701107 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk188 : scan (hit6) (downCost.drop 10) 2 29012551 10377534 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 29012551 10377534 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 29012551 10377534
    (by decide) (by decide) down6Chunk186 down6Chunk187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk189 : scan (hit6) (downCost.drop 10) 1 19234314 20155771 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk190 : scan (hit6) (downCost.drop 9) 2 29012551 10377534 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 29012551 10377534 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 29012551 10377534
    (by decide) (by decide) down6Chunk188 down6Chunk189

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk191 : scan (hit6) (downCost.drop 9) 1 19428720 19961365 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk192 : scan (hit6) (downCost.drop 8) 2 29012551 10377534 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 29012551 10377534 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 29012551 10377534
    (by decide) (by decide) down6Chunk190 down6Chunk191

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk193 : scan (hit6) (downCost.drop 8) 1 20501971 18888114 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk194 : scan (hit6) (downCost.drop 7) 2 29012551 10377534 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 29012551 10377534 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 29012551 10377534
    (by decide) (by decide) down6Chunk192 down6Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk195 : scan (hit6) (downCost.drop 7) 1 20737907 18652178 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk196 : scan (hit6) (downCost.drop 6) 2 29012551 10377534 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 29012551 10377534 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 29012551 10377534
    (by decide) (by decide) down6Chunk194 down6Chunk195

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk197 : scan (hit6) (downCost.drop 5) 3 36792818 2597267 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 3 36792818 2597267 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 3 36792818 2597267
    (by decide) (by decide) down6Chunk181 down6Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk198 : scan (hit6) (downCost.drop 13) 2 29271304 10118781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk199 : scan (hit6) (downCost.drop 13) 1 18156759 21233326 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk200 : scan (hit6) (downCost.drop 12) 2 29271304 10118781 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 29271304 10118781 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 29271304 10118781
    (by decide) (by decide) down6Chunk198 down6Chunk199

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk201 : scan (hit6) (downCost.drop 12) 1 18456278 20933807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk202 : scan (hit6) (downCost.drop 11) 2 29271304 10118781 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 29271304 10118781 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 29271304 10118781
    (by decide) (by decide) down6Chunk200 down6Chunk201

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk203 : scan (hit6) (downCost.drop 11) 1 18947731 20442354 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk204 : scan (hit6) (downCost.drop 10) 2 29271304 10118781 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 29271304 10118781 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 29271304 10118781
    (by decide) (by decide) down6Chunk202 down6Chunk203

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk205 : scan (hit6) (downCost.drop 10) 1 19493067 19897018 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk206 : scan (hit6) (downCost.drop 9) 2 29271304 10118781 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 29271304 10118781 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 29271304 10118781
    (by decide) (by decide) down6Chunk204 down6Chunk205

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk207 : scan (hit6) (downCost.drop 9) 1 19687473 19702612 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk208 : scan (hit6) (downCost.drop 8) 2 29271304 10118781 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 29271304 10118781 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 29271304 10118781
    (by decide) (by decide) down6Chunk206 down6Chunk207

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk209 : scan (hit6) (downCost.drop 8) 1 20760724 18629361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk210 : scan (hit6) (downCost.drop 7) 2 29271304 10118781 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 29271304 10118781 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 29271304 10118781
    (by decide) (by decide) down6Chunk208 down6Chunk209

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk211 : scan (hit6) (downCost.drop 7) 1 20996660 18393425 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk212 : scan (hit6) (downCost.drop 6) 2 29271304 10118781 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 29271304 10118781 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 29271304 10118781
    (by decide) (by decide) down6Chunk210 down6Chunk211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk213 : scan (hit6) (downCost.drop 6) 1 21491037 17899048 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk214 : scan (hit6) (downCost.drop 5) 2 29271304 10118781 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 29271304 10118781 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 29271304 10118781
    (by decide) (by decide) down6Chunk212 down6Chunk213

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk215 : scan (hit6) (downCost.drop 4) 3 36792818 2597267 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 3 36792818 2597267 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 3 36792818 2597267
    (by decide) (by decide) down6Chunk197 down6Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk216 : scan (hit6) (downCost.drop 13) 2 30995805 8394280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk217 : scan (hit6) (downCost.drop 13) 1 19881260 19508825 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk218 : scan (hit6) (downCost.drop 12) 2 30995805 8394280 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 30995805 8394280 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 30995805 8394280
    (by decide) (by decide) down6Chunk216 down6Chunk217

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk219 : scan (hit6) (downCost.drop 12) 1 20180779 19209306 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk220 : scan (hit6) (downCost.drop 11) 2 30995805 8394280 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 30995805 8394280 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 30995805 8394280
    (by decide) (by decide) down6Chunk218 down6Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk221 : scan (hit6) (downCost.drop 11) 1 20672232 18717853 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk222 : scan (hit6) (downCost.drop 10) 2 30995805 8394280 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 30995805 8394280 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 30995805 8394280
    (by decide) (by decide) down6Chunk220 down6Chunk221

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk223 : scan (hit6) (downCost.drop 10) 1 21217568 18172517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk224 : scan (hit6) (downCost.drop 9) 2 30995805 8394280 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 30995805 8394280 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 30995805 8394280
    (by decide) (by decide) down6Chunk222 down6Chunk223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk225 : scan (hit6) (downCost.drop 9) 1 21411974 17978111 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk226 : scan (hit6) (downCost.drop 8) 2 30995805 8394280 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 30995805 8394280 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 30995805 8394280
    (by decide) (by decide) down6Chunk224 down6Chunk225

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk227 : scan (hit6) (downCost.drop 8) 1 22485225 16904860 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk228 : scan (hit6) (downCost.drop 7) 2 30995805 8394280 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 30995805 8394280 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 30995805 8394280
    (by decide) (by decide) down6Chunk226 down6Chunk227

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk229 : scan (hit6) (downCost.drop 7) 1 22721161 16668924 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk230 : scan (hit6) (downCost.drop 6) 2 30995805 8394280 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 30995805 8394280 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 30995805 8394280
    (by decide) (by decide) down6Chunk228 down6Chunk229

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk231 : scan (hit6) (downCost.drop 6) 1 23215538 16174547 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk232 : scan (hit6) (downCost.drop 5) 2 30995805 8394280 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 30995805 8394280 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 30995805 8394280
    (by decide) (by decide) down6Chunk230 down6Chunk231

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk233 : scan (hit6) (downCost.drop 5) 1 23474291 15915794 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk234 : scan (hit6) (downCost.drop 4) 2 30995805 8394280 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 30995805 8394280 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 30995805 8394280
    (by decide) (by decide) down6Chunk232 down6Chunk233

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk235 : scan (hit6) (downCost.drop 3) 3 36792818 2597267 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 3 36792818 2597267 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 3 36792818 2597267
    (by decide) (by decide) down6Chunk215 down6Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk236 : scan (hit6) (downCost.drop 13) 2 33041030 6349055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk237 : scan (hit6) (downCost.drop 13) 1 21926485 17463600 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk238 : scan (hit6) (downCost.drop 12) 2 33041030 6349055 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 33041030 6349055 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 33041030 6349055
    (by decide) (by decide) down6Chunk236 down6Chunk237

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk239 : scan (hit6) (downCost.drop 12) 1 22226004 17164081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk240 : scan (hit6) (downCost.drop 11) 2 33041030 6349055 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 33041030 6349055 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 33041030 6349055
    (by decide) (by decide) down6Chunk238 down6Chunk239

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk241 : scan (hit6) (downCost.drop 11) 1 22717457 16672628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk242 : scan (hit6) (downCost.drop 10) 2 33041030 6349055 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 33041030 6349055 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 33041030 6349055
    (by decide) (by decide) down6Chunk240 down6Chunk241

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk243 : scan (hit6) (downCost.drop 10) 1 23262793 16127292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk244 : scan (hit6) (downCost.drop 9) 2 33041030 6349055 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 33041030 6349055 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 33041030 6349055
    (by decide) (by decide) down6Chunk242 down6Chunk243

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk245 : scan (hit6) (downCost.drop 9) 1 23457199 15932886 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk246 : scan (hit6) (downCost.drop 8) 2 33041030 6349055 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 33041030 6349055 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 33041030 6349055
    (by decide) (by decide) down6Chunk244 down6Chunk245

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk247 : scan (hit6) (downCost.drop 8) 1 24530450 14859635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk248 : scan (hit6) (downCost.drop 7) 2 33041030 6349055 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 33041030 6349055 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 33041030 6349055
    (by decide) (by decide) down6Chunk246 down6Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk249 : scan (hit6) (downCost.drop 7) 1 24766386 14623699 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk250 : scan (hit6) (downCost.drop 6) 2 33041030 6349055 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 33041030 6349055 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 33041030 6349055
    (by decide) (by decide) down6Chunk248 down6Chunk249

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk251 : scan (hit6) (downCost.drop 6) 1 25260763 14129322 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk252 : scan (hit6) (downCost.drop 5) 2 33041030 6349055 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 33041030 6349055 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 33041030 6349055
    (by decide) (by decide) down6Chunk250 down6Chunk251

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk253 : scan (hit6) (downCost.drop 5) 1 25519516 13870569 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk254 : scan (hit6) (downCost.drop 4) 2 33041030 6349055 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 33041030 6349055 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 33041030 6349055
    (by decide) (by decide) down6Chunk252 down6Chunk253

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk255 : scan (hit6) (downCost.drop 4) 1 27244017 12146068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk256 : scan (hit6) (downCost.drop 3) 2 33041030 6349055 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 2 33041030 6349055 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 2 33041030 6349055
    (by decide) (by decide) down6Chunk254 down6Chunk255

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk257 : scan (hit6) (downCost.drop 2) 3 36792818 2597267 = false := by
  change scan (hit6) (3751788 :: downCost.drop 3) 3 36792818 2597267 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 3) 3 36792818 2597267
    (by decide) (by decide) down6Chunk235 down6Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk258 : scan (hit6) (downCost.drop 13) 2 33800465 5589620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk259 : scan (hit6) (downCost.drop 13) 1 22685920 16704165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk260 : scan (hit6) (downCost.drop 12) 2 33800465 5589620 = false := by
  change scan (hit6) (11114545 :: downCost.drop 13) 2 33800465 5589620 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 13) 2 33800465 5589620
    (by decide) (by decide) down6Chunk258 down6Chunk259

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk261 : scan (hit6) (downCost.drop 12) 1 22985439 16404646 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk262 : scan (hit6) (downCost.drop 11) 2 33800465 5589620 = false := by
  change scan (hit6) (10815026 :: downCost.drop 12) 2 33800465 5589620 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 12) 2 33800465 5589620
    (by decide) (by decide) down6Chunk260 down6Chunk261

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk263 : scan (hit6) (downCost.drop 11) 1 23476892 15913193 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk264 : scan (hit6) (downCost.drop 10) 2 33800465 5589620 = false := by
  change scan (hit6) (10323573 :: downCost.drop 11) 2 33800465 5589620 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 11) 2 33800465 5589620
    (by decide) (by decide) down6Chunk262 down6Chunk263

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk265 : scan (hit6) (downCost.drop 10) 1 24022228 15367857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk266 : scan (hit6) (downCost.drop 9) 2 33800465 5589620 = false := by
  change scan (hit6) (9778237 :: downCost.drop 10) 2 33800465 5589620 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 10) 2 33800465 5589620
    (by decide) (by decide) down6Chunk264 down6Chunk265

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk267 : scan (hit6) (downCost.drop 9) 1 24216634 15173451 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk268 : scan (hit6) (downCost.drop 8) 2 33800465 5589620 = false := by
  change scan (hit6) (9583831 :: downCost.drop 9) 2 33800465 5589620 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 9) 2 33800465 5589620
    (by decide) (by decide) down6Chunk266 down6Chunk267

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk269 : scan (hit6) (downCost.drop 8) 1 25289885 14100200 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk270 : scan (hit6) (downCost.drop 7) 2 33800465 5589620 = false := by
  change scan (hit6) (8510580 :: downCost.drop 8) 2 33800465 5589620 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 8) 2 33800465 5589620
    (by decide) (by decide) down6Chunk268 down6Chunk269

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk271 : scan (hit6) (downCost.drop 7) 1 25525821 13864264 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk272 : scan (hit6) (downCost.drop 6) 2 33800465 5589620 = false := by
  change scan (hit6) (8274644 :: downCost.drop 7) 2 33800465 5589620 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 7) 2 33800465 5589620
    (by decide) (by decide) down6Chunk270 down6Chunk271

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk273 : scan (hit6) (downCost.drop 6) 1 26020198 13369887 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk274 : scan (hit6) (downCost.drop 5) 2 33800465 5589620 = false := by
  change scan (hit6) (7780267 :: downCost.drop 6) 2 33800465 5589620 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 6) 2 33800465 5589620
    (by decide) (by decide) down6Chunk272 down6Chunk273

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk275 : scan (hit6) (downCost.drop 5) 1 26278951 13111134 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk276 : scan (hit6) (downCost.drop 4) 2 33800465 5589620 = false := by
  change scan (hit6) (7521514 :: downCost.drop 5) 2 33800465 5589620 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 5) 2 33800465 5589620
    (by decide) (by decide) down6Chunk274 down6Chunk275

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk277 : scan (hit6) (downCost.drop 4) 1 28003452 11386633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk278 : scan (hit6) (downCost.drop 3) 2 33800465 5589620 = false := by
  change scan (hit6) (5797013 :: downCost.drop 4) 2 33800465 5589620 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 4) 2 33800465 5589620
    (by decide) (by decide) down6Chunk276 down6Chunk277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk279 : scan (hit6) (downCost.drop 3) 1 30048677 9341408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk280 : scan (hit6) (downCost.drop 2) 2 33800465 5589620 = false := by
  change scan (hit6) (3751788 :: downCost.drop 3) 2 33800465 5589620 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 3) 2 33800465 5589620
    (by decide) (by decide) down6Chunk278 down6Chunk279

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk281 : scan (hit6) (downCost.drop 1) 3 36792818 2597267 = false := by
  change scan (hit6) (2992353 :: downCost.drop 2) 3 36792818 2597267 = false
  exact scan_reassemble (hit6) 2992353 (downCost.drop 2) 3 36792818 2597267
    (by decide) (by decide) down6Chunk257 down6Chunk280

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 4 39390085 0 = false := by
  change scan (hit6) (2597267 :: downCost.drop 1) 4 39390085 0 = false
  exact scan_reassemble (hit6) 2597267 (downCost.drop 1) 4 39390085 0
    (by decide) (by decide) down6Chunk150 down6Chunk281

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 142357548 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 142357548 78525776 4 6 15138421 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([2597267,2992353,3751788,5797013] : List ℕ).toFinset downCost.toFinset 4 5797013 15138421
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := SparseExchangePoints.answer
