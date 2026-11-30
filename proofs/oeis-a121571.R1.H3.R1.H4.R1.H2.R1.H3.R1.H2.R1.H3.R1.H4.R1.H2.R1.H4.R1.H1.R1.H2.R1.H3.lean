import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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



private def downCost : List ℕ := [3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 143574455+77308869 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 23752447 then (if q < 20072932 then (if q < 18531028 then (if q < 17767029 then (if q < 17393048 then (if q < 17285615 then (if q < 17171180 then (if q < 17093553 then (if q < 17085723 then (q == 17072158) else (q == 17085723)) else (if q < 17154431 then (q == 17093553) else (q == 17154431))) else (if q < 17221371 then (if q < 17207095 then (q == 17171180) else (q == 17207095)) else (if q < 17225234 then (q == 17221371) else (if q < 17264566 then (q == 17225234) else (q == 17264566))))) else (if q < 17315572 then (if q < 17312095 then (if q < 17298146 then (q == 17285615) else (q == 17298146)) else (if q < 17314184 then (q == 17312095) else (q == 17314184))) else (if q < 17358406 then (if q < 17328844 then (q == 17315572) else (q == 17328844)) else (if q < 17376299 then (q == 17358406) else (if q < 17379843 then (q == 17376299) else (q == 17379843)))))) else (if q < 17567563 then (if q < 17449832 then (if q < 17400214 then (if q < 17398826 then (q == 17393048) else (q == 17398826)) else (if q < 17416252 then (q == 17400214) else (q == 17416252))) else (if q < 17489164 then (if q < 17453926 then (q == 17449832) else (q == 17453926)) else (if q < 17507303 then (q == 17489164) else (if q < 17549424 then (q == 17507303) else (q == 17549424))))) else (if q < 17642624 then (if q < 17616144 then (if q < 17611590 then (q == 17567563) else (q == 17611590)) else (if q < 17641152 then (q == 17616144) else (if q < 17642240 then (q == 17641152) else (q == 17642240)))) else (if q < 17658989 then (if q < 17657901 then (q == 17642624) else (q == 17657901)) else (if q < 17723233 then (q == 17658989) else (if q < 17732578 then (q == 17723233) else (q == 17732578))))))) else (if q < 18110035 then (if q < 17942119 then (if q < 17827289 then (if q < 17792838 then (if q < 17783493 then (q == 17767029) else (q == 17783493)) else (if q < 17817220 then (q == 17792838) else (q == 17817220))) else (if q < 17924693 then (if q < 17877480 then (q == 17827289) else (q == 17877480)) else (if q < 17925370 then (q == 17924693) else (if q < 17941724 then (q == 17925370) else (q == 17941724))))) else (if q < 18033150 then (if q < 17971681 then (if q < 17958473 then (q == 17942119) else (q == 17958473)) else (if q < 17984953 then (q == 17971681) else (q == 17984953))) else (if q < 18076379 then (if q < 18059630 then (q == 18033150) else (q == 18059630)) else (if q < 18093410 then (q == 18076379) else (if q < 18105941 then (q == 18093410) else (q == 18105941)))))) else (if q < 18359125 then (if q < 18267699 then (if q < 18201887 then (if q < 18168107 then (q == 18110035) else (q == 18168107)) else (if q < 18228367 then (q == 18201887) else (q == 18228367))) else (if q < 18315098 then (if q < 18272253 then (q == 18267699) else (q == 18272253)) else (if q < 18324483 then (q == 18315098) else (if q < 18341232 then (q == 18324483) else (q == 18341232))))) else (if q < 18403347 then (if q < 18379342 then (if q < 18366291 then (q == 18359125) else (q == 18366291)) else (if q < 18388687 then (q == 18379342) else (if q < 18392676 then (q == 18388687) else (q == 18392676)))) else (if q < 18419385 then (if q < 18405436 then (q == 18403347) else (q == 18405436)) else (if q < 18426551 then (q == 18419385) else (if q < 18514990 then (q == 18426551) else (q == 18514990)))))))) else (if q < 19265137 then (if q < 18864169 then (if q < 18708620 then (if q < 18623978 then (if q < 18567656 then (if q < 18533640 then (q == 18531028) else (q == 18533640)) else (if q < 18598228 then (q == 18567656) else (q == 18598228))) else (if q < 18669288 then (if q < 18655012 then (q == 18623978) else (q == 18655012)) else (if q < 18689259 then (q == 18669288) else (if q < 18706008 then (q == 18689259) else (q == 18706008))))) else (if q < 18824216 then (if q < 18793366 then (if q < 18732488 then (q == 18708620) else (q == 18732488)) else (if q < 18797736 then (q == 18793366) else (q == 18797736))) else (if q < 18843557 then (if q < 18840965 then (q == 18824216) else (q == 18840965)) else (if q < 18857996 then (q == 18843557) else (if q < 18860306 then (q == 18857996) else (q == 18860306)))))) else (if q < 19015234 then (if q < 18949422 then (if q < 18937081 then (if q < 18901843 then (q == 18864169) else (q == 18901843)) else (if q < 18937758 then (q == 18937081) else (q == 18937758))) else (if q < 18954507 then (if q < 18952034 then (q == 18949422) else (q == 18952034)) else (if q < 18975902 then (q == 18954507) else (if q < 18997341 then (q == 18975902) else (q == 18997341))))) else (if q < 19150882 then (if q < 19039149 then (if q < 19022400 then (q == 19015234) else (q == 19022400)) else (if q < 19072018 then (q == 19039149) else (if q < 19088767 then (q == 19072018) else (q == 19088767)))) else (if q < 19180495 then (if q < 19174086 then (q == 19150882) else (q == 19174086)) else (if q < 19211760 then (q == 19180495) else (if q < 19240755 then (q == 19211760) else (q == 19240755))))))) else (if q < 19649378 then (if q < 19431773 then (if q < 19325397 then (if q < 19281175 then (if q < 19280087 then (q == 19265137) else (q == 19280087)) else (if q < 19282563 then (q == 19281175) else (q == 19282563))) else (if q < 19371513 then (if q < 19369424 then (q == 19325397) else (q == 19369424)) else (if q < 19415735 then (q == 19371513) else (if q < 19416823 then (q == 19415735) else (q == 19416823))))) else (if q < 19557952 then (if q < 19481067 then (if q < 19456155 then (q == 19431773) else (q == 19456155)) else (if q < 19516415 then (q == 19481067) else (if q < 19541327 then (q == 19516415) else (q == 19541327)))) else (if q < 19608143 then (if q < 19605531 then (q == 19557952) else (q == 19605531)) else (if q < 19610616 then (q == 19608143) else (if q < 19624892 then (q == 19610616) else (q == 19624892)))))) else (if q < 19840822 then (if q < 19744876 then (if q < 19699953 then (if q < 19699569 then (q == 19649378) else (q == 19699569)) else (if q < 19709638 then (q == 19699953) else (q == 19709638))) else (if q < 19807042 then (if q < 19759829 then (q == 19744876) else (q == 19759829)) else (if q < 19824073 then (q == 19807042) else (if q < 19836604 then (q == 19824073) else (q == 19836604))))) else (if q < 19938672 then (if q < 19867302 then (if q < 19853353 then (q == 19840822) else (q == 19853353)) else (if q < 19867869 then (q == 19867302) else (if q < 19884618 then (q == 19867869) else (q == 19884618)))) else (if q < 20025533 then (if q < 19988290 then (q == 19938672) else (q == 19988290)) else (if q < 20027622 then (q == 20025533) else (if q < 20042282 then (q == 20027622) else (q == 20042282))))))))) else (if q < 21766967 then (if q < 20921498 then (if q < 20450005 then (if q < 20291474 then (if q < 20154602 then (if q < 20137176 then (if q < 20116959 then (q == 20072932) else (q == 20116959)) else (if q < 20153925 then (q == 20137176) else (q == 20153925))) else (if q < 20177219 then (if q < 20163270 then (q == 20154602) else (q == 20163270)) else (if q < 20285696 then (q == 20177219) else (if q < 20288862 then (q == 20285696) else (q == 20288862))))) else (if q < 20356062 then (if q < 20308223 then (if q < 20305487 then (q == 20291474) else (q == 20305487)) else (if q < 20355678 then (q == 20308223) else (q == 20355678))) else (if q < 20381812 then (if q < 20372427 then (q == 20356062) else (q == 20372427)) else (if q < 20397339 then (q == 20381812) else (if q < 20436671 then (q == 20397339) else (q == 20436671)))))) else (if q < 20659677 then (if q < 20588357 then (if q < 20496931 then (if q < 20463151 then (q == 20450005) else (q == 20463151)) else (if q < 20571608 then (q == 20496931) else (q == 20571608))) else (if q < 20598799 then (if q < 20590969 then (q == 20588357) else (q == 20590969)) else (if q < 20614837 then (q == 20598799) else (if q < 20622003 then (q == 20614837) else (q == 20622003))))) else (if q < 20850695 then (if q < 20773068 then (if q < 20712341 then (q == 20659677) else (q == 20712341)) else (if q < 20789817 then (q == 20773068) else (if q < 20819430 then (q == 20789817) else (q == 20819430)))) else (if q < 20881545 then (if q < 20879690 then (q == 20850695) else (q == 20879690)) else (if q < 20904072 then (q == 20881545) else (if q < 20904749 then (q == 20904072) else (q == 20904749))))))) else (if q < 21338504 then (if q < 21106114 then (if q < 21037921 then (if q < 20964332 then (if q < 20941805 then (q == 20921498) else (q == 20941805)) else (if q < 21033231 then (q == 20964332) else (q == 21033231))) else (if q < 21053448 then (if q < 21039009 then (q == 21037921) else (q == 21039009)) else (if q < 21054670 then (q == 21053448) else (if q < 21055758 then (q == 21054670) else (q == 21055758))))) else (if q < 21244466 then (if q < 21147486 then (if q < 21129347 then (q == 21106114) else (q == 21129347)) else (if q < 21189607 then (q == 21147486) else (if q < 21207746 then (q == 21189607) else (q == 21207746)))) else (if q < 21298084 then (if q < 21247078 then (q == 21244466) else (q == 21247078)) else (if q < 21315786 then (q == 21298084) else (if q < 21332535 then (q == 21315786) else (q == 21332535)))))) else (if q < 21577607 then (if q < 21407212 then (if q < 21382726 then (if q < 21368450 then (q == 21338504) else (q == 21368450)) else (if q < 21398764 then (q == 21382726) else (q == 21398764))) else (if q < 21475539 then (if q < 21467472 then (q == 21407212) else (q == 21467472)) else (if q < 21506804 then (q == 21475539) else (if q < 21564876 then (q == 21506804) else (q == 21564876))))) else (if q < 21627225 then (if q < 21611187 then (if q < 21598656 then (q == 21577607) else (q == 21598656)) else (if q < 21615281 then (q == 21611187) else (if q < 21625136 then (q == 21615281) else (q == 21625136)))) else (if q < 21711867 then (if q < 21689340 then (q == 21627225) else (q == 21689340)) else (if q < 21749541 then (q == 21711867) else (if q < 21750218 then (q == 21749541) else (q == 21750218)))))))) else (if q < 22701728 then (if q < 22220985 then (if q < 21955281 then (if q < 21820344 then (if q < 21802205 then (if q < 21785456 then (q == 21766967) else (q == 21785456)) else (if q < 21803595 then (q == 21802205) else (q == 21803595))) else (if q < 21907882 then (if q < 21893933 then (q == 21820344) else (q == 21893933)) else (if q < 21924631 then (q == 21907882) else (if q < 21954193 then (q == 21924631) else (q == 21954193))))) else (if q < 22045619 then (if q < 22019525 then (if q < 21994613 then (q == 21955281) else (q == 21994613)) else (if q < 22036274 then (q == 22019525) else (q == 22036274))) else (if q < 22080070 then (if q < 22063321 then (q == 22045619) else (q == 22063321)) else (if q < 22130261 then (q == 22080070) else (if q < 22194505 then (q == 22130261) else (q == 22194505)))))) else (if q < 22423076 then (if q < 22298612 then (if q < 22238411 then (if q < 22237734 then (q == 22220985) else (q == 22237734)) else (if q < 22254765 then (q == 22238411) else (q == 22254765))) else (if q < 22348803 then (if q < 22346191 then (q == 22298612) else (q == 22346191)) else (if q < 22362816 then (q == 22348803) else (if q < 22372671 then (q == 22362816) else (q == 22372671))))) else (if q < 22637524 then (if q < 22520480 then (if q < 22481148 then (q == 22423076) else (q == 22481148)) else (if q < 22577264 then (q == 22520480) else (if q < 22580740 then (q == 22577264) else (q == 22580740)))) else (if q < 22672166 then (if q < 22655417 then (q == 22637524) else (q == 22655417)) else (if q < 22679332 then (q == 22672166) else (if q < 22692383 then (q == 22679332) else (q == 22692383))))))) else (if q < 23250799 then (if q < 23046147 then (if q < 22937019 then (if q < 22846681 then (if q < 22786421 then (q == 22701728) else (q == 22786421)) else (if q < 22920270 then (q == 22846681) else (q == 22920270))) else (if q < 23002300 then (if q < 22954721 then (q == 22937019) else (q == 22954721)) else (if q < 23004912 then (q == 23002300) else (if q < 23021661 then (q == 23004912) else (q == 23021661))))) else (if q < 23156598 then (if q < 23106407 then (if q < 23096338 then (q == 23046147) else (q == 23096338)) else (if q < 23110777 then (q == 23106407) else (if q < 23137257 then (q == 23110777) else (q == 23137257)))) else (if q < 23214884 then (if q < 23198135 then (q == 23156598) else (q == 23198135)) else (if q < 23233373 then (q == 23214884) else (if q < 23250122 then (q == 23233373) else (q == 23250122)))))) else (if q < 23524801 then (if q < 23373115 then (if q < 23328275 then (if q < 23265075 then (q == 23250799) else (q == 23265075)) else (if q < 23335441 then (q == 23328275) else (q == 23335441))) else (if q < 23389153 then (if q < 23385059 then (q == 23373115) else (q == 23385059)) else (if q < 23442530 then (q == 23389153) else (if q < 23493536 then (q == 23442530) else (q == 23493536))))) else (if q < 23631890 then (if q < 23578178 then (if q < 23532868 then (q == 23524801) else (q == 23532868)) else (if q < 23593128 then (q == 23578178) else (if q < 23594216 then (q == 23593128) else (q == 23594216)))) else (if q < 23682465 then (if q < 23667805 then (q == 23631890) else (q == 23667805)) else (if q < 23684554 then (q == 23682465) else (if q < 23702256 then (q == 23684554) else (q == 23702256)))))))))) else (if q < 29603743 then (if q < 26206974 then (if q < 25086109 then (if q < 24287999 then (if q < 24012610 then (if q < 23860924 then (if q < 23794108 then (if q < 23769196 then (q == 23752447) else (q == 23769196)) else (if q < 23810733 then (q == 23794108) else (q == 23810733))) else (if q < 23921184 then (if q < 23870993 then (q == 23860924) else (q == 23870993)) else (if q < 23945670 then (q == 23921184) else (if q < 23962419 then (q == 23945670) else (q == 23962419))))) else (if q < 24120650 then (if q < 24103334 then (if q < 24076854 then (q == 24012610) else (q == 24076854)) else (if q < 24120083 then (q == 24103334) else (q == 24120083))) else (if q < 24149645 then (if q < 24137114 then (q == 24120650) else (q == 24137114)) else (if q < 24180910 then (q == 24149645) else (if q < 24278314 then (q == 24180910) else (q == 24278314)))))) else (if q < 24694853 then (if q < 24450217 then (if q < 24340663 then (if q < 24338574 then (q == 24287999) else (q == 24338574)) else (if q < 24430000 then (q == 24340663) else (q == 24430000))) else (if q < 24604515 then (if q < 24544255 then (q == 24450217) else (q == 24544255)) else (if q < 24618528 then (q == 24604515) else (if q < 24668719 then (q == 24618528) else (q == 24668719))))) else (if q < 24884649 then (if q < 24749712 then (if q < 24732963 then (q == 24694853) else (q == 24732963)) else (if q < 24776192 then (q == 24749712) else (if q < 24837070 then (q == 24776192) else (q == 24837070)))) else (if q < 24904010 then (if q < 24887261 then (q == 24884649) else (q == 24887261)) else (if q < 24972718 then (q == 24904010) else (if q < 25012050 then (q == 24972718) else (q == 25012050))))))) else (if q < 25568567 then (if q < 25255464 then (if q < 25163736 then (if q < 25132471 then (if q < 25115722 then (q == 25086109) else (q == 25115722)) else (if q < 25146987 then (q == 25132471) else (q == 25146987))) else (if q < 25200364 then (if q < 25194586 then (q == 25163736) else (q == 25194586)) else (if q < 25217113 then (q == 25200364) else (if q < 25217790 then (q == 25217113) else (q == 25217790))))) else (if q < 25389724 then (if q < 25350962 then (if q < 25290702 then (q == 25255464) else (q == 25290702)) else (if q < 25352050 then (q == 25350962) else (q == 25352050))) else (if q < 25460527 then (if q < 25442388 then (q == 25389724) else (q == 25442388)) else (if q < 25499859 then (q == 25460527) else (if q < 25560119 then (q == 25499859) else (q == 25560119)))))) else (if q < 25877917 then (if q < 25651545 then (if q < 25628827 then (if q < 25584605 then (q == 25568567) else (q == 25584605)) else (if q < 25634796 then (q == 25628827) else (q == 25634796))) else (if q < 25759585 then (if q < 25720253 then (q == 25651545) else (q == 25720253)) else (if q < 25788580 then (q == 25759585) else (if q < 25819845 then (q == 25788580) else (q == 25819845))))) else (if q < 26062582 then (if q < 25928322 then (if q < 25911573 then (q == 25877917) else (q == 25911573)) else (if q < 26002999 then (q == 25928322) else (if q < 26045833 then (q == 26002999) else (q == 26045833)))) else (if q < 26098497 then (if q < 26063259 then (q == 26062582) else (q == 26063259)) else (if q < 26116636 then (q == 26098497) else (if q < 26160663 then (q == 26116636) else (q == 26160663)))))))) else (if q < 27702194 then (if q < 27028659 then (if q < 26611653 then (if q < 26345328 then (if q < 26307654 then (if q < 26220923 then (q == 26206974) else (q == 26220923)) else (if q < 26332566 then (q == 26307654) else (q == 26332566))) else (if q < 26507546 then (if q < 26376362 then (q == 26345328) else (q == 26376362)) else (if q < 26534026 then (q == 26507546) else (if q < 26594904 then (q == 26534026) else (q == 26594904))))) else (if q < 26816772 then (if q < 26661844 then (if q < 26659108 then (q == 26611653) else (q == 26659108)) else (if q < 26675857 then (q == 26661844) else (q == 26675857))) else (if q < 26890305 then (if q < 26833521 then (q == 26816772) else (q == 26833521)) else (if q < 26894399 then (q == 26890305) else (if q < 26968458 then (q == 26894399) else (q == 26968458)))))) else (if q < 27342439 then (if q < 27207502 then (if q < 27099462 then (if q < 27082713 then (q == 27028659) else (q == 27082713)) else (if q < 27173051 then (q == 27099462) else (q == 27173051))) else (if q < 27257693 then (if q < 27233311 then (q == 27207502) else (q == 27233311)) else (if q < 27267762 then (q == 27257693) else (if q < 27317953 then (q == 27267762) else (q == 27317953))))) else (if q < 27546414 then (if q < 27409379 then (if q < 27359188 then (q == 27342439) else (q == 27359188)) else (if q < 27450916 then (q == 27409379) else (if q < 27511176 then (q == 27450916) else (q == 27511176)))) else (if q < 27641934 then (if q < 27550508 then (q == 27546414) else (q == 27550508)) else (if q < 27684768 then (q == 27641934) else (if q < 27686156 then (q == 27684768) else (q == 27686156))))))) else (if q < 28540780 then (if q < 28065488 then (if q < 27845909 then (if q < 27793245 then (if q < 27755571 then (q == 27702194) else (q == 27755571)) else (if q < 27829160 then (q == 27793245) else (q == 27829160))) else (if q < 27944931 then (if q < 27928182 then (q == 27845909) else (q == 27928182)) else (if q < 27980846 then (q == 27944931) else (if q < 28015297 then (q == 27980846) else (q == 28015297))))) else (if q < 28258711 then (if q < 28107025 then (if q < 28103162 then (q == 28065488) else (q == 28103162)) else (if q < 28123774 then (q == 28107025) else (if q < 28173965 then (q == 28123774) else (q == 28173965)))) else (if q < 28389895 then (if q < 28298043 then (q == 28258711) else (q == 28298043)) else (if q < 28416375 then (q == 28389895) else (if q < 28433691 then (q == 28416375) else (q == 28433691)))))) else (if q < 29200302 then (if q < 28857296 then (if q < 28601040 then (if q < 28591355 then (q == 28540780) else (q == 28591355)) else (if q < 28652233 then (q == 28601040) else (q == 28652233))) else (if q < 29089851 then (if q < 29046004 then (q == 28857296) else (q == 29046004)) else (if q < 29140042 then (q == 29089851) else (if q < 29150111 then (q == 29140042) else (q == 29150111))))) else (if q < 29460028 then (if q < 29325091 then (if q < 29308342 then (q == 29200302) else (q == 29308342)) else (if q < 29399768 then (q == 29325091) else (if q < 29428763 then (q == 29399768) else (q == 29428763)))) else (if q < 29551079 then (if q < 29513405 then (q == 29460028) else (q == 29513405)) else (if q < 29567117 then (q == 29551079) else (if q < 29568505 then (q == 29567117) else (q == 29568505))))))))) else (if q < 34476007 then (if q < 31763957 then (if q < 30641620 then (if q < 29985511 then (if q < 29796151 then (if q < 29742097 then (if q < 29702765 then (q == 29603743) else (q == 29702765)) else (if q < 29745960 then (q == 29742097) else (q == 29745960))) else (if q < 29881608 then (if q < 29812900 then (q == 29796151) else (q == 29812900)) else (if q < 29897646 then (q == 29881608) else (if q < 29947837 then (q == 29897646) else (q == 29947837))))) else (if q < 30224614 then (if q < 30072626 then (if q < 30055877 then (q == 29985511) else (q == 30055877)) else (if q < 30164354 then (q == 30072626) else (q == 30164354))) else (if q < 30316040 then (if q < 30298614 then (q == 30224614) else (q == 30298614)) else (if q < 30358874 then (q == 30316040) else (if q < 30473704 then (q == 30358874) else (q == 30473704)))))) else (if q < 31324951 then (if q < 30972149 then (if q < 30847685 then (if q < 30658369 then (q == 30641620) else (q == 30658369)) else (if q < 30907945 then (q == 30847685) else (q == 30907945))) else (if q < 31190014 then (if q < 31129813 then (q == 30972149) else (q == 31129813)) else (if q < 31190691 then (q == 31190014) else (if q < 31207440 then (q == 31190691) else (q == 31207440))))) else (if q < 31503794 then (if q < 31395754 then (if q < 31341700 then (q == 31324951) else (q == 31341700)) else (if q < 31433428 then (q == 31395754) else (if q < 31486092 then (q == 31433428) else (q == 31486092)))) else (if q < 31570734 then (if q < 31520543 then (q == 31503794) else (q == 31520543)) else (if q < 31624446 then (q == 31570734) else (if q < 31655480 then (q == 31624446) else (q == 31655480))))))) else (if q < 33072363 then (if q < 32142201 then (if q < 31938226 then (if q < 31863549 then (if q < 31803289 then (q == 31763957) else (q == 31803289)) else (if q < 31937549 then (q == 31863549) else (q == 31937549))) else (if q < 31997809 then (if q < 31954975 then (q == 31938226) else (q == 31954975)) else (if q < 32089537 then (q == 31997809) else (if q < 32106286 then (q == 32089537) else (q == 32106286))))) else (if q < 32420066 then (if q < 32241223 then (if q < 32180963 then (q == 32142201) else (q == 32180963)) else (if q < 32280555 then (q == 32241223) else (if q < 32416203 then (q == 32280555) else (q == 32416203)))) else (if q < 32837072 then (if q < 32611084 then (q == 32420066) else (q == 32611084)) else (if q < 32853821 then (q == 32837072) else (if q < 32965274 then (q == 32853821) else (q == 32965274)))))) else (if q < 33819898 then (if q < 33453083 then (if q < 33386143 then (if q < 33382280 then (q == 33072363) else (q == 33382280)) else (if q < 33402892 then (q == 33386143) else (q == 33402892))) else (if q < 33621383 then (if q < 33561123 then (q == 33453083) else (q == 33561123)) else (if q < 33712809 then (q == 33621383) else (if q < 33728472 then (q == 33712809) else (q == 33728472))))) else (if q < 34059001 then (if q < 33880158 then (if q < 33864120 then (q == 33819898) else (q == 33864120)) else (if q < 34038389 then (q == 33880158) else (if q < 34055138 then (q == 34038389) else (q == 34055138)))) else (if q < 34146866 then (if q < 34109192 then (q == 34059001) else (q == 34109192)) else (if q < 34298552 then (q == 34146866) else (if q < 34368918 then (q == 34298552) else (q == 34368918)))))))) else (if q < 38116190 then (if q < 36099581 then (if q < 35503055 then (if q < 34894401 then (if q < 34611655 then (if q < 34477395 then (q == 34476007) else (q == 34477395)) else (if q < 34830197 then (q == 34611655) else (q == 34830197))) else (if q < 35160726 then (if q < 34954661 then (q == 34894401) else (q == 34954661)) else (if q < 35443472 then (q == 35160726) else (if q < 35486306 then (q == 35443472) else (q == 35486306))))) else (if q < 35746469 then (if q < 35577732 then (if q < 35503732 then (q == 35503055) else (q == 35503732)) else (if q < 35637992 then (q == 35577732) else (q == 35637992))) else (if q < 35816835 then (if q < 35785801 then (q == 35746469) else (q == 35785801)) else (if q < 35920738 then (q == 35816835) else (if q < 35937487 then (q == 35920738) else (q == 35937487)))))) else (if q < 36593596 then (if q < 36251267 then (if q < 36233841 then (if q < 36116330 then (q == 36099581) else (q == 36116330)) else (if q < 36250590 then (q == 36233841) else (q == 36250590))) else (if q < 36402578 then (if q < 36342318 then (q == 36251267) else (q == 36342318)) else (if q < 36494004 then (q == 36402578) else (if q < 36533336 then (q == 36494004) else (q == 36533336))))) else (if q < 37695321 then (if q < 37368655 then (if q < 37150113 then (q == 36593596) else (q == 37150113)) else (if q < 37385404 then (q == 37368655) else (if q < 37543635 then (q == 37385404) else (q == 37543635)))) else (if q < 37874164 then (if q < 37699184 then (q == 37695321) else (q == 37699184)) else (if q < 37981253 then (q == 37874164) else (if q < 38041513 then (q == 37981253) else (q == 38041513))))))) else (if q < 40655359 then (if q < 39739087 then (if q < 38459907 then (if q < 38291170 then (if q < 38132939 then (q == 38116190) else (q == 38132939)) else (if q < 38351430 then (q == 38291170) else (q == 38351430))) else (if q < 39143238 then (if q < 38789048 then (q == 38459907) else (q == 38789048)) else (if q < 39207442 then (q == 39143238) else (if q < 39425984 then (q == 39207442) else (q == 39425984))))) else (if q < 40098842 then (if q < 39799347 then (if q < 39756513 then (q == 39739087) else (q == 39756513)) else (if q < 39890773 then (q == 39799347) else (if q < 40082093 then (q == 39890773) else (q == 40082093)))) else (if q < 40233779 then (if q < 40173519 then (q == 40098842) else (q == 40173519)) else (if q < 40412622 then (q == 40233779) else (if q < 40546882 then (q == 40412622) else (q == 40546882)))))) else (if q < 42604211 then (if q < 41681696 then (if q < 40846377 then (if q < 40829628 then (q == 40655359) else (q == 40829628)) else (if q < 41621436 then (q == 40846377) else (q == 41621436))) else (if q < 42277545 then (if q < 41856676 then (q == 41681696) else (q == 41856676)) else (if q < 42294294 then (q == 42277545) else (if q < 42429231 then (q == 42294294) else (q == 42429231))))) else (if q < 44486560 then (if q < 44052128 then (if q < 43739025 then (q == 42604211) else (q == 43739025)) else (if q < 44334874 then (q == 44052128) else (if q < 44395134 then (q == 44334874) else (q == 44395134)))) else (if q < 45934477 then (if q < 45142669 then (q == 44486560) else (q == 45142669)) else (if q < 46590586 then (q == 45934477) else (if q < 48647915 then (q == 46590586) else (q == 48647915)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 143574455 17070315 hit5) (upCost.drop 0) 5 60238554 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 30) 3 48647915 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 30) 2 34676034 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 29) 3 48647915 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 30) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 30) 3 48647915 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 29) 2 34697953 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 28) 3 48647915 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 29) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 29) 3 48647915 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 28) 2 34710397 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 27) 3 48647915 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 28) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 28) 3 48647915 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 27) 2 34754363 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 26) 3 48647915 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 27) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 27) 3 48647915 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 26) 2 34789814 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 25) 3 48647915 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 26) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 26) 3 48647915 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 25) 2 34853497 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 24) 3 48647915 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 25) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 25) 3 48647915 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 24) 2 34960943 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 23) 3 48647915 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 24) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 24) 3 48647915 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 23) 2 35025656 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 22) 3 48647915 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 23) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 23) 3 48647915 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 22) 2 35061033 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 21) 3 48647915 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 22) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 22) 3 48647915 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 21) 2 35138236 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 20) 3 48647915 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 21) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 21) 3 48647915 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 20) 2 35180230 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 19) 3 48647915 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 20) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 20) 3 48647915 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 19) 2 35271435 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 18) 3 48647915 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 19) 3 48647915 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 19) 3 48647915 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 18) 2 35676007 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 17) 3 48647915 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 18) 3 48647915 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 18) 3 48647915 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 17) 2 35819154 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 16) 3 48647915 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 17) 3 48647915 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 17) 3 48647915 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 16) 2 36059885 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 15) 3 48647915 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 16) 3 48647915 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 16) 3 48647915 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 15) 2 36147492 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 14) 3 48647915 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 15) 3 48647915 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 15) 3 48647915 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 14) 2 36645756 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 13) 3 48647915 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 14) 3 48647915 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 14) 3 48647915 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 13) 2 36758261 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 12) 3 48647915 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 13) 3 48647915 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 13) 3 48647915 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 12) 2 37123626 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 11) 3 48647915 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 12) 3 48647915 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 12) 3 48647915 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 11) 2 37533370 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 10) 3 48647915 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 3 48647915 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 3 48647915 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 37832889 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 11) 1 26718344 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 10) 2 37832889 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 37832889 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 37832889 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 9) 3 48647915 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 3 48647915 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 3 48647915 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 11) 2 38324342 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 11) 1 27209797 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 10) 2 38324342 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 38324342 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 38324342 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 10) 1 27509316 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 9) 2 38324342 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 38324342 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 38324342 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 8) 3 48647915 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 3 48647915 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 3 48647915 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 11) 2 38869678 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 11) 1 27755133 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 10) 2 38869678 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 38869678 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 38869678 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 10) 1 28054652 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 9) 2 38869678 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 38869678 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 38869678 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 9) 1 28546105 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 8) 2 38869678 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 38869678 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 38869678 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 7) 3 48647915 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 3 48647915 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 3 48647915 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 11) 2 39064084 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 11) 1 27949539 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 10) 2 39064084 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 39064084 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 39064084 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 10) 1 28249058 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 9) 2 39064084 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 39064084 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 39064084 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 9) 1 28740511 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 8) 2 39064084 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 39064084 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 39064084 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 8) 1 29285847 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 7) 2 39064084 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 39064084 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 39064084 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 6) 3 48647915 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 3 48647915 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 3 48647915 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 11) 2 40137335 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 11) 1 29022790 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 10) 2 40137335 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 40137335 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 40137335 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 10) 1 29322309 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 9) 2 40137335 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 40137335 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 40137335 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 9) 1 29813762 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 8) 2 40137335 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 40137335 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 40137335 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 8) 1 30359098 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 7) 2 40137335 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 40137335 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 40137335 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 7) 1 30553504 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 6) 2 40137335 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 40137335 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 40137335 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 5) 3 48647915 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 3 48647915 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 3 48647915 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 11) 2 40373271 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 11) 1 29258726 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 10) 2 40373271 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 40373271 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 40373271 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 10) 1 29558245 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 9) 2 40373271 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 40373271 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 40373271 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 9) 1 30049698 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 8) 2 40373271 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 40373271 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 40373271 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 8) 1 30595034 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 7) 2 40373271 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 40373271 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 40373271 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 7) 1 30789440 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 6) 2 40373271 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 40373271 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 40373271 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 6) 1 31862691 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 5) 2 40373271 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 40373271 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 40373271 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 4) 3 48647915 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 3 48647915 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 3 48647915 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 11) 2 40867648 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 11) 1 29753103 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 10) 2 40867648 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 40867648 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 40867648 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 10) 1 30052622 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 9) 2 40867648 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 40867648 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 40867648 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 9) 1 30544075 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 8) 2 40867648 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 40867648 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 40867648 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 8) 1 31089411 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 7) 2 40867648 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 40867648 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 40867648 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 7) 1 31283817 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 6) 2 40867648 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 40867648 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 40867648 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 6) 1 32357068 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 5) 2 40867648 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 40867648 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 40867648 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 5) 1 32593004 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 4) 2 40867648 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 40867648 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 40867648 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 3) 3 48647915 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 3 48647915 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 3 48647915 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 11) 2 41126401 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 11) 1 30011856 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 10) 2 41126401 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 41126401 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 41126401 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 10) 1 30311375 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 9) 2 41126401 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 41126401 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 41126401 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 9) 1 30802828 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 8) 2 41126401 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 41126401 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 41126401 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 8) 1 31348164 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 7) 2 41126401 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 41126401 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 41126401 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 7) 1 31542570 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 6) 2 41126401 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 41126401 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 41126401 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 6) 1 32615821 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 5) 2 41126401 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 41126401 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 41126401 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 5) 1 32851757 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 4) 2 41126401 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 41126401 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 41126401 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 4) 1 33346134 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 3) 2 41126401 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 41126401 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 41126401 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 2) 3 48647915 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 3 48647915 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 3 48647915 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 11) 2 42850902 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 11) 1 31736357 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 10) 2 42850902 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 42850902 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 42850902 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 10) 1 32035876 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 9) 2 42850902 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 42850902 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 42850902 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 9) 1 32527329 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 8) 2 42850902 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 42850902 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 42850902 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 8) 1 33072665 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 7) 2 42850902 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 42850902 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 42850902 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 7) 1 33267071 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 6) 2 42850902 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 42850902 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 42850902 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 6) 1 34340322 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 5) 2 42850902 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 42850902 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 42850902 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 5) 1 34576258 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 4) 2 42850902 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 42850902 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 42850902 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 4) 1 35070635 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 3) 2 42850902 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 42850902 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 42850902 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 3) 1 35329388 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 2) 2 42850902 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 2 42850902 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 2 42850902 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 1) 3 48647915 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 2) 3 48647915 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 2) 3 48647915 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 11) 2 44896127 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 11) 1 33781582 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 10) 2 44896127 3751788 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 44896127 3751788 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 44896127 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 10) 1 34081101 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 9) 2 44896127 3751788 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 44896127 3751788 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 44896127 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 9) 1 34572554 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 8) 2 44896127 3751788 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 44896127 3751788 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 44896127 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 8) 1 35117890 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 7) 2 44896127 3751788 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 44896127 3751788 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 44896127 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 7) 1 35312296 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 6) 2 44896127 3751788 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 44896127 3751788 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 44896127 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 6) 1 36385547 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 5) 2 44896127 3751788 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 44896127 3751788 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 44896127 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 5) 1 36621483 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 4) 2 44896127 3751788 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 44896127 3751788 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 44896127 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 4) 1 37115860 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 3) 2 44896127 3751788 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 44896127 3751788 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 44896127 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 3) 1 37374613 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 2) 2 44896127 3751788 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 2 44896127 3751788 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 2 44896127 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 2) 1 39099114 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 1) 2 44896127 3751788 = false := by
  change scan (hit5) (5797013 :: downCost.drop 2) 2 44896127 3751788 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 2) 2 44896127 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 48647915 0 = false := by
  change scan (hit5) (3751788 :: downCost.drop 1) 3 48647915 0 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 1) 3 48647915 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143574455 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143574455 77308869 3 5 17070315 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([3751788,5797013,7521514] : List ℕ).toFinset downCost.toFinset 3 7521514 17070315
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := SparseExchangePoints.answer
