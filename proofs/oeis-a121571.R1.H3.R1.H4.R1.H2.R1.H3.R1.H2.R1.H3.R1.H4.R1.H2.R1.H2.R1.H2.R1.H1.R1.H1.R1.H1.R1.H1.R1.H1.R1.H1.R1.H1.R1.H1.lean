import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

import Mathlib.Tactic.Eval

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


private def downCost : List ℕ := [7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+80762030 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 38429604 then (if q < 31621334 then (if q < 28089608 then (if q < 26253682 then (if q < 25667939 then (if q < 25121478 then (if q < 24917503 then (if q < 24881094 then (if q < 24722863 then (q == 24642228) else (q == 24722863)) else (if q < 24897843 then (q == 24881094) else (q == 24897843))) else (if q < 25075167 then (if q < 25032780 then (q == 24917503) else (q == 25032780)) else (if q < 25118868 then (q == 25075167) else (q == 25118868)))) else (if q < 25443370 then (if q < 25337408 then (if q < 25284744 then (q == 25121478) else (q == 25284744)) else (if q < 25337410 then (q == 25337408) else (q == 25337410))) else (if q < 25615273 then (if q < 25503630 then (q == 25443370) else (q == 25503630)) else (if q < 25665464 then (q == 25615273) else (q == 25665464))))) else (if q < 25991439 then (if q < 25898019 then (if q < 25863920 then (if q < 25782282 then (q == 25667939) else (q == 25782282)) else (if q < 25893927 then (q == 25863920) else (q == 25893927))) else (if q < 25920636 then (if q < 25910676 then (q == 25898019) else (q == 25910676)) else (if q < 25924180 then (q == 25920636) else (q == 25924180)))) else (if q < 26087555 then (if q < 26047046 then (if q < 26032279 then (q == 25991439) else (q == 26032279)) else (if q < 26084945 then (q == 26047046) else (q == 26084945))) else (if q < 26193422 then (if q < 26099479 then (q == 26087555) else (q == 26099479)) else (if q < 26251165 then (q == 26193422) else (q == 26251165)))))) else (if q < 27263553 then (if q < 26671715 then (if q < 26480697 then (if q < 26400062 then (if q < 26365420 then (q == 26253682) else (q == 26365420)) else (if q < 26455758 then (q == 26400062) else (q == 26455758))) else (if q < 26520029 then (if q < 26516018 then (q == 26480697) else (q == 26516018)) else (if q < 26566785 then (q == 26520029) else (q == 26566785)))) else (if q < 26933024 then (if q < 26780192 then (if q < 26763443 then (q == 26671715) else (q == 26763443)) else (if q < 26849531 then (q == 26780192) else (q == 26849531))) else (if q < 27003827 then (if q < 27001217 then (q == 26933024) else (q == 27001217)) else (if q < 27111867 then (q == 27003827) else (q == 27111867))))) else (if q < 27672602 then (if q < 27421217 then (if q < 27342073 then (if q < 27304399 then (q == 27263553) else (q == 27304399)) else (if q < 27368553 then (q == 27342073) else (q == 27368553))) else (if q < 27532862 then (if q < 27436301 then (q == 27421217) else (q == 27436301)) else (if q < 27655853 then (q == 27532862) else (q == 27655853)))) else (if q < 27951256 then (if q < 27749273 then (if q < 27699082 then (q == 27672602) else (q == 27699082)) else (if q < 27804880 then (q == 27749273) else (q == 27804880))) else (if q < 27998182 then (if q < 27981828 then (q == 27951256) else (q == 27981828)) else (if q < 28011516 then (q == 27998182) else (q == 28011516))))))) else (if q < 29880531 then (if q < 28761661 then (if q < 28449134 then (if q < 28328711 then (if q < 28119632 then (if q < 28116088 then (q == 28089608) else (q == 28116088)) else (if q < 28149868 then (q == 28119632) else (q == 28149868))) else (if q < 28402378 then (if q < 28380941 then (q == 28328711) else (q == 28380941)) else (if q < 28422749 then (q == 28402378) else (q == 28422749)))) else (if q < 28624114 then (if q < 28538026 then (if q < 28483009 then (q == 28449134) else (q == 28483009)) else (if q < 28607365 then (q == 28538026) else (q == 28607365))) else (if q < 28745717 then (if q < 28711470 then (q == 28624114) else (q == 28711470)) else (if q < 28759051 then (q == 28745717) else (q == 28759051))))) else (if q < 29388208 then (if q < 29128476 then (if q < 28994216 then (if q < 28900015 then (q == 28761661) else (q == 28900015)) else (if q < 29078858 then (q == 28994216) else (q == 29078858))) else (if q < 29230544 then (if q < 29194135 then (q == 29128476) else (q == 29194135)) else (if q < 29294788 then (q == 29230544) else (q == 29294788)))) else (if q < 29597785 then (if q < 29537525 then (if q < 29425882 then (q == 29388208) else (q == 29425882)) else (if q < 29590191 then (q == 29537525) else (q == 29590191))) else (if q < 29739662 then (if q < 29650451 then (q == 29597785) else (q == 29650451)) else (if q < 29756411 then (q == 29739662) else (q == 29756411)))))) else (if q < 30489714 then (if q < 30233677 then (if q < 30176961 then (if q < 30160212 then (if q < 30081991 then (q == 29880531) else (q == 30081991)) else (if q < 30173417 then (q == 30160212) else (q == 30173417))) else (if q < 30206968 then (if q < 30193634 then (q == 30176961) else (q == 30193634)) else (if q < 30211060 then (q == 30206968) else (q == 30211060)))) else (if q < 30397986 then (if q < 30345320 then (if q < 30246300 then (q == 30233677) else (q == 30246300)) else (if q < 30347932 then (q == 30345320) else (q == 30347932))) else (if q < 30412520 then (if q < 30400596 then (q == 30397986) else (q == 30400596)) else (if q < 30438270 then (q == 30412520) else (q == 30438270))))) else (if q < 30961207 then (if q < 30752050 then (if q < 30628066 then (if q < 30506463 then (q == 30489714) else (q == 30506463)) else (if q < 30678461 then (q == 30628066) else (q == 30678461))) else (if q < 30829526 then (if q < 30768799 then (q == 30752050) else (q == 30768799)) else (if q < 30833070 then (q == 30829526) else (q == 30833070)))) else (if q < 31162572 then (if q < 31094379 then (if q < 31076484 then (q == 30961207) else (q == 31076484)) else (if q < 31095467 then (q == 31094379) else (q == 31095467))) else (if q < 31246065 then (if q < 31185805 then (q == 31162572) else (q == 31185805)) else (if q < 31378597 then (q == 31246065) else (if q < 31424908 then (q == 31378597) else (q == 31424908))))))))) else (if q < 34802755 then (if q < 33277300 then (if q < 32390985 then (if q < 32075983 then (if q < 31841914 then (if q < 31655114 then (if q < 31638365 then (q == 31621334) else (q == 31638365)) else (if q < 31681594 then (q == 31655114) else (q == 31681594))) else (if q < 31964340 then (if q < 31845903 then (q == 31841914) else (q == 31845903)) else (if q < 31968894 then (q == 31964340) else (q == 31968894)))) else (if q < 32277443 then (if q < 32250963 then (if q < 32128649 then (q == 32075983) else (q == 32128649)) else (if q < 32264297 then (q == 32250963) else (q == 32264297))) else (if q < 32311223 then (if q < 32294869 then (q == 32277443) else (q == 32294869)) else (if q < 32385900 then (q == 32311223) else (q == 32385900))))) else (if q < 32719041 then (if q < 32633722 then (if q < 32405261 then (if q < 32402649 then (q == 32390985) else (q == 32402649)) else (if q < 32429129 then (q == 32405261) else (q == 32429129))) else (if q < 32711875 then (if q < 32693982 then (q == 32633722) else (q == 32693982)) else (if q < 32715419 then (q == 32711875) else (q == 32715419)))) else (if q < 33058758 then (if q < 32920406 then (if q < 32735790 then (q == 32719041) else (q == 32735790)) else (if q < 32976728 then (q == 32920406) else (q == 32976728))) else (if q < 33152796 then (if q < 33061370 then (q == 33058758) else (q == 33061370)) else (if q < 33213056 then (q == 33152796) else (q == 33213056)))))) else (if q < 34133312 then (if q < 33738923 then (if q < 33441517 then (if q < 33307257 then (if q < 33289831 then (q == 33277300) else (q == 33289831)) else (if q < 33391899 then (q == 33307257) else (q == 33391899))) else (if q < 33722174 then (if q < 33607829 then (q == 33441517) else (q == 33607829)) else (if q < 33724263 then (q == 33722174) else (q == 33724263)))) else (if q < 33886483 then (if q < 33833817 then (if q < 33808905 then (q == 33738923) else (q == 33808905)) else (if q < 33850566 then (q == 33833817) else (q == 33850566))) else (if q < 34024835 then (if q < 33903232 then (q == 33886483) else (q == 33903232)) else (if q < 34052703 then (q == 34024835) else (q == 34052703))))) else (if q < 34486458 then (if q < 34357976 then (if q < 34193572 then (if q < 34159792 then (q == 34133312) else (q == 34159792)) else (if q < 34334772 then (q == 34193572) else (q == 34334772))) else (if q < 34469709 then (if q < 34395032 then (q == 34357976) else (q == 34395032)) else (if q < 34473253 then (q == 34469709) else (q == 34473253)))) else (if q < 34660973 then (if q < 34559341 then (if q < 34506675 then (q == 34486458) else (q == 34506675)) else (if q < 34600713 then (q == 34559341) else (q == 34600713))) else (if q < 34751311 then (if q < 34734562 then (q == 34660973) else (q == 34734562)) else (if q < 34789421 then (q == 34751311) else (q == 34789421))))))) else (if q < 36651362 then (if q < 35691254 then (if q < 35274248 then (if q < 35142567 then (if q < 34943719 then (if q < 34941107 then (q == 34802755) else (q == 34941107)) else (if q < 35065091 then (q == 34943719) else (q == 35065091))) else (if q < 35203445 then (if q < 35172180 then (q == 35142567) else (q == 35172180)) else (if q < 35256822 then (q == 35203445) else (q == 35256822)))) else (if q < 35408508 then (if q < 35361109 then (if q < 35347160 then (q == 35274248) else (q == 35347160)) else (if q < 35407420 then (q == 35361109) else (q == 35407420))) else (if q < 35482097 then (if q < 35472752 then (q == 35408508) else (q == 35472752)) else (if q < 35498846 then (q == 35482097) else (q == 35498846))))) else (if q < 36217121 then (if q < 35934375 then (if q < 35891146 then (if q < 35691638 then (q == 35691254) else (q == 35691638)) else (if q < 35917626 then (q == 35891146) else (q == 35917626))) else (if q < 36108644 then (if q < 35951406 then (q == 35934375) else (q == 35951406)) else (if q < 36154955 then (q == 36108644) else (q == 36154955)))) else (if q < 36441690 then (if q < 36373497 then (if q < 36277381 then (q == 36217121) else (q == 36277381)) else (if q < 36389024 then (q == 36373497) else (q == 36389024))) else (if q < 36564004 then (if q < 36547255 then (q == 36441690) else (q == 36547255)) else (if q < 36590484 then (q == 36564004) else (q == 36590484)))))) else (if q < 37398897 then (if q < 37024916 then (if q < 36718302 then (if q < 36701553 then (if q < 36698941 then (q == 36651362) else (q == 36698941)) else (if q < 36704026 then (q == 36701553) else (q == 36704026))) else (if q < 36930014 then (if q < 36873230 then (q == 36718302) else (q == 36873230)) else (if q < 36946763 then (q == 36930014) else (q == 36946763)))) else (if q < 37229509 then (if q < 37121032 then (if q < 37032082 then (q == 37024916) else (q == 37032082)) else (if q < 37139171 then (q == 37121032) else (q == 37139171))) else (if q < 37314151 then (if q < 37289769 then (q == 37229509) else (q == 37289769)) else (if q < 37374411 then (q == 37314151) else (q == 37374411))))) else (if q < 37974955 then (if q < 37556561 then (if q < 37465837 then (if q < 37449088 then (q == 37398897) else (q == 37449088)) else (if q < 37530081 then (q == 37465837) else (q == 37530081))) else (if q < 37602872 then (if q < 37590341 then (q == 37556561) else (q == 37590341)) else (if q < 37885618 then (q == 37602872) else (q == 37885618)))) else (if q < 38146858 then (if q < 38037304 then (if q < 38035215 then (q == 37974955) else (q == 38035215)) else (if q < 38121946 then (q == 38037304) else (q == 38121946))) else (if q < 38199524 then (if q < 38186190 then (q == 38146858) else (q == 38186190)) else (if q < 38337876 then (q == 38199524) else (if q < 38340488 then (q == 38337876) else (q == 38340488)))))))))) else (if q < 47562419 then (if q < 42152348 then (if q < 40204187 then (if q < 39256760 then (if q < 38782750 then (if q < 38631064 then (if q < 38472833 then (if q < 38446353 then (q == 38429604) else (q == 38446353)) else (if q < 38568949 then (q == 38472833) else (q == 38568949))) else (if q < 38671017 then (if q < 38647813 then (q == 38631064) else (q == 38647813)) else (if q < 38708691 then (q == 38671017) else (q == 38708691)))) else (if q < 39047603 then (if q < 38913754 then (if q < 38897005 then (q == 38782750) else (q == 38897005)) else (if q < 38987343 then (q == 38913754) else (q == 38987343))) else (if q < 39102462 then (if q < 39088023 then (q == 39047603) else (q == 39088023)) else (if q < 39196500 then (q == 39102462) else (q == 39196500))))) else (if q < 39660201 then (if q < 39516486 then (if q < 39456226 then (if q < 39364800 then (q == 39256760) else (q == 39364800)) else (if q < 39485221 then (q == 39456226) else (q == 39485221))) else (if q < 39613890 then (if q < 39569863 then (q == 39516486) else (q == 39569863)) else (if q < 39643452 then (q == 39613890) else (q == 39643452)))) else (if q < 39852609 then (if q < 39785793 then (if q < 39674150 then (q == 39660201) else (q == 39674150)) else (if q < 39795138 then (q == 39785793) else (q == 39795138))) else (if q < 40068539 then (if q < 40004295 then (q == 39852609) else (q == 40004295)) else (if q < 40112335 then (q == 40068539) else (q == 40112335)))))) else (if q < 41247149 then (if q < 40686538 then (if q < 40513413 then (if q < 40269999 then (if q < 40230667 then (q == 40204187) else (q == 40230667)) else (if q < 40421685 then (q == 40269999) else (q == 40421685))) else (if q < 40535940 then (if q < 40530162 then (q == 40513413) else (q == 40530162)) else (if q < 40626278 then (q == 40535940) else (q == 40626278)))) else (if q < 40964403 then (if q < 40904143 then (if q < 40860296 then (q == 40686538) else (q == 40860296)) else (if q < 40954334 then (q == 40904143) else (q == 40954334))) else (if q < 41186271 then (if q < 41014594 then (q == 40964403) else (q == 41014594)) else (if q < 41243055 then (q == 41186271) else (q == 41243055))))) else (if q < 41610443 then (if q < 41452212 then (if q < 41381409 then (if q < 41282387 then (q == 41247149) else (q == 41282387)) else (if q < 41434073 then (q == 41381409) else (q == 41434073))) else (if q < 41542550 then (if q < 41525801 then (q == 41452212) else (q == 41525801)) else (if q < 41560252 then (q == 41542550) else (q == 41560252)))) else (if q < 41826373 then (if q < 41711938 then (if q < 41627192 then (q == 41610443) else (q == 41627192)) else (if q < 41762129 then (q == 41711938) else (q == 41762129))) else (if q < 41869602 then (if q < 41843122 then (q == 41826373) else (q == 41843122)) else (if q < 41994684 then (q == 41869602) else (q == 41994684))))))) else (if q < 44643918 then (if q < 43438738 then (if q < 42944105 then (if q < 42593269 then (if q < 42287996 then (if q < 42198659 then (q == 42152348) else (q == 42198659)) else (if q < 42499231 then (q == 42287996) else (q == 42499231))) else (if q < 42742645 then (if q < 42653529 then (q == 42593269) else (q == 42653529)) else (if q < 42881990 then (q == 42742645) else (q == 42881990)))) else (if q < 43210046 then (if q < 43021732 then (if q < 43004983 then (q == 42944105) else (q == 43004983)) else (if q < 43164736 then (q == 43021732) else (q == 43164736))) else (if q < 43300384 then (if q < 43249378 then (q == 43210046) else (q == 43249378)) else (if q < 43401064 then (q == 43300384) else (q == 43401064))))) else (if q < 43910182 then (if q < 43617581 then (if q < 43492792 then (if q < 43442601 then (q == 43438738) else (q == 43442601)) else (if q < 43509541 then (q == 43492792) else (q == 43509541))) else (if q < 43752518 then (if q < 43677841 then (q == 43617581) else (q == 43677841)) else (if q < 43769267 then (q == 43752518) else (q == 43769267)))) else (if q < 44165650 then (if q < 43956493 then (if q < 43926931 then (q == 43910182) else (q == 43926931)) else (if q < 44094847 then (q == 43956493) else (q == 44094847))) else (if q < 44425376 then (if q < 44381580 then (q == 44165650) else (q == 44381580)) else (if q < 44583040 then (q == 44425376) else (q == 44583040)))))) else (if q < 45694450 then (if q < 45217184 then (if q < 44922570 then (if q < 44848981 then (if q < 44826454 then (q == 44643918) else (q == 44826454)) else (if q < 44886655 then (q == 44848981) else (q == 44886655))) else (if q < 45131727 then (if q < 44939319 then (q == 44922570) else (q == 44939319)) else (if q < 45200435 then (q == 45131727) else (q == 45200435)))) else (if q < 45542764 then (if q < 45391453 then (if q < 45267375 then (q == 45217184) else (q == 45267375)) else (if q < 45499930 then (q == 45391453) else (q == 45499930))) else (if q < 45595428 then (if q < 45560190 then (q == 45542764) else (q == 45560190)) else (if q < 45634190 then (q == 45595428) else (q == 45634190))))) else (if q < 46307725 then (if q < 45977196 then (if q < 45873293 then (if q < 45838842 then (q == 45694450) else (q == 45838842)) else (if q < 45923484 then (q == 45873293) else (q == 45923484))) else (if q < 46156039 then (if q < 46139414 then (q == 45977196) else (q == 46139414)) else (if q < 46290299 then (q == 46156039) else (q == 46290299)))) else (if q < 46906310 then (if q < 46839370 then (if q < 46465389 then (q == 46307725) else (q == 46465389)) else (if q < 46889561 then (q == 46839370) else (q == 46889561))) else (if q < 47318024 then (if q < 47257764 then (q == 46906310) else (q == 47257764)) else (if q < 47425113 then (q == 47318024) else (if q < 47477777 then (q == 47425113) else (q == 47477777))))))))) else (if q < 54091837 then (if q < 50290237 then (if q < 49199696 then (if q < 48065559 then (if q < 47755642 then (if q < 47735030 then (if q < 47600093 then (q == 47562419) else (q == 47600093)) else (if q < 47751779 then (q == 47735030) else (q == 47751779))) else (if q < 47913873 then (if q < 47805833 then (q == 47755642) else (q == 47805833)) else (if q < 47930622 then (q == 47913873) else (q == 47930622)))) else (if q < 48407888 then (if q < 48223223 then (if q < 48172648 then (q == 48065559) else (q == 48172648)) else (if q < 48347628 then (q == 48223223) else (q == 48347628))) else (if q < 48956959 then (if q < 48896699 then (q == 48407888) else (q == 48896699)) else (if q < 49182947 then (q == 48956959) else (q == 49182947))))) else (if q < 49795545 then (if q < 49482442 then (if q < 49373965 then (if q < 49235611 then (q == 49199696) else (q == 49235611)) else (if q < 49444768 then (q == 49373965) else (q == 49444768))) else (if q < 49552808 then (if q < 49513476 then (q == 49482442) else (q == 49513476)) else (if q < 49704494 then (q == 49552808) else (q == 49704494)))) else (if q < 49930482 then (if q < 49812971 then (if q < 49796222 then (q == 49795545) else (q == 49796222)) else (if q < 49855805 then (q == 49812971) else (q == 49855805))) else (if q < 50138551 then (if q < 49947231 then (q == 49930482) else (q == 49947231)) else (if q < 50229977 then (q == 50138551) else (q == 50229977)))))) else (if q < 52048071 then (if q < 51435157 then (if q < 50886086 then (if q < 50603340 then (if q < 50469080 then (q == 50290237) else (q == 50469080)) else (if q < 50821882 then (q == 50603340) else (q == 50821882))) else (if q < 51202602 then (if q < 51152411 then (q == 50886086) else (q == 51152411)) else (if q < 51240276 then (q == 51202602) else (q == 51240276)))) else (if q < 51738154 then (if q < 51570805 then (if q < 51569417 then (q == 51435157) else (q == 51569417)) else (if q < 51677894 then (q == 51570805) else (q == 51677894))) else (if q < 51913134 then (if q < 51896385 then (q == 51738154) else (q == 51896385)) else (if q < 51987811 then (q == 51913134) else (q == 51987811))))) else (if q < 53209740 then (if q < 52643920 then (if q < 52334003 then (if q < 52226914 then (q == 52048071) else (q == 52226914)) else (if q < 52485689 then (q == 52334003) else (q == 52485689))) else (if q < 52879211 then (if q < 52660669 then (q == 52643920) else (q == 52660669)) else (if q < 53192991 then (q == 52879211) else (q == 53192991)))) else (if q < 53626746 then (if q < 53495988 then (if q < 53435728 then (q == 53209740) else (q == 53435728)) else (if q < 53535320 then (q == 53495988) else (q == 53535320))) else (if q < 53778734 then (if q < 53687006 then (q == 53626746) else (q == 53687006)) else (if q < 53795483 then (q == 53778734) else (if q < 53865849 then (q == 53795483) else (q == 53865849)))))))) else (if q < 57923038 then (if q < 55882458 then (if q < 54543018 then (if q < 54282855 then (if q < 54109263 then (if q < 54108586 then (q == 54091837) else (q == 54108586)) else (if q < 54243523 then (q == 54109263) else (q == 54243523))) else (if q < 54451592 then (if q < 54391332 then (q == 54282855) else (q == 54391332)) else (if q < 54526269 then (q == 54451592) else (q == 54526269)))) else (if q < 55417669 then (if q < 55134923 then (if q < 55074663 then (q == 54543018) else (q == 55074663)) else (if q < 55199127 then (q == 55134923) else (q == 55199127))) else (if q < 55730772 then (if q < 55553317 then (q == 55417669) else (q == 55553317)) else (if q < 55748198 then (q == 55730772) else (q == 55748198))))) else (if q < 56956961 then (if q < 56165204 then (if q < 55990935 then (if q < 55974186 then (q == 55882458) else (q == 55974186)) else (if q < 56149166 then (q == 55990935) else (q == 56149166))) else (if q < 56300852 then (if q < 56209426 then (q == 56165204) else (q == 56209426)) else (if q < 56647044 then (q == 56300852) else (q == 56647044)))) else (if q < 57613121 then (if q < 57192252 then (if q < 57175503 then (q == 56956961) else (q == 57175503)) else (if q < 57506032 then (q == 57192252) else (q == 57506032))) else (if q < 57788101 then (if q < 57748769 then (q == 57613121) else (q == 57748769)) else (if q < 57848361 then (q == 57788101) else (q == 57848361)))))) else (if q < 60462207 then (if q < 58839310 then (if q < 58404878 then (if q < 58031515 then (if q < 57939787 then (q == 57923038) else (q == 57939787)) else (if q < 58091775 then (q == 58031515) else (q == 58091775))) else (if q < 58687624 then (if q < 58595896 then (q == 58404878) else (q == 58595896)) else (if q < 58704373 then (q == 58687624) else (q == 58704373)))) else (if q < 59730710 then (if q < 59387704 then (if q < 59370955 then (q == 58839310) else (q == 59370955)) else (if q < 59670450 then (q == 59387704) else (q == 59670450))) else (if q < 60287227 then (if q < 60043813 then (q == 59730710) else (q == 60043813)) else (if q < 60326559 then (q == 60287227) else (q == 60326559))))) else (if q < 62344556 then (if q < 61926162 then (if q < 61428284 then (if q < 60478245 then (q == 60462207) else (q == 60478245)) else (if q < 61488544 then (q == 61428284) else (q == 61488544))) else (if q < 62101142 then (if q < 62084393 then (q == 61926162) else (q == 62084393)) else (if q < 62236079 then (q == 62101142) else (q == 62236079)))) else (if q < 63983491 then (if q < 63683996 then (if q < 63000665 then (q == 62344556) else (q == 63000665)) else (if q < 63966742 then (q == 63683996) else (q == 63966742))) else (if q < 65741325 then (if q < 64639600 then (q == 63983491) else (q == 64639600)) else (if q < 66397434 then (q == 65741325) else (if q < 68279783 then (q == 66397434) else (q == 68279783)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 140121294 24565491 hit3) (upCost.drop 0) 3 56196539 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan hit3 (downCost.drop 27) 3 68279783 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan hit3 (downCost.drop 27) 2 54307902 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan hit3 (downCost.drop 26) 3 68279783 0 = false := by
  change scan hit3 (13971881 :: downCost.drop 27) 3 68279783 0 = false
  exact scan_reassemble hit3 13971881 (downCost.drop 27) 3 68279783 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan hit3 (downCost.drop 26) 2 54329821 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan hit3 (downCost.drop 25) 3 68279783 0 = false := by
  change scan hit3 (13949962 :: downCost.drop 26) 3 68279783 0 = false
  exact scan_reassemble hit3 13949962 (downCost.drop 26) 3 68279783 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan hit3 (downCost.drop 25) 2 54342265 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan hit3 (downCost.drop 24) 3 68279783 0 = false := by
  change scan hit3 (13937518 :: downCost.drop 25) 3 68279783 0 = false
  exact scan_reassemble hit3 13937518 (downCost.drop 25) 3 68279783 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan hit3 (downCost.drop 24) 2 54386231 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan hit3 (downCost.drop 23) 3 68279783 0 = false := by
  change scan hit3 (13893552 :: downCost.drop 24) 3 68279783 0 = false
  exact scan_reassemble hit3 13893552 (downCost.drop 24) 3 68279783 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan hit3 (downCost.drop 23) 2 54421682 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan hit3 (downCost.drop 22) 3 68279783 0 = false := by
  change scan hit3 (13858101 :: downCost.drop 23) 3 68279783 0 = false
  exact scan_reassemble hit3 13858101 (downCost.drop 23) 3 68279783 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan hit3 (downCost.drop 22) 2 54485365 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan hit3 (downCost.drop 21) 3 68279783 0 = false := by
  change scan hit3 (13794418 :: downCost.drop 22) 3 68279783 0 = false
  exact scan_reassemble hit3 13794418 (downCost.drop 22) 3 68279783 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan hit3 (downCost.drop 21) 2 54592811 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan hit3 (downCost.drop 20) 3 68279783 0 = false := by
  change scan hit3 (13686972 :: downCost.drop 21) 3 68279783 0 = false
  exact scan_reassemble hit3 13686972 (downCost.drop 21) 3 68279783 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan hit3 (downCost.drop 20) 2 54657524 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan hit3 (downCost.drop 19) 3 68279783 0 = false := by
  change scan hit3 (13622259 :: downCost.drop 20) 3 68279783 0 = false
  exact scan_reassemble hit3 13622259 (downCost.drop 20) 3 68279783 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan hit3 (downCost.drop 19) 2 54692901 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan hit3 (downCost.drop 18) 3 68279783 0 = false := by
  change scan hit3 (13586882 :: downCost.drop 19) 3 68279783 0 = false
  exact scan_reassemble hit3 13586882 (downCost.drop 19) 3 68279783 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan hit3 (downCost.drop 18) 2 54770104 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan hit3 (downCost.drop 17) 3 68279783 0 = false := by
  change scan hit3 (13509679 :: downCost.drop 18) 3 68279783 0 = false
  exact scan_reassemble hit3 13509679 (downCost.drop 18) 3 68279783 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan hit3 (downCost.drop 17) 2 54812098 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan hit3 (downCost.drop 16) 3 68279783 0 = false := by
  change scan hit3 (13467685 :: downCost.drop 17) 3 68279783 0 = false
  exact scan_reassemble hit3 13467685 (downCost.drop 17) 3 68279783 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan hit3 (downCost.drop 16) 2 54903303 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan hit3 (downCost.drop 15) 3 68279783 0 = false := by
  change scan hit3 (13376480 :: downCost.drop 16) 3 68279783 0 = false
  exact scan_reassemble hit3 13376480 (downCost.drop 16) 3 68279783 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan hit3 (downCost.drop 15) 2 55307875 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan hit3 (downCost.drop 14) 3 68279783 0 = false := by
  change scan hit3 (12971908 :: downCost.drop 15) 3 68279783 0 = false
  exact scan_reassemble hit3 12971908 (downCost.drop 15) 3 68279783 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan hit3 (downCost.drop 14) 2 55451022 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan hit3 (downCost.drop 13) 3 68279783 0 = false := by
  change scan hit3 (12828761 :: downCost.drop 14) 3 68279783 0 = false
  exact scan_reassemble hit3 12828761 (downCost.drop 14) 3 68279783 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan hit3 (downCost.drop 13) 2 55691753 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan hit3 (downCost.drop 12) 3 68279783 0 = false := by
  change scan hit3 (12588030 :: downCost.drop 13) 3 68279783 0 = false
  exact scan_reassemble hit3 12588030 (downCost.drop 13) 3 68279783 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan hit3 (downCost.drop 12) 2 55779360 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk32 : scan hit3 (downCost.drop 11) 3 68279783 0 = false := by
  change scan hit3 (12500423 :: downCost.drop 12) 3 68279783 0 = false
  exact scan_reassemble hit3 12500423 (downCost.drop 12) 3 68279783 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk33 : scan hit3 (downCost.drop 11) 2 56277624 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk34 : scan hit3 (downCost.drop 10) 3 68279783 0 = false := by
  change scan hit3 (12002159 :: downCost.drop 11) 3 68279783 0 = false
  exact scan_reassemble hit3 12002159 (downCost.drop 11) 3 68279783 0
    (by decide) (by decide) down3Chunk32 down3Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk35 : scan hit3 (downCost.drop 10) 2 56390129 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk36 : scan hit3 (downCost.drop 9) 3 68279783 0 = false := by
  change scan hit3 (11889654 :: downCost.drop 10) 3 68279783 0 = false
  exact scan_reassemble hit3 11889654 (downCost.drop 10) 3 68279783 0
    (by decide) (by decide) down3Chunk34 down3Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk37 : scan hit3 (downCost.drop 9) 2 56755494 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk38 : scan hit3 (downCost.drop 8) 3 68279783 0 = false := by
  change scan hit3 (11524289 :: downCost.drop 9) 3 68279783 0 = false
  exact scan_reassemble hit3 11524289 (downCost.drop 9) 3 68279783 0
    (by decide) (by decide) down3Chunk36 down3Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk39 : scan hit3 (downCost.drop 8) 2 57165238 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk40 : scan hit3 (downCost.drop 7) 3 68279783 0 = false := by
  change scan hit3 (11114545 :: downCost.drop 8) 3 68279783 0 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 8) 3 68279783 0
    (by decide) (by decide) down3Chunk38 down3Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk41 : scan hit3 (downCost.drop 8) 2 57464757 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk42 : scan hit3 (downCost.drop 8) 1 46350212 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk43 : scan hit3 (downCost.drop 7) 2 57464757 10815026 = false := by
  change scan hit3 (11114545 :: downCost.drop 8) 2 57464757 10815026 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 8) 2 57464757 10815026
    (by decide) (by decide) down3Chunk41 down3Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk44 : scan hit3 (downCost.drop 6) 3 68279783 0 = false := by
  change scan hit3 (10815026 :: downCost.drop 7) 3 68279783 0 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 7) 3 68279783 0
    (by decide) (by decide) down3Chunk40 down3Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk45 : scan hit3 (downCost.drop 8) 2 57956210 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk46 : scan hit3 (downCost.drop 8) 1 46841665 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk47 : scan hit3 (downCost.drop 7) 2 57956210 10323573 = false := by
  change scan hit3 (11114545 :: downCost.drop 8) 2 57956210 10323573 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 8) 2 57956210 10323573
    (by decide) (by decide) down3Chunk45 down3Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk48 : scan hit3 (downCost.drop 7) 1 47141184 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk49 : scan hit3 (downCost.drop 6) 2 57956210 10323573 = false := by
  change scan hit3 (10815026 :: downCost.drop 7) 2 57956210 10323573 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 7) 2 57956210 10323573
    (by decide) (by decide) down3Chunk47 down3Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk50 : scan hit3 (downCost.drop 5) 3 68279783 0 = false := by
  change scan hit3 (10323573 :: downCost.drop 6) 3 68279783 0 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 6) 3 68279783 0
    (by decide) (by decide) down3Chunk44 down3Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk51 : scan hit3 (downCost.drop 8) 2 58501546 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk52 : scan hit3 (downCost.drop 8) 1 47387001 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk53 : scan hit3 (downCost.drop 7) 2 58501546 9778237 = false := by
  change scan hit3 (11114545 :: downCost.drop 8) 2 58501546 9778237 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 8) 2 58501546 9778237
    (by decide) (by decide) down3Chunk51 down3Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk54 : scan hit3 (downCost.drop 7) 1 47686520 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk55 : scan hit3 (downCost.drop 6) 2 58501546 9778237 = false := by
  change scan hit3 (10815026 :: downCost.drop 7) 2 58501546 9778237 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 7) 2 58501546 9778237
    (by decide) (by decide) down3Chunk53 down3Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk56 : scan hit3 (downCost.drop 6) 1 48177973 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk57 : scan hit3 (downCost.drop 5) 2 58501546 9778237 = false := by
  change scan hit3 (10323573 :: downCost.drop 6) 2 58501546 9778237 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 6) 2 58501546 9778237
    (by decide) (by decide) down3Chunk55 down3Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk58 : scan hit3 (downCost.drop 4) 3 68279783 0 = false := by
  change scan hit3 (9778237 :: downCost.drop 5) 3 68279783 0 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 5) 3 68279783 0
    (by decide) (by decide) down3Chunk50 down3Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk59 : scan hit3 (downCost.drop 8) 2 58695952 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk60 : scan hit3 (downCost.drop 8) 1 47581407 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk61 : scan hit3 (downCost.drop 7) 2 58695952 9583831 = false := by
  change scan hit3 (11114545 :: downCost.drop 8) 2 58695952 9583831 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 8) 2 58695952 9583831
    (by decide) (by decide) down3Chunk59 down3Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk62 : scan hit3 (downCost.drop 7) 1 47880926 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk63 : scan hit3 (downCost.drop 6) 2 58695952 9583831 = false := by
  change scan hit3 (10815026 :: downCost.drop 7) 2 58695952 9583831 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 7) 2 58695952 9583831
    (by decide) (by decide) down3Chunk61 down3Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk64 : scan hit3 (downCost.drop 6) 1 48372379 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk65 : scan hit3 (downCost.drop 5) 2 58695952 9583831 = false := by
  change scan hit3 (10323573 :: downCost.drop 6) 2 58695952 9583831 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 6) 2 58695952 9583831
    (by decide) (by decide) down3Chunk63 down3Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk66 : scan hit3 (downCost.drop 5) 1 48917715 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk67 : scan hit3 (downCost.drop 4) 2 58695952 9583831 = false := by
  change scan hit3 (9778237 :: downCost.drop 5) 2 58695952 9583831 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 5) 2 58695952 9583831
    (by decide) (by decide) down3Chunk65 down3Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk68 : scan hit3 (downCost.drop 3) 3 68279783 0 = false := by
  change scan hit3 (9583831 :: downCost.drop 4) 3 68279783 0 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 4) 3 68279783 0
    (by decide) (by decide) down3Chunk58 down3Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk69 : scan hit3 (downCost.drop 8) 2 59769203 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk70 : scan hit3 (downCost.drop 8) 1 48654658 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk71 : scan hit3 (downCost.drop 7) 2 59769203 8510580 = false := by
  change scan hit3 (11114545 :: downCost.drop 8) 2 59769203 8510580 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 8) 2 59769203 8510580
    (by decide) (by decide) down3Chunk69 down3Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk72 : scan hit3 (downCost.drop 7) 1 48954177 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk73 : scan hit3 (downCost.drop 6) 2 59769203 8510580 = false := by
  change scan hit3 (10815026 :: downCost.drop 7) 2 59769203 8510580 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 7) 2 59769203 8510580
    (by decide) (by decide) down3Chunk71 down3Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk74 : scan hit3 (downCost.drop 6) 1 49445630 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk75 : scan hit3 (downCost.drop 5) 2 59769203 8510580 = false := by
  change scan hit3 (10323573 :: downCost.drop 6) 2 59769203 8510580 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 6) 2 59769203 8510580
    (by decide) (by decide) down3Chunk73 down3Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk76 : scan hit3 (downCost.drop 5) 1 49990966 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk77 : scan hit3 (downCost.drop 4) 2 59769203 8510580 = false := by
  change scan hit3 (9778237 :: downCost.drop 5) 2 59769203 8510580 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 5) 2 59769203 8510580
    (by decide) (by decide) down3Chunk75 down3Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk78 : scan hit3 (downCost.drop 4) 1 50185372 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk79 : scan hit3 (downCost.drop 3) 2 59769203 8510580 = false := by
  change scan hit3 (9583831 :: downCost.drop 4) 2 59769203 8510580 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 4) 2 59769203 8510580
    (by decide) (by decide) down3Chunk77 down3Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk80 : scan hit3 (downCost.drop 2) 3 68279783 0 = false := by
  change scan hit3 (8510580 :: downCost.drop 3) 3 68279783 0 = false
  exact scan_reassemble hit3 8510580 (downCost.drop 3) 3 68279783 0
    (by decide) (by decide) down3Chunk68 down3Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk81 : scan hit3 (downCost.drop 8) 2 60005139 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk82 : scan hit3 (downCost.drop 8) 1 48890594 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk83 : scan hit3 (downCost.drop 7) 2 60005139 8274644 = false := by
  change scan hit3 (11114545 :: downCost.drop 8) 2 60005139 8274644 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 8) 2 60005139 8274644
    (by decide) (by decide) down3Chunk81 down3Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk84 : scan hit3 (downCost.drop 7) 1 49190113 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk85 : scan hit3 (downCost.drop 6) 2 60005139 8274644 = false := by
  change scan hit3 (10815026 :: downCost.drop 7) 2 60005139 8274644 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 7) 2 60005139 8274644
    (by decide) (by decide) down3Chunk83 down3Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk86 : scan hit3 (downCost.drop 6) 1 49681566 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk87 : scan hit3 (downCost.drop 5) 2 60005139 8274644 = false := by
  change scan hit3 (10323573 :: downCost.drop 6) 2 60005139 8274644 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 6) 2 60005139 8274644
    (by decide) (by decide) down3Chunk85 down3Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk88 : scan hit3 (downCost.drop 5) 1 50226902 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk89 : scan hit3 (downCost.drop 4) 2 60005139 8274644 = false := by
  change scan hit3 (9778237 :: downCost.drop 5) 2 60005139 8274644 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 5) 2 60005139 8274644
    (by decide) (by decide) down3Chunk87 down3Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk90 : scan hit3 (downCost.drop 4) 1 50421308 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk91 : scan hit3 (downCost.drop 3) 2 60005139 8274644 = false := by
  change scan hit3 (9583831 :: downCost.drop 4) 2 60005139 8274644 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 4) 2 60005139 8274644
    (by decide) (by decide) down3Chunk89 down3Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk92 : scan hit3 (downCost.drop 3) 1 51494559 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk93 : scan hit3 (downCost.drop 2) 2 60005139 8274644 = false := by
  change scan hit3 (8510580 :: downCost.drop 3) 2 60005139 8274644 = false
  exact scan_reassemble hit3 8510580 (downCost.drop 3) 2 60005139 8274644
    (by decide) (by decide) down3Chunk91 down3Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk94 : scan hit3 (downCost.drop 1) 3 68279783 0 = false := by
  change scan hit3 (8274644 :: downCost.drop 2) 3 68279783 0 = false
  exact scan_reassemble hit3 8274644 (downCost.drop 2) 3 68279783 0
    (by decide) (by decide) down3Chunk80 down3Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk95 : scan hit3 (downCost.drop 8) 2 60499516 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk96 : scan hit3 (downCost.drop 8) 1 49384971 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk97 : scan hit3 (downCost.drop 7) 2 60499516 7780267 = false := by
  change scan hit3 (11114545 :: downCost.drop 8) 2 60499516 7780267 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 8) 2 60499516 7780267
    (by decide) (by decide) down3Chunk95 down3Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk98 : scan hit3 (downCost.drop 7) 1 49684490 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk99 : scan hit3 (downCost.drop 6) 2 60499516 7780267 = false := by
  change scan hit3 (10815026 :: downCost.drop 7) 2 60499516 7780267 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 7) 2 60499516 7780267
    (by decide) (by decide) down3Chunk97 down3Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk100 : scan hit3 (downCost.drop 6) 1 50175943 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk101 : scan hit3 (downCost.drop 5) 2 60499516 7780267 = false := by
  change scan hit3 (10323573 :: downCost.drop 6) 2 60499516 7780267 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 6) 2 60499516 7780267
    (by decide) (by decide) down3Chunk99 down3Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk102 : scan hit3 (downCost.drop 5) 1 50721279 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk103 : scan hit3 (downCost.drop 4) 2 60499516 7780267 = false := by
  change scan hit3 (9778237 :: downCost.drop 5) 2 60499516 7780267 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 5) 2 60499516 7780267
    (by decide) (by decide) down3Chunk101 down3Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk104 : scan hit3 (downCost.drop 4) 1 50915685 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk105 : scan hit3 (downCost.drop 3) 2 60499516 7780267 = false := by
  change scan hit3 (9583831 :: downCost.drop 4) 2 60499516 7780267 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 4) 2 60499516 7780267
    (by decide) (by decide) down3Chunk103 down3Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk106 : scan hit3 (downCost.drop 3) 1 51988936 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk107 : scan hit3 (downCost.drop 2) 2 60499516 7780267 = false := by
  change scan hit3 (8510580 :: downCost.drop 3) 2 60499516 7780267 = false
  exact scan_reassemble hit3 8510580 (downCost.drop 3) 2 60499516 7780267
    (by decide) (by decide) down3Chunk105 down3Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk108 : scan hit3 (downCost.drop 2) 1 52224872 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk109 : scan hit3 (downCost.drop 1) 2 60499516 7780267 = false := by
  change scan hit3 (8274644 :: downCost.drop 2) 2 60499516 7780267 = false
  exact scan_reassemble hit3 8274644 (downCost.drop 2) 2 60499516 7780267
    (by decide) (by decide) down3Chunk107 down3Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan hit3 (downCost.drop 0) 3 68279783 0 = false := by
  change scan hit3 (7780267 :: downCost.drop 1) 3 68279783 0 = false
  exact scan_reassemble hit3 7780267 (downCost.drop 1) 3 68279783 0
    (by decide) (by decide) down3Chunk94 down3Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 80762030 3 3 24565491 12482247 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([7780267,8274644,8510580] : List ℕ).toFinset downCost.toFinset 3 8510580 24565491
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950] : List ℕ).toFinset upCost.toFinset 3 5878950 12482247
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up3
  · simpa only [List.drop_zero] using down3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := SparseExchangePoints.answer
