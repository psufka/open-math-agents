import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 145710914+75172410 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 23423660 then (if q < 19788172 then (if q < 18435149 then (if q < 17704363 then (if q < 17404868 then (if q < 17232965 then (if q < 17143628 then (if q < 17104296 then (q == 17075301) else (if q < 17128678 then (q == 17104296) else (q == 17128678))) else (if q < 17146104 then (if q < 17144716 then (q == 17143628) else (q == 17144716)) else (if q < 17188938 then (q == 17146104) else (q == 17188938)))) else (if q < 17295314 then (if q < 17279276 then (if q < 17235054 then (q == 17232965) else (q == 17235054)) else (if q < 17280364 then (q == 17279276) else (q == 17280364))) else (if q < 17344608 then (if q < 17319696 then (q == 17295314) else (q == 17319696)) else (if q < 17379956 then (q == 17344608) else (q == 17379956))))) else (if q < 17563110 then (if q < 17471684 then (if q < 17421493 then (q == 17404868) else (if q < 17469072 then (q == 17421493) else (q == 17469072))) else (if q < 17488433 then (if q < 17474157 then (q == 17471684) else (q == 17474157)) else (if q < 17512919 then (q == 17488433) else (q == 17512919)))) else (if q < 17623370 then (if q < 17573179 then (if q < 17563494 then (q == 17563110) else (q == 17563494)) else (if q < 17608417 then (q == 17573179) else (q == 17608417))) else (if q < 17687614 then (if q < 17670583 then (q == 17623370) else (q == 17670583)) else (if q < 17700145 then (q == 17687614) else (q == 17700145)))))) else (if q < 18026811 then (if q < 17889074 then (if q < 17731410 then (if q < 17716894 then (q == 17704363) else (if q < 17730843 then (q == 17716894) else (q == 17730843))) else (if q < 17802213 then (if q < 17748159 then (q == 17731410) else (q == 17748159)) else (if q < 17851831 then (q == 17802213) else (q == 17851831)))) else (if q < 17980500 then (if q < 17905823 then (if q < 17891163 then (q == 17889074) else (q == 17891163)) else (if q < 17936473 then (q == 17905823) else (q == 17936473))) else (if q < 18017466 then (if q < 18000717 then (q == 17980500) else (q == 18000717)) else (if q < 18018143 then (q == 18017466) else (q == 18018143))))) else (if q < 18219603 then (if q < 18155015 then (if q < 18149237 then (if q < 18040760 then (q == 18026811) else (q == 18040760)) else (if q < 18152403 then (q == 18149237) else (q == 18152403))) else (if q < 18171764 then (if q < 18169028 then (q == 18155015) else (q == 18169028)) else (if q < 18219219 then (q == 18171764) else (q == 18219219)))) else (if q < 18300212 then (if q < 18245353 then (if q < 18235968 then (q == 18219603) else (q == 18235968)) else (if q < 18260880 then (q == 18245353) else (q == 18260880))) else (if q < 18326692 then (if q < 18313546 then (q == 18300212) else (q == 18313546)) else (if q < 18360472 then (q == 18326692) else (q == 18360472))))))) else (if q < 19108007 then (if q < 18768290 then (if q < 18575882 then (if q < 18462340 then (if q < 18451898 then (q == 18435149) else (if q < 18454510 then (q == 18451898) else (q == 18454510))) else (if q < 18485544 then (if q < 18478378 then (q == 18462340) else (q == 18478378)) else (if q < 18523218 then (q == 18485544) else (q == 18523218)))) else (if q < 18714236 then (if q < 18653358 then (if q < 18636609 then (q == 18575882) else (q == 18636609)) else (if q < 18682971 then (q == 18653358) else (q == 18682971))) else (if q < 18745086 then (if q < 18743231 then (q == 18714236) else (q == 18743231)) else (if q < 18767613 then (q == 18745086) else (q == 18767613))))) else (if q < 18916989 then (if q < 18827873 then (if q < 18785039 then (q == 18768290) else (if q < 18805346 then (q == 18785039) else (q == 18805346))) else (if q < 18901462 then (if q < 18896772 then (q == 18827873) else (q == 18896772)) else (if q < 18902550 then (q == 18901462) else (q == 18902550)))) else (if q < 18992888 then (if q < 18919299 then (if q < 18918211 then (q == 18916989) else (q == 18918211)) else (if q < 18969655 then (q == 18919299) else (q == 18969655))) else (if q < 19053148 then (if q < 19011027 then (q == 18992888) else (q == 19011027)) else (if q < 19071287 then (q == 19053148) else (q == 19071287)))))) else (if q < 19462197 then (if q < 19246267 then (if q < 19179327 then (if q < 19110619 then (q == 19108007) else (if q < 19161625 then (q == 19110619) else (q == 19161625))) else (if q < 19202045 then (if q < 19196076 then (q == 19179327) else (q == 19196076)) else (if q < 19231991 then (q == 19202045) else (q == 19231991)))) else (if q < 19339080 then (if q < 19270753 then (if q < 19262305 then (q == 19246267) else (q == 19262305)) else (if q < 19331013 then (q == 19270753) else (q == 19331013))) else (if q < 19428417 then (if q < 19370345 then (q == 19339080) else (q == 19370345)) else (if q < 19441148 then (q == 19428417) else (q == 19441148))))) else (if q < 19613759 then (if q < 19490766 then (if q < 19478822 then (if q < 19474728 then (q == 19462197) else (q == 19474728)) else (if q < 19488677 then (q == 19478822) else (q == 19488677))) else (if q < 19575408 then (if q < 19552881 then (q == 19490766) else (q == 19552881)) else (if q < 19613082 then (q == 19575408) else (q == 19613082)))) else (if q < 19667136 then (if q < 19648997 then (if q < 19630508 then (q == 19613759) else (q == 19630508)) else (if q < 19665746 then (q == 19648997) else (q == 19665746))) else (if q < 19757474 then (if q < 19683885 then (q == 19667136) else (q == 19683885)) else (if q < 19771423 then (q == 19757474) else (q == 19771423)))))))) else (if q < 21456669 then (if q < 20565269 then (if q < 20162153 then (if q < 19926862 then (if q < 19858154 then (if q < 19817734 then (q == 19788172) else (if q < 19818822 then (q == 19817734) else (q == 19818822))) else (if q < 19899815 then (if q < 19883066 then (q == 19858154) else (q == 19883066)) else (if q < 19909160 then (q == 19899815) else (q == 19909160)))) else (if q < 20084526 then (if q < 19993802 then (if q < 19943611 then (q == 19926862) else (q == 19943611)) else (if q < 20058046 then (q == 19993802) else (q == 20058046))) else (if q < 20101952 then (if q < 20101275 then (q == 20084526) else (q == 20101275)) else (if q < 20118306 then (q == 20101952) else (q == 20118306))))) else (if q < 20384021 then (if q < 20226357 then (if q < 20209732 then (q == 20162153) else (if q < 20212344 then (q == 20209732) else (q == 20212344))) else (if q < 20286617 then (if q < 20236212 then (q == 20226357) else (q == 20236212)) else (if q < 20344689 then (q == 20286617) else (q == 20344689)))) else (if q < 20518958 then (if q < 20444281 then (if q < 20440805 then (q == 20384021) else (q == 20440805)) else (if q < 20501065 then (q == 20444281) else (q == 20501065))) else (if q < 20542873 then (if q < 20535707 then (q == 20518958) else (q == 20535707)) else (if q < 20555924 then (q == 20542873) else (q == 20555924)))))) else (if q < 21061676 then (if q < 20868453 then (if q < 20783811 then (if q < 20649962 then (q == 20565269) else (if q < 20710222 then (q == 20649962) else (q == 20710222))) else (if q < 20818262 then (if q < 20800560 then (q == 20783811) else (q == 20800560)) else (if q < 20865841 then (q == 20818262) else (q == 20865841)))) else (if q < 20969948 then (if q < 20909688 then (if q < 20885202 then (q == 20868453) else (q == 20885202)) else (if q < 20959879 then (q == 20909688) else (q == 20959879))) else (if q < 21000798 then (if q < 20974318 then (q == 20969948) else (q == 20974318)) else (if q < 21020139 then (q == 21000798) else (q == 21020139))))) else (if q < 21236656 then (if q < 21114340 then (if q < 21096914 then (if q < 21078425 then (q == 21061676) else (q == 21078425)) else (if q < 21113663 then (q == 21096914) else (q == 21113663))) else (if q < 21191816 then (if q < 21128616 then (q == 21114340) else (q == 21128616)) else (if q < 21198982 then (q == 21191816) else (q == 21198982)))) else (if q < 21357077 then (if q < 21252694 then (if q < 21248600 then (q == 21236656) else (q == 21248600)) else (if q < 21306071 then (q == 21252694) else (q == 21306071))) else (if q < 21396409 then (if q < 21388342 then (q == 21357077) else (q == 21388342)) else (if q < 21441719 then (q == 21396409) else (q == 21441719))))))) else (if q < 22407796 then (if q < 21825960 then (if q < 21615988 then (if q < 21531346 then (if q < 21457757 then (q == 21456669) else (if q < 21495431 then (q == 21457757) else (q == 21495431))) else (if q < 21548095 then (if q < 21546006 then (q == 21531346) else (q == 21546006)) else (if q < 21565797 then (q == 21548095) else (q == 21565797)))) else (if q < 21724465 then (if q < 21657649 then (if q < 21632737 then (q == 21615988) else (q == 21632737)) else (if q < 21674274 then (q == 21657649) else (q == 21674274))) else (if q < 21784725 then (if q < 21734534 then (q == 21724465) else (q == 21734534)) else (if q < 21809211 then (q == 21784725) else (q == 21809211))))) else (if q < 22013186 then (if q < 21966875 then (if q < 21876151 then (q == 21825960) else (if q < 21940395 then (q == 21876151) else (q == 21940395))) else (if q < 21984191 then (if q < 21983624 then (q == 21966875) else (q == 21983624)) else (if q < 22000655 then (q == 21984191) else (q == 22000655)))) else (if q < 22202115 then (if q < 22141855 then (if q < 22044451 then (q == 22013186) else (q == 22044451)) else (if q < 22151540 then (q == 22141855) else (q == 22151540))) else (if q < 22293541 then (if q < 22204204 then (q == 22202115) else (q == 22204204)) else (if q < 22313758 then (q == 22293541) else (q == 22313758)))))) else (if q < 22979263 then (if q < 22639733 then (if q < 22532260 then (if q < 22468056 then (q == 22407796) else (if q < 22482069 then (q == 22468056) else (q == 22482069))) else (if q < 22596504 then (if q < 22558394 then (q == 22532260) else (q == 22558394)) else (if q < 22613253 then (q == 22596504) else (q == 22613253)))) else (if q < 22767551 then (if q < 22748190 then (if q < 22700611 then (q == 22639733) else (q == 22700611)) else (if q < 22750802 then (q == 22748190) else (q == 22750802))) else (if q < 22875591 then (if q < 22836259 then (q == 22767551) else (q == 22836259)) else (if q < 22949650 then (q == 22875591) else (q == 22949650))))) else (if q < 23119005 then (if q < 23058127 then (if q < 23010528 then (if q < 22996012 then (q == 22979263) else (q == 22996012)) else (if q < 23027277 then (q == 23010528) else (q == 23027277))) else (if q < 23080654 then (if q < 23063905 then (q == 23058127) else (q == 23063905)) else (if q < 23081331 then (q == 23080654) else (q == 23081331)))) else (if q < 23253265 then (if q < 23214503 then (if q < 23154243 then (q == 23119005) else (q == 23154243)) else (if q < 23215591 then (q == 23214503) else (q == 23215591))) else (if q < 23324068 then (if q < 23305929 then (q == 23253265) else (q == 23305929)) else (if q < 23363400 then (q == 23324068) else (q == 23363400))))))))) else (if q < 29188492 then (if q < 25709450 then (if q < 24522649 then (if q < 23926123 then (if q < 23623126 then (if q < 23492368 then (if q < 23432108 then (q == 23423660) else (if q < 23448146 then (q == 23432108) else (q == 23448146))) else (if q < 23515086 then (if q < 23498337 then (q == 23492368) else (q == 23498337)) else (if q < 23583794 then (q == 23515086) else (q == 23583794)))) else (if q < 23775114 then (if q < 23683386 then (if q < 23652121 then (q == 23623126) else (q == 23652121)) else (if q < 23741458 then (q == 23683386) else (q == 23741458))) else (if q < 23866540 then (if q < 23791863 then (q == 23775114) else (q == 23791863)) else (if q < 23909374 then (q == 23866540) else (q == 23909374))))) else (if q < 24171195 then (if q < 23980177 then (if q < 23926800 then (q == 23926123) else (if q < 23962038 then (q == 23926800) else (q == 23962038))) else (if q < 24070515 then (if q < 24024204 then (q == 23980177) else (q == 24024204)) else (if q < 24084464 then (q == 24070515) else (q == 24084464)))) else (if q < 24371087 then (if q < 24208869 then (if q < 24196107 then (q == 24171195) else (q == 24196107)) else (if q < 24239903 then (q == 24208869) else (q == 24239903))) else (if q < 24458445 then (if q < 24397567 then (q == 24371087) else (q == 24397567)) else (if q < 24475194 then (q == 24458445) else (q == 24475194)))))) else (if q < 25131303 then (if q < 24831999 then (if q < 24680313 then (if q < 24525385 then (q == 24522649) else (if q < 24539398 then (q == 24525385) else (q == 24539398))) else (if q < 24753846 then (if q < 24697062 then (q == 24680313) else (q == 24697062)) else (if q < 24757940 then (q == 24753846) else (q == 24757940)))) else (if q < 25036592 then (if q < 24946254 then (if q < 24892200 then (q == 24831999) else (q == 24892200)) else (if q < 24963003 then (q == 24946254) else (q == 24963003))) else (if q < 25096852 then (if q < 25071043 then (q == 25036592) else (q == 25071043)) else (if q < 25121234 then (q == 25096852) else (q == 25121234))))) else (if q < 25414049 then (if q < 25272920 then (if q < 25205980 then (if q < 25181494 then (q == 25131303) else (q == 25181494)) else (if q < 25222729 then (q == 25205980) else (q == 25222729))) else (if q < 25374717 then (if q < 25314457 then (q == 25272920) else (q == 25314457)) else (if q < 25409955 then (q == 25374717) else (q == 25409955)))) else (if q < 25565735 then (if q < 25548309 then (if q < 25505475 then (q == 25414049) else (q == 25505475)) else (if q < 25549697 then (q == 25548309) else (q == 25549697))) else (if q < 25656786 then (if q < 25619112 then (q == 25565735) else (q == 25619112)) else (if q < 25692701 then (q == 25656786) else (q == 25692701))))))) else (if q < 27376946 then (if q < 26404321 then (if q < 25970566 then (if q < 25844387 then (if q < 25791723 then (q == 25709450) else (if q < 25808472 then (q == 25791723) else (q == 25808472))) else (if q < 25929029 then (if q < 25878838 then (q == 25844387) else (q == 25878838)) else (if q < 25966703 then (q == 25929029) else (q == 25966703)))) else (if q < 26161584 then (if q < 26037506 then (if q < 25987315 then (q == 25970566) else (q == 25987315)) else (if q < 26122252 then (q == 26037506) else (q == 26122252))) else (if q < 26279916 then (if q < 26253436 then (q == 26161584) else (q == 26253436)) else (if q < 26297232 then (q == 26279916) else (q == 26297232))))) else (if q < 27003583 then (if q < 26515774 then (if q < 26454896 then (q == 26404321) else (if q < 26464581 then (q == 26454896) else (q == 26464581))) else (if q < 26909545 then (if q < 26720837 then (q == 26515774) else (q == 26720837)) else (if q < 26953392 then (q == 26909545) else (q == 26953392)))) else (if q < 27188632 then (if q < 27063843 then (if q < 27013652 then (q == 27003583) else (q == 27013652)) else (if q < 27171883 then (q == 27063843) else (q == 27171883))) else (if q < 27292304 then (if q < 27263309 then (q == 27188632) else (q == 27263309)) else (if q < 27323569 then (q == 27292304) else (q == 27323569)))))) else (if q < 27936167 then (if q < 27609501 then (if q < 27432046 then (if q < 27414620 then (q == 27376946) else (if q < 27430658 then (q == 27414620) else (q == 27430658))) else (if q < 27566306 then (if q < 27467284 then (q == 27432046) else (q == 27467284)) else (if q < 27605638 then (q == 27566306) else (q == 27605638)))) else (if q < 27761187 then (if q < 27676441 then (if q < 27659692 then (q == 27609501) else (q == 27659692)) else (if q < 27745149 then (q == 27676441) else (q == 27745149))) else (if q < 27849052 then (if q < 27811378 then (q == 27761187) else (q == 27811378)) else (if q < 27919418 then (q == 27849052) else (q == 27919418))))) else (if q < 28521910 then (if q < 28179581 then (if q < 28088155 then (if q < 28027895 then (q == 27936167) else (q == 28027895)) else (if q < 28162155 then (q == 28088155) else (q == 28162155))) else (if q < 28337245 then (if q < 28222415 then (q == 28179581) else (q == 28222415)) else (if q < 28505161 then (q == 28337245) else (q == 28505161)))) else (if q < 28993354 then (if q < 28771486 then (if q < 28711226 then (q == 28521910) else (q == 28711226)) else (if q < 28835690 then (q == 28771486) else (q == 28835690))) else (if q < 29054232 then (if q < 29053555 then (q == 28993354) else (q == 29053555)) else (if q < 29070981 then (q == 29054232) else (q == 29070981)))))))) else (if q < 33610010 then (if q < 31245821 then (if q < 29818516 then (if q < 29434275 then (if q < 29296969 then (if q < 29205241 then (q == 29188492) else (if q < 29259295 then (q == 29205241) else (q == 29259295))) else (if q < 29367335 then (if q < 29349633 then (q == 29296969) else (q == 29349633)) else (if q < 29384084 then (q == 29367335) else (q == 29384084)))) else (if q < 29666830 then (if q < 29519021 then (if q < 29487987 then (q == 29434275) else (q == 29487987)) else (if q < 29627498 then (q == 29519021) else (q == 29627498))) else (if q < 29801090 then (if q < 29727090 then (q == 29666830) else (q == 29727090)) else (if q < 29801767 then (q == 29801090) else (q == 29801767))))) else (if q < 30144096 then (if q < 29969827 then (if q < 29861350 then (q == 29818516) else (if q < 29953078 then (q == 29861350) else (q == 29953078))) else (if q < 30044504 then (if q < 30005742 then (q == 29969827) else (q == 30005742)) else (if q < 30104764 then (q == 30044504) else (q == 30104764)))) else (if q < 30700613 then (if q < 30283607 then (if q < 30279744 then (q == 30144096) else (q == 30279744)) else (if q < 30474625 then (q == 30283607) else (q == 30474625))) else (if q < 30828815 then (if q < 30717362 then (q == 30700613) else (q == 30717362)) else (if q < 30935904 then (q == 30828815) else (q == 30935904)))))) else (if q < 32010407 then (if q < 31592013 then (if q < 31316624 then (if q < 31249684 then (q == 31245821) else (if q < 31266433 then (q == 31249684) else (q == 31266433))) else (if q < 31484924 then (if q < 31424664 then (q == 31316624) else (q == 31424664)) else (if q < 31576350 then (q == 31484924) else (q == 31576350)))) else (if q < 31901930 then (if q < 31727661 then (if q < 31683439 then (q == 31592013) else (q == 31683439)) else (if q < 31743699 then (q == 31727661) else (q == 31743699))) else (if q < 31922542 then (if q < 31918679 then (q == 31901930) else (q == 31918679)) else (if q < 31972733 then (q == 31922542) else (q == 31972733))))) else (if q < 32818202 then (if q < 32340936 then (if q < 32232459 then (if q < 32162093 then (q == 32010407) else (q == 32162093)) else (if q < 32339548 then (q == 32232459) else (q == 32339548))) else (if q < 32693738 then (if q < 32475196 then (q == 32340936) else (q == 32475196)) else (if q < 32757942 then (q == 32693738) else (q == 32757942)))) else (if q < 33366596 then (if q < 33307013 then (if q < 33024267 then (q == 32818202) else (q == 33024267)) else (if q < 33349847 then (q == 33307013) else (q == 33349847))) else (if q < 33441273 then (if q < 33367273 then (q == 33366596) else (q == 33367273)) else (if q < 33501533 then (q == 33441273) else (q == 33501533))))))) else (if q < 37070983 then (if q < 35013654 then (if q < 34097382 then (if q < 33784279 then (if q < 33649342 then (q == 33610010) else (if q < 33680376 then (q == 33649342) else (q == 33680376))) else (if q < 33963122 then (if q < 33801028 then (q == 33784279) else (q == 33801028)) else (if q < 33979871 then (q == 33963122) else (q == 33979871)))) else (if q < 34266119 then (if q < 34114808 then (if q < 34114131 then (q == 34097382) else (q == 34114131)) else (if q < 34205859 then (q == 34114808) else (q == 34205859))) else (if q < 34396877 then (if q < 34357545 then (q == 34266119) else (q == 34357545)) else (if q < 34457137 then (q == 34396877) else (q == 34457137))))) else (if q < 35905054 then (if q < 35558862 then (if q < 35248945 then (if q < 35232196 then (q == 35013654) else (q == 35232196)) else (if q < 35407176 then (q == 35248945) else (q == 35407176))) else (if q < 35737705 then (if q < 35562725 then (q == 35558862) else (q == 35562725)) else (if q < 35844794 then (q == 35737705) else (q == 35844794)))) else (if q < 36214971 then (if q < 35996480 then (if q < 35979731 then (q == 35905054) else (q == 35979731)) else (if q < 36154711 then (q == 35996480) else (q == 36154711))) else (if q < 36652589 then (if q < 36323448 then (q == 36214971) else (q == 36323448)) else (if q < 37006779 then (q == 36652589) else (q == 37006779)))))) else (if q < 39484977 then (if q < 37962383 then (if q < 37620054 then (if q < 37289525 then (q == 37070983) else (if q < 37602628 then (q == 37289525) else (q == 37602628))) else (if q < 37754314 then (if q < 37662888 then (q == 37620054) else (q == 37662888)) else (if q < 37945634 then (q == 37754314) else (q == 37945634)))) else (if q < 38410423 then (if q < 38097320 then (if q < 38037060 then (q == 37962383) else (q == 38037060)) else (if q < 38276163 then (q == 38097320) else (q == 38276163))) else (if q < 38693169 then (if q < 38518900 then (q == 38410423) else (q == 38518900)) else (if q < 38709918 then (q == 38693169) else (q == 38709918))))) else (if q < 41915669 then (if q < 40157835 then (if q < 39720217 then (if q < 39545237 then (q == 39484977) else (q == 39545237)) else (if q < 40141086 then (q == 39720217) else (q == 40141086))) else (if q < 40467752 then (if q < 40292772 then (q == 40157835) else (q == 40292772)) else (if q < 41602566 then (q == 40467752) else (q == 41602566)))) else (if q < 43006210 then (if q < 42258675 then (if q < 42198415 then (q == 41915669) else (q == 42198415)) else (if q < 42350101 then (q == 42258675) else (q == 42350101))) else (if q < 44454127 then (if q < 43798018 then (q == 43006210) else (q == 43798018)) else (if q < 46511456 then (q == 44454127) else (q == 46511456))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 145710914 17070315 hit5) (upCost.drop 0) 5 58102095 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 30) 3 46511456 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 30) 2 32539575 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 29) 3 46511456 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 30) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 30) 3 46511456 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 29) 2 32561494 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 28) 3 46511456 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 29) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 29) 3 46511456 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 28) 2 32573938 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 27) 3 46511456 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 28) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 28) 3 46511456 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 27) 2 32617904 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 26) 3 46511456 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 27) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 27) 3 46511456 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 26) 2 32653355 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 25) 3 46511456 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 26) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 26) 3 46511456 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 25) 2 32717038 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 24) 3 46511456 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 25) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 25) 3 46511456 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 24) 2 32824484 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 23) 3 46511456 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 24) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 24) 3 46511456 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 23) 2 32889197 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 22) 3 46511456 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 23) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 23) 3 46511456 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 22) 2 32924574 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 21) 3 46511456 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 22) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 22) 3 46511456 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 21) 2 33001777 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 20) 3 46511456 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 21) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 21) 3 46511456 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 20) 2 33043771 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 19) 3 46511456 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 20) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 20) 3 46511456 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 19) 2 33134976 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 18) 3 46511456 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 19) 3 46511456 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 19) 3 46511456 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 18) 2 33539548 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 17) 3 46511456 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 18) 3 46511456 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 18) 3 46511456 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 17) 2 33682695 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 16) 3 46511456 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 17) 3 46511456 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 17) 3 46511456 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 16) 2 33923426 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 15) 3 46511456 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 16) 3 46511456 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 16) 3 46511456 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 15) 2 34011033 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 14) 3 46511456 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 15) 3 46511456 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 15) 3 46511456 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 14) 2 34509297 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 13) 3 46511456 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 14) 3 46511456 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 14) 3 46511456 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 13) 2 34621802 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 12) 3 46511456 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 13) 3 46511456 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 13) 3 46511456 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 12) 2 34987167 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 11) 3 46511456 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 12) 3 46511456 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 12) 3 46511456 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 11) 2 35396911 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 10) 3 46511456 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 3 46511456 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 3 46511456 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 35696430 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 11) 1 24581885 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 10) 2 35696430 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 35696430 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 35696430 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 9) 3 46511456 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 3 46511456 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 3 46511456 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 11) 2 36187883 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 11) 1 25073338 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 10) 2 36187883 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 36187883 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 36187883 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 10) 1 25372857 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 9) 2 36187883 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 36187883 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 36187883 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 8) 3 46511456 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 3 46511456 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 3 46511456 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 11) 2 36733219 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 11) 1 25618674 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 10) 2 36733219 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 36733219 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 36733219 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 10) 1 25918193 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 9) 2 36733219 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 36733219 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 36733219 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 9) 1 26409646 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 8) 2 36733219 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 36733219 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 36733219 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 7) 3 46511456 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 3 46511456 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 3 46511456 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 11) 2 36927625 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 11) 1 25813080 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 10) 2 36927625 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 36927625 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 36927625 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 10) 1 26112599 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 9) 2 36927625 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 36927625 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 36927625 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 9) 1 26604052 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 8) 2 36927625 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 36927625 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 36927625 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 8) 1 27149388 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 7) 2 36927625 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 36927625 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 36927625 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 6) 3 46511456 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 3 46511456 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 3 46511456 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 11) 2 38000876 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 11) 1 26886331 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 10) 2 38000876 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 38000876 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 38000876 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 10) 1 27185850 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 9) 2 38000876 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 38000876 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 38000876 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 9) 1 27677303 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 8) 2 38000876 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 38000876 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 38000876 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 8) 1 28222639 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 7) 2 38000876 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 38000876 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 38000876 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 7) 1 28417045 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 6) 2 38000876 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 38000876 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 38000876 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 5) 3 46511456 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 3 46511456 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 3 46511456 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 11) 2 38236812 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 11) 1 27122267 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 10) 2 38236812 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 38236812 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 38236812 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 10) 1 27421786 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 9) 2 38236812 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 38236812 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 38236812 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 9) 1 27913239 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 8) 2 38236812 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 38236812 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 38236812 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 8) 1 28458575 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 7) 2 38236812 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 38236812 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 38236812 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 7) 1 28652981 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 6) 2 38236812 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 38236812 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 38236812 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 6) 1 29726232 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 5) 2 38236812 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 38236812 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 38236812 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 4) 3 46511456 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 3 46511456 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 3 46511456 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 11) 2 38731189 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 11) 1 27616644 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 10) 2 38731189 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 38731189 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 38731189 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 10) 1 27916163 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 9) 2 38731189 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 38731189 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 38731189 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 9) 1 28407616 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 8) 2 38731189 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 38731189 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 38731189 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 8) 1 28952952 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 7) 2 38731189 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 38731189 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 38731189 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 7) 1 29147358 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 6) 2 38731189 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 38731189 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 38731189 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 6) 1 30220609 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 5) 2 38731189 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 38731189 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 38731189 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 5) 1 30456545 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 4) 2 38731189 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 38731189 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 38731189 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 3) 3 46511456 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 3 46511456 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 3 46511456 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 11) 2 38989942 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 11) 1 27875397 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 10) 2 38989942 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 38989942 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 38989942 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 10) 1 28174916 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 9) 2 38989942 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 38989942 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 38989942 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 9) 1 28666369 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 8) 2 38989942 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 38989942 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 38989942 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 8) 1 29211705 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 7) 2 38989942 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 38989942 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 38989942 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 7) 1 29406111 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 6) 2 38989942 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 38989942 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 38989942 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 6) 1 30479362 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 5) 2 38989942 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 38989942 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 38989942 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 5) 1 30715298 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 4) 2 38989942 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 38989942 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 38989942 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 4) 1 31209675 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 3) 2 38989942 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 38989942 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 38989942 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 2) 3 46511456 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 3 46511456 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 3 46511456 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 11) 2 40714443 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 11) 1 29599898 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 10) 2 40714443 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 40714443 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 40714443 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 10) 1 29899417 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 9) 2 40714443 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 40714443 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 40714443 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 9) 1 30390870 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 8) 2 40714443 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 40714443 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 40714443 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 8) 1 30936206 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 7) 2 40714443 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 40714443 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 40714443 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 7) 1 31130612 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 6) 2 40714443 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 40714443 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 40714443 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 6) 1 32203863 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 5) 2 40714443 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 40714443 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 40714443 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 5) 1 32439799 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 4) 2 40714443 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 40714443 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 40714443 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 4) 1 32934176 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 3) 2 40714443 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 40714443 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 40714443 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 3) 1 33192929 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 2) 2 40714443 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 2 40714443 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 2 40714443 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 1) 3 46511456 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 2) 3 46511456 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 2) 3 46511456 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 11) 2 42759668 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 11) 1 31645123 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 10) 2 42759668 3751788 = false := by
  change scan (hit5) (11114545 :: downCost.drop 11) 2 42759668 3751788 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 11) 2 42759668 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 10) 1 31944642 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 9) 2 42759668 3751788 = false := by
  change scan (hit5) (10815026 :: downCost.drop 10) 2 42759668 3751788 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 10) 2 42759668 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 9) 1 32436095 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 8) 2 42759668 3751788 = false := by
  change scan (hit5) (10323573 :: downCost.drop 9) 2 42759668 3751788 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 9) 2 42759668 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 8) 1 32981431 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 7) 2 42759668 3751788 = false := by
  change scan (hit5) (9778237 :: downCost.drop 8) 2 42759668 3751788 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 8) 2 42759668 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 7) 1 33175837 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 6) 2 42759668 3751788 = false := by
  change scan (hit5) (9583831 :: downCost.drop 7) 2 42759668 3751788 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 7) 2 42759668 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 6) 1 34249088 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 5) 2 42759668 3751788 = false := by
  change scan (hit5) (8510580 :: downCost.drop 6) 2 42759668 3751788 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 6) 2 42759668 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 5) 1 34485024 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 4) 2 42759668 3751788 = false := by
  change scan (hit5) (8274644 :: downCost.drop 5) 2 42759668 3751788 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 5) 2 42759668 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 4) 1 34979401 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 3) 2 42759668 3751788 = false := by
  change scan (hit5) (7780267 :: downCost.drop 4) 2 42759668 3751788 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 4) 2 42759668 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 3) 1 35238154 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 2) 2 42759668 3751788 = false := by
  change scan (hit5) (7521514 :: downCost.drop 3) 2 42759668 3751788 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 3) 2 42759668 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 2) 1 36962655 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 1) 2 42759668 3751788 = false := by
  change scan (hit5) (5797013 :: downCost.drop 2) 2 42759668 3751788 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 2) 2 42759668 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 46511456 0 = false := by
  change scan (hit5) (3751788 :: downCost.drop 1) 3 46511456 0 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 1) 3 46511456 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 145710914 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 145710914 75172410 3 5 17070315 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := SparseExchangePoints.answer
