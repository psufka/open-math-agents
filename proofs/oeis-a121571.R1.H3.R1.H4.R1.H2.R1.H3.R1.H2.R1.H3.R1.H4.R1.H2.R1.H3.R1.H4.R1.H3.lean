import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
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



private def downCost : List ℕ := [5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 143873082+77010242 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 29717437 then (if q < 25103824 then (if q < 23002984 then (if q < 22146972 then (if q < 21555067 then (if q < 21255572 then (if q < 21180895 then (if q < 21121312 then (if q < 21120635 then (q == 21108104) else (q == 21120635)) else (if q < 21134584 then (q == 21121312) else (if q < 21138061 then (q == 21134584) else (q == 21138061)))) else (if q < 21202332 then (if q < 21198788 then (q == 21180895) else (q == 21198788)) else (if q < 21205954 then (q == 21202332) else (if q < 21222703 then (q == 21205954) else (q == 21222703))))) else (if q < 21463641 then (if q < 21357640 then (if q < 21272321 then (q == 21255572) else (q == 21272321)) else (if q < 21421884 then (q == 21357640) else (if q < 21438633 then (q == 21421884) else (q == 21438633)))) else (if q < 21465113 then (if q < 21464729 then (q == 21463641) else (q == 21464729)) else (if q < 21515304 then (q == 21465113) else (if q < 21552978 then (q == 21515304) else (q == 21552978)))))) else (if q < 21794170 then (if q < 21717287 then (if q < 21639709 then (if q < 21615327 then (q == 21555067) else (q == 21615327)) else (if q < 21664621 then (q == 21639709) else (if q < 21699969 then (q == 21664621) else (q == 21699969)))) else (if q < 21747859 then (if q < 21724881 then (q == 21717287) else (q == 21724881)) else (if q < 21764213 then (q == 21747859) else (if q < 21777547 then (q == 21764213) else (q == 21777547))))) else (if q < 21928430 then (if q < 21882119 then (if q < 21855639 then (q == 21794170) else (q == 21855639)) else (if q < 21883507 then (q == 21882119) else (if q < 21915899 then (q == 21883507) else (q == 21915899)))) else (if q < 22024376 then (if q < 21990596 then (q == 21928430) else (if q < 22007627 then (q == 21990596) else (q == 22007627))) else (if q < 22050856 then (q == 22024376) else (if q < 22094742 then (q == 22050856) else (q == 22094742))))))) else (if q < 22527692 then (if q < 22337479 then (if q < 22225836 then (if q < 22209087 then (if q < 22188780 then (q == 22146972) else (q == 22188780)) else (if q < 22211176 then (q == 22209087) else (if q < 22215165 then (q == 22211176) else (q == 22215165)))) else (if q < 22300513 then (if q < 22249040 then (q == 22225836) else (q == 22249040)) else (if q < 22304057 then (q == 22300513) else (if q < 22320730 then (q == 22304057) else (q == 22320730))))) else (if q < 22472416 then (if q < 22360773 then (if q < 22338156 then (q == 22337479) else (q == 22338156)) else (if q < 22373396 then (q == 22360773) else (if q < 22390145 then (q == 22373396) else (q == 22390145)))) else (if q < 22491777 then (if q < 22475028 then (q == 22472416) else (if q < 22477501 then (q == 22475028) else (q == 22477501))) else (if q < 22511748 then (q == 22491777) else (if q < 22525082 then (q == 22511748) else (q == 22525082)))))) else (if q < 22771911 then (if q < 22646705 then (if q < 22565366 then (if q < 22539616 then (q == 22527692) else (q == 22539616)) else (if q < 22620225 then (q == 22565366) else (if q < 22633559 then (q == 22620225) else (q == 22633559)))) else (if q < 22680485 then (if q < 22666046 then (q == 22646705) else (q == 22666046)) else (if q < 22755162 then (q == 22680485) else (if q < 22760247 then (q == 22755162) else (q == 22760247))))) else (if q < 22894507 then (if q < 22798391 then (if q < 22774523 then (q == 22771911) else (q == 22774523)) else (if q < 22805557 then (q == 22798391) else (if q < 22844889 then (q == 22805557) else (q == 22844889)))) else (if q < 22960166 then (if q < 22895895 then (q == 22894507) else (if q < 22956622 then (q == 22895895) else (q == 22956622))) else (if q < 22973371 then (q == 22960166) else (if q < 22996575 then (q == 22973371) else (q == 22996575)))))))) else (if q < 24091436 then (if q < 23522058 then (if q < 23238224 then (if q < 23105052 then (if q < 23063244 then (if q < 23034249 then (q == 23002984) else (q == 23034249)) else (if q < 23087626 then (q == 23063244) else (if q < 23088303 then (q == 23087626) else (q == 23088303)))) else (if q < 23191913 then (if q < 23147886 then (q == 23105052) else (q == 23147886)) else (if q < 23221475 then (q == 23191913) else (if q < 23222563 then (q == 23221475) else (q == 23222563))))) else (if q < 23363816 then (if q < 23289668 then (if q < 23239312 then (q == 23238224) else (q == 23239312)) else (if q < 23303556 then (q == 23289668) else (if q < 23312901 then (q == 23303556) else (q == 23312901)))) else (if q < 23428020 then (if q < 23373161 then (q == 23363816) else (q == 23373161)) else (if q < 23430632 then (q == 23428020) else (if q < 23505693 then (q == 23430632) else (q == 23505693)))))) else (if q < 23808690 then (if q < 23659093 then (if q < 23552004 then (if q < 23522442 then (q == 23522058) else (q == 23522442)) else (if q < 23582318 then (q == 23552004) else (if q < 23646562 then (q == 23582318) else (q == 23646562)))) else (if q < 23748430 then (if q < 23690358 then (q == 23659093) else (q == 23690358)) else (if q < 23761161 then (q == 23748430) else (if q < 23782210 then (q == 23761161) else (q == 23782210))))) else (if q < 23959665 then (if q < 23848022 then (if q < 23810779 then (q == 23808690) else (q == 23810779)) else (if q < 23895421 then (q == 23848022) else (if q < 23939448 then (q == 23895421) else (q == 23939448)))) else (if q < 23977091 then (if q < 23969010 then (q == 23959665) else (if q < 23972999 then (q == 23969010) else (q == 23972999))) else (if q < 23985759 then (q == 23977091) else (if q < 23999708 then (q == 23985759) else (q == 23999708))))))) else (if q < 24532357 then (if q < 24272494 then (if q < 24178551 then (if q < 24111351 then (if q < 24108185 then (q == 24091436) else (q == 24108185)) else (if q < 24113963 then (q == 24111351) else (if q < 24178167 then (q == 24113963) else (q == 24178167)))) else (if q < 24204301 then (if q < 24203079 then (q == 24178551) else (q == 24203079)) else (if q < 24219828 then (q == 24204301) else (if q < 24255745 then (q == 24219828) else (q == 24255745))))) else (if q < 24421965 then (if q < 24394097 then (if q < 24378059 then (q == 24272494) else (q == 24378059)) else (if q < 24404539 then (q == 24394097) else (if q < 24421288 then (q == 24404539) else (q == 24421288)))) else (if q < 24482166 then (if q < 24438319 then (q == 24421965) else (if q < 24444492 then (q == 24438319) else (q == 24444492))) else (if q < 24518081 then (q == 24482166) else (if q < 24529745 then (q == 24518081) else (q == 24529745)))))) else (if q < 24842515 then (if q < 24727238 then (if q < 24556225 then (if q < 24534830 then (q == 24532357) else (q == 24534830)) else (if q < 24595557 then (q == 24556225) else (if q < 24704034 then (q == 24595557) else (q == 24704034)))) else (if q < 24764294 then (if q < 24760818 then (q == 24727238) else (q == 24760818)) else (if q < 24821078 then (q == 24764294) else (if q < 24838971 then (q == 24821078) else (q == 24838971))))) else (if q < 24875937 then (if q < 24860410 then (if q < 24855720 then (q == 24842515) else (q == 24855720)) else (if q < 24861498 then (q == 24860410) else (if q < 24862886 then (q == 24861498) else (q == 24862886)))) else (if q < 24969975 then (if q < 24928603 then (q == 24875937) else (if q < 24951836 then (q == 24928603) else (q == 24951836))) else (if q < 25012096 then (q == 24969975) else (if q < 25030235 then (q == 25012096) else (q == 25030235))))))))) else (if q < 27316025 then (if q < 26077254 then (if q < 25568613 then (if q < 25340152 then (if q < 25190939 then (if q < 25138275 then (if q < 25120573 then (q == 25103824) else (q == 25120573)) else (if q < 25185854 then (q == 25138275) else (if q < 25188466 then (q == 25185854) else (q == 25188466)))) else (if q < 25229701 then (if q < 25205215 then (q == 25190939) else (q == 25205215)) else (if q < 25279892 then (q == 25229701) else (if q < 25289961 then (q == 25279892) else (q == 25289961))))) else (if q < 25433676 then (if q < 25404396 then (if q < 25387365 then (q == 25340152) else (q == 25387365)) else (if q < 25416927 then (q == 25404396) else (if q < 25421145 then (q == 25416927) else (q == 25421145)))) else (if q < 25447625 then (if q < 25434353 then (q == 25433676) else (q == 25434353)) else (if q < 25511829 then (q == 25447625) else (if q < 25518995 then (q == 25511829) else (q == 25518995)))))) else (if q < 25851359 then (if q < 25730371 then (if q < 25607945 then (if q < 25572707 then (q == 25568613) else (q == 25572707)) else (if q < 25626084 then (q == 25607945) else (if q < 25716422 then (q == 25626084) else (q == 25716422)))) else (if q < 25776682 then (if q < 25734925 then (q == 25730371) else (q == 25734925)) else (if q < 25777770 then (q == 25776682) else (if q < 25842014 then (q == 25777770) else (q == 25842014))))) else (if q < 25952750 then (if q < 25868108 then (if q < 25866019 then (q == 25851359) else (q == 25866019)) else (if q < 25885810 then (q == 25868108) else (if q < 25936001 then (q == 25885810) else (q == 25936001)))) else (if q < 26030328 then (if q < 25977662 then (q == 25952750) else (if q < 26016994 then (q == 25977662) else (q == 26016994))) else (if q < 26043474 then (q == 26030328) else (if q < 26060900 then (q == 26043474) else (q == 26060900))))))) else (if q < 26742759 then (if q < 26460013 then (if q < 26260408 then (if q < 26168680 then (if q < 26151931 then (q == 26077254) else (q == 26151931)) else (if q < 26171292 then (q == 26168680) else (if q < 26195160 then (q == 26171292) else (q == 26195160)))) else (if q < 26303637 then (if q < 26286888 then (q == 26260408) else (q == 26286888)) else (if q < 26320668 then (q == 26303637) else (if q < 26399753 then (q == 26320668) else (q == 26399753))))) else (if q < 26522128 then (if q < 26477906 then (if q < 26461868 then (q == 26460013) else (q == 26461868)) else (if q < 26485072 then (q == 26477906) else (if q < 26501821 then (q == 26485072) else (q == 26501821)))) else (if q < 26633771 then (if q < 26524217 then (q == 26522128) else (if q < 26613554 then (q == 26524217) else (q == 26613554))) else (if q < 26686437 then (q == 26633771) else (if q < 26727809 then (q == 26686437) else (q == 26727809)))))) else (if q < 27020624 then (if q < 26916517 then (if q < 26824789 then (if q < 26788069 then (q == 26742759) else (q == 26788069)) else (if q < 26827401 then (q == 26824789) else (if q < 26878407 then (q == 26827401) else (q == 26878407)))) else (if q < 26933266 then (if q < 26918827 then (q == 26916517) else (q == 26918827)) else (if q < 26959746 then (q == 26933266) else (if q < 26979087 then (q == 26959746) else (q == 26979087))))) else (if q < 27087564 then (if q < 27068203 then (if q < 27055862 then (q == 27020624) else (q == 27055862)) else (if q < 27070815 then (q == 27068203) else (if q < 27073288 then (q == 27070815) else (q == 27073288)))) else (if q < 27207548 then (if q < 27157930 then (q == 27087564) else (if q < 27195604 then (q == 27157930) else (q == 27195604))) else (if q < 27269663 then (q == 27207548) else (if q < 27299276 then (q == 27269663) else (q == 27299276)))))))) else (if q < 28517342 then (if q < 27835099 then (if q < 27534516 then (if q < 27401344 then (if q < 27347290 then (if q < 27330541 then (q == 27316025) else (q == 27330541)) else (if q < 27383918 then (q == 27347290) else (if q < 27400667 then (q == 27383918) else (q == 27400667)))) else (if q < 27488205 then (if q < 27474256 then (q == 27401344) else (q == 27474256)) else (if q < 27490294 then (q == 27488205) else (if q < 27504954 then (q == 27490294) else (q == 27504954))))) else (if q < 27625942 then (if q < 27574936 then (if q < 27535604 then (q == 27534516) else (q == 27535604)) else (if q < 27599848 then (q == 27574936) else (if q < 27616597 then (q == 27599848) else (q == 27616597)))) else (if q < 27768159 then (if q < 27683413 then (q == 27625942) else (if q < 27743673 then (q == 27683413) else (q == 27743673))) else (if q < 27818350 then (q == 27768159) else (if q < 27818734 then (q == 27818350) else (q == 27818734)))))) else (if q < 28235740 then (if q < 27972134 then (if q < 27925823 then (if q < 27899343 then (q == 27835099) else (q == 27899343)) else (if q < 27943139 then (q == 27925823) else (if q < 27959603 then (q == 27943139) else (q == 27959603)))) else (if q < 28061471 then (if q < 28003399 then (q == 27972134) else (q == 28003399)) else (if q < 28100803 then (q == 28061471) else (if q < 28161063 then (q == 28100803) else (q == 28161063))))) else (if q < 28366744 then (if q < 28272706 then (if q < 28252489 then (q == 28235740) else (q == 28252489)) else (if q < 28282051 then (q == 28272706) else (if q < 28344217 then (q == 28282051) else (q == 28344217)))) else (if q < 28491208 then (if q < 28404477 then (q == 28366744) else (if q < 28427004 then (q == 28404477) else (q == 28427004))) else (if q < 28500593 then (q == 28491208) else (if q < 28516120 then (q == 28500593) else (q == 28516120))))))) else (if q < 29152012 then (if q < 28845398 then (if q < 28709750 then (if q < 28568786 then (if q < 28555452 then (q == 28517342) else (q == 28555452)) else (if q < 28691100 then (q == 28568786) else (if q < 28707138 then (q == 28691100) else (q == 28707138)))) else (if q < 28778458 then (if q < 28717580 then (q == 28709750) else (q == 28717580)) else (if q < 28795207 then (q == 28778458) else (if q < 28831122 then (q == 28795207) else (q == 28831122))))) else (if q < 29017075 then (if q < 28938211 then (if q < 28908598 then (q == 28845398) else (q == 28908598)) else (if q < 28969476 then (q == 28938211) else (if q < 29000326 then (q == 28969476) else (q == 29000326)))) else (if q < 29073859 then (if q < 29022853 then (q == 29017075) else (if q < 29040279 then (q == 29022853) else (q == 29040279))) else (if q < 29077953 then (q == 29073859) else (if q < 29113191 then (q == 29077953) else (q == 29113191)))))) else (if q < 29416865 then (if q < 29264877 then (if q < 29174539 then (if q < 29173451 then (q == 29152012) else (q == 29173451)) else (if q < 29212213 then (q == 29174539) else (if q < 29248128 then (q == 29212213) else (q == 29248128)))) else (if q < 29283016 then (if q < 29266267 then (q == 29264877) else (q == 29266267)) else (if q < 29356605 then (q == 29283016) else (if q < 29391056 then (q == 29356605) else (q == 29391056))))) else (if q < 29525993 then (if q < 29451316 then (if q < 29441247 then (q == 29416865) else (q == 29441247)) else (if q < 29457285 then (q == 29451316) else (if q < 29501507 then (q == 29457285) else (q == 29501507)))) else (if q < 29657177 then (if q < 29542742 then (q == 29525993) else (if q < 29592933 then (q == 29542742) else (q == 29592933))) else (if q < 29683657 then (q == 29657177) else (if q < 29700406 then (q == 29683657) else (q == 29700406)))))))))) else (if q < 37013751 then (if q < 32962531 then (if q < 31229558 then (if q < 30464972 then (if q < 30029463 then (if q < 29885748 then (if q < 29734062 then (if q < 29729968 then (q == 29717437) else (q == 29729968)) else (if q < 29825488 then (q == 29734062) else (if q < 29868322 then (q == 29825488) else (q == 29868322)))) else (if q < 29939125 then (if q < 29920986 then (q == 29885748) else (q == 29920986)) else (if q < 29983152 then (q == 29939125) else (if q < 30012714 then (q == 29983152) else (q == 30012714))))) else (if q < 30249042 then (if q < 30155055 then (if q < 30043412 then (q == 30029463) else (q == 30043412)) else (if q < 30164400 then (q == 30155055) else (if q < 30198851 then (q == 30164400) else (q == 30198851)))) else (if q < 30330035 then (if q < 30313286 then (q == 30249042) else (q == 30313286)) else (if q < 30356515 then (q == 30330035) else (if q < 30417393 then (q == 30356515) else (q == 30417393)))))) else (if q < 30790947 then (if q < 30599929 then (if q < 30481597 then (if q < 30467584 then (q == 30464972) else (q == 30467584)) else (if q < 30484333 then (q == 30481597) else (if q < 30573449 then (q == 30484333) else (q == 30573449)))) else (if q < 30696045 then (if q < 30639261 then (q == 30599929) else (q == 30639261)) else (if q < 30712794 then (q == 30696045) else (if q < 30774909 then (q == 30712794) else (q == 30774909))))) else (if q < 31040850 then (if q < 30835787 then (if q < 30798113 then (q == 30790947) else (q == 30798113)) else (if q < 30905202 then (q == 30835787) else (if q < 30995540 then (q == 30905202) else (q == 30995540)))) else (if q < 31140442 then (if q < 31055800 then (q == 31040850) else (if q < 31080182 then (q == 31055800) else (q == 31080182))) else (if q < 31164928 then (q == 31140442) else (if q < 31215119 then (q == 31164928) else (q == 31215119))))))) else (if q < 31925651 then (if q < 31612317 then (if q < 31368903 then (if q < 31273405 then (if q < 31231868 then (q == 31229558) else (q == 31231868)) else (if q < 31323596 then (q == 31273405) else (if q < 31333665 then (q == 31323596) else (q == 31333665)))) else (if q < 31491896 then (if q < 31383856 then (q == 31368903) else (q == 31383856)) else (if q < 31508645 then (q == 31491896) else (if q < 31583322 then (q == 31508645) else (q == 31583322))))) else (if q < 31750671 then (if q < 31651649 then (if q < 31643582 then (q == 31612317) else (q == 31643582)) else (if q < 31696959 then (q == 31651649) else (if q < 31740986 then (q == 31696959) else (q == 31740986)))) else (if q < 31803335 then (if q < 31787297 then (q == 31750671) else (if q < 31801246 then (q == 31787297) else (q == 31801246))) else (if q < 31887977 then (q == 31803335) else (if q < 31912889 then (q == 31887977) else (q == 31912889)))))) else (if q < 32256180 then (if q < 32131391 then (if q < 31979705 then (if q < 31929514 then (q == 31925651) else (q == 31929514)) else (if q < 31996454 then (q == 31979705) else (if q < 32081200 then (q == 31996454) else (q == 32081200)))) else (if q < 32212384 then (if q < 32195635 then (q == 32131391) else (q == 32195635)) else (if q < 32238864 then (q == 32212384) else (if q < 32239431 then (q == 32238864) else (q == 32239431))))) else (if q < 32657258 then (if q < 32413844 then (if q < 32397095 then (q == 32256180) else (q == 32397095)) else (if q < 32474722 then (q == 32413844) else (if q < 32548781 then (q == 32474722) else (q == 32548781)))) else (if q < 32753374 then (if q < 32663036 then (q == 32657258) else (if q < 32679785 then (q == 32663036) else (q == 32679785))) else (if q < 32813634 then (q == 32753374) else (if q < 32868493 then (q == 32813634) else (q == 32868493)))))))) else (if q < 34720365 then (if q < 33687348 then (if q < 33373568 then (if q < 33222257 then (if q < 33031239 then (if q < 33022791 then (q == 32962531) else (q == 33022791)) else (if q < 33091499 then (q == 33031239) else (if q < 33130831 then (q == 33091499) else (q == 33130831)))) else (if q < 33282517 then (if q < 33251252 then (q == 33222257) else (q == 33251252)) else (if q < 33313367 then (q == 33282517) else (if q < 33335894 then (q == 33313367) else (q == 33335894))))) else (if q < 33508505 then (if q < 33390994 then (if q < 33374245 then (q == 33373568) else (q == 33374245)) else (if q < 33409483 then (q == 33390994) else (if q < 33426232 then (q == 33409483) else (q == 33426232)))) else (if q < 33579308 then (if q < 33525254 then (q == 33508505) else (if q < 33561169 then (q == 33525254) else (q == 33561169))) else (if q < 33618640 then (q == 33579308) else (if q < 33669646 then (q == 33618640) else (q == 33669646)))))) else (if q < 34047103 then (if q < 33839034 then (if q < 33754288 then (if q < 33704097 then (q == 33687348) else (q == 33704097)) else (if q < 33770326 then (q == 33754288) else (if q < 33808000 then (q == 33770326) else (q == 33808000)))) else (if q < 33970218 then (if q < 33878366 then (q == 33839034) else (q == 33878366)) else (if q < 33986843 then (q == 33970218) else (if q < 33996698 then (q == 33986843) else (q == 33996698))))) else (if q < 34279444 then (if q < 34121780 then (if q < 34121103 then (q == 34047103) else (q == 34121103)) else (if q < 34138529 then (q == 34121780) else (if q < 34181363 then (q == 34138529) else (q == 34181363)))) else (if q < 34464109 then (if q < 34296193 then (q == 34279444) else (if q < 34325755 then (q == 34296193) else (q == 34325755))) else (if q < 34626327 then (q == 34464109) else (if q < 34670174 then (q == 34626327) else (q == 34670174))))))) else (if q < 35636637 then (if q < 35255917 then (if q < 35009086 then (if q < 34780625 then (if q < 34730434 then (q == 34720365) else (q == 34730434)) else (if q < 34794638 then (q == 34780625) else (if q < 34952302 then (q == 34794638) else (q == 34952302)))) else (if q < 35147440 then (if q < 35013180 then (q == 35009086) else (q == 35013180)) else (if q < 35148828 then (q == 35147440) else (if q < 35218243 then (q == 35148828) else (q == 35218243))))) else (if q < 35393223 then (if q < 35308581 then (if q < 35291832 then (q == 35255917) else (q == 35291832)) else (if q < 35326283 then (q == 35308581) else (if q < 35376474 then (q == 35326283) else (q == 35376474)))) else (if q < 35565834 then (if q < 35477969 then (q == 35393223) else (if q < 35528160 then (q == 35477969) else (q == 35528160))) else (if q < 35569697 then (q == 35565834) else (if q < 35586446 then (q == 35569697) else (q == 35586446)))))) else (if q < 36221943 then (if q < 35912026 then (if q < 35760715 then (if q < 35744677 then (q == 35636637) else (q == 35744677)) else (if q < 35804937 then (q == 35760715) else (if q < 35896363 then (q == 35804937) else (q == 35896363)))) else (if q < 36003452 then (if q < 35964690 then (q == 35912026) else (q == 35964690)) else (if q < 36054027 then (q == 36003452) else (if q < 36063712 then (q == 36054027) else (q == 36063712))))) else (if q < 36552472 then (if q < 36242555 then (if q < 36238692 then (q == 36221943) else (q == 36238692)) else (if q < 36292746 then (q == 36242555) else (if q < 36508676 then (q == 36292746) else (q == 36508676)))) else (if q < 36771014 then (if q < 36659561 then (q == 36552472) else (if q < 36710136 then (q == 36659561) else (q == 36710136))) else (if q < 36787763 then (q == 36771014) else (if q < 36976077 then (q == 36787763) else (q == 36976077))))))))) else (if q < 42282396 then (if q < 39460481 then (if q < 37969355 then (if q < 37535298 then (if q < 37275572 then (if q < 37204769 then (if q < 37066415 then (q == 37013751) else (q == 37066415)) else (if q < 37208632 then (q == 37204769) else (if q < 37258823 then (q == 37208632) else (q == 37258823)))) else (if q < 37383612 then (if q < 37344280 then (q == 37275572) else (q == 37344280)) else (if q < 37443872 then (q == 37383612) else (if q < 37518549 then (q == 37443872) else (q == 37518549))))) else (if q < 37722524 then (if q < 37669860 then (if q < 37627026 then (q == 37535298) else (q == 37627026)) else (if q < 37686609 then (q == 37669860) else (if q < 37687286 then (q == 37686609) else (q == 37687286)))) else (if q < 37821546 then (if q < 37761286 then (q == 37722524) else (q == 37761286)) else (if q < 37860878 then (q == 37821546) else (if q < 37931681 then (q == 37860878) else (q == 37931681)))))) else (if q < 38592485 then (if q < 38283135 then (if q < 38104292 then (if q < 38000389 then (q == 37969355) else (q == 38000389)) else (if q < 38121041 then (q == 38104292) else (if q < 38191407 then (q == 38121041) else (q == 38191407)))) else (if q < 38417395 then (if q < 38299884 then (q == 38283135) else (q == 38299884)) else (if q < 38434144 then (q == 38417395) else (if q < 38434821 then (q == 38434144) else (q == 38434821))))) else (if q < 38983215 then (if q < 38716890 then (if q < 38652686 then (q == 38592485) else (q == 38652686)) else (if q < 38777150 then (q == 38716890) else (if q < 38966466 then (q == 38777150) else (q == 38966466)))) else (if q < 39308795 then (if q < 39033406 then (q == 38983215) else (if q < 39265961 then (q == 39033406) else (q == 39265961))) else (if q < 39326221 then (q == 39308795) else (if q < 39400221 then (q == 39326221) else (q == 39400221))))))) else (if q < 41023795 then (if q < 39922070 then (if q < 39689515 then (if q < 39568958 then (if q < 39552209 then (q == 39460481) else (q == 39552209)) else (if q < 39604873 then (q == 39568958) else (if q < 39639324 then (q == 39604873) else (q == 39639324)))) else (if q < 39743227 then (if q < 39727189 then (q == 39689515) else (q == 39727189)) else (if q < 39878875 then (q == 39743227) else (if q < 39882738 then (q == 39878875) else (q == 39882738))))) else (if q < 40225067 then (if q < 40057718 then (if q < 40056330 then (q == 39922070) else (q == 40056330)) else (if q < 40073756 then (q == 40057718) else (if q < 40164807 then (q == 40073756) else (q == 40164807)))) else (if q < 40474724 then (if q < 40299744 then (q == 40225067) else (if q < 40316493 then (q == 40299744) else (q == 40316493))) else (if q < 40534984 then (q == 40474724) else (if q < 40972602 then (q == 40534984) else (q == 40972602)))))) else (if q < 41679904 then (if q < 41501061 then (if q < 41191144 then (if q < 41084055 then (q == 41023795) else (q == 41084055)) else (if q < 41326792 then (q == 41191144) else (if q < 41366124 then (q == 41326792) else (q == 41366124)))) else (if q < 41521673 then (if q < 41517810 then (q == 41501061) else (q == 41517810)) else (if q < 41571864 then (q == 41521673) else (if q < 41609538 then (q == 41571864) else (q == 41609538))))) else (if q < 41940067 then (if q < 41831590 then (if q < 41696653 then (q == 41679904) else (q == 41696653)) else (if q < 41922641 then (q == 41831590) else (if q < 41938679 then (q == 41922641) else (q == 41938679)))) else (if q < 42113659 then (if q < 41982901 then (q == 41940067) else (if q < 42074327 then (q == 41982901) else (q == 42074327))) else (if q < 42173919 then (q == 42113659) else (if q < 42265647 then (q == 42173919) else (q == 42265647)))))))) else (if q < 46251720 then (if q < 44040230 then (if q < 43279507 then (if q < 42948978 then (if q < 42417333 then (if q < 42357073 then (q == 42282396) else (q == 42357073)) else (if q < 42596176 then (q == 42417333) else (if q < 42730436 then (q == 42596176) else (q == 42730436)))) else (if q < 43013182 then (if q < 42965727 then (q == 42948978) else (q == 42965727)) else (if q < 43029931 then (q == 43013182) else (if q < 43248473 then (q == 43029931) else (q == 43248473))))) else (if q < 43696513 then (if q < 43562253 then (if q < 43561576 then (q == 43279507) else (q == 43561576)) else (if q < 43579002 then (q == 43562253) else (if q < 43621836 then (q == 43579002) else (q == 43621836)))) else (if q < 43865250 then (if q < 43713262 then (q == 43696513) else (if q < 43804990 then (q == 43713262) else (q == 43804990))) else (if q < 43904582 then (q == 43865250) else (if q < 43996008 then (q == 43904582) else (q == 43996008)))))) else (if q < 45336836 then (if q < 44477848 then (if q < 44235111 then (if q < 44056268 then (q == 44040230) else (q == 44056268)) else (if q < 44369371 then (q == 44235111) else (if q < 44461099 then (q == 44369371) else (q == 44461099)))) else (if q < 44652117 then (if q < 44612785 then (q == 44477848) else (q == 44612785)) else (if q < 44787765 then (q == 44652117) else (if q < 45006307 then (q == 44787765) else (q == 45006307))))) else (if q < 45753842 then (if q < 45504185 then (if q < 45443925 then (q == 45336836) else (q == 45443925)) else (if q < 45662416 then (q == 45504185) else (if q < 45679165 then (q == 45662416) else (q == 45679165)))) else (if q < 45992945 then (if q < 45814102 then (q == 45753842) else (if q < 45922579 then (q == 45814102) else (q == 45922579))) else (if q < 46100034 then (q == 45992945) else (if q < 46235682 then (q == 46100034) else (q == 46235682))))))) else (if q < 48965158 then (if q < 47561514 then (if q < 46670114 then (if q < 46426700 then (if q < 46409951 then (q == 46251720) else (q == 46409951)) else (if q < 46518428 then (q == 46426700) else (if q < 46578688 then (q == 46518428) else (q == 46578688)))) else (if q < 47262019 then (if q < 47201759 then (q == 46670114) else (q == 47201759)) else (if q < 47326223 then (q == 47262019) else (if q < 47544765 then (q == 47326223) else (q == 47544765))))) else (if q < 48118031 then (if q < 47874617 then (if q < 47857868 then (q == 47561514) else (q == 47857868)) else (if q < 47875294 then (q == 47874617) else (if q < 48009554 then (q == 47875294) else (q == 48009554)))) else (if q < 48292300 then (if q < 48157363 then (q == 48118031) else (if q < 48217623 then (q == 48157363) else (q == 48217623))) else (if q < 48309049 then (q == 48292300) else (if q < 48774140 then (q == 48309049) else (q == 48774140)))))) else (if q < 51514800 then (if q < 49975457 then (if q < 49740217 then (if q < 49319348 then (q == 48965158) else (q == 49319348)) else (if q < 49756966 then (q == 49740217) else (if q < 49915197 then (q == 49756966) else (q == 49915197)))) else (if q < 50413075 then (if q < 50066883 then (q == 49975457) else (q == 50066883)) else (if q < 50722992 then (q == 50413075) else (if q < 50831469 then (q == 50722992) else (q == 50831469))))) else (if q < 52470404 then (if q < 51857806 then (if q < 51797546 then (q == 51514800) else (q == 51797546)) else (if q < 52170909 then (q == 51857806) else (if q < 52453655 then (q == 52170909) else (q == 52453655)))) else (if q < 54228238 then (if q < 52605341 then (q == 52470404) else (if q < 54053258 then (q == 52605341) else (q == 54053258))) else (if q < 56110587 then (q == 54228238) else (if q < 56766696 then (q == 56110587) else (q == 56766696)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 143873082 21098794 hit4) (upCost.drop 0) 4 55911448 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 29) 3 56766696 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 29) 2 42794815 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 28) 3 56766696 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 29) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 29) 3 56766696 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 28) 2 42816734 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 27) 3 56766696 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 28) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 28) 3 56766696 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 27) 2 42829178 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 26) 3 56766696 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 27) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 27) 3 56766696 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 26) 2 42873144 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 25) 3 56766696 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 26) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 26) 3 56766696 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 25) 2 42908595 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 24) 3 56766696 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 25) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 25) 3 56766696 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 24) 2 42972278 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 23) 3 56766696 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 24) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 24) 3 56766696 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 23) 2 43079724 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 22) 3 56766696 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 23) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 23) 3 56766696 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 22) 2 43144437 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 21) 3 56766696 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 22) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 22) 3 56766696 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 21) 2 43179814 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 20) 3 56766696 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 21) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 21) 3 56766696 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 20) 2 43257017 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 19) 3 56766696 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 20) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 20) 3 56766696 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 19) 2 43299011 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 18) 3 56766696 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 19) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 19) 3 56766696 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 18) 2 43390216 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 17) 3 56766696 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 18) 3 56766696 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 18) 3 56766696 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 17) 2 43794788 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 16) 3 56766696 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 17) 3 56766696 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 17) 3 56766696 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 16) 2 43937935 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 15) 3 56766696 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 16) 3 56766696 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 16) 3 56766696 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 15) 2 44178666 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 14) 3 56766696 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 15) 3 56766696 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 15) 3 56766696 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 14) 2 44266273 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 13) 3 56766696 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 14) 3 56766696 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 14) 3 56766696 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 13) 2 44764537 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 12) 3 56766696 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 13) 3 56766696 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 13) 3 56766696 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 12) 2 44877042 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 11) 3 56766696 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 12) 3 56766696 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 12) 3 56766696 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 11) 2 45242407 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 10) 3 56766696 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 11) 3 56766696 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 11) 3 56766696 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 10) 2 45652151 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 9) 3 56766696 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 10) 3 56766696 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 10) 3 56766696 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 10) 2 45951670 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 10) 1 34837125 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 9) 2 45951670 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 10) 2 45951670 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 10) 2 45951670 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 8) 3 56766696 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 9) 3 56766696 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 9) 3 56766696 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 10) 2 46443123 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 10) 1 35328578 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 9) 2 46443123 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 10) 2 46443123 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 10) 2 46443123 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 9) 1 35628097 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 8) 2 46443123 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 9) 2 46443123 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 9) 2 46443123 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 7) 3 56766696 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 8) 3 56766696 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 8) 3 56766696 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 10) 2 46988459 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 10) 1 35873914 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 9) 2 46988459 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 10) 2 46988459 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 10) 2 46988459 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 9) 1 36173433 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 8) 2 46988459 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 9) 2 46988459 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 9) 2 46988459 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 8) 1 36664886 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 7) 2 46988459 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 8) 2 46988459 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 8) 2 46988459 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 6) 3 56766696 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 7) 3 56766696 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 7) 3 56766696 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 10) 2 47182865 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 10) 1 36068320 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 9) 2 47182865 9583831 = false := by
  change scan (hit4) (11114545 :: downCost.drop 10) 2 47182865 9583831 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 10) 2 47182865 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 9) 1 36367839 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 8) 2 47182865 9583831 = false := by
  change scan (hit4) (10815026 :: downCost.drop 9) 2 47182865 9583831 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 9) 2 47182865 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 8) 1 36859292 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 7) 2 47182865 9583831 = false := by
  change scan (hit4) (10323573 :: downCost.drop 8) 2 47182865 9583831 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 8) 2 47182865 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 7) 1 37404628 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 6) 2 47182865 9583831 = false := by
  change scan (hit4) (9778237 :: downCost.drop 7) 2 47182865 9583831 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 7) 2 47182865 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 5) 3 56766696 0 = false := by
  change scan (hit4) (9583831 :: downCost.drop 6) 3 56766696 0 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 6) 3 56766696 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 10) 2 48256116 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 10) 1 37141571 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 9) 2 48256116 8510580 = false := by
  change scan (hit4) (11114545 :: downCost.drop 10) 2 48256116 8510580 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 10) 2 48256116 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 9) 1 37441090 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 8) 2 48256116 8510580 = false := by
  change scan (hit4) (10815026 :: downCost.drop 9) 2 48256116 8510580 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 9) 2 48256116 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 8) 1 37932543 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 7) 2 48256116 8510580 = false := by
  change scan (hit4) (10323573 :: downCost.drop 8) 2 48256116 8510580 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 8) 2 48256116 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 7) 1 38477879 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 6) 2 48256116 8510580 = false := by
  change scan (hit4) (9778237 :: downCost.drop 7) 2 48256116 8510580 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 7) 2 48256116 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 6) 1 38672285 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 5) 2 48256116 8510580 = false := by
  change scan (hit4) (9583831 :: downCost.drop 6) 2 48256116 8510580 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 6) 2 48256116 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 4) 3 56766696 0 = false := by
  change scan (hit4) (8510580 :: downCost.drop 5) 3 56766696 0 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 5) 3 56766696 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 10) 2 48492052 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 10) 1 37377507 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 9) 2 48492052 8274644 = false := by
  change scan (hit4) (11114545 :: downCost.drop 10) 2 48492052 8274644 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 10) 2 48492052 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 9) 1 37677026 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 8) 2 48492052 8274644 = false := by
  change scan (hit4) (10815026 :: downCost.drop 9) 2 48492052 8274644 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 9) 2 48492052 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 8) 1 38168479 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 7) 2 48492052 8274644 = false := by
  change scan (hit4) (10323573 :: downCost.drop 8) 2 48492052 8274644 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 8) 2 48492052 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 7) 1 38713815 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 6) 2 48492052 8274644 = false := by
  change scan (hit4) (9778237 :: downCost.drop 7) 2 48492052 8274644 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 7) 2 48492052 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 6) 1 38908221 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 5) 2 48492052 8274644 = false := by
  change scan (hit4) (9583831 :: downCost.drop 6) 2 48492052 8274644 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 6) 2 48492052 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 5) 1 39981472 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 4) 2 48492052 8274644 = false := by
  change scan (hit4) (8510580 :: downCost.drop 5) 2 48492052 8274644 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 5) 2 48492052 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 3) 3 56766696 0 = false := by
  change scan (hit4) (8274644 :: downCost.drop 4) 3 56766696 0 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 4) 3 56766696 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 10) 2 48986429 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 10) 1 37871884 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 9) 2 48986429 7780267 = false := by
  change scan (hit4) (11114545 :: downCost.drop 10) 2 48986429 7780267 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 10) 2 48986429 7780267
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 9) 1 38171403 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 8) 2 48986429 7780267 = false := by
  change scan (hit4) (10815026 :: downCost.drop 9) 2 48986429 7780267 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 9) 2 48986429 7780267
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 8) 1 38662856 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 7) 2 48986429 7780267 = false := by
  change scan (hit4) (10323573 :: downCost.drop 8) 2 48986429 7780267 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 8) 2 48986429 7780267
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 7) 1 39208192 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 6) 2 48986429 7780267 = false := by
  change scan (hit4) (9778237 :: downCost.drop 7) 2 48986429 7780267 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 7) 2 48986429 7780267
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 6) 1 39402598 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 5) 2 48986429 7780267 = false := by
  change scan (hit4) (9583831 :: downCost.drop 6) 2 48986429 7780267 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 6) 2 48986429 7780267
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 5) 1 40475849 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 4) 2 48986429 7780267 = false := by
  change scan (hit4) (8510580 :: downCost.drop 5) 2 48986429 7780267 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 5) 2 48986429 7780267
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 4) 1 40711785 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 3) 2 48986429 7780267 = false := by
  change scan (hit4) (8274644 :: downCost.drop 4) 2 48986429 7780267 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 4) 2 48986429 7780267
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 2) 3 56766696 0 = false := by
  change scan (hit4) (7780267 :: downCost.drop 3) 3 56766696 0 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 3) 3 56766696 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 10) 2 49245182 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 10) 1 38130637 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 9) 2 49245182 7521514 = false := by
  change scan (hit4) (11114545 :: downCost.drop 10) 2 49245182 7521514 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 10) 2 49245182 7521514
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 9) 1 38430156 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 8) 2 49245182 7521514 = false := by
  change scan (hit4) (10815026 :: downCost.drop 9) 2 49245182 7521514 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 9) 2 49245182 7521514
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 8) 1 38921609 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 7) 2 49245182 7521514 = false := by
  change scan (hit4) (10323573 :: downCost.drop 8) 2 49245182 7521514 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 8) 2 49245182 7521514
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 7) 1 39466945 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 6) 2 49245182 7521514 = false := by
  change scan (hit4) (9778237 :: downCost.drop 7) 2 49245182 7521514 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 7) 2 49245182 7521514
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 6) 1 39661351 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 5) 2 49245182 7521514 = false := by
  change scan (hit4) (9583831 :: downCost.drop 6) 2 49245182 7521514 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 6) 2 49245182 7521514
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 5) 1 40734602 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 4) 2 49245182 7521514 = false := by
  change scan (hit4) (8510580 :: downCost.drop 5) 2 49245182 7521514 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 5) 2 49245182 7521514
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 4) 1 40970538 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 3) 2 49245182 7521514 = false := by
  change scan (hit4) (8274644 :: downCost.drop 4) 2 49245182 7521514 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 4) 2 49245182 7521514
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 3) 1 41464915 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 2) 2 49245182 7521514 = false := by
  change scan (hit4) (7780267 :: downCost.drop 3) 2 49245182 7521514 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 3) 2 49245182 7521514
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 1) 3 56766696 0 = false := by
  change scan (hit4) (7521514 :: downCost.drop 2) 3 56766696 0 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 2) 3 56766696 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 10) 2 50969683 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 10) 1 39855138 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 9) 2 50969683 5797013 = false := by
  change scan (hit4) (11114545 :: downCost.drop 10) 2 50969683 5797013 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 10) 2 50969683 5797013
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 9) 1 40154657 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 8) 2 50969683 5797013 = false := by
  change scan (hit4) (10815026 :: downCost.drop 9) 2 50969683 5797013 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 9) 2 50969683 5797013
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 8) 1 40646110 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 7) 2 50969683 5797013 = false := by
  change scan (hit4) (10323573 :: downCost.drop 8) 2 50969683 5797013 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 8) 2 50969683 5797013
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 7) 1 41191446 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 6) 2 50969683 5797013 = false := by
  change scan (hit4) (9778237 :: downCost.drop 7) 2 50969683 5797013 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 7) 2 50969683 5797013
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 6) 1 41385852 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 5) 2 50969683 5797013 = false := by
  change scan (hit4) (9583831 :: downCost.drop 6) 2 50969683 5797013 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 6) 2 50969683 5797013
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 5) 1 42459103 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 4) 2 50969683 5797013 = false := by
  change scan (hit4) (8510580 :: downCost.drop 5) 2 50969683 5797013 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 5) 2 50969683 5797013
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 4) 1 42695039 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 3) 2 50969683 5797013 = false := by
  change scan (hit4) (8274644 :: downCost.drop 4) 2 50969683 5797013 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 4) 2 50969683 5797013
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 3) 1 43189416 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 2) 2 50969683 5797013 = false := by
  change scan (hit4) (7780267 :: downCost.drop 3) 2 50969683 5797013 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 3) 2 50969683 5797013
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 2) 1 43448169 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 1) 2 50969683 5797013 = false := by
  change scan (hit4) (7521514 :: downCost.drop 2) 2 50969683 5797013 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 2) 2 50969683 5797013
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 56766696 0 = false := by
  change scan (hit4) (5797013 :: downCost.drop 1) 3 56766696 0 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 1) 3 56766696 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143873082 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143873082 77010242 3 4 21098794 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([5797013,7521514,7780267] : List ℕ).toFinset downCost.toFinset 3 7780267 21098794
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := SparseExchangePoints.answer
