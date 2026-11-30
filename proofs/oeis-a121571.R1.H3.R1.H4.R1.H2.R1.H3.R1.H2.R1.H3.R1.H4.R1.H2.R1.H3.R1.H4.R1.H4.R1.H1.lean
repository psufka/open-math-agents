import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 145918307+74965017 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 31345769 then (if q < 26995054 then (if q < 25254051 then (if q < 24416643 then (if q < 23971769 then (if q < 23806134 then (if q < 23689700 then (if q < 23671197 then (q == 23580859) else (if q < 23685146 then (q == 23671197) else (q == 23685146))) else (if q < 23732545 then (if q < 23731457 then (q == 23689700) else (q == 23731457)) else (if q < 23796789 then (q == 23732545) else (q == 23796789)))) else (if q < 23840585 then (if q < 23820794 then (q == 23806134) else (if q < 23822883 then (q == 23820794) else (q == 23822883))) else (if q < 23907525 then (if q < 23890776 then (q == 23840585) else (q == 23890776)) else (if q < 23932437 then (q == 23907525) else (q == 23932437))))) else (if q < 24126067 then (if q < 24015675 then (if q < 23985103 then (q == 23971769) else (if q < 23998249 then (q == 23985103) else (q == 23998249))) else (if q < 24106706 then (if q < 24032029 then (q == 24015675) else (q == 24032029)) else (if q < 24123455 then (q == 24106706) else (q == 24123455)))) else (if q < 24258412 then (if q < 24215183 then (if q < 24149935 then (q == 24126067) else (q == 24149935)) else (if q < 24241663 then (q == 24215183) else (q == 24241663))) else (if q < 24354528 then (if q < 24275443 then (q == 24258412) else (q == 24275443)) else (if q < 24414788 then (q == 24354528) else (q == 24414788)))))) else (if q < 24871292 then (if q < 24588546 then (if q < 24456596 then (if q < 24432681 then (q == 24416643) else (if q < 24439847 then (q == 24432681) else (q == 24439847))) else (if q < 24478992 then (if q < 24476903 then (q == 24456596) else (q == 24476903)) else (if q < 24568329 then (q == 24478992) else (q == 24568329)))) else (if q < 24742844 then (if q < 24682584 then (if q < 24641212 then (q == 24588546) else (q == 24641212)) else (if q < 24697534 then (q == 24682584) else (q == 24697534))) else (if q < 24782176 then (if q < 24779564 then (q == 24742844) else (q == 24779564)) else (if q < 24833182 then (q == 24782176) else (q == 24833182))))) else (if q < 25022978 then (if q < 24914521 then (if q < 24873602 then (q == 24871292) else (if q < 24888041 then (q == 24873602) else (q == 24888041))) else (if q < 24975399 then (if q < 24933862 then (q == 24914521) else (q == 24933862)) else (if q < 25010637 then (q == 24975399) else (q == 25010637)))) else (if q < 25112705 then (if q < 25028063 then (if q < 25025590 then (q == 25022978) else (q == 25025590)) else (if q < 25042339 then (q == 25028063) else (q == 25042339))) else (if q < 25162323 then (if q < 25150379 then (q == 25112705) else (q == 25150379)) else (if q < 25224438 then (q == 25162323) else (q == 25224438))))))) else (if q < 26055578 then (if q < 25571372 then (if q < 25429031 then (if q < 25302065 then (if q < 25270800 then (q == 25254051) else (if q < 25285316 then (q == 25270800) else (q == 25285316))) else (if q < 25355442 then (if q < 25338693 then (q == 25302065) else (q == 25338693)) else (if q < 25356119 then (q == 25355442) else (q == 25356119)))) else (if q < 25489291 then (if q < 25445069 then (if q < 25442980 then (q == 25429031) else (q == 25442980)) else (if q < 25459729 then (q == 25445069) else (q == 25459729))) else (if q < 25529711 then (if q < 25490379 then (q == 25489291) else (q == 25490379)) else (if q < 25554623 then (q == 25529711) else (q == 25554623))))) else (if q < 25789874 then (if q < 25698448 then (if q < 25580717 then (q == 25571372) else (if q < 25638188 then (q == 25580717) else (q == 25638188))) else (if q < 25773125 then (if q < 25722934 then (q == 25698448) else (q == 25722934)) else (if q < 25773509 then (q == 25773125) else (q == 25773509)))) else (if q < 25914378 then (if q < 25880598 then (if q < 25854118 then (q == 25789874) else (q == 25854118)) else (if q < 25897914 then (q == 25880598) else (q == 25897914))) else (if q < 25958174 then (if q < 25926909 then (q == 25914378) else (q == 25926909)) else (if q < 26016246 then (q == 25958174) else (q == 26016246)))))) else (if q < 26523561 then (if q < 26321519 then (if q < 26207264 then (if q < 26115838 then (q == 26055578) else (if q < 26190515 then (q == 26115838) else (q == 26190515))) else (if q < 26236826 then (if q < 26227481 then (q == 26207264) else (q == 26227481)) else (if q < 26298992 then (q == 26236826) else (q == 26298992)))) else (if q < 26455368 then (if q < 26381779 then (if q < 26359252 then (q == 26321519) else (q == 26359252)) else (if q < 26445983 then (q == 26381779) else (q == 26445983))) else (if q < 26472117 then (if q < 26470895 then (q == 26455368) else (q == 26470895)) else (if q < 26510227 then (q == 26472117) else (q == 26510227))))) else (if q < 26785897 then (if q < 26664525 then (if q < 26645875 then (q == 26523561) else (if q < 26661913 then (q == 26645875) else (q == 26661913))) else (if q < 26733233 then (if q < 26672355 then (q == 26664525) else (q == 26672355)) else (if q < 26749982 then (q == 26733233) else (q == 26749982)))) else (if q < 26924251 then (if q < 26863373 then (if q < 26800173 then (q == 26785897) else (q == 26800173)) else (if q < 26892986 then (q == 26863373) else (q == 26892986))) else (if q < 26971850 then (if q < 26955101 then (q == 26924251) else (q == 26955101)) else (if q < 26977628 then (q == 26971850) else (q == 26977628)))))))) else (if q < 28995625 then (if q < 27840523 then (if q < 27396022 then (if q < 27166988 then (if q < 27067966 then (if q < 27028634 then (q == 26995054) else (if q < 27032728 then (q == 27028634) else (q == 27032728))) else (if q < 27128226 then (if q < 27106787 then (q == 27067966) else (q == 27106787)) else (if q < 27129314 then (q == 27128226) else (q == 27129314)))) else (if q < 27237791 then (if q < 27219652 then (if q < 27202903 then (q == 27166988) else (q == 27202903)) else (if q < 27221042 then (q == 27219652) else (q == 27221042))) else (if q < 27345831 then (if q < 27311380 then (q == 27237791) else (q == 27311380)) else (if q < 27371640 then (q == 27345831) else (q == 27371640))))) else (if q < 27611952 then (if q < 27456282 then (if q < 27406091 then (q == 27396022) else (if q < 27412060 then (q == 27406091) else (q == 27412060))) else (if q < 27497517 then (if q < 27480768 then (q == 27456282) else (q == 27480768)) else (if q < 27547708 then (q == 27497517) else (q == 27547708)))) else (if q < 27684743 then (if q < 27655181 then (if q < 27638432 then (q == 27611952) else (q == 27638432)) else (if q < 27672212 then (q == 27655181) else (q == 27672212))) else (if q < 27780263 then (if q < 27688837 then (q == 27684743) else (q == 27688837)) else (if q < 27823097 then (q == 27780263) else (q == 27823097)))))) else (if q < 28419747 then (if q < 28109830 then (if q < 27937927 then (if q < 27875761 then (q == 27840523) else (if q < 27893900 then (q == 27875761) else (q == 27893900))) else (if q < 27984238 then (if q < 27967489 then (q == 27937927) else (q == 27967489)) else (if q < 27998187 then (q == 27984238) else (q == 27998187)))) else (if q < 28268061 then (if q < 28153626 then (if q < 28119175 then (q == 28109830) else (q == 28119175)) else (if q < 28203817 then (q == 28153626) else (q == 28203817))) else (if q < 28311290 then (if q < 28284810 then (q == 28268061) else (q == 28284810)) else (if q < 28372168 then (q == 28311290) else (q == 28372168))))) else (if q < 28650820 then (if q < 28439108 then (if q < 28422359 then (q == 28419747) else (if q < 28436372 then (q == 28422359) else (q == 28436372))) else (if q < 28554704 then (if q < 28528224 then (q == 28439108) else (q == 28528224)) else (if q < 28594036 then (q == 28554704) else (q == 28594036)))) else (if q < 28752888 then (if q < 28729684 then (if q < 28667569 then (q == 28650820) else (q == 28667569)) else (if q < 28745722 then (q == 28729684) else (q == 28745722))) else (if q < 28859977 then (if q < 28790562 then (q == 28752888) else (q == 28790562)) else (if q < 28950315 then (q == 28859977) else (q == 28950315))))))) else (if q < 29951229 then (if q < 29538097 then (if q < 29186643 then (if q < 29095217 then (if q < 29010575 then (q == 28995625) else (if q < 29034957 then (q == 29010575) else (q == 29034957))) else (if q < 29169894 then (if q < 29119703 then (q == 29095217) else (q == 29119703)) else (if q < 29184333 then (q == 29169894) else (q == 29184333)))) else (if q < 29323678 then (if q < 29278371 then (if q < 29228180 then (q == 29186643) else (q == 29228180)) else (if q < 29288440 then (q == 29278371) else (q == 29288440))) else (if q < 29446671 then (if q < 29338631 then (q == 29323678) else (q == 29338631)) else (if q < 29463420 then (q == 29446671) else (q == 29463420))))) else (if q < 29742072 then (if q < 29606424 then (if q < 29567092 then (q == 29538097) else (if q < 29598357 then (q == 29567092) else (q == 29598357))) else (if q < 29695761 then (if q < 29651734 then (q == 29606424) else (q == 29651734)) else (if q < 29705446 then (q == 29695761) else (q == 29705446)))) else (if q < 29867664 then (if q < 29758110 then (if q < 29756021 then (q == 29742072) else (q == 29756021)) else (if q < 29842752 then (q == 29758110) else (q == 29842752))) else (if q < 29884289 then (if q < 29880426 then (q == 29867664) else (q == 29880426)) else (if q < 29934480 then (q == 29884289) else (q == 29934480)))))) else (if q < 30708149 then (if q < 30210955 then (if q < 30150410 then (if q < 30035975 then (q == 29951229) else (if q < 30086166 then (q == 30035975) else (q == 30086166))) else (if q < 30193639 then (if q < 30167159 then (q == 30150410) else (q == 30167159)) else (if q < 30194206 then (q == 30193639) else (q == 30194206)))) else (if q < 30503556 then (if q < 30368619 then (if q < 30351870 then (q == 30210955) else (q == 30351870)) else (if q < 30429497 then (q == 30368619) else (q == 30429497))) else (if q < 30617811 then (if q < 30612033 then (q == 30503556) else (q == 30612033)) else (if q < 30634560 then (q == 30617811) else (q == 30634560))))) else (if q < 31085606 then (if q < 30917306 then (if q < 30768409 then (q == 30708149) else (if q < 30823268 then (q == 30768409) else (q == 30823268))) else (if q < 30986014 then (if q < 30977566 then (q == 30917306) else (q == 30977566)) else (if q < 31046274 then (q == 30986014) else (q == 31046274)))) else (if q < 31268142 then (if q < 31206027 then (if q < 31177032 then (q == 31085606) else (q == 31177032)) else (if q < 31237292 then (q == 31206027) else (q == 31237292))) else (if q < 31328343 then (if q < 31290669 then (q == 31268142) else (q == 31290669)) else (if q < 31329020 then (q == 31328343) else (q == 31329020))))))))) else (if q < 37681964 then (if q < 34008802 then (if q < 32624949 then (if q < 31793809 then (if q < 31573415 then (if q < 31463280 then (if q < 31364258 then (q == 31345769) else (if q < 31381007 then (q == 31364258) else (q == 31381007))) else (if q < 31515944 then (if q < 31480029 then (q == 31463280) else (q == 31480029)) else (if q < 31534083 then (q == 31515944) else (q == 31534083)))) else (if q < 31658872 then (if q < 31624421 then (q == 31573415) else (if q < 31642123 then (q == 31624421) else (q == 31642123))) else (if q < 31725101 then (if q < 31709063 then (q == 31658872) else (q == 31709063)) else (if q < 31762775 then (q == 31725101) else (q == 31762775))))) else (if q < 32076555 then (if q < 31941618 then (if q < 31833141 then (q == 31793809) else (if q < 31924993 then (q == 31833141) else (q == 31924993))) else (if q < 32001878 then (if q < 31951473 then (q == 31941618) else (q == 31951473)) else (if q < 32075878 then (q == 32001878) else (q == 32075878)))) else (if q < 32250968 then (if q < 32136138 then (if q < 32093304 then (q == 32076555) else (q == 32093304)) else (if q < 32234219 then (q == 32136138) else (q == 32234219))) else (if q < 32418884 then (if q < 32280530 then (q == 32250968) else (q == 32280530)) else (if q < 32581102 then (q == 32418884) else (q == 32581102)))))) else (if q < 33331249 then (if q < 32967955 then (if q < 32735400 then (if q < 32675140 then (q == 32624949) else (if q < 32685209 then (q == 32675140) else (q == 32685209))) else (if q < 32907077 then (if q < 32749413 then (q == 32735400) else (q == 32749413)) else (if q < 32963861 then (q == 32907077) else (q == 32963861)))) else (if q < 33210692 then (if q < 33103603 then (if q < 33102215 then (q == 32967955) else (q == 33102215)) else (if q < 33173018 then (q == 33103603) else (q == 33173018))) else (if q < 33263356 then (if q < 33246607 then (q == 33210692) else (q == 33246607)) else (if q < 33281058 then (q == 33263356) else (q == 33281058))))) else (if q < 33591412 then (if q < 33482935 then (if q < 33347998 then (q == 33331249) else (if q < 33432744 then (q == 33347998) else (q == 33432744))) else (if q < 33524472 then (if q < 33520609 then (q == 33482935) else (q == 33520609)) else (if q < 33541221 then (q == 33524472) else (q == 33541221)))) else (if q < 33851138 then (if q < 33715490 then (if q < 33699452 then (q == 33591412) else (q == 33699452)) else (if q < 33759712 then (q == 33715490) else (q == 33759712))) else (if q < 33919465 then (if q < 33866801 then (q == 33851138) else (q == 33866801)) else (if q < 33958227 then (q == 33919465) else (q == 33958227))))))) else (if q < 35776321 then (if q < 35159544 then (if q < 34507247 then (if q < 34193467 then (if q < 34018487 then (q == 34008802) else (if q < 34176718 then (q == 34018487) else (q == 34176718))) else (if q < 34247521 then (if q < 34197330 then (q == 34193467) else (q == 34197330)) else (if q < 34463451 then (q == 34247521) else (q == 34463451)))) else (if q < 34742538 then (if q < 34664911 then (if q < 34614336 then (q == 34507247) else (q == 34614336)) else (if q < 34725789 then (q == 34664911) else (q == 34725789))) else (if q < 34968526 then (if q < 34930852 then (q == 34742538) else (q == 34930852)) else (if q < 35021190 then (q == 34968526) else (q == 35021190))))) else (if q < 35473324 then (if q < 35230347 then (if q < 35163407 then (q == 35159544) else (if q < 35213598 then (q == 35163407) else (q == 35213598))) else (if q < 35338387 then (if q < 35299055 then (q == 35230347) else (q == 35299055)) else (if q < 35398647 then (q == 35338387) else (q == 35398647)))) else (if q < 35641384 then (if q < 35581801 then (if q < 35490073 then (q == 35473324) else (q == 35490073)) else (if q < 35624635 then (q == 35581801) else (q == 35624635))) else (if q < 35677299 then (if q < 35642061 then (q == 35641384) else (q == 35642061)) else (if q < 35716061 then (q == 35677299) else (q == 35716061)))))) else (if q < 36671665 then (if q < 36146182 then (if q < 35924130 then (if q < 35815653 then (q == 35776321) else (if q < 35886456 then (q == 35815653) else (q == 35886456))) else (if q < 36059067 then (if q < 35955164 then (q == 35924130) else (q == 35955164)) else (if q < 36075816 then (q == 36059067) else (q == 36075816)))) else (if q < 36388919 then (if q < 36254659 then (if q < 36237910 then (q == 36146182) else (q == 36237910)) else (if q < 36372170 then (q == 36254659) else (q == 36372170))) else (if q < 36547260 then (if q < 36389596 then (q == 36388919) else (q == 36389596)) else (if q < 36607461 then (q == 36547260) else (q == 36607461))))) else (if q < 37280996 then (if q < 36937990 then (if q < 36731925 then (q == 36671665) else (if q < 36921241 then (q == 36731925) else (q == 36921241))) else (if q < 37220736 then (if q < 36988181 then (q == 36937990) else (q == 36988181)) else (if q < 37263570 then (q == 37220736) else (q == 37263570)))) else (if q < 37523733 then (if q < 37415256 then (if q < 37354996 then (q == 37280996) else (q == 37354996)) else (if q < 37506984 then (q == 37415256) else (q == 37506984))) else (if q < 37594099 then (if q < 37559648 then (q == 37523733) else (q == 37559648)) else (if q < 37644290 then (q == 37594099) else (q == 37644290)))))))) else (if q < 42324146 then (if q < 39894842 then (if q < 38978570 then (if q < 38028531 then (if q < 37837513 then (if q < 37698002 then (q == 37681964) else (if q < 37833650 then (q == 37698002) else (q == 37833650))) else (if q < 38011105 then (if q < 37876845 then (q == 37837513) else (q == 37876845)) else (if q < 38012493 then (q == 38011105) else (q == 38012493)))) else (if q < 38271268 then (if q < 38179842 then (if q < 38119582 then (q == 38028531) else (q == 38119582)) else (if q < 38254519 then (q == 38179842) else (q == 38254519))) else (if q < 38489759 then (if q < 38429499 then (q == 38271268) else (q == 38429499)) else (if q < 38927377 then (q == 38489759) else (q == 38927377))))) else (if q < 39476448 then (if q < 39281567 then (if q < 39038830 then (q == 38978570) else (if q < 39145919 then (q == 39038830) else (q == 39145919))) else (if q < 39455836 then (if q < 39320899 then (q == 39281567) else (q == 39320899)) else (if q < 39472585 then (q == 39455836) else (q == 39472585)))) else (if q < 39651428 then (if q < 39564313 then (if q < 39526639 then (q == 39476448) else (q == 39526639)) else (if q < 39634679 then (q == 39564313) else (q == 39634679))) else (if q < 39877416 then (if q < 39786365 then (q == 39651428) else (q == 39786365)) else (if q < 39893454 then (q == 39877416) else (q == 39893454)))))) else (if q < 41203248 then (if q < 40311848 then (if q < 40068434 then (if q < 39937676 then (q == 39894842) else (if q < 40029102 then (q == 39937676) else (q == 40029102))) else (if q < 40220422 then (if q < 40128694 then (q == 40068434) else (q == 40128694)) else (if q < 40237171 then (q == 40220422) else (q == 40237171)))) else (if q < 40903753 then (if q < 40550951 then (if q < 40372108 then (q == 40311848) else (q == 40372108)) else (if q < 40685211 then (q == 40550951) else (q == 40685211))) else (if q < 40967957 then (if q < 40920502 then (q == 40903753) else (q == 40920502)) else (if q < 40984706 then (q == 40967957) else (q == 40984706))))) else (if q < 41668037 then (if q < 41517028 then (if q < 41234282 then (q == 41203248) else (if q < 41516351 then (q == 41234282) else (q == 41516351))) else (if q < 41576611 then (if q < 41533777 then (q == 41517028) else (q == 41533777)) else (if q < 41651288 then (q == 41576611) else (q == 41651288)))) else (if q < 41950783 then (if q < 41820025 then (if q < 41759765 then (q == 41668037) else (q == 41759765)) else (if q < 41859357 then (q == 41820025) else (q == 41859357))) else (if q < 42011043 then (if q < 41995005 then (q == 41950783) else (q == 41995005)) else (if q < 42189886 then (q == 42011043) else (q == 42189886))))))) else (if q < 45829392 then (if q < 43947720 then (if q < 43291611 then (if q < 42567560 then (if q < 42415874 then (q == 42324146) else (if q < 42432623 then (q == 42415874) else (q == 42432623))) else (if q < 42742540 then (if q < 42606892 then (q == 42567560) else (q == 42606892)) else (if q < 42961082 then (q == 42742540) else (q == 42961082)))) else (if q < 43633940 then (if q < 43458960 then (if q < 43398700 then (q == 43291611) else (q == 43398700)) else (if q < 43617191 then (q == 43458960) else (q == 43617191))) else (if q < 43768877 then (if q < 43708617 then (q == 43633940) else (q == 43708617)) else (if q < 43877354 then (q == 43768877) else (q == 43877354))))) else (if q < 44533463 then (if q < 44206495 then (if q < 44054809 then (q == 43947720) else (if q < 44190457 then (q == 44054809) else (q == 44190457))) else (if q < 44381475 then (if q < 44364726 then (q == 44206495) else (q == 44364726)) else (if q < 44473203 then (q == 44381475) else (q == 44473203)))) else (if q < 45280998 then (if q < 45156534 then (if q < 44624889 then (q == 44533463) else (q == 44624889)) else (if q < 45216794 then (q == 45156534) else (q == 45216794))) else (if q < 45516289 then (if q < 45499540 then (q == 45280998) else (q == 45499540)) else (if q < 45812643 then (q == 45516289) else (q == 45812643)))))) else (if q < 48021658 then (if q < 46263824 then (if q < 46072806 then (if q < 45830069 then (q == 45829392) else (if q < 45964329 then (q == 45830069) else (q == 45964329))) else (if q < 46172398 then (if q < 46112138 then (q == 46072806) else (q == 46112138)) else (if q < 46247075 then (q == 46172398) else (q == 46247075)))) else (if q < 47694992 then (if q < 46919933 then (if q < 46728915 then (q == 46263824) else (q == 46728915)) else (if q < 47274123 then (q == 46919933) else (q == 47274123))) else (if q < 47869972 then (if q < 47711741 then (q == 47694992) else (q == 47711741)) else (if q < 47930232 then (q == 47869972) else (q == 47930232))))) else (if q < 50125684 then (if q < 48786244 then (if q < 48367850 then (q == 48021658) else (if q < 48677767 then (q == 48367850) else (q == 48677767))) else (if q < 49752321 then (if q < 49469575 then (q == 48786244) else (q == 49469575)) else (if q < 49812581 then (q == 49752321) else (q == 49812581)))) else (if q < 52008033 then (if q < 50425179 then (if q < 50408430 then (q == 50125684) else (q == 50408430)) else (if q < 50560116 then (q == 50425179) else (q == 50560116))) else (if q < 54065362 then (if q < 52183013 then (q == 52008033) else (q == 52183013)) else (if q < 54721471 then (q == 54065362) else (q == 54721471))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 145918307 23576425 hit4) (upCost.drop 0) 4 51388592 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 28) 3 54721471 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 28) 2 40749590 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 27) 3 54721471 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 28) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 28) 3 54721471 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 27) 2 40771509 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 26) 3 54721471 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 27) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 27) 3 54721471 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 26) 2 40783953 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 25) 3 54721471 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 26) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 26) 3 54721471 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 25) 2 40827919 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 24) 3 54721471 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 25) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 25) 3 54721471 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 24) 2 40863370 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 23) 3 54721471 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 24) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 24) 3 54721471 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 23) 2 40927053 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 22) 3 54721471 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 23) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 23) 3 54721471 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 22) 2 41034499 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 21) 3 54721471 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 22) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 22) 3 54721471 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 21) 2 41099212 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 20) 3 54721471 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 21) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 21) 3 54721471 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 20) 2 41134589 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 19) 3 54721471 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 20) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 20) 3 54721471 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 19) 2 41211792 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 18) 3 54721471 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 19) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 19) 3 54721471 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 18) 2 41253786 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 17) 3 54721471 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 18) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 18) 3 54721471 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 17) 2 41344991 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 16) 3 54721471 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 17) 3 54721471 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 17) 3 54721471 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 16) 2 41749563 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 15) 3 54721471 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 16) 3 54721471 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 16) 3 54721471 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 15) 2 41892710 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 14) 3 54721471 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 15) 3 54721471 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 15) 3 54721471 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 14) 2 42133441 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 13) 3 54721471 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 14) 3 54721471 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 14) 3 54721471 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 13) 2 42221048 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 12) 3 54721471 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 13) 3 54721471 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 13) 3 54721471 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 12) 2 42719312 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 11) 3 54721471 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 12) 3 54721471 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 12) 3 54721471 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 11) 2 42831817 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 10) 3 54721471 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 11) 3 54721471 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 11) 3 54721471 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 10) 2 43197182 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 9) 3 54721471 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 10) 3 54721471 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 10) 3 54721471 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 9) 2 43606926 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 8) 3 54721471 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 9) 3 54721471 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 9) 3 54721471 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 9) 2 43906445 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 9) 1 32791900 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 8) 2 43906445 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 9) 2 43906445 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 9) 2 43906445 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 7) 3 54721471 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 8) 3 54721471 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 8) 3 54721471 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 9) 2 44397898 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 9) 1 33283353 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 8) 2 44397898 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 9) 2 44397898 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 9) 2 44397898 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 8) 1 33582872 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 7) 2 44397898 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 8) 2 44397898 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 8) 2 44397898 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 6) 3 54721471 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 7) 3 54721471 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 7) 3 54721471 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 9) 2 44943234 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 9) 1 33828689 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 8) 2 44943234 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 9) 2 44943234 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 9) 2 44943234 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 8) 1 34128208 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 7) 2 44943234 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 8) 2 44943234 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 8) 2 44943234 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 7) 1 34619661 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 6) 2 44943234 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 7) 2 44943234 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 7) 2 44943234 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 5) 3 54721471 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 6) 3 54721471 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 6) 3 54721471 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 9) 2 45137640 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 9) 1 34023095 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 8) 2 45137640 9583831 = false := by
  change scan (hit4) (11114545 :: downCost.drop 9) 2 45137640 9583831 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 9) 2 45137640 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 8) 1 34322614 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 7) 2 45137640 9583831 = false := by
  change scan (hit4) (10815026 :: downCost.drop 8) 2 45137640 9583831 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 8) 2 45137640 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 7) 1 34814067 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 6) 2 45137640 9583831 = false := by
  change scan (hit4) (10323573 :: downCost.drop 7) 2 45137640 9583831 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 7) 2 45137640 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 6) 1 35359403 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 5) 2 45137640 9583831 = false := by
  change scan (hit4) (9778237 :: downCost.drop 6) 2 45137640 9583831 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 6) 2 45137640 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 4) 3 54721471 0 = false := by
  change scan (hit4) (9583831 :: downCost.drop 5) 3 54721471 0 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 5) 3 54721471 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 9) 2 46210891 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 9) 1 35096346 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 8) 2 46210891 8510580 = false := by
  change scan (hit4) (11114545 :: downCost.drop 9) 2 46210891 8510580 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 9) 2 46210891 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 8) 1 35395865 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 7) 2 46210891 8510580 = false := by
  change scan (hit4) (10815026 :: downCost.drop 8) 2 46210891 8510580 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 8) 2 46210891 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 7) 1 35887318 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 6) 2 46210891 8510580 = false := by
  change scan (hit4) (10323573 :: downCost.drop 7) 2 46210891 8510580 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 7) 2 46210891 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 6) 1 36432654 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 5) 2 46210891 8510580 = false := by
  change scan (hit4) (9778237 :: downCost.drop 6) 2 46210891 8510580 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 6) 2 46210891 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 5) 1 36627060 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 4) 2 46210891 8510580 = false := by
  change scan (hit4) (9583831 :: downCost.drop 5) 2 46210891 8510580 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 5) 2 46210891 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 3) 3 54721471 0 = false := by
  change scan (hit4) (8510580 :: downCost.drop 4) 3 54721471 0 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 4) 3 54721471 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 9) 2 46446827 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 9) 1 35332282 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 8) 2 46446827 8274644 = false := by
  change scan (hit4) (11114545 :: downCost.drop 9) 2 46446827 8274644 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 9) 2 46446827 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 8) 1 35631801 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 7) 2 46446827 8274644 = false := by
  change scan (hit4) (10815026 :: downCost.drop 8) 2 46446827 8274644 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 8) 2 46446827 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 7) 1 36123254 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 6) 2 46446827 8274644 = false := by
  change scan (hit4) (10323573 :: downCost.drop 7) 2 46446827 8274644 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 7) 2 46446827 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 6) 1 36668590 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 5) 2 46446827 8274644 = false := by
  change scan (hit4) (9778237 :: downCost.drop 6) 2 46446827 8274644 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 6) 2 46446827 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 5) 1 36862996 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 4) 2 46446827 8274644 = false := by
  change scan (hit4) (9583831 :: downCost.drop 5) 2 46446827 8274644 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 5) 2 46446827 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 4) 1 37936247 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 3) 2 46446827 8274644 = false := by
  change scan (hit4) (8510580 :: downCost.drop 4) 2 46446827 8274644 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 4) 2 46446827 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 2) 3 54721471 0 = false := by
  change scan (hit4) (8274644 :: downCost.drop 3) 3 54721471 0 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 3) 3 54721471 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 9) 2 46941204 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 9) 1 35826659 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 8) 2 46941204 7780267 = false := by
  change scan (hit4) (11114545 :: downCost.drop 9) 2 46941204 7780267 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 9) 2 46941204 7780267
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 8) 1 36126178 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 7) 2 46941204 7780267 = false := by
  change scan (hit4) (10815026 :: downCost.drop 8) 2 46941204 7780267 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 8) 2 46941204 7780267
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 7) 1 36617631 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 6) 2 46941204 7780267 = false := by
  change scan (hit4) (10323573 :: downCost.drop 7) 2 46941204 7780267 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 7) 2 46941204 7780267
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 6) 1 37162967 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 5) 2 46941204 7780267 = false := by
  change scan (hit4) (9778237 :: downCost.drop 6) 2 46941204 7780267 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 6) 2 46941204 7780267
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 5) 1 37357373 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 4) 2 46941204 7780267 = false := by
  change scan (hit4) (9583831 :: downCost.drop 5) 2 46941204 7780267 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 5) 2 46941204 7780267
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 4) 1 38430624 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 3) 2 46941204 7780267 = false := by
  change scan (hit4) (8510580 :: downCost.drop 4) 2 46941204 7780267 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 4) 2 46941204 7780267
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 3) 1 38666560 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 2) 2 46941204 7780267 = false := by
  change scan (hit4) (8274644 :: downCost.drop 3) 2 46941204 7780267 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 3) 2 46941204 7780267
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 1) 3 54721471 0 = false := by
  change scan (hit4) (7780267 :: downCost.drop 2) 3 54721471 0 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 2) 3 54721471 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 9) 2 47199957 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 9) 1 36085412 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 8) 2 47199957 7521514 = false := by
  change scan (hit4) (11114545 :: downCost.drop 9) 2 47199957 7521514 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 9) 2 47199957 7521514
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 8) 1 36384931 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 7) 2 47199957 7521514 = false := by
  change scan (hit4) (10815026 :: downCost.drop 8) 2 47199957 7521514 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 8) 2 47199957 7521514
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 7) 1 36876384 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 6) 2 47199957 7521514 = false := by
  change scan (hit4) (10323573 :: downCost.drop 7) 2 47199957 7521514 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 7) 2 47199957 7521514
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 6) 1 37421720 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 5) 2 47199957 7521514 = false := by
  change scan (hit4) (9778237 :: downCost.drop 6) 2 47199957 7521514 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 6) 2 47199957 7521514
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 5) 1 37616126 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 4) 2 47199957 7521514 = false := by
  change scan (hit4) (9583831 :: downCost.drop 5) 2 47199957 7521514 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 5) 2 47199957 7521514
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 4) 1 38689377 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 3) 2 47199957 7521514 = false := by
  change scan (hit4) (8510580 :: downCost.drop 4) 2 47199957 7521514 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 4) 2 47199957 7521514
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 3) 1 38925313 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 2) 2 47199957 7521514 = false := by
  change scan (hit4) (8274644 :: downCost.drop 3) 2 47199957 7521514 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 3) 2 47199957 7521514
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 2) 1 39419690 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 1) 2 47199957 7521514 = false := by
  change scan (hit4) (7780267 :: downCost.drop 2) 2 47199957 7521514 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 2) 2 47199957 7521514
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 54721471 0 = false := by
  change scan (hit4) (7521514 :: downCost.drop 1) 3 54721471 0 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 1) 3 54721471 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 145918307 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 145918307 74965017 3 4 23576425 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([7521514,7780267,8274644] : List ℕ).toFinset downCost.toFinset 3 8274644 23576425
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
