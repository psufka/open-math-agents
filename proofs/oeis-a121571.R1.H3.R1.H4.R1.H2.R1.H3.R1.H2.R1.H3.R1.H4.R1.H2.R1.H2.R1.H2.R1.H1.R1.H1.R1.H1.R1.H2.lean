import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def hit3 (q : ℕ) : Bool := (if q < 25075335 then (if q < 14747587 then (if q < 10706564 then (if q < 8614201 then (if q < 7677211 then (if q < 7105744 then (if q < 6967203 then (if q < 6815517 then (if q < 6760939 then (q == 6749278) else (if q < 6807695 then (q == 6760939) else (q == 6807695))) else (if q < 6856367 then (if q < 6832266 then (q == 6815517) else (q == 6832266)) else (if q < 6958169 then (q == 6856367) else (q == 6958169)))) else (if q < 7066381 then (if q < 7031347 then (q == 6967203) else (if q < 7038804 then (q == 7031347) else (q == 7038804))) else (if q < 7090441 then (if q < 7088995 then (q == 7066381) else (q == 7088995)) else (if q < 7091607 then (q == 7090441) else (q == 7091607))))) else (if q < 7226704 then (if q < 7175083 then (if q < 7157807 then (q == 7105744) else (if q < 7166284 then (q == 7157807) else (q == 7166284))) else (if q < 7200906 then (if q < 7183033 then (q == 7175083) else (q == 7183033)) else (if q < 7218067 then (q == 7200906) else (q == 7218067)))) else (if q < 7391013 then (if q < 7261166 then (q == 7226704) else (if q < 7326769 then (q == 7261166) else (q == 7326769))) else (if q < 7543912 then (if q < 7396910 then (q == 7391013) else (q == 7396910)) else (if q < 7557233 then (q == 7543912) else (q == 7557233)))))) else (if q < 8239092 then (if q < 7857015 then (if q < 7813916 then (if q < 7761853 then (q == 7677211) else (if q < 7798343 then (q == 7761853) else (q == 7798343))) else (if q < 7839142 then (if q < 7835887 then (q == 7813916) else (q == 7835887)) else (if q < 7852636 then (q == 7839142) else (q == 7852636)))) else (if q < 7974239 then (if q < 7858603 then (q == 7857015) else (if q < 7874441 then (q == 7858603) else (q == 7874441))) else (if q < 8008701 then (if q < 7977783 then (q == 7974239) else (q == 7977783)) else (if q < 8057684 then (q == 8008701) else (q == 8057684))))) else (if q < 8415120 then (if q < 8307285 then (if q < 8271448 then (q == 8239092) else (if q < 8291447 then (q == 8271448) else (q == 8291447))) else (if q < 8362987 then (if q < 8307380 then (q == 8307285) else (q == 8307380)) else (if q < 8388213 then (q == 8362987) else (q == 8388213)))) else (if q < 8569621 then (if q < 8454452 then (if q < 8422657 then (q == 8415120) else (q == 8422657)) else (if q < 8508745 then (q == 8454452) else (q == 8508745))) else (if q < 8605724 then (if q < 8569623 then (q == 8569621) else (q == 8569623)) else (if q < 8606138 then (q == 8605724) else (q == 8606138))))))) else (if q < 9521133 then (if q < 9057432 then (if q < 8805219 then (if q < 8697866 then (if q < 8630950 then (q == 8614201) else (if q < 8665984 then (q == 8630950) else (q == 8665984))) else (if q < 8727930 then (if q < 8714615 then (q == 8697866) else (q == 8714615)) else (if q < 8774686 then (q == 8727930) else (q == 8774686)))) else (if q < 8913696 then (if q < 8848275 then (q == 8805219) else (if q < 8865024 then (q == 8848275) else (q == 8865024))) else (if q < 8973956 then (if q < 8948730 then (q == 8913696) else (q == 8948730)) else (if q < 8986627 then (q == 8973956) else (q == 8986627))))) else (if q < 9317158 then (if q < 9261833 then (if q < 9096133 then (q == 9057432) else (if q < 9156393 then (q == 9096133) else (q == 9156393))) else (if q < 9287059 then (if q < 9279259 then (q == 9261833) else (q == 9279259)) else (if q < 9301746 then (q == 9287059) else (q == 9301746)))) else (if q < 9413519 then (if q < 9319768 then (if q < 9318495 then (q == 9317158) else (q == 9318495)) else (if q < 9370724 then (q == 9319768) else (q == 9370724))) else (if q < 9435045 then (if q < 9422156 then (q == 9413519) else (q == 9422156)) else (if q < 9474822 then (q == 9435045) else (q == 9474822)))))) else (if q < 10054055 then (if q < 9739364 then (if q < 9632275 then (if q < 9569805 then (q == 9521133) else (if q < 9573399 then (q == 9569805) else (q == 9573399))) else (if q < 9696265 then (if q < 9644202 then (q == 9632275) else (q == 9644202)) else (if q < 9721491 then (q == 9696265) else (q == 9721491)))) else (if q < 9914344 then (if q < 9752242 then (q == 9739364) else (if q < 9903928 then (q == 9752242) else (q == 9903928))) else (if q < 10029282 then (if q < 9974604 then (q == 9914344) else (q == 9974604)) else (if q < 10049281 then (q == 10029282) else (q == 10049281))))) else (if q < 10336801 then (if q < 10066030 then (if q < 10061592 then (q == 10054055) else (if q < 10065119 then (q == 10061592) else (q == 10065119))) else (if q < 10253136 then (if q < 10206083 then (q == 10066030) else (q == 10206083)) else (if q < 10322901 then (q == 10253136) else (q == 10322901)))) else (if q < 10487210 then (if q < 10434544 then (if q < 10391094 then (q == 10336801) else (q == 10391094)) else (if q < 10472449 then (q == 10434544) else (q == 10472449))) else (if q < 10653430 then (if q < 10536612 then (q == 10487210) else (q == 10536612)) else (if q < 10671530 then (q == 10653430) else (q == 10671530)))))))) else (if q < 12676028 then (if q < 11488124 then (if q < 11144182 then (if q < 10940681 then (if q < 10731790 then (if q < 10722139 then (q == 10706564) else (if q < 10723313 then (q == 10722139) else (q == 10723313))) else (if q < 10815266 then (if q < 10765075 then (q == 10731790) else (q == 10765075)) else (if q < 10832015 then (q == 10815266) else (q == 10832015)))) else (if q < 11037093 then (if q < 10953618 then (q == 10940681) else (if q < 11021316 then (q == 10953618) else (q == 11021316))) else (if q < 11073980 then (if q < 11070436 then (q == 11037093) else (q == 11070436)) else (if q < 11128558 then (q == 11073980) else (q == 11128558))))) else (if q < 11379422 then (if q < 11319162 then (if q < 11169408 then (q == 11144182) else (if q < 11271210 then (q == 11169408) else (q == 11271210))) else (if q < 11344388 then (if q < 11327639 then (q == 11319162) else (q == 11327639)) else (if q < 11351845 then (q == 11344388) else (q == 11351845)))) else (if q < 11454099 then (if q < 11402036 then (q == 11379422) else (if q < 11403482 then (q == 11402036) else (q == 11403482))) else (if q < 11479325 then (if q < 11470848 then (q == 11454099) else (q == 11470848)) else (if q < 11479485 then (q == 11479325) else (q == 11479485)))))) else (if q < 12148928 then (if q < 11768851 then (if q < 11539745 then (if q < 11497198 then (q == 11488124) else (if q < 11513947 then (q == 11497198) else (q == 11513947))) else (if q < 11688216 then (if q < 11634591 then (q == 11539745) else (q == 11634591)) else (if q < 11704054 then (q == 11688216) else (q == 11704054)))) else (if q < 12094635 then (if q < 11796693 then (q == 11768851) else (if q < 11856953 then (q == 11796693) else (q == 11856953))) else (if q < 12126957 then (if q < 12111384 then (q == 12094635) else (q == 12111384)) else (if q < 12135594 then (q == 12126957) else (q == 12135594))))) else (if q < 12401535 then (if q < 12289892 then (if q < 12170056 then (q == 12148928) else (if q < 12287280 then (q == 12170056) else (q == 12287280))) else (if q < 12345499 then (if q < 12310465 then (q == 12289892) else (q == 12310465)) else (if q < 12370725 then (q == 12345499) else (q == 12370725)))) else (if q < 12518353 then (if q < 12454201 then (if q < 12452802 then (q == 12401535) else (q == 12452802)) else (if q < 12491873 then (q == 12454201) else (q == 12491873))) else (if q < 12604488 then (if q < 12552133 then (q == 12518353) else (q == 12552133)) else (if q < 12620421 then (q == 12604488) else (q == 12620421))))))) else (if q < 13574874 then (if q < 13136133 then (if q < 12966574 then (if q < 12882664 then (if q < 12767493 then (q == 12676028) else (if q < 12822404 then (q == 12767493) else (q == 12822404))) else (if q < 12918765 then (if q < 12902016 then (q == 12882664) else (q == 12902016)) else (if q < 12927242 then (q == 12918765) else (q == 12927242)))) else (if q < 13040971 then (if q < 13010907 then (q == 12966574) else (if q < 13037427 then (q == 13010907) else (q == 13037427))) else (if q < 13093034 then (if q < 13078645 then (q == 13040971) else (q == 13078645)) else (if q < 13118260 then (q == 13093034) else (q == 13118260))))) else (if q < 13299668 then (if q < 13201511 then (if q < 13147982 then (q == 13136133) else (if q < 13161316 then (q == 13147982) else (q == 13161316))) else (if q < 13226737 then (if q < 13209988 then (q == 13201511) else (q == 13209988)) else (if q < 13261771 then (q == 13226737) else (q == 13261771)))) else (if q < 13392425 then (if q < 13302280 then (if q < 13299670 then (q == 13299668) else (q == 13299670)) else (if q < 13370473 then (q == 13302280) else (q == 13370473))) else (if q < 13478513 then (if q < 13409174 then (q == 13392425) else (q == 13409174)) else (if q < 13554527 then (q == 13478513) else (q == 13554527)))))) else (if q < 14052405 then (if q < 13826180 then (if q < 13632809 then (if q < 13614787 then (q == 13574874) else (if q < 13630199 then (q == 13614787) else (q == 13630199))) else (if q < 13735197 then (if q < 13734754 then (q == 13632809) else (q == 13734754)) else (if q < 13787863 then (q == 13735197) else (q == 13787863)))) else (if q < 13886440 then (if q < 13857620 then (q == 13826180) else (if q < 13882846 then (q == 13857620) else (q == 13882846))) else (if q < 14017943 then (if q < 14009306 then (q == 13886440) else (q == 14009306)) else (if q < 14049815 then (q == 14017943) else (q == 14049815))))) else (if q < 14485344 then (if q < 14227385 then (if q < 14065283 then (q == 14052405) else (if q < 14210636 then (q == 14065283) else (q == 14210636))) else (if q < 14458864 then (if q < 14362322 then (q == 14227385) else (q == 14362322)) else (if q < 14482289 then (q == 14458864) else (q == 14482289)))) else (if q < 14575682 then (if q < 14540951 then (if q < 14519124 then (q == 14485344) else (q == 14519124)) else (if q < 14566177 then (q == 14540951) else (q == 14566177))) else (if q < 14649842 then (if q < 14635942 then (q == 14575682) else (q == 14635942)) else (if q < 14747585 then (q == 14649842) else (q == 14747585))))))))) else (if q < 19428014 then (if q < 17135445 then (if q < 15792526 then (if q < 15266659 then (if q < 15031360 then (if q < 14959345 then (if q < 14800251 then (q == 14747587) else (if q < 14848923 then (q == 14800251) else (q == 14848923))) else (if q < 15019605 then (if q < 14984571 then (q == 14959345) else (q == 14984571)) else (if q < 15030331 then (q == 15019605) else (q == 15030331)))) else (if q < 15128307 then (if q < 15078116 then (q == 15031360) else (if q < 15114973 then (q == 15078116) else (q == 15114973))) else (if q < 15231791 then (if q < 15193462 then (q == 15128307) else (q == 15193462)) else (if q < 15253722 then (q == 15231791) else (q == 15253722))))) else (if q < 15497732 then (if q < 15360862 then (if q < 15274097 then (q == 15266659) else (if q < 15334357 then (q == 15274097) else (q == 15334357))) else (if q < 15457223 then (if q < 15383477 then (q == 15360862) else (q == 15383477)) else (if q < 15495122 then (q == 15457223) else (q == 15495122)))) else (if q < 15632203 then (if q < 15615454 then (q == 15497732) else (if q < 15617103 then (q == 15615454) else (q == 15617103))) else (if q < 15767140 then (if q < 15640680 then (q == 15632203) else (q == 15640680)) else (if q < 15775777 then (q == 15767140) else (q == 15775777)))))) else (if q < 16598280 then (if q < 16092985 then (if q < 15930206 then (if q < 15810239 then (q == 15792526) else (if q < 15849571 then (q == 15810239) else (q == 15849571))) else (if q < 16001257 then (if q < 15947632 then (q == 15930206) else (q == 15947632)) else (if q < 16081892 then (q == 16001257) else (q == 16081892)))) else (if q < 16407676 then (if q < 16109734 then (q == 16092985) else (if q < 16364638 then (q == 16109734) else (q == 16364638))) else (if q < 16509513 then (if q < 16448635 then (q == 16407676) else (q == 16448635)) else (if q < 16542673 then (q == 16509513) else (q == 16542673))))) else (if q < 16767242 then (if q < 16623506 then (if q < 16602933 then (q == 16598280) else (if q < 16606757 then (q == 16602933) else (q == 16606757))) else (if q < 16714576 then (if q < 16658540 then (q == 16623506) else (q == 16658540)) else (if q < 16765843 then (q == 16714576) else (q == 16765843)))) else (if q < 16831394 then (if q < 16804914 then (if q < 16788165 then (q == 16767242) else (q == 16788165)) else (if q < 16804916 then (q == 16804914) else (q == 16804916))) else (if q < 17114140 then (if q < 16997322 then (q == 16831394) else (q == 16997322)) else (if q < 17118696 then (q == 17114140) else (q == 17118696))))))) else (if q < 18139221 then (if q < 17497803 then (if q < 17374937 then (if q < 17254389 then (if q < 17198782 then (q == 17135445) else (if q < 17215057 then (q == 17198782) else (q == 17215057))) else (if q < 17279615 then (if q < 17257048 then (q == 17254389) else (q == 17257048)) else (if q < 17350468 then (q == 17279615) else (q == 17350468)))) else (if q < 17414712 then (if q < 17391686 then (q == 17374937) else (if q < 17406075 then (q == 17391686) else (q == 17406075))) else (if q < 17461023 then (if q < 17449174 then (q == 17414712) else (q == 17449174)) else (if q < 17461025 then (q == 17461023) else (q == 17461025))))) else (if q < 17705466 then (if q < 17552451 then (if q < 17514552 then (q == 17497803) else (if q < 17523029 then (q == 17514552) else (q == 17523029))) else (if q < 17612711 then (if q < 17555061 then (q == 17552451) else (q == 17555061)) else (if q < 17615321 then (q == 17612711) else (q == 17615321)))) else (if q < 17867568 then (if q < 17791554 then (if q < 17731920 then (q == 17705466) else (q == 17731920)) else (if q < 17812555 then (q == 17791554) else (q == 17812555))) else (if q < 18047795 then (if q < 17987535 then (q == 17867568) else (q == 17987535)) else (if q < 18122472 then (q == 18047795) else (q == 18122472)))))) else (if q < 18798385 then (if q < 18523677 then (if q < 18211170 then (if q < 18170661 then (q == 18139221) else (if q < 18208560 then (q == 18170661) else (q == 18208560))) else (if q < 18362856 then (if q < 18330984 then (q == 18211170) else (q == 18330984)) else (if q < 18427100 then (q == 18362856) else (q == 18427100)))) else (if q < 18755156 then (if q < 18593322 then (q == 18523677) else (if q < 18704965 then (q == 18593322) else (q == 18704965))) else (if q < 18771905 then (if q < 18757631 then (q == 18755156) else (q == 18757631)) else (if q < 18795330 then (q == 18771905) else (q == 18795330))))) else (if q < 19081131 then (if q < 18888723 then (if q < 18853992 then (q == 18798385) else (if q < 18871974 then (q == 18853992) else (q == 18871974))) else (if q < 19013872 then (if q < 19000368 then (q == 18888723) else (q == 19000368)) else (if q < 19060628 then (q == 19013872) else (q == 19060628)))) else (if q < 19340857 then (if q < 19161964 then (if q < 19136738 then (q == 19081131) else (q == 19136738)) else (if q < 19272386 then (q == 19161964) else (q == 19272386))) else (if q < 19343374 then (if q < 19343372 then (q == 19340857) else (q == 19343372)) else (if q < 19344401 then (q == 19343374) else (q == 19344401)))))))) else (if q < 21865492 then (if q < 20822554 then (if q < 19930144 then (if q < 19656477 then (if q < 19544832 then (if q < 19489754 then (q == 19428014) else (if q < 19506503 then (q == 19489754) else (q == 19506503))) else (if q < 19587138 then (if q < 19570389 then (q == 19544832) else (q == 19570389)) else (if q < 19605710 then (q == 19587138) else (q == 19605710)))) else (if q < 19808163 then (if q < 19673903 then (q == 19656477) else (if q < 19761407 then (q == 19673903) else (q == 19761407))) else (if q < 19869884 then (if q < 19810773 then (q == 19808163) else (q == 19810773)) else (if q < 19928495 then (q == 19869884) else (q == 19928495))))) else (if q < 20394091 then (if q < 20093519 then (if q < 20088818 then (q == 19930144) else (if q < 20090909 then (q == 20088818) else (q == 20090909))) else (if q < 20243247 then (if q < 20162612 then (q == 20093519) else (q == 20162612)) else (if q < 20353245 then (q == 20243247) else (q == 20353245)))) else (if q < 20525993 then (if q < 20406026 then (q == 20394091) else (if q < 20510909 then (q == 20406026) else (q == 20510909))) else (if q < 20762294 then (if q < 20677679 then (q == 20525993) else (q == 20677679)) else (if q < 20788774 then (q == 20762294) else (q == 20788774)))))) else (if q < 21431737 then (if q < 21101208 then (if q < 20894572 then (if q < 20838965 then (q == 20822554) else (if q < 20855714 then (q == 20838965) else (q == 20855714))) else (if q < 20919798 then (if q < 20911321 then (q == 20894572) else (q == 20911321)) else (if q < 21101206 then (q == 20919798) else (q == 21101206)))) else (if q < 21239560 then (if q < 21117957 then (q == 21101208) else (if q < 21209324 then (q == 21117957) else (q == 21209324))) else (if q < 21418403 then (if q < 21310363 then (q == 21239560) else (q == 21310363)) else (if q < 21427181 then (q == 21418403) else (q == 21427181))))) else (if q < 21687978 then (if q < 21567430 then (if q < 21511823 then (q == 21431737) else (if q < 21538826 then (q == 21511823) else (q == 21538826))) else (if q < 21572701 then (if q < 21570089 then (q == 21567430) else (q == 21570089)) else (if q < 21627718 then (q == 21572701) else (q == 21627718)))) else (if q < 21801162 then (if q < 21727753 then (if q < 21713806 then (q == 21687978) else (q == 21713806)) else (if q < 21774066 then (q == 21727753) else (q == 21774066))) else (if q < 21848743 then (if q < 21810844 then (q == 21801162) else (q == 21810844)) else (if q < 21851353 then (q == 21848743) else (q == 21851353))))))) else (if q < 23487678 then (if q < 22846103 then (if q < 22435513 then (if q < 22125596 then (if q < 21868102 then (q == 21865492) else (if q < 22044961 then (q == 21868102) else (q == 22044961))) else (if q < 22300576 then (if q < 22283827 then (q == 22125596) else (q == 22283827)) else (if q < 22320236 then (q == 22300576) else (q == 22320236)))) else (if q < 22524211 then (if q < 22477900 then (q == 22435513) else (if q < 22521601 then (q == 22477900) else (q == 22521601))) else (if q < 22740141 then (if q < 22687477 then (q == 22524211) else (q == 22687477)) else (if q < 22740143 then (q == 22740141) else (q == 22740143))))) else (if q < 23296660 then (if q < 23068197 then (if q < 22906363 then (q == 22846103) else (if q < 23018006 then (q == 22906363) else (q == 23018006))) else (if q < 23185015 then (if q < 23070672 then (q == 23068197) else (q == 23070672)) else (if q < 23266653 then (q == 23185015) else (q == 23266653)))) else (if q < 23326913 then (if q < 23313409 then (if q < 23300752 then (q == 23296660) else (q == 23300752)) else (if q < 23323369 then (q == 23313409) else (q == 23323369))) else (if q < 23435012 then (if q < 23394172 then (q == 23326913) else (q == 23394172)) else (if q < 23449779 then (q == 23435012) else (q == 23449779)))))) else (if q < 24166176 then (if q < 23802795 then (if q < 23596155 then (if q < 23490288 then (q == 23487678) else (if q < 23502212 then (q == 23490288) else (q == 23502212))) else (if q < 23656415 then (if q < 23653898 then (q == 23596155) else (q == 23653898)) else (if q < 23768153 then (q == 23656415) else (q == 23768153)))) else (if q < 23918751 then (if q < 23858491 then (q == 23802795) else (if q < 23883430 then (q == 23858491) else (q == 23883430))) else (if q < 23969518 then (if q < 23922762 then (q == 23918751) else (q == 23922762)) else (if q < 24074448 then (q == 23969518) else (q == 24074448))))) else (if q < 24666286 then (if q < 24335757 then (if q < 24182925 then (q == 24166176) else (if q < 24252264 then (q == 24182925) else (q == 24252264))) else (if q < 24406560 then (if q < 24403950 then (q == 24335757) else (q == 24403950)) else (if q < 24514600 then (q == 24406560) else (q == 24514600)))) else (if q < 24823950 then (if q < 24744806 then (if q < 24707132 then (q == 24666286) else (q == 24707132)) else (if q < 24771286 then (q == 24744806) else (q == 24771286))) else (if q < 24935595 then (if q < 24839034 then (q == 24823950) else (q == 24839034)) else (if q < 25058586 then (q == 24935595) else (q == 25058586)))))))))) else (if q < 37255342 then (if q < 31236550 then (if q < 27909196 then (if q < 26531209 then (if q < 25805111 then (if q < 25414249 then (if q < 25207613 then (if q < 25101815 then (q == 25075335) else (if q < 25152006 then (q == 25101815) else (q == 25152006))) else (if q < 25384561 then (if q < 25353989 then (q == 25207613) else (q == 25353989)) else (if q < 25400915 then (q == 25384561) else (q == 25400915)))) else (if q < 25522365 then (if q < 25492341 then (q == 25414249) else (if q < 25518821 then (q == 25492341) else (q == 25518821))) else (if q < 25731444 then (if q < 25552601 then (q == 25522365) else (q == 25552601)) else (if q < 25783674 then (q == 25731444) else (q == 25783674))))) else (if q < 26114203 then (if q < 25885742 then (if q < 25825482 then (q == 25805111) else (if q < 25851867 then (q == 25825482) else (q == 25851867))) else (if q < 26010098 then (if q < 25940759 then (q == 25885742) else (q == 25940759)) else (if q < 26026847 then (q == 26010098) else (q == 26026847)))) else (if q < 26164394 then (if q < 26148450 then (q == 26114203) else (if q < 26161784 then (q == 26148450) else (q == 26161784))) else (if q < 26396949 then (if q < 26302748 then (q == 26164394) else (q == 26302748)) else (if q < 26481591 then (q == 26396949) else (q == 26481591)))))) else (if q < 27562945 then (if q < 26992924 then (if q < 26697521 then (if q < 26596868 then (q == 26531209) else (if q < 26633277 then (q == 26596868) else (q == 26633277))) else (if q < 26828615 then (if q < 26790941 then (q == 26697521) else (q == 26790941)) else (if q < 26940258 then (q == 26828615) else (q == 26940258)))) else (if q < 27142395 then (if q < 27000518 then (q == 26992924) else (if q < 27053184 then (q == 27000518) else (q == 27053184))) else (if q < 27283264 then (if q < 27159144 then (q == 27142395) else (q == 27159144)) else (if q < 27484724 then (q == 27283264) else (q == 27484724))))) else (if q < 27649033 then (if q < 27596367 then (if q < 27576150 then (q == 27562945) else (if q < 27579694 then (q == 27576150) else (q == 27579694))) else (if q < 27613793 then (if q < 27609701 then (q == 27596367) else (q == 27609701)) else (if q < 27636410 then (q == 27613793) else (q == 27636410)))) else (if q < 27803329 then (if q < 27750665 then (if q < 27748053 then (q == 27649033) else (q == 27748053)) else (if q < 27800719 then (q == 27750665) else (q == 27800719))) else (if q < 27841003 then (if q < 27815253 then (q == 27803329) else (q == 27815253)) else (if q < 27892447 then (q == 27841003) else (q == 27892447))))))) else (if q < 29697602 then (if q < 28781330 then (if q < 28363940 then (if q < 28154783 then (if q < 28030799 then (q == 27909196) else (if q < 28081194 then (q == 28030799) else (q == 28081194))) else (if q < 28232259 then (if q < 28171532 then (q == 28154783) else (q == 28171532)) else (if q < 28235803 then (q == 28232259) else (q == 28235803)))) else (if q < 28498200 then (if q < 28479217 then (q == 28363940) else (if q < 28497112 then (q == 28479217) else (q == 28497112))) else (if q < 28588538 then (if q < 28565305 then (q == 28498200) else (q == 28565305)) else (if q < 28648798 then (q == 28588538) else (q == 28648798))))) else (if q < 29248636 then (if q < 29041098 then (if q < 28827641 then (q == 28781330) else (if q < 29024067 then (q == 28827641) else (q == 29024067))) else (if q < 29084327 then (if q < 29057847 then (q == 29041098) else (q == 29057847)) else (if q < 29244647 then (q == 29084327) else (q == 29244647)))) else (if q < 29531382 then (if q < 29371627 then (if q < 29367073 then (q == 29248636) else (q == 29367073)) else (if q < 29478716 then (q == 29371627) else (q == 29478716))) else (if q < 29667030 then (if q < 29653696 then (q == 29531382) else (q == 29653696)) else (if q < 29680176 then (q == 29667030) else (q == 29680176)))))) else (if q < 30379461 then (if q < 30036455 then (if q < 29793718 then (if q < 29713956 then (q == 29697602) else (if q < 29788633 then (q == 29713956) else (q == 29788633))) else (if q < 29807994 then (if q < 29805382 then (q == 29793718) else (q == 29805382)) else (if q < 29831862 then (q == 29807994) else (q == 29831862)))) else (if q < 30118152 then (if q < 30096715 then (q == 30036455) else (if q < 30114608 then (q == 30096715) else (q == 30114608))) else (if q < 30138523 then (if q < 30121774 then (q == 30118152) else (q == 30121774)) else (if q < 30323139 then (q == 30138523) else (q == 30323139))))) else (if q < 30709990 then (if q < 30555529 then (if q < 30461491 then (q == 30379461) else (if q < 30464103 then (q == 30461491) else (q == 30464103))) else (if q < 30680033 then (if q < 30615789 then (q == 30555529) else (q == 30615789)) else (if q < 30692564 then (q == 30680033) else (q == 30692564)))) else (if q < 31124907 then (if q < 30844250 then (if q < 30794632 then (q == 30709990) else (q == 30794632)) else (if q < 31010562 then (q == 30844250) else (q == 31010562))) else (if q < 31141656 then (if q < 31126996 then (q == 31124907) else (q == 31126996)) else (if q < 31211638 then (q == 31141656) else (q == 31211638)))))))) else (if q < 34106759 then (if q < 32606178 then (if q < 31889191 then (if q < 31562525 then (if q < 31305965 then (if q < 31253299 then (q == 31236550) else (if q < 31289216 then (q == 31253299) else (q == 31289216))) else (if q < 31455436 then (if q < 31427568 then (q == 31305965) else (q == 31427568)) else (if q < 31536045 then (q == 31455436) else (q == 31536045)))) else (if q < 31760709 then (if q < 31596305 then (q == 31562525) else (if q < 31737505 then (q == 31596305) else (q == 31737505))) else (if q < 31872442 then (if q < 31797765 then (q == 31760709) else (q == 31797765)) else (if q < 31875986 then (q == 31872442) else (q == 31875986))))) else (if q < 32192154 then (if q < 32003446 then (if q < 31909408 then (q == 31889191) else (if q < 31962074 then (q == 31909408) else (q == 31962074))) else (if q < 32137295 then (if q < 32063706 then (q == 32003446) else (q == 32063706)) else (if q < 32154044 then (q == 32137295) else (q == 32154044)))) else (if q < 32346452 then (if q < 32205488 then (q == 32192154) else (if q < 32343840 then (q == 32205488) else (q == 32343840))) else (if q < 32545300 then (if q < 32467824 then (q == 32346452) else (q == 32467824)) else (if q < 32574913 then (q == 32545300) else (q == 32574913)))))) else (if q < 33337108 then (if q < 32875485 then (if q < 32749893 then (if q < 32659555 then (q == 32606178) else (if q < 32676981 then (q == 32659555) else (q == 32676981))) else (if q < 32810153 then (if q < 32763842 then (q == 32749893) else (q == 32763842)) else (if q < 32811241 then (q == 32810153) else (q == 32811241)))) else (if q < 33093987 then (if q < 32884830 then (q == 32875485) else (if q < 32901579 then (q == 32884830) else (q == 32901579))) else (if q < 33293879 then (if q < 33094371 then (q == 33093987) else (q == 33094371)) else (if q < 33320359 then (q == 33293879) else (q == 33320359))))) else (if q < 33791757 then (if q < 33557688 then (if q < 33354139 then (q == 33337108) else (if q < 33511377 then (q == 33354139) else (q == 33511377))) else (if q < 33680114 then (if q < 33619854 then (q == 33557688) else (q == 33619854)) else (if q < 33776230 then (q == 33680114) else (q == 33776230)))) else (if q < 33993217 then (if q < 33949988 then (if q < 33844423 then (q == 33791757) else (q == 33844423)) else (if q < 33966737 then (q == 33949988) else (q == 33966737))) else (if q < 34101674 then (if q < 34054095 then (q == 33993217) else (q == 34054095)) else (if q < 34104286 then (q == 34101674) else (q == 34104286))))))) else (if q < 35743221 then (if q < 34851821 then (if q < 34523765 then (if q < 34332747 then (if q < 34121035 then (q == 34106759) else (if q < 34275963 then (q == 34121035) else (q == 34275963))) else (if q < 34427649 then (if q < 34349496 then (q == 34332747) else (q == 34349496)) else (if q < 34434815 then (q == 34427649) else (q == 34434815)))) else (if q < 34692502 then (if q < 34541904 then (q == 34523765) else (if q < 34632242 then (q == 34541904) else (q == 34632242))) else (if q < 34777144 then (if q < 34716884 then (q == 34692502) else (q == 34716884)) else (if q < 34801630 then (q == 34777144) else (q == 34801630))))) else (if q < 35377688 then (if q < 34959294 then (if q < 34868570 then (q == 34851821) else (if q < 34932814 then (q == 34868570) else (q == 34932814))) else (if q < 35005605 then (if q < 34993074 then (q == 34959294) else (q == 34993074)) else (if q < 35288351 then (q == 35005605) else (q == 35288351)))) else (if q < 35549591 then (if q < 35440037 then (if q < 35437948 then (q == 35377688) else (q == 35437948)) else (if q < 35524679 then (q == 35440037) else (q == 35524679))) else (if q < 35602257 then (if q < 35588923 then (q == 35549591) else (q == 35588923)) else (if q < 35740609 then (q == 35602257) else (q == 35740609)))))) else (if q < 36490756 then (if q < 36073750 then (if q < 35875566 then (if q < 35832337 then (q == 35743221) else (if q < 35849086 then (q == 35832337) else (q == 35849086))) else (if q < 36033797 then (if q < 35971682 then (q == 35875566) else (q == 35971682)) else (if q < 36050546 then (q == 36033797) else (q == 36050546)))) else (if q < 36299738 then (if q < 36111424 then (q == 36073750) else (if q < 36185483 then (q == 36111424) else (q == 36185483))) else (if q < 36390076 then (if q < 36316487 then (q == 36299738) else (q == 36316487)) else (if q < 36450336 then (q == 36390076) else (q == 36450336))))) else (if q < 36919219 then (if q < 36659493 then (if q < 36505195 then (q == 36490756) else (if q < 36599233 then (q == 36505195) else (q == 36599233))) else (if q < 36858959 then (if q < 36767533 then (q == 36659493) else (q == 36767533)) else (if q < 36887954 then (q == 36858959) else (q == 36887954)))) else (if q < 37062934 then (if q < 37016623 then (if q < 36972596 then (q == 36919219) else (q == 36972596)) else (if q < 37046185 then (q == 37016623) else (q == 37046185))) else (if q < 37188526 then (if q < 37076883 then (q == 37062934) else (q == 37076883)) else (if q < 37197871 then (q == 37188526) else (q == 37197871))))))))) else (if q < 46359692 then (if q < 41080574 then (if q < 39013176 then (if q < 38306876 then (if q < 37824418 then (if q < 37515068 then (if q < 37407028 then (q == 37255342) else (if q < 37471272 then (q == 37407028) else (q == 37471272))) else (if q < 37633400 then (if q < 37606920 then (q == 37515068) else (q == 37606920)) else (if q < 37672732 then (q == 37633400) else (q == 37672732)))) else (if q < 37938673 then (if q < 37916146 then (q == 37824418) else (if q < 37932895 then (q == 37916146) else (q == 37932895))) else (if q < 38089271 then (if q < 38029011 then (q == 37938673) else (q == 38029011)) else (if q < 38263029 then (q == 38089271) else (q == 38263029))))) else (if q < 38685120 then (if q < 38417327 then (if q < 38357067 then (q == 38306876) else (if q < 38367136 then (q == 38357067) else (q == 38367136))) else (if q < 38645788 then (if q < 38589004 then (q == 38417327) else (q == 38589004)) else (if q < 38649882 then (q == 38645788) else (q == 38649882)))) else (if q < 38854945 then (if q < 38784142 then (q == 38685120) else (if q < 38836806 then (q == 38784142) else (q == 38836806))) else (if q < 38945283 then (if q < 38928534 then (q == 38854945) else (q == 38928534)) else (if q < 38962985 then (q == 38945283) else (q == 38962985)))))) else (if q < 40145378 then (if q < 39397417 then (if q < 39164862 then (if q < 39029925 then (q == 39013176) else (if q < 39114671 then (q == 39029925) else (q == 39114671))) else (if q < 39245855 then (if q < 39229106 then (q == 39164862) else (q == 39229106)) else (if q < 39272335 then (q == 39245855) else (q == 39272335)))) else (if q < 39690729 then (if q < 39555081 then (q == 39397417) else (if q < 39601392 then (q == 39555081) else (q == 39601392))) else (if q < 39996002 then (if q < 39901964 then (q == 39690729) else (q == 39901964)) else (if q < 40056262 then (q == 39996002) else (q == 40056262))))) else (if q < 40652111 then (if q < 40407716 then (if q < 40284723 then (q == 40145378) else (if q < 40346838 then (q == 40284723) else (q == 40346838))) else (if q < 40567469 then (if q < 40424465 then (q == 40407716) else (q == 40424465)) else (if q < 40612779 then (q == 40567469) else (q == 40612779)))) else (if q < 40845334 then (if q < 40803797 then (if q < 40703117 then (q == 40652111) else (q == 40703117)) else (if q < 40841471 then (q == 40803797) else (q == 40841471))) else (if q < 40912274 then (if q < 40895525 then (q == 40845334) else (q == 40895525)) else (if q < 41020314 then (q == 40912274) else (q == 41020314))))))) else (if q < 43276026 then (if q < 42289388 then (if q < 41568383 then (if q < 41312915 then (if q < 41155251 then (q == 41080574) else (if q < 41172000 then (q == 41155251) else (q == 41172000))) else (if q < 41359226 then (if q < 41329664 then (q == 41312915) else (q == 41329664)) else (if q < 41497580 then (q == 41359226) else (q == 41497580)))) else (if q < 41985773 then (if q < 41784313 then (q == 41568383) else (if q < 41828109 then (q == 41784313) else (q == 41828109))) else (if q < 42229187 then (if q < 42046651 then (q == 41985773) else (q == 42046651)) else (if q < 42251714 then (q == 42229187) else (q == 42251714))))) else (if q < 42794186 then (if q < 42534460 then (if q < 42325303 then (q == 42289388) else (if q < 42342052 then (q == 42325303) else (q == 42342052))) else (if q < 42619917 then (if q < 42603168 then (q == 42534460) else (q == 42603168)) else (if q < 42670108 then (q == 42619917) else (q == 42670108)))) else (if q < 42998161 then (if q < 42945497 then (if q < 42902663 then (q == 42794186) else (q == 42902663)) else (if q < 42962923 then (q == 42945497) else (q == 42962923))) else (if q < 43097183 then (if q < 43036923 then (q == 42998161) else (q == 43036923)) else (if q < 43241575 then (q == 43097183) else (q == 43241575)))))) else (if q < 44880510 then (if q < 43868122 then (if q < 43542147 then (if q < 43326217 then (q == 43276026) else (if q < 43379929 then (q == 43326217) else (q == 43379929))) else (if q < 43693032 then (if q < 43558772 then (q == 43542147) else (q == 43558772)) else (if q < 43710458 then (q == 43693032) else (q == 43710458)))) else (if q < 44309043 then (if q < 44242103 then (q == 43868122) else (if q < 44292294 then (q == 44242103) else (q == 44292294))) else (if q < 44720757 then (if q < 44660497 then (q == 44309043) else (q == 44660497)) else (if q < 44827846 then (q == 44720757) else (q == 44827846))))) else (if q < 45316606 then (if q < 45137763 then (if q < 44965152 then (q == 44880510) else (if q < 45002826 then (q == 44965152) else (q == 45002826))) else (if q < 45158375 then (if q < 45154512 then (q == 45137763) else (q == 45154512)) else (if q < 45208566 then (q == 45158375) else (q == 45208566)))) else (if q < 45625956 then (if q < 45468292 then (if q < 45333355 then (q == 45316606) else (q == 45333355)) else (if q < 45575381 then (q == 45468292) else (q == 45575381))) else (if q < 45810621 then (if q < 45750361 then (q == 45625956) else (q == 45750361)) else (if q < 46299432 then (q == 45810621) else (q == 46299432)))))))) else (if q < 51929002 then (if q < 49080627 then (if q < 47333215 then (if q < 46916209 then (if q < 46638344 then (if q < 46585680 then (q == 46359692) else (if q < 46602429 then (q == 46585680) else (q == 46602429))) else (if q < 46847501 then (if q < 46776698 then (q == 46638344) else (q == 46776698)) else (if q < 46885175 then (q == 46847501) else (q == 46885175)))) else (if q < 47198278 then (if q < 46955541 then (q == 46916209) else (if q < 47107227 then (q == 46955541) else (q == 47107227))) else (if q < 47215704 then (if q < 47198955 then (q == 47198278) else (q == 47198955)) else (if q < 47258538 then (q == 47215704) else (q == 47258538))))) else (if q < 48224615 then (if q < 47632710 then (if q < 47349964 then (q == 47333215) else (if q < 47541284 then (q == 47349964) else (q == 47541284))) else (if q < 47871813 then (if q < 47692970 then (q == 47632710) else (q == 47692970)) else (if q < 48006073 then (q == 47871813) else (q == 48006073)))) else (if q < 48643009 then (if q < 48555144 then (if q < 48288819 then (q == 48224615) else (q == 48288819)) else (if q < 48605335 then (q == 48555144) else (q == 48605335))) else (if q < 48972150 then (if q < 48837890 then (q == 48643009) else (q == 48837890)) else (if q < 48973538 then (q == 48972150) else (q == 48973538)))))) else (if q < 50838461 then (if q < 49736736 then (if q < 49315867 then (if q < 49140887 then (q == 49080627) else (if q < 49299118 then (q == 49140887) else (q == 49299118))) else (if q < 49450804 then (if q < 49390544 then (q == 49315867) else (q == 49390544)) else (if q < 49629647 then (q == 49450804) else (q == 49629647)))) else (if q < 50063402 then (if q < 49888422 then (q == 49736736) else (if q < 50046653 then (q == 49888422) else (q == 50046653))) else (if q < 50595724 then (if q < 50281944 then (q == 50063402) else (q == 50281944)) else (if q < 50612473 then (q == 50595724) else (q == 50612473))))) else (if q < 51268582 then (if q < 51029479 then (if q < 50898721 then (q == 50838461) else (if q < 50938053 then (q == 50898721) else (q == 50938053))) else (if q < 51181467 then (if q < 51089739 then (q == 51029479) else (q == 51089739)) else (if q < 51198216 then (q == 51181467) else (q == 51198216)))) else (if q < 51646256 then (if q < 51511319 then (if q < 51494570 then (q == 51268582) else (q == 51494570)) else (if q < 51511996 then (q == 51511319) else (q == 51511996))) else (if q < 51794065 then (if q < 51685588 then (q == 51646256) else (q == 51685588)) else (if q < 51854325 then (q == 51794065) else (q == 51854325))))))) else (if q < 55807611 then (if q < 53612159 then (if q < 53133505 then (if q < 52537656 then (if q < 51945751 then (q == 51929002) else (if q < 52477396 then (q == 51945751) else (q == 52477396))) else (if q < 52820402 then (if q < 52601860 then (q == 52537656) else (q == 52601860)) else (if q < 52956050 then (q == 52820402) else (q == 52956050)))) else (if q < 53376919 then (if q < 53150931 then (q == 53133505) else (if q < 53285191 then (q == 53150931) else (q == 53285191))) else (if q < 53551899 then (if q < 53393668 then (q == 53376919) else (q == 53393668)) else (if q < 53567937 then (q == 53551899) else (q == 53567937))))) else (if q < 55015854 then (if q < 54359694 then (if q < 53703585 then (q == 53612159) else (if q < 54049777 then (q == 53703585) else (q == 54049777))) else (if q < 54594985 then (if q < 54578236 then (q == 54359694) else (q == 54578236)) else (if q < 54908765 then (q == 54594985) else (q == 54908765)))) else (if q < 55325771 then (if q < 55190834 then (if q < 55151502 then (q == 55015854) else (q == 55151502)) else (if q < 55251094 then (q == 55190834) else (q == 55251094))) else (if q < 55434248 then (if q < 55342520 then (q == 55325771) else (q == 55342520)) else (if q < 55494508 then (q == 55434248) else (q == 55494508)))))) else (if q < 58831017 then (if q < 57073183 then (if q < 56107106 then (if q < 55998629 then (q == 55807611) else (if q < 56090357 then (q == 55998629) else (q == 56090357))) else (if q < 56773688 then (if q < 56242043 then (q == 56107106) else (q == 56242043)) else (if q < 56790437 then (q == 56773688) else (q == 56790437)))) else (if q < 57689960 then (if q < 57133443 then (q == 57073183) else (if q < 57446546 then (q == 57133443) else (q == 57446546))) else (if q < 57864940 then (if q < 57729292 then (q == 57689960) else (q == 57729292)) else (if q < 57880978 then (q == 57864940) else (q == 57880978))))) else (if q < 60403398 then (if q < 59487126 then (if q < 58891277 then (q == 58831017) else (if q < 59328895 then (q == 58891277) else (q == 59328895))) else (if q < 59638812 then (if q < 59503875 then (q == 59487126) else (q == 59503875)) else (if q < 59747289 then (q == 59638812) else (q == 59747289)))) else (if q < 62042333 then (if q < 61369475 then (if q < 61086729 then (q == 60403398) else (q == 61086729)) else (if q < 61386224 then (q == 61369475) else (q == 61386224))) else (if q < 63800167 then (if q < 63144058 then (q == 62042333) else (q == 63144058)) else (if q < 65682516 then (q == 63800167) else (q == 65682516)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 142718561 6744141 hit3) (upCost.drop 0) 3 71420622 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan hit3 (downCost.drop 12) 2 65682516 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan hit3 (downCost.drop 12) 1 54567971 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan hit3 (downCost.drop 11) 2 65682516 0 = false := by
  change scan hit3 (11114545 :: downCost.drop 12) 2 65682516 0 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 12) 2 65682516 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan hit3 (downCost.drop 11) 1 54867490 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan hit3 (downCost.drop 10) 2 65682516 0 = false := by
  change scan hit3 (10815026 :: downCost.drop 11) 2 65682516 0 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 11) 2 65682516 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan hit3 (downCost.drop 10) 1 55358943 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan hit3 (downCost.drop 9) 2 65682516 0 = false := by
  change scan hit3 (10323573 :: downCost.drop 10) 2 65682516 0 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 10) 2 65682516 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan hit3 (downCost.drop 9) 1 55904279 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan hit3 (downCost.drop 8) 2 65682516 0 = false := by
  change scan hit3 (9778237 :: downCost.drop 9) 2 65682516 0 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 9) 2 65682516 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan hit3 (downCost.drop 8) 1 56098685 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan hit3 (downCost.drop 7) 2 65682516 0 = false := by
  change scan hit3 (9583831 :: downCost.drop 8) 2 65682516 0 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 8) 2 65682516 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan hit3 (downCost.drop 7) 1 57171936 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan hit3 (downCost.drop 6) 2 65682516 0 = false := by
  change scan hit3 (8510580 :: downCost.drop 7) 2 65682516 0 = false
  exact scan_reassemble hit3 8510580 (downCost.drop 7) 2 65682516 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan hit3 (downCost.drop 6) 1 57407872 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan hit3 (downCost.drop 5) 2 65682516 0 = false := by
  change scan hit3 (8274644 :: downCost.drop 6) 2 65682516 0 = false
  exact scan_reassemble hit3 8274644 (downCost.drop 6) 2 65682516 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan hit3 (downCost.drop 5) 1 57902249 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan hit3 (downCost.drop 4) 2 65682516 0 = false := by
  change scan hit3 (7780267 :: downCost.drop 5) 2 65682516 0 = false
  exact scan_reassemble hit3 7780267 (downCost.drop 5) 2 65682516 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan hit3 (downCost.drop 4) 1 58161002 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan hit3 (downCost.drop 3) 2 65682516 0 = false := by
  change scan hit3 (7521514 :: downCost.drop 4) 2 65682516 0 = false
  exact scan_reassemble hit3 7521514 (downCost.drop 4) 2 65682516 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan hit3 (downCost.drop 3) 1 59885503 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan hit3 (downCost.drop 2) 2 65682516 0 = false := by
  change scan hit3 (5797013 :: downCost.drop 3) 2 65682516 0 = false
  exact scan_reassemble hit3 5797013 (downCost.drop 3) 2 65682516 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan hit3 (downCost.drop 2) 1 61930728 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan hit3 (downCost.drop 1) 2 65682516 0 = false := by
  change scan hit3 (3751788 :: downCost.drop 2) 2 65682516 0 = false
  exact scan_reassemble hit3 3751788 (downCost.drop 2) 2 65682516 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan hit3 (downCost.drop 1) 1 62690163 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan hit3 (downCost.drop 0) 2 65682516 0 = false := by
  change scan hit3 (2992353 :: downCost.drop 1) 2 65682516 0 = false
  exact scan_reassemble hit3 2992353 (downCost.drop 1) 2 65682516 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 142718561 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 142718561 78164763 2 3 6744141 12482247 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([2992353,3751788] : List ℕ).toFinset downCost.toFinset 2 3751788 6744141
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
