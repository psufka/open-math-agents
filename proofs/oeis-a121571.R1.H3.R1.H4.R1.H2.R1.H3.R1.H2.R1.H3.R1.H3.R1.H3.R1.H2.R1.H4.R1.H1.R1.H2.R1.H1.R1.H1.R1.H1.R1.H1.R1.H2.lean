import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893]
private def queries : List ℕ := [203558415,203755684,204189487,204214524,204726258,204770821,205531130,206271853,206357657,206365193,208123027,208281705,208467305,208477302,209077266,209337036,210005376,210661485,211546880,212989424,214166731,214914266]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 143113647+71800619 := by decide +kernel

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
private def hit5Block0 (q : ℕ) : Bool := (if q < 25085915 then (if q < 24986974 then (if q < 24906017 then (if q < 24874028 then (if q < 24852007 then (q == 24850624) else (if q < 24865127 then (q == 24852007) else (q == 24865127))) else (if q < 24895187 then (q == 24874028) else (if q < 24905340 then (q == 24895187) else (q == 24905340)))) else (if q < 24959101 then (if q < 24907961 then (q == 24906017) else (if q < 24951655 then (q == 24907961) else (q == 24951655))) else (if q < 24965454 then (q == 24959101) else (if q < 24983111 then (q == 24965454) else (q == 24983111))))) else (if q < 25009302 then (if q < 24999387 then (if q < 24988484 then (q == 24986974) else (if q < 24992575 then (q == 24988484) else (q == 24992575))) else (if q < 25003664 then (q == 24999387) else (if q < 25004522 then (q == 25003664) else (q == 25004522)))) else (if q < 25056779 then (if q < 25014864 then (q == 25009302) else (if q < 25030850 then (q == 25014864) else (q == 25030850))) else (if q < 25057328 then (q == 25056779) else (if q < 25078379 then (q == 25057328) else (q == 25078379)))))) else (if q < 25193630 then (if q < 25165110 then (if q < 25142583 then (if q < 25086592 then (q == 25085915) else (if q < 25139969 then (q == 25086592) else (q == 25139969))) else (if q < 25148754 then (q == 25142583) else (if q < 25150119 then (q == 25148754) else (q == 25150119)))) else (if q < 25179502 then (if q < 25165787 then (q == 25165110) else (if q < 25177992 then (q == 25165787) else (q == 25177992))) else (if q < 25183365 then (q == 25179502) else (if q < 25189844 then (q == 25183365) else (q == 25189844))))) else (if q < 25230307 then (if q < 25204899 then (if q < 25194682 then (q == 25193630) else (if q < 25194902 then (q == 25194682) else (q == 25194902))) else (if q < 25207456 then (q == 25204899) else (if q < 25220852 then (q == 25207456) else (q == 25220852)))) else (if q < 25248346 then (if q < 25233556 then (q == 25230307) else (if q < 25244593 then (q == 25233556) else (q == 25244593))) else (if q < 25264758 then (q == 25248346) else (if q < 25314949 then (q == 25264758) else (q == 25314949)))))))
private def hit5Block1 (q : ℕ) : Bool := (if q < 25605850 then (if q < 25473704 then (if q < 25420729 then (if q < 25395832 then (if q < 25329329 then (q == 25317098) else (if q < 25342393 then (q == 25329329) else (q == 25342393))) else (if q < 25399695 then (q == 25395832) else (if q < 25408524 then (q == 25399695) else (q == 25408524)))) else (if q < 25440190 then (if q < 25422916 then (q == 25420729) else (if q < 25430193 then (q == 25422916) else (q == 25430193))) else (if q < 25448667 then (q == 25440190) else (if q < 25463899 then (q == 25448667) else (q == 25463899))))) else (if q < 25532182 then (if q < 25508172 then (if q < 25493282 then (q == 25473704) else (if q < 25508116 then (q == 25493282) else (q == 25508116))) else (if q < 25520347 then (q == 25508172) else (if q < 25521236 then (q == 25520347) else (q == 25521236)))) else (if q < 25565130 then (if q < 25554510 then (q == 25532182) else (if q < 25558373 then (q == 25554510) else (q == 25558373))) else (if q < 25574675 then (q == 25565130) else (if q < 25601759 then (q == 25574675) else (q == 25601759)))))) else (if q < 25740110 then (if q < 25655496 then (if q < 25623647 then (if q < 25607764 then (q == 25605850) else (if q < 25621563 then (q == 25607764) else (q == 25621563))) else (if q < 25627462 then (q == 25623647) else (if q < 25648684 then (q == 25627462) else (q == 25648684)))) else (if q < 25733353 then (if q < 25691654 then (q == 25655496) else (if q < 25699190 then (q == 25691654) else (q == 25699190))) else (if q < 25734488 then (q == 25733353) else (if q < 25736019 then (q == 25734488) else (q == 25736019))))) else (if q < 25762399 then (if q < 25743973 then (if q < 25742024 then (q == 25740110) else (if q < 25742701 then (q == 25742024) else (q == 25742701))) else (if q < 25750107 then (q == 25743973) else (if q < 25753970 then (q == 25750107) else (q == 25753970)))) else (if q < 25825914 then (if q < 25763973 then (q == 25762399) else (if q < 25804863 then (q == 25763973) else (q == 25804863))) else (if q < 25833450 then (q == 25825914) else (if q < 25834127 then (q == 25833450) else (q == 25834127)))))))
private def hit5Block2 (q : ℕ) : Bool := (if q < 26064633 then (if q < 25985438 then (if q < 25928950 then (if q < 25887504 then (if q < 25876961 then (q == 25850501) else (if q < 25886416 then (q == 25876961) else (q == 25886416))) else (if q < 25900702 then (q == 25887504) else (if q < 25918953 then (q == 25900702) else (q == 25918953)))) else (if q < 25954991 then (if q < 25937379 then (q == 25928950) else (if q < 25948179 then (q == 25937379) else (q == 25948179))) else (if q < 25969800 then (q == 25954991) else (if q < 25977842 then (q == 25969800) else (q == 25977842))))) else (if q < 26040154 then (if q < 26019991 then (if q < 25992128 then (q == 25985438) else (if q < 26012293 then (q == 25992128) else (q == 26012293))) else (if q < 26030001 then (q == 26019991) else (if q < 26033983 then (q == 26030001) else (q == 26033983)))) else (if q < 26055804 then (if q < 26041519 then (q == 26040154) else (if q < 26051941 then (q == 26041519) else (q == 26051941))) else (if q < 26061265 then (q == 26055804) else (if q < 26062484 then (q == 26061265) else (q == 26062484)))))) else (if q < 26187725 then (if q < 26147230 then (if q < 26083116 then (if q < 26076864 then (q == 26064633) else (if q < 26079025 then (q == 26076864) else (q == 26079025))) else (if q < 26086302 then (q == 26083116) else (if q < 26096299 then (q == 26086302) else (q == 26096299)))) else (if q < 26168920 then (if q < 26160418 then (q == 26147230) else (if q < 26164281 then (q == 26160418) else (q == 26164281))) else (if q < 26176456 then (q == 26168920) else (if q < 26177728 then (q == 26176456) else (q == 26177728))))) else (if q < 26255707 then (if q < 26204981 then (if q < 26188291 then (q == 26187725) else (if q < 26196202 then (q == 26188291) else (q == 26196202))) else (if q < 26210619 then (q == 26204981) else (if q < 26221239 then (q == 26210619) else (q == 26221239)))) else (if q < 26285090 then (if q < 26261959 then (q == 26255707) else (if q < 26279717 then (q == 26261959) else (q == 26279717))) else (if q < 26299924 then (q == 26285090) else (if q < 26319096 then (q == 26299924) else (q == 26319096)))))))
private def hit5Block3 (q : ℕ) : Bool := (if q < 26633951 then (if q < 26490236 then (if q < 26406216 then (if q < 26355299 then (if q < 26350071 then (q == 26347763) else (if q < 26353934 then (q == 26350071) else (q == 26353934))) else (if q < 26371182 then (q == 26355299) else (if q < 26396219 then (q == 26371182) else (q == 26396219)))) else (if q < 26447066 then (if q < 26431028 then (q == 26406216) else (if q < 26446725 then (q == 26431028) else (q == 26446725))) else (if q < 26482023 then (q == 26447066) else (if q < 26489559 then (q == 26482023) else (q == 26489559))))) else (if q < 26609841 then (if q < 26528914 then (if q < 26504696 then (q == 26490236) else (if q < 26514693 then (q == 26504696) else (q == 26514693))) else (if q < 26590500 then (q == 26528914) else (if q < 26598036 then (q == 26590500) else (q == 26598036)))) else (if q < 26625909 then (if q < 26613704 then (q == 26609841) else (if q < 26622046 then (q == 26613704) else (q == 26622046))) else (if q < 26627419 then (q == 26625909) else (if q < 26628096 then (q == 26627419) else (q == 26628096)))))) else (if q < 26787689 then (if q < 26696263 then (if q < 26648237 then (if q < 26641547 then (q == 26633951) else (if q < 26642599 then (q == 26641547) else (q == 26642599))) else (if q < 26676100 then (q == 26648237) else (if q < 26695714 then (q == 26676100) else (q == 26695714)))) else (if q < 26762356 then (if q < 26709489 then (q == 26696263) else (if q < 26732973 then (q == 26709489) else (q == 26732973))) else (if q < 26777536 then (q == 26762356) else (if q < 26781518 then (q == 26777536) else (q == 26781518))))) else (if q < 26843749 then (if q < 26790310 then (if q < 26788684 then (q == 26787689) else (if q < 26789054 then (q == 26788684) else (q == 26789054))) else (if q < 26832565 then (q == 26790310) else (if q < 26833837 then (q == 26832565) else (q == 26833837)))) else (if q < 26870833 then (if q < 26843834 then (q == 26843749) else (if q < 26865460 then (q == 26843834) else (q == 26865460))) else (if q < 26874924 then (q == 26870833) else (if q < 26907953 then (q == 26874924) else (q == 26907953)))))))
private def hit5Block4 (q : ℕ) : Bool := (if q < 27265950 then (if q < 27066631 then (if q < 26968264 then (if q < 26952516 then (if q < 26935826 then (q == 26911816) else (if q < 26941199 then (q == 26935826) else (q == 26941199))) else (if q < 26956033 then (q == 26952516) else (if q < 26965290 then (q == 26956033) else (q == 26965290)))) else (if q < 27044303 then (if q < 27002427 then (q == 26968264) else (if q < 27006180 then (q == 27002427) else (q == 27006180))) else (if q < 27047459 then (q == 27044303) else (if q < 27061851 then (q == 27047459) else (q == 27061851))))) else (if q < 27188027 then (if q < 27114657 then (if q < 27072193 then (q == 27066631) else (if q < 27102834 then (q == 27072193) else (q == 27102834))) else (if q < 27147107 then (q == 27114657) else (if q < 27178563 then (q == 27147107) else (q == 27178563)))) else (if q < 27240694 then (if q < 27197298 then (q == 27188027) else (if q < 27198024 then (q == 27197298) else (q == 27198024))) else (if q < 27252231 then (q == 27240694) else (if q < 27262228 then (q == 27252231) else (q == 27262228)))))) else (if q < 27457024 then (if q < 27374954 then (if q < 27345571 then (if q < 27278181 then (q == 27265950) else (if q < 27282044 then (q == 27278181) else (q == 27282044))) else (if q < 27365598 then (q == 27345571) else (if q < 27374427 then (q == 27365598) else (q == 27374427)))) else (if q < 27389082 then (if q < 27375631 then (q == 27374954) else (if q < 27385296 then (q == 27375631) else (q == 27385296))) else (if q < 27402908 then (q == 27389082) else (if q < 27443798 then (q == 27402908) else (q == 27443798))))) else (if q < 27537845 then (if q < 27521569 then (if q < 27499858 then (q == 27457024) else (if q < 27505996 then (q == 27499858) else (q == 27505996))) else (if q < 27526942 then (q == 27521569) else (if q < 27531033 then (q == 27526942) else (q == 27531033)))) else (if q < 27615702 then (if q < 27591284 then (q == 27537845) else (if q < 27608335 then (q == 27591284) else (q == 27608335))) else (if q < 27616837 then (q == 27615702) else (if q < 27618368 then (q == 27616837) else (q == 27618368)))))))
private def hit5Block5 (q : ℕ) : Bool := (if q < 27934290 then (if q < 27797988 then (if q < 27715799 then (if q < 27703568 then (if q < 27624373 then (q == 27622459) else (if q < 27658536 then (q == 27624373) else (q == 27658536))) else (if q < 27706013 then (q == 27703568) else (if q < 27712825 then (q == 27706013) else (q == 27712825)))) else (if q < 27728302 then (if q < 27717960 then (q == 27715799) else (if q < 27727634 then (q == 27717960) else (q == 27727634))) else (if q < 27749962 then (q == 27728302) else (if q < 27791817 then (q == 27749962) else (q == 27791817))))) else (if q < 27819728 then (if q < 27803216 then (if q < 27799353 then (q == 27797988) else (if q < 27801302 then (q == 27799353) else (q == 27801302))) else (if q < 27811299 then (q == 27803216) else (if q < 27819099 then (q == 27811299) else (q == 27819099)))) else (if q < 27854133 then (if q < 27844136 then (q == 27819728) else (if q < 27853407 then (q == 27844136) else (q == 27853407))) else (if q < 27862192 then (q == 27854133) else (if q < 27894642 then (q == 27862192) else (q == 27894642)))))) else (if q < 28113133 then (if q < 28042767 then (if q < 27944833 then (if q < 27935562 then (q == 27934290) else (if q < 27938153 then (q == 27935562) else (q == 27938153))) else (if q < 27945559 then (q == 27944833) else (if q < 27958031 then (q == 27945559) else (q == 27958031)))) else (if q < 28070640 then (if q < 28057758 then (q == 28042767) else (if q < 28069963 then (q == 28057758) else (q == 28069963))) else (if q < 28087330 then (q == 28070640) else (if q < 28092968 then (q == 28087330) else (q == 28092968))))) else (if q < 28204559 then (if q < 28153628 then (if q < 28121962 then (q == 28113133) else (if q < 28143631 then (q == 28121962) else (q == 28143631))) else (if q < 28162105 then (q == 28153628) else (if q < 28187142 then (q == 28162105) else (q == 28187142)))) else (if q < 28229435 then (if q < 28204900 then (q == 28204559) else (if q < 28221610 then (q == 28204900) else (q == 28221610))) else (if q < 28236971 then (q == 28229435) else (if q < 28247393 then (q == 28236971) else (q == 28247393)))))))
private def hit5Block6 (q : ℕ) : Bool := (if q < 28546888 then (if q < 28406071 then (if q < 28313377 then (if q < 28278568 then (if q < 28271811 then (q == 28253531) else (if q < 28274477 then (q == 28271811) else (q == 28274477))) else (if q < 28280482 then (q == 28278568) else (if q < 28288565 then (q == 28280482) else (q == 28288565)))) else (if q < 28371908 then (if q < 28355870 then (q == 28313377) else (if q < 28364372 then (q == 28355870) else (q == 28364372))) else (if q < 28383743 then (q == 28371908) else (if q < 28400433 then (q == 28383743) else (q == 28400433))))) else (if q < 28475837 then (if q < 28454097 then (if q < 28411263 then (q == 28406071) else (if q < 28453548 then (q == 28411263) else (q == 28453548))) else (if q < 28457411 then (q == 28454097) else (if q < 28467408 then (q == 28457411) else (q == 28467408)))) else (if q < 28514548 then (if q < 28504395 then (q == 28475837) else (if q < 28509768 then (q == 28504395) else (q == 28509768))) else (if q < 28539352 then (q == 28514548) else (if q < 28545523 then (q == 28539352) else (q == 28545523)))))) else (if q < 28713867 then (if q < 28671033 then (if q < 28591671 then (if q < 28550751 then (q == 28546888) else (if q < 28590399 then (q == 28550751) else (q == 28590399))) else (if q < 28600942 then (q == 28591671) else (if q < 28601668 then (q == 28600942) else (q == 28601668)))) else (if q < 28700148 then (if q < 28683238 then (q == 28671033) else (if q < 28698876 then (q == 28683238) else (q == 28698876))) else (if q < 28705566 then (q == 28700148) else (if q < 28710145 then (q == 28705566) else (q == 28710145))))) else (if q < 28817498 then (if q < 28753592 then (if q < 28726098 then (q == 28713867) else (if q < 28743439 then (q == 28726098) else (q == 28743439))) else (if q < 28790302 then (q == 28753592) else (if q < 28805293 then (q == 28790302) else (q == 28805293)))) else (if q < 28823548 then (if q < 28818175 then (q == 28817498) else (if q < 28819685 then (q == 28818175) else (q == 28819685))) else (if q < 28834865 then (q == 28823548) else (if q < 28847639 then (q == 28834865) else (q == 28847639)))))))
private def hit5Block7 (q : ℕ) : Bool := (if q < 29267645 then (if q < 29060912 then (if q < 28934677 then (if q < 28901163 then (if q < 28888529 then (q == 28860668) else (if q < 28891166 then (q == 28888529) else (q == 28891166))) else (if q < 28904941 then (q == 28901163) else (if q < 28909640 then (q == 28904941) else (q == 28909640)))) else (if q < 28998528 then (if q < 28969145 then (q == 28934677) else (if q < 28969486 then (q == 28969145) else (q == 28969486))) else (if q < 29013362 then (q == 28998528) else (if q < 29028017 then (q == 29013362) else (q == 29028017))))) else (if q < 29160742 then (if q < 29103405 then (if q < 29067372 then (q == 29060912) else (if q < 29070376 then (q == 29067372) else (q == 29070376))) else (if q < 29148299 then (q == 29103405) else (if q < 29160504 then (q == 29148299) else (q == 29160504)))) else (if q < 29247270 then (if q < 29165877 then (q == 29160742) else (if q < 29201632 then (q == 29165877) else (q == 29201632))) else (if q < 29247947 then (q == 29247270) else (if q < 29257303 then (q == 29247947) else (q == 29257303)))))) else (if q < 29503748 then (if q < 29461402 then (if q < 29339373 then (if q < 29310109 then (q == 29267645) else (if q < 29327142 then (q == 29310109) else (q == 29327142))) else (if q < 29382207 then (q == 29339373) else (if q < 29446411 then (q == 29382207) else (q == 29446411)))) else (if q < 29490684 then (if q < 29473633 then (q == 29461402) else (if q < 29475794 then (q == 29473633) else (q == 29475794))) else (if q < 29490974 then (q == 29490684) else (if q < 29501127 then (q == 29490974) else (q == 29501127))))) else (if q < 29588362 then (if q < 29561050 then (if q < 29540885 then (q == 29503748) else (if q < 29557187 then (q == 29540885) else (q == 29557187))) else (if q < 29569879 then (q == 29561050) else (if q < 29584271 then (q == 29569879) else (q == 29584271)))) else (if q < 29674166 then (if q < 29595174 then (q == 29588362) else (if q < 29652476 then (q == 29595174) else (q == 29652476))) else (if q < 29681702 then (q == 29674166) else (if q < 29701448 then (q == 29681702) else (q == 29701448)))))))
private def hit5Block8 (q : ℕ) : Bool := (if q < 30267602 then (if q < 29987269 then (if q < 29860545 then (if q < 29736482 then (if q < 29717021 then (q == 29715865) else (if q < 29726485 then (q == 29717021) else (q == 29726485))) else (if q < 29760897 then (q == 29736482) else (if q < 29816639 then (q == 29760897) else (q == 29816639)))) else (if q < 29913412 then (if q < 29901465 then (q == 29860545) else (if q < 29911462 then (q == 29901465) else (q == 29911462))) else (if q < 29923754 then (q == 29913412) else (if q < 29952312 then (q == 29923754) else (q == 29952312))))) else (if q < 30153483 then (if q < 30038316 then (if q < 29994805 then (q == 29987269) else (if q < 29995482 then (q == 29994805) else (q == 29995482))) else (if q < 30129742 then (q == 30038316) else (if q < 30146793 then (q == 30129742) else (q == 30146793)))) else (if q < 30251283 then (if q < 30238219 then (q == 30153483) else (if q < 30244471 then (q == 30238219) else (q == 30244471))) else (if q < 30262229 then (q == 30251283) else (if q < 30266092 then (q == 30262229) else (q == 30266092)))))) else (if q < 30357557 then (if q < 30331806 then (if q < 30304722 then (if q < 30282782 then (q == 30267602) else (if q < 30288420 then (q == 30282782) else (q == 30288420))) else (if q < 30308585 then (q == 30304722) else (if q < 30330275 then (q == 30308585) else (q == 30330275)))) else (if q < 30337811 then (if q < 30335897 then (q == 30331806) else (if q < 30336446 then (q == 30335897) else (q == 30336446))) else (if q < 30339083 then (q == 30337811) else (if q < 30349080 then (q == 30339083) else (q == 30349080))))) else (if q < 30472748 then (if q < 30429237 then (if q < 30382594 then (q == 30357557) else (if q < 30421701 then (q == 30382594) else (q == 30421701))) else (if q < 30441072 then (q == 30429237) else (if q < 30463400 then (q == 30441072) else (q == 30463400)))) else (if q < 30511426 then (if q < 30474020 then (q == 30472748) else (if q < 30484017 then (q == 30474020) else (q == 30484017))) else (if q < 30596216 then (q == 30511426) else (if q < 30608080 then (q == 30596216) else (q == 30608080)))))))
private def hit5Block9 (q : ℕ) : Bool := (if q < 31208814 then (if q < 30923711 then (if q < 30743017 then (if q < 30658997 then (if q < 30649000 then (q == 30608421) else (if q < 30651591 then (q == 30649000) else (q == 30651591))) else (if q < 30699847 then (q == 30658997) else (if q < 30742340 then (q == 30699847) else (q == 30742340)))) else (if q < 30880877 then (if q < 30771196 then (q == 30743017) else (if q < 30785851 then (q == 30771196) else (q == 30785851))) else (if q < 30894328 then (q == 30880877) else (if q < 30918338 then (q == 30894328) else (q == 30918338))))) else (if q < 31026815 then (if q < 30985754 then (if q < 30938891 then (q == 30923711) else (if q < 30949044 then (q == 30938891) else (q == 30949044))) else (if q < 30992006 then (q == 30985754) else (if q < 31015137 then (q == 30992006) else (q == 31015137)))) else (if q < 31083981 then (if q < 31043091 then (q == 31026815) else (if q < 31077810 then (q == 31043091) else (q == 31077810))) else (if q < 31085346 then (q == 31083981) else (if q < 31129619 then (q == 31085346) else (q == 31129619)))))) else (if q < 31618379 then (if q < 31358143 then (if q < 31264556 then (if q < 31223206 then (q == 31208814) else (if q < 31258961 then (q == 31223206) else (q == 31258961))) else (if q < 31343751 then (q == 31264556) else (if q < 31355956 then (q == 31343751) else (q == 31355956)))) else (if q < 31518731 then (if q < 31439536 then (q == 31358143) else (if q < 31443399 then (q == 31439536) else (q == 31443399))) else (if q < 31536986 then (q == 31518731) else (if q < 31598214 then (q == 31536986) else (q == 31598214))))) else (if q < 31774350 then (if q < 31699200 then (if q < 31641863 then (q == 31618379) else (if q < 31671246 then (q == 31641863) else (q == 31671246))) else (if q < 31710146 then (q == 31699200) else (if q < 31752639 then (q == 31710146) else (q == 31752639)))) else (if q < 31785728 then (if q < 31779723 then (q == 31774350) else (if q < 31783814 then (q == 31779723) else (q == 31783814))) else (if q < 31793811 then (q == 31785728) else (if q < 31869618 then (q == 31793811) else (q == 31869618)))))))
private def hit5Block10 (q : ℕ) : Bool := (if q < 32533263 then (if q < 32254323 then (if q < 32095645 then (if q < 31970741 then (if q < 31911317 then (q == 31877154) else (if q < 31920665 then (q == 31911317) else (q == 31920665))) else (if q < 31981083 then (q == 31970741) else (if q < 32012091 then (q == 31981083) else (q == 32012091)))) else (if q < 32187071 then (if q < 32096917 then (q == 32095645) else (if q < 32106914 then (q == 32096917) else (q == 32106914))) else (if q < 32190934 then (q == 32187071) else (if q < 32204122 then (q == 32190934) else (q == 32204122))))) else (if q < 32414886 then (if q < 32365914 then (if q < 32323421 then (q == 32254323) else (if q < 32345749 then (q == 32323421) else (q == 32345749))) else (if q < 32366255 then (q == 32365914) else (if q < 32393775 then (q == 32366255) else (q == 32393775)))) else (if q < 32457681 then (if q < 32439923 then (q == 32414886) else (if q < 32449920 then (q == 32439923) else (q == 32449920))) else (if q < 32525727 then (q == 32457681) else (if q < 32531349 then (q == 32525727) else (q == 32531349)))))) else (if q < 32966648 then (if q < 32706878 then (if q < 32653545 then (if q < 32541346 then (q == 32533263) else (if q < 32624689 then (q == 32541346) else (q == 32624689))) else (if q < 32665750 then (q == 32653545) else (if q < 32668200 then (q == 32665750) else (q == 32668200)))) else (if q < 32843180 then (if q < 32800687 then (q == 32706878) else (if q < 32806060 then (q == 32800687) else (q == 32806060))) else (if q < 32887453 then (q == 32843180) else (if q < 32951657 then (q == 32887453) else (q == 32951657))))) else (if q < 33113790 then (if q < 32996220 then (if q < 32979530 then (q == 32966648) else (if q < 32981040 then (q == 32979530) else (q == 32981040))) else (if q < 33001858 then (q == 32996220) else (if q < 33049884 then (q == 33001858) else (q == 33049884)))) else (if q < 33197455 then (if q < 33141310 then (q == 33113790) else (if q < 33187458 then (q == 33141310) else (q == 33187458))) else (if q < 33222267 then (q == 33197455) else (if q < 33280798 then (q == 33222267) else (q == 33280798)))))))
private def hit5Block11 (q : ℕ) : Bool := (if q < 34382523 then (if q < 33793666 then (if q < 33543562 then (if q < 33413285 then (if q < 33321885 then (q == 33309654) else (if q < 33401080 then (q == 33321885) else (q == 33401080))) else (if q < 33418658 then (q == 33413285) else (if q < 33500728 then (q == 33418658) else (q == 33500728)))) else (if q < 33699192 then (if q < 33553595 then (q == 33543562) else (if q < 33634988 then (q == 33553595) else (q == 33634988))) else (if q < 33728575 then (q == 33699192) else (if q < 33756529 then (q == 33728575) else (q == 33756529))))) else (if q < 34057189 then (if q < 33977994 then (if q < 33797419 then (q == 33793666) else (if q < 33843057 then (q == 33797419) else (q == 33843057))) else (if q < 33979266 then (q == 33977994) else (if q < 33989263 then (q == 33979266) else (q == 33989263)))) else (if q < 34248263 then (if q < 34069420 then (q == 34057189) else (if q < 34156837 then (q == 34069420) else (q == 34156837))) else (if q < 34248604 then (q == 34248263) else (if q < 34291097 then (q == 34248604) else (q == 34291097)))))) else (if q < 34848997 then (if q < 34589227 then (if q < 34449775 then (if q < 34399574 then (q == 34382523) else (if q < 34423584 then (q == 34399574) else (q == 34423584))) else (if q < 34497252 then (q == 34449775) else (if q < 34583056 then (q == 34497252) else (q == 34583056)))) else (if q < 34635375 then (if q < 34590592 then (q == 34589227) else (if q < 34634103 then (q == 34590592) else (q == 34634103))) else (if q < 34645372 then (q == 34635375) else (if q < 34725529 then (q == 34645372) else (q == 34725529))))) else (if q < 35147109 then (if q < 34904372 then (if q < 34861202 then (q == 34848997) else (if q < 34863389 then (q == 34861202) else (q == 34863389))) else (if q < 34996139 then (q == 34904372) else (if q < 35038632 then (q == 34996139) else (q == 35038632)))) else (if q < 35245336 then (if q < 35171119 then (q == 35147109) else (if q < 35176492 then (q == 35171119) else (q == 35176492))) else (if q < 35338127 then (q == 35245336) else (if q < 35381638 then (q == 35338127) else (q == 35381638)))))))
private def hit5Block12 (q : ℕ) : Bool := (if q < 37302665 then (if q < 36507104 then (if q < 35610924 then (if q < 35517337 then (if q < 35505106 then (q == 35425911) else (q == 35505106)) else (if q < 35519498 then (q == 35517337) else (if q < 35600891 then (q == 35519498) else (q == 35600891)))) else (if q < 36267033 then (if q < 36038509 then (q == 35610924) else (if q < 36173446 then (q == 36038509) else (q == 36173446))) else (if q < 36305933 then (q == 36267033) else (if q < 36348426 then (q == 36305933) else (q == 36348426))))) else (if q < 36829555 then (if q < 36692704 then (if q < 36619036 then (q == 36507104) else (q == 36619036)) else (if q < 36702701 then (q == 36692704) else (if q < 36786044 then (q == 36702701) else (q == 36786044)))) else (if q < 37053468 then (if q < 36920981 then (q == 36829555) else (if q < 36962042 then (q == 36920981) else (q == 36962042))) else (if q < 37058841 then (q == 37053468) else (if q < 37095961 then (q == 37058841) else (q == 37095961)))))) else (if q < 38978310 then (if q < 37796343 then (if q < 37562435 then (if q < 37483240 then (q == 37302665) else (q == 37483240)) else (if q < 37709577 then (q == 37562435) else (if q < 37714950 then (q == 37709577) else (q == 37714950)))) else (if q < 38501385 then (if q < 38139349 then (q == 37796343) else (if q < 38230775 then (q == 38139349) else (q == 38230775))) else (if q < 38543878 then (q == 38501385) else (if q < 38886884 then (q == 38543878) else (q == 38886884))))) else (if q < 40334801 then (if q < 39634419 then (if q < 39157494 then (q == 38978310) else (q == 39157494)) else (if q < 39678692 then (q == 39634419) else (if q < 39772279 then (q == 39678692) else (q == 39772279)))) else (if q < 41214823 then (if q < 40426227 then (q == 40334801) else (if q < 41082336 then (q == 40426227) else (q == 41082336))) else (if q < 42392130 then (q == 41214823) else (if q < 43139665 then (q == 42392130) else (q == 43139665)))))))
private def hit5 (q : ℕ) : Bool := (if q < 28253531 then (if q < 26347763 then (if q < 25317098 then hit5Block0 q else (if q < 25850501 then hit5Block1 q else hit5Block2 q)) else (if q < 26911816 then hit5Block3 q else (if q < 27622459 then hit5Block4 q else hit5Block5 q))) else (if q < 30608421 then (if q < 28860668 then hit5Block6 q else (if q < 29715865 then hit5Block7 q else hit5Block8 q)) else (if q < 33309654 then (if q < 31877154 then hit5Block9 q else hit5Block10 q) else (if q < 35425911 then hit5Block11 q else hit5Block12 q))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 143113647 24850582 hit5) (upCost.drop 0) 5 46950037 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 5) 4 43139665 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 6) 3 34865021 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 6) 2 26354441 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 5) 3 34865021 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 34865021 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 34865021 8274644
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 4) 4 43139665 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 4 43139665 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 4 43139665 0
    (by decide) (by decide) down5Chunk0 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 6) 3 35359398 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 6) 2 26848818 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 5) 3 35359398 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 35359398 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 35359398 7780267
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 5) 2 27084754 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 4) 3 35359398 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 35359398 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 35359398 7780267
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 3) 4 43139665 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 4 43139665 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 4 43139665 0
    (by decide) (by decide) down5Chunk4 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 6) 3 35618151 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 6) 2 27107571 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 5) 3 35618151 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 35618151 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 35618151 7521514
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 5) 2 27343507 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 4) 3 35618151 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 35618151 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 35618151 7521514
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 5) 2 27837884 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 5) 1 19563240 23576425 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 4) 2 27837884 15301781 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 27837884 15301781 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 27837884 15301781
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 3) 3 35618151 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 35618151 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 35618151 7521514
    (by decide) (by decide) down5Chunk15 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 2) 4 43139665 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 4 43139665 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 4 43139665 0
    (by decide) (by decide) down5Chunk10 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 9) 3 37342652 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 9) 2 27019079 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 8) 3 37342652 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 3 37342652 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 3 37342652 5797013
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 8) 2 27564415 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 7) 3 37342652 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 3 37342652 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 3 37342652 5797013
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 7) 2 27758821 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 6) 3 37342652 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 3 37342652 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 3 37342652 5797013
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 11) 2 28832072 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 11) 1 17717527 25422138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 10) 2 28832072 14307593 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 28832072 14307593 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 28832072 14307593
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 10) 1 18017046 25122619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 9) 2 28832072 14307593 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 28832072 14307593 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 28832072 14307593
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 9) 1 18508499 24631166 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 8) 2 28832072 14307593 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 28832072 14307593 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 28832072 14307593
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 8) 1 19053835 24085830 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 7) 2 28832072 14307593 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 28832072 14307593 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 28832072 14307593
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 7) 1 19248241 23891424 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 6) 2 28832072 14307593 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 28832072 14307593 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 28832072 14307593
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 5) 3 37342652 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 37342652 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 37342652 5797013
    (by decide) (by decide) down5Chunk27 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 11) 2 29068008 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 11) 1 17953463 25186202 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 10) 2 29068008 14071657 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29068008 14071657 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29068008 14071657
    (by decide) (by decide) down5Chunk40 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 10) 1 18252982 24886683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 9) 2 29068008 14071657 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 29068008 14071657 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 29068008 14071657
    (by decide) (by decide) down5Chunk42 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 9) 1 18744435 24395230 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 8) 2 29068008 14071657 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 29068008 14071657 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 29068008 14071657
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 8) 1 19289771 23849894 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 7) 2 29068008 14071657 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 29068008 14071657 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 29068008 14071657
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 7) 1 19484177 23655488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 6) 2 29068008 14071657 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 29068008 14071657 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 29068008 14071657
    (by decide) (by decide) down5Chunk48 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 6) 1 20557428 22582237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 5) 2 29068008 14071657 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 29068008 14071657 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 29068008 14071657
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 4) 3 37342652 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 37342652 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 37342652 5797013
    (by decide) (by decide) down5Chunk39 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 11) 2 29562385 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 11) 1 18447840 24691825 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 10) 2 29562385 13577280 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29562385 13577280 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29562385 13577280
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 10) 1 18747359 24392306 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 9) 2 29562385 13577280 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 29562385 13577280 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 29562385 13577280
    (by decide) (by decide) down5Chunk56 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 9) 1 19238812 23900853 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 8) 2 29562385 13577280 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 29562385 13577280 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 29562385 13577280
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 8) 1 19784148 23355517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 7) 2 29562385 13577280 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 29562385 13577280 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 29562385 13577280
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 7) 1 19978554 23161111 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 6) 2 29562385 13577280 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 29562385 13577280 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 29562385 13577280
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 6) 1 21051805 22087860 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 5) 2 29562385 13577280 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 29562385 13577280 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 29562385 13577280
    (by decide) (by decide) down5Chunk64 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 5) 1 21287741 21851924 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 4) 2 29562385 13577280 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 29562385 13577280 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 29562385 13577280
    (by decide) (by decide) down5Chunk66 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 3) 3 37342652 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 37342652 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 37342652 5797013
    (by decide) (by decide) down5Chunk53 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 11) 2 29821138 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 11) 1 18706593 24433072 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 10) 2 29821138 13318527 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29821138 13318527 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29821138 13318527
    (by decide) (by decide) down5Chunk70 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 10) 1 19006112 24133553 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 9) 2 29821138 13318527 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 29821138 13318527 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 29821138 13318527
    (by decide) (by decide) down5Chunk72 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 9) 1 19497565 23642100 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 8) 2 29821138 13318527 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 29821138 13318527 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 29821138 13318527
    (by decide) (by decide) down5Chunk74 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 8) 1 20042901 23096764 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 7) 2 29821138 13318527 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 29821138 13318527 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 29821138 13318527
    (by decide) (by decide) down5Chunk76 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 7) 1 20237307 22902358 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 6) 2 29821138 13318527 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 29821138 13318527 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 29821138 13318527
    (by decide) (by decide) down5Chunk78 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 6) 1 21310558 21829107 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 5) 2 29821138 13318527 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 29821138 13318527 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 29821138 13318527
    (by decide) (by decide) down5Chunk80 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 5) 1 21546494 21593171 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 4) 2 29821138 13318527 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 29821138 13318527 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 29821138 13318527
    (by decide) (by decide) down5Chunk82 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 4) 1 22040871 21098794 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 3) 2 29821138 13318527 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 29821138 13318527 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 29821138 13318527
    (by decide) (by decide) down5Chunk84 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 2) 3 37342652 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 3 37342652 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 3 37342652 5797013
    (by decide) (by decide) down5Chunk69 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 1) 4 43139665 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 4 43139665 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 4 43139665 0
    (by decide) (by decide) down5Chunk20 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 12) 3 39387877 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 12) 2 27863588 15276077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 11) 3 39387877 3751788 = false := by
  change scan hit5 (11524289 :: downCost.drop 12) 3 39387877 3751788 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 12) 3 39387877 3751788
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 11) 2 28273332 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 10) 3 39387877 3751788 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 3 39387877 3751788 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 3 39387877 3751788
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 11) 2 28572851 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 11) 1 17458306 25681359 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 10) 2 28572851 14566814 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 28572851 14566814 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 28572851 14566814
    (by decide) (by decide) down5Chunk94 down5Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 9) 3 39387877 3751788 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 3 39387877 3751788 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 3 39387877 3751788
    (by decide) (by decide) down5Chunk93 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 11) 2 29064304 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 11) 1 17949759 25189906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 10) 2 29064304 14075361 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29064304 14075361 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29064304 14075361
    (by decide) (by decide) down5Chunk98 down5Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 10) 1 18249278 24890387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 9) 2 29064304 14075361 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 29064304 14075361 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 29064304 14075361
    (by decide) (by decide) down5Chunk100 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 8) 3 39387877 3751788 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 3 39387877 3751788 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 3 39387877 3751788
    (by decide) (by decide) down5Chunk97 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 11) 2 29609640 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 11) 1 18495095 24644570 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 10) 2 29609640 13530025 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29609640 13530025 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29609640 13530025
    (by decide) (by decide) down5Chunk104 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 10) 1 18794614 24345051 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 9) 2 29609640 13530025 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 29609640 13530025 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 29609640 13530025
    (by decide) (by decide) down5Chunk106 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 9) 1 19286067 23853598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 8) 2 29609640 13530025 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 29609640 13530025 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 29609640 13530025
    (by decide) (by decide) down5Chunk108 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 7) 3 39387877 3751788 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 3 39387877 3751788 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 3 39387877 3751788
    (by decide) (by decide) down5Chunk103 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 11) 2 29804046 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 11) 1 18689501 24450164 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 10) 2 29804046 13335619 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29804046 13335619 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29804046 13335619
    (by decide) (by decide) down5Chunk112 down5Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 10) 1 18989020 24150645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 9) 2 29804046 13335619 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 29804046 13335619 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 29804046 13335619
    (by decide) (by decide) down5Chunk114 down5Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 9) 1 19480473 23659192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 8) 2 29804046 13335619 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 29804046 13335619 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 29804046 13335619
    (by decide) (by decide) down5Chunk116 down5Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 8) 1 20025809 23113856 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 7) 2 29804046 13335619 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 29804046 13335619 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 29804046 13335619
    (by decide) (by decide) down5Chunk118 down5Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 6) 3 39387877 3751788 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 3 39387877 3751788 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 3 39387877 3751788
    (by decide) (by decide) down5Chunk111 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 11) 2 30877297 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 11) 1 19762752 23376913 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 10) 2 30877297 12262368 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 30877297 12262368 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 30877297 12262368
    (by decide) (by decide) down5Chunk122 down5Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 10) 1 20062271 23077394 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 9) 2 30877297 12262368 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 30877297 12262368 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 30877297 12262368
    (by decide) (by decide) down5Chunk124 down5Chunk125

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 9) 1 20553724 22585941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 8) 2 30877297 12262368 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 30877297 12262368 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 30877297 12262368
    (by decide) (by decide) down5Chunk126 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 8) 1 21099060 22040605 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 7) 2 30877297 12262368 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 30877297 12262368 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 30877297 12262368
    (by decide) (by decide) down5Chunk128 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 7) 1 21293466 21846199 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 6) 2 30877297 12262368 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 30877297 12262368 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 30877297 12262368
    (by decide) (by decide) down5Chunk130 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 5) 3 39387877 3751788 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 39387877 3751788 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 39387877 3751788
    (by decide) (by decide) down5Chunk121 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 11) 2 31113233 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 11) 1 19998688 23140977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 10) 2 31113233 12026432 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 31113233 12026432 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 31113233 12026432
    (by decide) (by decide) down5Chunk134 down5Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 10) 1 20298207 22841458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 9) 2 31113233 12026432 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 31113233 12026432 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 31113233 12026432
    (by decide) (by decide) down5Chunk136 down5Chunk137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 9) 1 20789660 22350005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 8) 2 31113233 12026432 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 31113233 12026432 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 31113233 12026432
    (by decide) (by decide) down5Chunk138 down5Chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 8) 1 21334996 21804669 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 7) 2 31113233 12026432 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 31113233 12026432 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 31113233 12026432
    (by decide) (by decide) down5Chunk140 down5Chunk141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 7) 1 21529402 21610263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 6) 2 31113233 12026432 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 31113233 12026432 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 31113233 12026432
    (by decide) (by decide) down5Chunk142 down5Chunk143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 6) 1 22602653 20537012 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan hit5 (downCost.drop 5) 2 31113233 12026432 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 31113233 12026432 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 31113233 12026432
    (by decide) (by decide) down5Chunk144 down5Chunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan hit5 (downCost.drop 4) 3 39387877 3751788 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 39387877 3751788 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 39387877 3751788
    (by decide) (by decide) down5Chunk133 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan hit5 (downCost.drop 11) 2 31607610 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan hit5 (downCost.drop 11) 1 20493065 22646600 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan hit5 (downCost.drop 10) 2 31607610 11532055 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 31607610 11532055 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 31607610 11532055
    (by decide) (by decide) down5Chunk148 down5Chunk149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan hit5 (downCost.drop 10) 1 20792584 22347081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan hit5 (downCost.drop 9) 2 31607610 11532055 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 31607610 11532055 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 31607610 11532055
    (by decide) (by decide) down5Chunk150 down5Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan hit5 (downCost.drop 9) 1 21284037 21855628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan hit5 (downCost.drop 8) 2 31607610 11532055 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 31607610 11532055 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 31607610 11532055
    (by decide) (by decide) down5Chunk152 down5Chunk153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan hit5 (downCost.drop 8) 1 21829373 21310292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan hit5 (downCost.drop 7) 2 31607610 11532055 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 31607610 11532055 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 31607610 11532055
    (by decide) (by decide) down5Chunk154 down5Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan hit5 (downCost.drop 7) 1 22023779 21115886 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan hit5 (downCost.drop 6) 2 31607610 11532055 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 31607610 11532055 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 31607610 11532055
    (by decide) (by decide) down5Chunk156 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan hit5 (downCost.drop 6) 1 23097030 20042635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan hit5 (downCost.drop 5) 2 31607610 11532055 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 31607610 11532055 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 31607610 11532055
    (by decide) (by decide) down5Chunk158 down5Chunk159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan hit5 (downCost.drop 5) 1 23332966 19806699 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan hit5 (downCost.drop 4) 2 31607610 11532055 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 31607610 11532055 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 31607610 11532055
    (by decide) (by decide) down5Chunk160 down5Chunk161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan hit5 (downCost.drop 3) 3 39387877 3751788 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 39387877 3751788 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 39387877 3751788
    (by decide) (by decide) down5Chunk147 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan hit5 (downCost.drop 11) 2 31866363 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan hit5 (downCost.drop 11) 1 20751818 22387847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan hit5 (downCost.drop 10) 2 31866363 11273302 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 31866363 11273302 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 31866363 11273302
    (by decide) (by decide) down5Chunk164 down5Chunk165

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan hit5 (downCost.drop 10) 1 21051337 22088328 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan hit5 (downCost.drop 9) 2 31866363 11273302 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 31866363 11273302 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 31866363 11273302
    (by decide) (by decide) down5Chunk166 down5Chunk167

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan hit5 (downCost.drop 9) 1 21542790 21596875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan hit5 (downCost.drop 8) 2 31866363 11273302 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 31866363 11273302 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 31866363 11273302
    (by decide) (by decide) down5Chunk168 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan hit5 (downCost.drop 8) 1 22088126 21051539 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan hit5 (downCost.drop 7) 2 31866363 11273302 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 31866363 11273302 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 31866363 11273302
    (by decide) (by decide) down5Chunk170 down5Chunk171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan hit5 (downCost.drop 7) 1 22282532 20857133 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan hit5 (downCost.drop 6) 2 31866363 11273302 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 31866363 11273302 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 31866363 11273302
    (by decide) (by decide) down5Chunk172 down5Chunk173

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan hit5 (downCost.drop 6) 1 23355783 19783882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan hit5 (downCost.drop 5) 2 31866363 11273302 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 31866363 11273302 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 31866363 11273302
    (by decide) (by decide) down5Chunk174 down5Chunk175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan hit5 (downCost.drop 5) 1 23591719 19547946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan hit5 (downCost.drop 4) 2 31866363 11273302 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 31866363 11273302 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 31866363 11273302
    (by decide) (by decide) down5Chunk176 down5Chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan hit5 (downCost.drop 4) 1 24086096 19053569 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan hit5 (downCost.drop 3) 2 31866363 11273302 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 31866363 11273302 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 31866363 11273302
    (by decide) (by decide) down5Chunk178 down5Chunk179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan hit5 (downCost.drop 2) 3 39387877 3751788 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 3 39387877 3751788 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 3 39387877 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan hit5 (downCost.drop 11) 2 33590864 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan hit5 (downCost.drop 11) 1 22476319 20663346 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan hit5 (downCost.drop 10) 2 33590864 9548801 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 33590864 9548801 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 33590864 9548801
    (by decide) (by decide) down5Chunk182 down5Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan hit5 (downCost.drop 10) 1 22775838 20363827 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan hit5 (downCost.drop 9) 2 33590864 9548801 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 33590864 9548801 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 33590864 9548801
    (by decide) (by decide) down5Chunk184 down5Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan hit5 (downCost.drop 9) 1 23267291 19872374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan hit5 (downCost.drop 8) 2 33590864 9548801 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 33590864 9548801 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 33590864 9548801
    (by decide) (by decide) down5Chunk186 down5Chunk187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan hit5 (downCost.drop 8) 1 23812627 19327038 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan hit5 (downCost.drop 7) 2 33590864 9548801 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 33590864 9548801 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 33590864 9548801
    (by decide) (by decide) down5Chunk188 down5Chunk189

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan hit5 (downCost.drop 7) 1 24007033 19132632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan hit5 (downCost.drop 6) 2 33590864 9548801 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 33590864 9548801 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 33590864 9548801
    (by decide) (by decide) down5Chunk190 down5Chunk191

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan hit5 (downCost.drop 6) 1 25080284 18059381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan hit5 (downCost.drop 5) 2 33590864 9548801 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 33590864 9548801 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 33590864 9548801
    (by decide) (by decide) down5Chunk192 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan hit5 (downCost.drop 5) 1 25316220 17823445 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan hit5 (downCost.drop 4) 2 33590864 9548801 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 33590864 9548801 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 33590864 9548801
    (by decide) (by decide) down5Chunk194 down5Chunk195

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan hit5 (downCost.drop 4) 1 25810597 17329068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan hit5 (downCost.drop 3) 2 33590864 9548801 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 33590864 9548801 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 33590864 9548801
    (by decide) (by decide) down5Chunk196 down5Chunk197

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan hit5 (downCost.drop 3) 1 26069350 17070315 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan hit5 (downCost.drop 2) 2 33590864 9548801 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 2 33590864 9548801 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 2 33590864 9548801
    (by decide) (by decide) down5Chunk198 down5Chunk199

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan hit5 (downCost.drop 1) 3 39387877 3751788 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 3 39387877 3751788 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 3 39387877 3751788
    (by decide) (by decide) down5Chunk181 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 4 43139665 0 = false := by
  change scan hit5 (3751788 :: downCost.drop 1) 4 43139665 0 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 1) 4 43139665 0
    (by decide) (by decide) down5Chunk88 down5Chunk201

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143113647 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143113647 71800619 4 5 24850582 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([3751788,5797013,7521514,7780267] : List ℕ).toFinset downCost.toFinset 4 7780267 24850582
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
