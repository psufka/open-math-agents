import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 146379115+74504209 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29132889 then (if q < 26052636 then (if q < 24745848 then (if q < 24278053 then (if q < 23871197 then (if q < 23806993 then (if q < 23729366 then (q == 23702886) else (if q < 23790244 then (q == 23729366) else (q == 23790244))) else (if q < 23854448 then (q == 23806993) else (if q < 23857184 then (q == 23854448) else (q == 23857184)))) else (if q < 24085645 then (if q < 24012112 then (q == 23871197) else (if q < 24028861 then (q == 24012112) else (q == 24028861))) else (if q < 24163798 then (if q < 24089739 then (q == 24085645) else (q == 24089739)) else (if q < 24223999 then (q == 24163798) else (q == 24223999))))) else (if q < 24513293 then (if q < 24402842 then (if q < 24294802 then (q == 24278053) else (if q < 24368391 then (q == 24294802) else (q == 24368391))) else (if q < 24453033 then (if q < 24428651 then (q == 24402842) else (q == 24428651)) else (if q < 24463102 then (q == 24453033) else (q == 24463102)))) else (if q < 24604719 then (if q < 24537779 then (q == 24513293) else (if q < 24554528 then (q == 24537779) else (q == 24554528))) else (if q < 24706516 then (if q < 24646256 then (q == 24604719) else (q == 24646256)) else (if q < 24741754 then (q == 24706516) else (q == 24741754)))))) else (if q < 25260828 then (if q < 24988585 then (if q < 24881496 then (if q < 24837274 then (q == 24745848) else (if q < 24880108 then (q == 24837274) else (q == 24880108))) else (if q < 24897534 then (q == 24881496) else (if q < 24950911 then (q == 24897534) else (q == 24950911)))) else (if q < 25123522 then (if q < 25024500 then (q == 24988585) else (if q < 25041249 then (q == 25024500) else (q == 25041249))) else (if q < 25176186 then (if q < 25140271 then (q == 25123522) else (q == 25140271)) else (if q < 25210637 then (q == 25176186) else (q == 25210637))))) else (if q < 25585235 then (if q < 25319114 then (if q < 25298502 then (q == 25260828) else (if q < 25302365 then (q == 25298502) else (q == 25302365))) else (if q < 25454051 then (if q < 25369305 then (q == 25319114) else (q == 25369305)) else (if q < 25493383 then (q == 25454051) else (q == 25493383)))) else (if q < 25736120 then (if q < 25611715 then (q == 25585235) else (if q < 25629031 then (q == 25611715) else (q == 25629031))) else (if q < 25796380 then (if q < 25786695 then (q == 25736120) else (q == 25786695)) else (if q < 25847573 then (q == 25796380) else (q == 25847573))))))) else (if q < 27359694 then (if q < 26762457 then (if q < 26503682 then (if q < 26335382 then (if q < 26241344 then (q == 26052636) else (if q < 26285191 then (q == 26241344) else (q == 26285191))) else (if q < 26345451 then (q == 26335382) else (if q < 26395642 then (q == 26345451) else (q == 26395642)))) else (if q < 26624103 then (if q < 26520431 then (q == 26503682) else (if q < 26595108 then (q == 26520431) else (q == 26595108))) else (if q < 26708745 then (if q < 26655368 then (q == 26624103) else (q == 26655368)) else (if q < 26746419 then (q == 26708745) else (q == 26746419))))) else (if q < 27008240 then (if q < 26898105 then (if q < 26763845 then (q == 26762457) else (if q < 26799083 then (q == 26763845) else (q == 26799083))) else (if q < 26941300 then (if q < 26937437 then (q == 26898105) else (q == 26937437)) else (if q < 26991491 then (q == 26941300) else (q == 26991491)))) else (if q < 27143177 then (if q < 27076948 then (q == 27008240) else (if q < 27092986 then (q == 27076948) else (q == 27092986))) else (if q < 27251217 then (if q < 27180851 then (q == 27143177) else (q == 27180851)) else (if q < 27267966 then (q == 27251217) else (q == 27267966)))))) else (if q < 28402780 then (if q < 27853709 then (if q < 27511380 then (if q < 27419954 then (q == 27359694) else (if q < 27493954 then (q == 27419954) else (q == 27493954))) else (if q < 27669044 then (if q < 27554214 then (q == 27511380) else (q == 27554214)) else (if q < 27836960 then (q == 27669044) else (q == 27836960)))) else (if q < 28167489 then (if q < 28043025 then (q == 27853709) else (if q < 28103285 then (q == 28043025) else (q == 28103285))) else (if q < 28385354 then (if q < 28325153 then (q == 28167489) else (q == 28325153)) else (if q < 28386031 then (q == 28385354) else (q == 28386031))))) else (if q < 28715883 then (if q < 28591094 then (if q < 28520291 then (q == 28402780) else (if q < 28537040 then (q == 28520291) else (q == 28537040))) else (if q < 28681432 then (if q < 28628768 then (q == 28591094) else (q == 28628768)) else (if q < 28699134 then (q == 28681432) else (q == 28699134)))) else (if q < 28850820 then (if q < 28766074 then (q == 28715883) else (if q < 28819786 then (q == 28766074) else (q == 28819786))) else (if q < 28998629 then (if q < 28959297 then (q == 28850820) else (q == 28959297)) else (if q < 29058889 then (q == 28998629) else (q == 29058889)))))))) else (if q < 33429181 then (if q < 31075498 then (if q < 30032412 then (if q < 29337541 then (if q < 29193149 then (if q < 29133566 then (q == 29132889) else (if q < 29150315 then (q == 29133566) else (q == 29150315))) else (if q < 29284877 then (q == 29193149) else (if q < 29301626 then (q == 29284877) else (q == 29301626)))) else (if q < 29475895 then (if q < 29376303 then (q == 29337541) else (if q < 29436563 then (q == 29376303) else (q == 29436563))) else (if q < 29615406 then (if q < 29611543 then (q == 29475895) else (q == 29611543)) else (if q < 29806424 then (q == 29615406) else (q == 29806424))))) else (if q < 30648423 then (if q < 30267703 then (if q < 30049161 then (q == 30032412) else (if q < 30160614 then (q == 30049161) else (q == 30160614))) else (if q < 30581483 then (if q < 30577620 then (q == 30267703) else (q == 30577620)) else (if q < 30598232 then (q == 30581483) else (q == 30598232)))) else (if q < 30908149 then (if q < 30756463 then (q == 30648423) else (if q < 30816723 then (q == 30756463) else (q == 30816723))) else (if q < 31015238 then (if q < 30923812 then (q == 30908149) else (q == 30923812)) else (if q < 31059460 then (q == 31015238) else (q == 31059460)))))) else (if q < 32356066 then (if q < 31564258 then (if q < 31254341 then (if q < 31233729 then (q == 31075498) else (if q < 31250478 then (q == 31233729) else (q == 31250478))) else (if q < 31342206 then (if q < 31304532 then (q == 31254341) else (q == 31304532)) else (if q < 31493892 then (q == 31342206) else (q == 31493892)))) else (if q < 31806995 then (if q < 31671347 then (q == 31564258) else (if q < 31672735 then (q == 31671347) else (q == 31672735))) else (if q < 32089741 then (if q < 32025537 then (q == 31806995) else (q == 32025537)) else (if q < 32150001 then (q == 32089741) else (q == 32150001))))) else (if q < 32941809 then (if q < 32698395 then (if q < 32638812 then (q == 32356066) else (if q < 32681646 then (q == 32638812) else (q == 32681646))) else (if q < 32773072 then (if q < 32699072 then (q == 32698395) else (q == 32699072)) else (if q < 32833332 then (q == 32773072) else (q == 32833332)))) else (if q < 33116078 then (if q < 32981141 then (q == 32941809) else (if q < 33012175 then (q == 32981141) else (q == 33012175))) else (if q < 33294921 then (if q < 33132827 then (q == 33116078) else (q == 33132827)) else (if q < 33311670 then (q == 33294921) else (q == 33311670))))))) else (if q < 36951853 then (if q < 34894524 then (if q < 33728676 then (if q < 33537658 then (if q < 33445930 then (q == 33429181) else (if q < 33446607 then (q == 33445930) else (q == 33446607))) else (if q < 33597918 then (q == 33537658) else (if q < 33689344 then (q == 33597918) else (q == 33689344)))) else (if q < 34563995 then (if q < 33788936 then (q == 33728676) else (if q < 34345453 then (q == 33788936) else (q == 34345453))) else (if q < 34738975 then (if q < 34580744 then (q == 34563995) else (q == 34580744)) else (if q < 34890661 then (q == 34738975) else (q == 34890661))))) else (if q < 35546770 then (if q < 35236853 then (if q < 35069504 then (q == 34894524) else (if q < 35176593 then (q == 35069504) else (q == 35176593))) else (if q < 35328279 then (if q < 35311530 then (q == 35236853) else (q == 35311530)) else (if q < 35486510 then (q == 35328279) else (q == 35486510)))) else (if q < 36338578 then (if q < 35655247 then (q == 35546770) else (if q < 35984388 then (q == 35655247) else (q == 35984388))) else (if q < 36621324 then (if q < 36402782 then (q == 36338578) else (q == 36402782)) else (if q < 36934427 then (q == 36621324) else (q == 36934427)))))) else (if q < 39052016 then (if q < 37607962 then (if q < 37277433 then (if q < 36994687 then (q == 36951853) else (if q < 37086113 then (q == 36994687) else (q == 37086113))) else (if q < 37368859 then (if q < 37294182 then (q == 37277433) else (q == 37294182)) else (if q < 37429119 then (q == 37368859) else (q == 37429119)))) else (if q < 38024968 then (if q < 37742222 then (q == 37607962) else (if q < 37850699 then (q == 37742222) else (q == 37850699))) else (if q < 38816776 then (if q < 38041717 then (q == 38024968) else (q == 38041717)) else (if q < 38877036 then (q == 38816776) else (q == 38877036))))) else (if q < 41530214 then (if q < 39624571 then (if q < 39472885 then (q == 39052016) else (if q < 39489634 then (q == 39472885) else (q == 39489634))) else (if q < 40934365 then (if q < 39799551 then (q == 39624571) else (q == 39799551)) else (if q < 41247468 then (q == 40934365) else (q == 41247468)))) else (if q < 42338009 then (if q < 41590474 then (q == 41530214) else (if q < 41681900 then (q == 41590474) else (q == 41681900))) else (if q < 43785926 then (if q < 43129817 then (q == 42338009) else (q == 43129817)) else (if q < 45843255 then (q == 43785926) else (q == 45843255)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 146379115 23576425 hit5) (upCost.drop 0) 5 50927784 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 28) 3 45843255 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 28) 2 31871374 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 27) 3 45843255 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 28) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 28) 3 45843255 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 27) 2 31893293 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 26) 3 45843255 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 27) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 27) 3 45843255 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 26) 2 31905737 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 25) 3 45843255 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 26) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 26) 3 45843255 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 25) 2 31949703 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 24) 3 45843255 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 25) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 25) 3 45843255 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 24) 2 31985154 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 23) 3 45843255 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 24) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 24) 3 45843255 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 23) 2 32048837 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 22) 3 45843255 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 23) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 23) 3 45843255 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 22) 2 32156283 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 21) 3 45843255 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 22) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 22) 3 45843255 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 21) 2 32220996 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 20) 3 45843255 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 21) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 21) 3 45843255 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 20) 2 32256373 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 19) 3 45843255 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 20) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 20) 3 45843255 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 19) 2 32333576 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 18) 3 45843255 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 19) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 19) 3 45843255 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 18) 2 32375570 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 17) 3 45843255 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 18) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 18) 3 45843255 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 17) 2 32466775 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 16) 3 45843255 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 17) 3 45843255 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 17) 3 45843255 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 16) 2 32871347 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 15) 3 45843255 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 16) 3 45843255 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 16) 3 45843255 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 15) 2 33014494 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 14) 3 45843255 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 15) 3 45843255 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 15) 3 45843255 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 14) 2 33255225 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 13) 3 45843255 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 14) 3 45843255 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 14) 3 45843255 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 13) 2 33342832 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 12) 3 45843255 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 13) 3 45843255 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 13) 3 45843255 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 12) 2 33841096 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 11) 3 45843255 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 12) 3 45843255 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 12) 3 45843255 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 11) 2 33953601 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 10) 3 45843255 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 11) 3 45843255 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 11) 3 45843255 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 10) 2 34318966 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 9) 3 45843255 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 10) 3 45843255 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 10) 3 45843255 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 9) 2 34728710 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 8) 3 45843255 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 3 45843255 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 3 45843255 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 9) 2 35028229 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 9) 1 23913684 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 8) 2 35028229 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 35028229 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 35028229 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 3 45843255 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 3 45843255 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 3 45843255 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 2 35519682 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 9) 1 24405137 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 35519682 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 35519682 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 35519682 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 8) 1 24704656 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 2 35519682 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 35519682 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 35519682 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 6) 3 45843255 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 3 45843255 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 3 45843255 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 9) 2 36065018 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 9) 1 24950473 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 8) 2 36065018 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 36065018 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 36065018 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 8) 1 25249992 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 7) 2 36065018 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 36065018 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 36065018 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 7) 1 25741445 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 6) 2 36065018 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 36065018 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 36065018 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 5) 3 45843255 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 3 45843255 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 3 45843255 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 9) 2 36259424 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 9) 1 25144879 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 8) 2 36259424 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 36259424 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 36259424 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 8) 1 25444398 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 7) 2 36259424 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 36259424 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 36259424 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 1 25935851 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 6) 2 36259424 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 36259424 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 36259424 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 6) 1 26481187 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 5) 2 36259424 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 36259424 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 36259424 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 4) 3 45843255 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 3 45843255 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 3 45843255 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 9) 2 37332675 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 9) 1 26218130 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 8) 2 37332675 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 37332675 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 37332675 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 8) 1 26517649 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 7) 2 37332675 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 37332675 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 37332675 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 7) 1 27009102 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 6) 2 37332675 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 37332675 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 37332675 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 6) 1 27554438 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 5) 2 37332675 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 37332675 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 37332675 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 5) 1 27748844 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 4) 2 37332675 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 37332675 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 37332675 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 3) 3 45843255 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 3 45843255 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 3 45843255 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 9) 2 37568611 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 9) 1 26454066 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 37568611 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 37568611 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 37568611 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 8) 1 26753585 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 7) 2 37568611 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 37568611 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 37568611 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 7) 1 27245038 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 6) 2 37568611 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 37568611 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 37568611 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 6) 1 27790374 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 5) 2 37568611 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 37568611 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 37568611 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 5) 1 27984780 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 4) 2 37568611 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 37568611 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 37568611 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 4) 1 29058031 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 3) 2 37568611 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 37568611 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 37568611 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 2) 3 45843255 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 3 45843255 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 3 45843255 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 9) 2 38062988 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 9) 1 26948443 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 8) 2 38062988 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 38062988 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 38062988 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 8) 1 27247962 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 7) 2 38062988 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 38062988 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 38062988 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 7) 1 27739415 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 6) 2 38062988 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 38062988 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 38062988 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 6) 1 28284751 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 5) 2 38062988 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 38062988 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 38062988 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 5) 1 28479157 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 4) 2 38062988 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 38062988 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 38062988 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 4) 1 29552408 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 3) 2 38062988 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 38062988 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 38062988 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 3) 1 29788344 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 2) 2 38062988 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 38062988 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 38062988 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 1) 3 45843255 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 3 45843255 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 3 45843255 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 9) 2 38321741 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 9) 1 27207196 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 8) 2 38321741 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 38321741 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 38321741 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 8) 1 27506715 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 7) 2 38321741 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 38321741 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 38321741 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 7) 1 27998168 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 6) 2 38321741 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 38321741 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 38321741 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 6) 1 28543504 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 5) 2 38321741 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 38321741 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 38321741 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 5) 1 28737910 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 4) 2 38321741 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 38321741 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 38321741 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 4) 1 29811161 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 3) 2 38321741 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 38321741 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 38321741 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 3) 1 30047097 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 2) 2 38321741 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 38321741 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 38321741 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 2) 1 30541474 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 1) 2 38321741 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 2 38321741 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 2 38321741 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 45843255 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 1) 3 45843255 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 1) 3 45843255 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 146379115 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 146379115 74504209 3 5 23576425 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([7521514,7780267,8274644] : List ℕ).toFinset downCost.toFinset 3 8274644 23576425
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := SparseExchangePoints.answer
