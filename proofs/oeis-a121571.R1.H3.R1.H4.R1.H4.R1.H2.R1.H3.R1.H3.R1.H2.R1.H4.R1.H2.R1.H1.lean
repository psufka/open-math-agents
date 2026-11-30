import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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



private def downCost : List ℕ := [0,656109,2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+107960015 := by decide +kernel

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
private def hit1 (q : ℕ) : Bool := (if q < 65460719 then (if q < 39900679 then (if q < 22695927 then (if q < 16950590 then (if q < 9274862 then (if q < 8092376 then (q == 2009664) else (q == 8092376)) else (if q < 13837713 then (q == 9274862) else (q == 13837713))) else (if q < 21185443 then (if q < 18133076 then (q == 16950590) else (q == 18133076)) else (if q < 22367929 then (q == 21185443) else (q == 22367929)))) else (if q < 35024746 then (if q < 29279409 then (if q < 26930780 then (q == 22695927) else (q == 26930780)) else (if q < 30461895 then (q == 29279409) else (q == 30461895))) else (if q < 36213488 then (if q < 35031002 then (q == 35024746) else (q == 35031002)) else (if q < 38718193 then (q == 36213488) else (q == 38718193))))) else (if q < 54845239 then (if q < 45216755 then (if q < 44034269 then (if q < 40776339 then (q == 39900679) else (q == 40776339)) else (if q < 44463530 then (q == 44034269) else (q == 44463530))) else (if q < 49779606 then (if q < 49099902 then (q == 45216755) else (q == 49099902)) else (if q < 50282388 then (q == 49779606) else (q == 50282388)))) else (if q < 61172904 then (if q < 56660782 then (if q < 55478296 then (q == 54845239) else (q == 55478296)) else (if q < 59990418 then (q == 56660782) else (q == 59990418))) else (if q < 62873415 then (if q < 61223633 then (q == 61172904) else (q == 61223633)) else (if q < 64055901 then (q == 62873415) else (if q < 64278233 then (q == 64055901) else (q == 64278233))))))) else (if q < 88358104 then (if q < 76691943 then (if q < 70946606 then (if q < 68618752 then (if q < 65735755 then (q == 65460719) else (q == 65735755)) else (if q < 70023570 then (q == 68618752) else (q == 70023570))) else (if q < 74672877 then (if q < 72129092 then (q == 70946606) else (q == 72129092)) else (if q < 75855363 then (q == 74672877) else (q == 75855363)))) else (if q < 84696576 then (if q < 82612767 then (if q < 80418214 then (q == 76691943) else (q == 80418214)) else (if q < 83795253 then (q == 82612767) else (q == 83795253))) else (if q < 85879062 then (if q < 85708964 then (q == 84696576) else (q == 85708964)) else (if q < 86891450 then (q == 85879062) else (if q < 87675955 then (q == 86891450) else (q == 87675955)))))) else (if q < 98709432 then (if q < 93421292 then (if q < 90441913 then (if q < 88858441 then (q == 88358104) else (q == 88858441)) else (if q < 91454301 then (q == 90441913) else (q == 91454301))) else (if q < 95161871 then (if q < 93979385 then (q == 93421292) else (q == 93979385)) else (if q < 97961897 then (q == 95161871) else (q == 97961897)))) else (if q < 100157349 then (if q < 99724722 then (if q < 99144383 then (q == 98709432) else (q == 99144383)) else (if q < 99891918 then (q == 99724722) else (q == 99891918))) else (if q < 103707234 then (if q < 101339835 then (q == 100157349) else (q == 101339835)) else (if q < 104454769 then (q == 103707234) else (if q < 105902686 then (q == 104454769) else (q == 105902686))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up1 : scan (rejectedDemand queries 239061468 0 hit1) (upCost.drop 0) 1 107960015 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down1 : scan (hit1) (downCost.drop 0) 1 105902686 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 107960015 1 1 0 2057329 downCost upCost queries hit1 downOrder upOrder qBound
  · exact floor ([0] : List ℕ).toFinset downCost.toFinset 1 0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329] : List ℕ).toFinset upCost.toFinset 1 2057329 2057329
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up1
  · simpa only [List.drop_zero] using down1
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def hit2 (q : ℕ) : Bool := (if q < 40210749 then (if q < 20298768 then (if q < 10438343 then (if q < 5602420 then (if q < 3043224 then (if q < 1964234 then (if q < 1583532 then (if q < 1039569 then (q == 781748) else (if q < 1435076 then (q == 1039569) else (q == 1435076))) else (if q < 1737608 then (if q < 1627362 then (q == 1583532) else (q == 1627362)) else (if q < 1810009 then (q == 1737608) else (q == 1810009)))) else (if q < 2766018 then (if q < 2363520 then (if q < 2239270 then (q == 1964234) else (q == 2239270)) else (if q < 2411867 then (q == 2363520) else (q == 2411867))) else (if q < 2920094 then (if q < 2839894 then (q == 2766018) else (q == 2839894)) else (if q < 2992495 then (q == 2920094) else (q == 2992495))))) else (if q < 4587130 then (if q < 3667341 then (if q < 3546006 then (if q < 3094016 then (q == 3043224) else (q == 3094016)) else (if q < 3594353 then (q == 3546006) else (q == 3594353))) else (if q < 3762930 then (if q < 3756674 then (q == 3667341) else (q == 3756674)) else (if q < 3839595 then (q == 3762930) else (q == 3839595)))) else (if q < 4945416 then (if q < 4693006 then (if q < 4679729 then (q == 4587130) else (q == 4679729)) else (if q < 4849827 then (q == 4693006) else (q == 4849827))) else (if q < 5122267 then (if q < 5022081 then (q == 4945416) else (q == 5022081)) else (if q < 5177825 then (q == 5122267) else (q == 5177825)))))) else (if q < 7555346 then (if q < 6646720 then (if q < 6035047 then (if q < 5862215 then (if q < 5769616 then (q == 5602420) else (q == 5769616)) else (if q < 5875492 then (q == 5862215) else (q == 5875492))) else (if q < 6190213 then (if q < 6097824 then (q == 6035047) else (q == 6097824)) else (if q < 6527085 then (q == 6190213) else (q == 6527085)))) else (if q < 7328869 then (if q < 7217533 then (if q < 6875642 then (q == 6646720) else (q == 6875642)) else (if q < 7280310 then (q == 7217533) else (q == 7280310))) else (if q < 7482945 then (if q < 7450121 then (q == 7328869) else (q == 7450121)) else (if q < 7489201 then (q == 7482945) else (q == 7489201))))) else (if q < 9412678 then (if q < 8157204 then (if q < 8058128 then (if q < 7829206 then (q == 7555346) else (q == 7829206)) else (if q < 8108857 then (q == 8058128) else (q == 8108857))) else (if q < 8671687 then (if q < 8632607 then (q == 8157204) else (q == 8632607)) else (if q < 8715297 then (q == 8671687) else (q == 8715297)))) else (if q < 9758639 then (if q < 9584932 then (if q < 9508267 then (q == 9412678) else (q == 9508267)) else (if q < 9677498 then (q == 9584932) else (q == 9677498))) else (if q < 10332467 then (if q < 9897783 then (q == 9758639) else (q == 9897783)) else (if q < 10425066 then (q == 10332467) else (q == 10425066))))))) else (if q < 15429091 then (if q < 12943793 then (if q < 11843161 then (if q < 11163457 then (if q < 10859984 then (q == 10438343) else (if q < 10941125 then (q == 10859984) else (q == 10941125))) else (if q < 11761307 then (if q < 11176392 then (q == 11163457) else (q == 11176392)) else (if q < 11780384 then (q == 11761307) else (q == 11780384)))) else (if q < 12620979 then (if q < 12358878 then (if q < 12345943 then (q == 11843161) else (q == 12345943)) else (if q < 12392057 then (q == 12358878) else (q == 12392057))) else (if q < 12766197 then (if q < 12697809 then (q == 12620979) else (q == 12697809)) else (if q < 12773695 then (q == 12766197) else (q == 12773695))))) else (if q < 13956181 then (if q < 13254036 then (if q < 13195458 then (if q < 12950150 then (q == 12943793) else (q == 12950150)) else (if q < 13234538 then (q == 13195458) else (q == 13234538))) else (if q < 13880295 then (if q < 13445344 then (q == 13254036) else (q == 13445344)) else (if q < 13948683 then (q == 13880295) else (q == 13948683)))) else (if q < 14627830 then (if q < 14436522 then (if q < 14132636 then (q == 13956181) else (q == 14132636)) else (if q < 14460634 then (q == 14436522) else (q == 14460634))) else (if q < 14893261 then (if q < 14740686 then (q == 14627830) else (q == 14740686)) else (if q < 15422835 then (q == 14893261) else (q == 15422835)))))) else (if q < 17831830 then (if q < 16921729 then (if q < 16137033 then (if q < 15923172 then (if q < 15503976 then (q == 15429091) else (q == 15503976)) else (if q < 16075747 then (q == 15923172) else (q == 16075747))) else (if q < 16611577 then (if q < 16492468 then (q == 16137033) else (q == 16492468)) else (if q < 16908794 then (q == 16611577) else (q == 16908794)))) else (if q < 17512900 then (if q < 17319519 then (if q < 16932662 then (q == 16921729) else (q == 16932662)) else (if q < 17506644 then (q == 17319519) else (q == 17506644))) else (if q < 17674954 then (if q < 17541851 then (q == 17512900) else (q == 17541851)) else (if q < 17680197 then (q == 17674954) else (q == 17680197))))) else (if q < 18724337 then (if q < 18519032 then (if q < 18443146 then (if q < 18115148 then (q == 17831830) else (q == 18115148)) else (if q < 18511534 then (q == 18443146) else (q == 18511534))) else (if q < 18695386 then (if q < 18525288 then (q == 18519032) else (q == 18525288)) else (if q < 18695487 then (q == 18695386) else (q == 18695487)))) else (if q < 19116282 then (if q < 18999373 then (if q < 18862683 then (q == 18724337) else (q == 18862683)) else (if q < 19014316 then (q == 18999373) else (q == 19014316))) else (if q < 19190681 then (if q < 19128114 then (q == 19116282) else (q == 19128114)) else (if q < 19707774 then (q == 19190681) else (q == 19707774)))))))) else (if q < 29955561 then (if q < 24873451 then (if q < 22226602 then (if q < 21174428 then (if q < 20492279 then (if q < 20310600 then (q == 20298768) else (if q < 20486023 then (q == 20310600) else (q == 20486023))) else (if q < 20649155 then (if q < 20638598 then (q == 20492279) else (q == 20638598)) else (if q < 21044116 then (q == 20649155) else (q == 21044116)))) else (if q < 21831641 then (if q < 21558101 then (if q < 21200091 then (q == 21174428) else (q == 21200091)) else (if q < 21674765 then (q == 21558101) else (q == 21674765))) else (if q < 22053973 then (if q < 21882370 then (q == 21831641) else (q == 21882370)) else (if q < 22212479 then (q == 22053973) else (q == 22212479))))) else (if q < 23394965 then (if q < 22740587 then (if q < 22382577 then (if q < 22237805 then (q == 22226602) else (q == 22237805)) else (if q < 22677999 then (q == 22382577) else (q == 22677999))) else (if q < 23258237 then (if q < 23236459 then (q == 22740587) else (q == 23236459)) else (if q < 23287188 then (q == 23258237) else (q == 23287188)))) else (if q < 24210224 then (if q < 23577167 then (if q < 23425534 then (q == 23394965) else (q == 23425534)) else (if q < 24179470 then (q == 23577167) else (q == 24179470))) else (if q < 24432358 then (if q < 24270625 then (q == 24210224) else (q == 24270625)) else (if q < 24861619 then (q == 24432358) else (q == 24861619)))))) else (if q < 27222080 then (if q < 26209114 then (if q < 25392710 then (if q < 25026628 then (if q < 24936970 then (q == 24873451) else (q == 24936970)) else (if q < 25361956 then (q == 25026628) else (q == 25361956))) else (if q < 25774163 then (if q < 25614844 then (q == 25392710) else (q == 25614844)) else (if q < 26119456 then (q == 25774163) else (q == 26119456)))) else (if q < 26789453 then (if q < 26394492 then (if q < 26237616 then (q == 26209114) else (q == 26237616)) else (if q < 26516167 then (q == 26394492) else (q == 26516167))) else (if q < 26945428 then (if q < 26795709 then (q == 26789453) else (q == 26795709)) else (if q < 26956649 then (q == 26945428) else (q == 26956649))))) else (if q < 28404566 then (if q < 27799310 then (if q < 27528555 then (if q < 27303438 then (q == 27222080) else (q == 27303438)) else (if q < 27698653 then (q == 27528555) else (q == 27698653))) else (if q < 27957816 then (if q < 27936495 then (q == 27799310) else (q == 27936495)) else (if q < 27978195 then (q == 27957816) else (q == 27978195)))) else (if q < 29495546 then (if q < 28722346 then (if q < 28711041 then (q == 28404566) else (q == 28711041)) else (if q < 29118981 then (q == 28722346) else (q == 29118981))) else (if q < 29904832 then (if q < 29497991 then (q == 29495546) else (q == 29497991)) else (if q < 29924807 then (q == 29904832) else (q == 29924807))))))) else (if q < 34467683 then (if q < 32448617 then (if q < 30778221 then (if q < 30678032 then (if q < 30177695 then (q == 29955561) else (if q < 30482900 then (q == 30177695) else (q == 30482900))) else (if q < 30682307 then (if q < 30680477 then (q == 30678032) else (q == 30680477)) else (if q < 30771965 then (q == 30682307) else (q == 30771965)))) else (if q < 31605343 then (if q < 31525756 then (if q < 31519500 then (q == 30778221) else (q == 31519500)) else (if q < 31581800 then (q == 31525756) else (q == 31581800))) else (if q < 31960707 then (if q < 31665386 then (q == 31605343) else (q == 31665386)) else (if q < 32261504 then (q == 31960707) else (q == 32261504))))) else (if q < 33010161 then (if q < 32764286 then (if q < 32594188 then (if q < 32541046 then (q == 32448617) else (q == 32541046)) else (if q < 32708242 then (q == 32594188) else (q == 32708242))) else (if q < 32967417 then (if q < 32787829 then (q == 32764286) else (q == 32787829)) else (if q < 32973673 then (q == 32967417) else (q == 32973673)))) else (if q < 33776674 then (if q < 33631103 then (if q < 33273892 then (q == 33010161) else (q == 33273892)) else (if q < 33681832 then (q == 33631103) else (q == 33681832))) else (if q < 34192647 then (if q < 34156159 then (q == 33776674) else (q == 34156159)) else (if q < 34465412 then (q == 34192647) else (q == 34465412)))))) else (if q < 36981462 then (if q < 35798976 then (if q < 35243328 then (if q < 35212947 then (if q < 34561179 then (q == 34467683) else (q == 34561179)) else (if q < 35240883 then (q == 35212947) else (q == 35240883))) else (if q < 35647898 then (if q < 35331614 then (q == 35243328) else (q == 35331614)) else (if q < 35743665 then (q == 35647898) else (q == 35743665)))) else (if q < 36514100 then (if q < 36228237 then (if q < 35876385 then (q == 35798976) else (q == 35876385)) else (if q < 36395433 then (q == 36228237) else (q == 36395433))) else (if q < 36660864 then (if q < 36523558 then (q == 36514100) else (q == 36523558)) else (if q < 36736432 then (q == 36660864) else (q == 36736432))))) else (if q < 38193954 then (if q < 37350680 then (if q < 37271093 then (if q < 37058871 then (q == 36981462) else (q == 37058871)) else (if q < 37327137 then (q == 37271093) else (q == 37327137))) else (if q < 37918918 then (if q < 37843350 then (q == 37350680) else (q == 37843350)) else (if q < 37960194 then (q == 37918918) else (q == 37960194)))) else (if q < 38972582 then (if q < 38719010 then (if q < 38339525 then (q == 38193954) else (q == 38339525)) else (if q < 38755498 then (q == 38719010) else (q == 38755498))) else (if q < 39781488 then (if q < 39142680 then (q == 38972582) else (q == 39142680)) else (if q < 40155068 then (q == 39781488) else (q == 40155068))))))))) else (if q < 61482974 then (if q < 50592458 then (if q < 45355313 then (if q < 42122059 then (if q < 40963974 then (if q < 40529023 then (if q < 40306516 then (q == 40210749) else (if q < 40388507 then (q == 40306516) else (q == 40388507))) else (if q < 40939573 then (if q < 40864609 then (q == 40529023) else (q == 40864609)) else (if q < 40958284 then (q == 40939573) else (q == 40958284)))) else (if q < 41621722 then (if q < 41544313 then (if q < 41076951 then (q == 40963974) else (q == 41076951)) else (if q < 41570993 then (q == 41544313) else (q == 41570993))) else (if q < 41976940 then (if q < 41711509 then (q == 41621722) else (q == 41711509)) else (if q < 42047095 then (q == 41976940) else (q == 42047095))))) else (if q < 43654802 then (if q < 43159426 then (if q < 42472316 then (if q < 42406201 then (q == 42122059) else (q == 42406201)) else (if q < 42481769 then (q == 42472316) else (q == 42481769))) else (if q < 43404805 then (if q < 43271504 then (q == 43159426) else (q == 43271504)) else (if q < 43484704 then (q == 43404805) else (q == 43484704)))) else (if q < 44667190 then (if q < 44453990 then (if q < 43705531 then (q == 43654802) else (q == 43705531)) else (if q < 44587291 then (q == 44453990) else (q == 44587291))) else (if q < 44717919 then (if q < 44676322 then (q == 44667190) else (q == 44676322)) else (if q < 44847121 then (q == 44717919) else (q == 44847121)))))) else (if q < 47243003 then (if q < 46367701 then (if q < 45858808 then (if q < 45526825 then (if q < 45451695 then (q == 45355313) else (q == 45451695)) else (if q < 45594656 then (q == 45526825) else (q == 45594656))) else (if q < 46133844 then (if q < 46029607 then (q == 45858808) else (q == 46029607)) else (if q < 46274360 then (q == 46133844) else (q == 46274360)))) else (if q < 46684910 then (if q < 46609946 then (if q < 46537799 then (q == 46367701) else (q == 46537799)) else (if q < 46634181 then (q == 46609946) else (q == 46634181))) else (if q < 46777142 then (if q < 46760131 then (q == 46684910) else (q == 46760131)) else (if q < 47042573 then (q == 46777142) else (q == 47042573))))) else (if q < 48425489 then (if q < 47942617 then (if q < 47722277 then (if q < 47550187 then (q == 47243003) else (q == 47550187)) else (if q < 47772519 then (q == 47722277) else (q == 47772519))) else (if q < 48225059 then (if q < 48217653 then (q == 47942617) else (q == 48217653)) else (if q < 48334692 then (q == 48225059) else (q == 48334692)))) else (if q < 49230041 then (if q < 49016841 then (if q < 48955005 then (q == 48425489) else (q == 48955005)) else (if q < 49150142 then (q == 49016841) else (q == 49150142))) else (if q < 49739510 then (if q < 49517178 then (q == 49230041) else (q == 49517178)) else (if q < 50421659 then (q == 49739510) else (q == 50421659))))))) else (if q < 56253452 then (if q < 52988340 then (if q < 51755125 then (if q < 51197032 then (if q < 50921996 then (q == 50592458) else (if q < 51100650 then (q == 50921996) else (q == 51100650))) else (if q < 51339993 then (if q < 51225515 then (q == 51197032) else (q == 51225515)) else (if q < 51344695 then (q == 51339993) else (q == 51344695)))) else (if q < 52505468 then (if q < 52113038 then (if q < 51973050 then (q == 51755125) else (q == 51973050)) else (if q < 52408001 then (q == 52113038) else (q == 52408001))) else (if q < 52787910 then (if q < 52527181 then (q == 52505468) else (q == 52527181)) else (if q < 52937611 then (q == 52787910) else (q == 52937611))))) else (if q < 54610990 then (if q < 53517856 then (if q < 53420967 then (if q < 53155536 then (q == 52988340) else (q == 53155536)) else (if q < 53428504 then (q == 53420967) else (q == 53428504))) else (if q < 54440892 then (if q < 54080029 then (q == 53517856) else (q == 54080029)) else (if q < 54603453 then (q == 54440892) else (q == 54603453)))) else (if q < 55623378 then (if q < 55070966 then (if q < 54638122 then (q == 54610990) else (q == 54638122)) else (if q < 55484847 then (q == 55070966) else (q == 55484847))) else (if q < 55820608 then (if q < 55737637 then (q == 55623378) else (q == 55737637)) else (if q < 56042940 then (q == 55820608) else (q == 56042940)))))) else (if q < 59115575 then (if q < 57500462 then (if q < 56970852 then (if q < 56485172 then (if q < 56407883 then (q == 56253452) else (q == 56407883)) else (if q < 56920123 then (q == 56485172) else (q == 56920123))) else (if q < 57154775 then (if q < 57090032 then (q == 56970852) else (q == 57090032)) else (if q < 57225426 then (q == 57154775) else (q == 57225426)))) else (if q < 57933089 then (if q < 57667658 then (if q < 57590369 then (q == 57500462) else (q == 57590369)) else (if q < 57718387 then (q == 57667658) else (q == 57718387))) else (if q < 58337261 then (if q < 58167163 then (q == 57933089) else (q == 58167163)) else (if q < 58620634 then (q == 58337261) else (q == 58620634))))) else (if q < 60186229 then (if q < 59368169 then (if q < 59173841 then (if q < 59166304 then (q == 59115575) else (q == 59166304)) else (if q < 59349649 then (q == 59173841) else (q == 59349649))) else (if q < 60025452 then (if q < 59803120 then (q == 59368169) else (q == 59803120)) else (if q < 60134154 then (q == 60025452) else (q == 60134154)))) else (if q < 60816086 then (if q < 60550655 then (if q < 60383459 then (q == 60186229) else (q == 60383459)) else (if q < 60772987 then (q == 60550655) else (q == 60772987))) else (if q < 61207938 then (if q < 60816303 then (q == 60816086) else (q == 60816303)) else (if q < 61316640 then (q == 61207938) else (q == 61316640)))))))) else (if q < 77643769 then (if q < 68456650 then (if q < 65113506 then (if q < 62711313 then (if q < 61998572 then (if q < 61788277 then (q == 61482974) else (if q < 61955473 then (q == 61788277) else (q == 61955473))) else (if q < 62220904 then (if q < 62153220 then (q == 61998572) else (q == 62153220)) else (if q < 62230509 then (q == 62220904) else (q == 62230509)))) else (if q < 63893799 then (if q < 63403390 then (if q < 62900112 then (q == 62711313) else (q == 62900112)) else (if q < 63678426 then (q == 63403390) else (q == 63678426))) else (if q < 64365971 then (if q < 63912500 then (q == 63893799) else (q == 63912500)) else (if q < 65094665 then (q == 64365971) else (q == 65094665))))) else (if q < 66693825 then (if q < 66277151 then (if q < 65879491 then (if q < 65770789 then (q == 65113506) else (q == 65770789)) else (if q < 66107053 then (q == 65879491) else (q == 66107053))) else (if q < 66518324 then (if q < 66437584 then (q == 66277151) else (q == 66437584)) else (if q < 66561423 then (q == 66518324) else (q == 66561423)))) else (if q < 67876311 then (if q < 67441360 then (if q < 67289539 then (q == 66693825) else (q == 67289539)) else (if q < 67620070 then (q == 67441360) else (q == 67620070))) else (if q < 68074044 then (if q < 67966241 then (q == 67876311) else (q == 67966241)) else (if q < 68190862 then (q == 68074044) else (q == 68190862)))))) else (if q < 72352727 then (if q < 70840002 then (if q < 69373348 then (if q < 68889277 then (if q < 68623846 then (q == 68456650) else (q == 68623846)) else (if q < 69256530 then (q == 68889277) else (q == 69256530))) else (if q < 70157853 then (if q < 70071763 then (q == 69373348) else (q == 70071763)) else (if q < 70420096 then (q == 70157853) else (q == 70420096)))) else (if q < 71602582 then (if q < 71170241 then (if q < 71167631 then (q == 70840002) else (q == 71167631)) else (if q < 71340339 then (q == 71170241) else (q == 71340339))) else (if q < 72182921 then (if q < 71852390 then (q == 71602582) else (q == 71852390)) else (if q < 72350117 then (q == 72182921) else (q == 72350117))))) else (if q < 74634614 then (if q < 73798034 then (if q < 72615548 then (if q < 72439162 then (q == 72352727) else (q == 72439162)) else (if q < 73186697 then (q == 72615548) else (q == 73186697))) else (if q < 73936199 then (if q < 73819381 then (q == 73798034) else (q == 73819381)) else (if q < 74377474 then (q == 73936199) else (q == 74377474)))) else (if q < 76461283 then (if q < 75903190 then (if q < 75559960 then (q == 74634614) else (q == 75559960)) else (if q < 76165433 then (q == 75903190) else (q == 76165433))) else (if q < 76915578 then (if q < 76912968 then (q == 76461283) else (q == 76912968)) else (if q < 77473671 then (q == 76915578) else (q == 77473671))))))) else (if q < 85185999 then (if q < 81737924 then (if q < 80122811 then (if q < 78656157 then (if q < 78359986 then (q == 77643769) else (if q < 78360885 then (q == 78359986) else (q == 78360885))) else (if q < 79440662 then (if q < 79107521 then (q == 78656157) else (q == 79107521)) else (if q < 79542472 then (q == 79440662) else (q == 79542472)))) else (if q < 80623148 then (if q < 80443795 then (if q < 80290007 then (q == 80122811) else (q == 80290007)) else (if q < 80555438 then (q == 80443795) else (q == 80555438))) else (if q < 81456183 then (if q < 81191330 then (q == 80623148) else (q == 81191330)) else (if q < 81626281 then (q == 81456183) else (q == 81626281))))) else (if q < 83423174 then (if q < 82638669 then (if q < 82206620 then (if q < 82203718 then (q == 81737924) else (q == 82203718)) else (if q < 82373816 then (q == 82206620) else (q == 82373816))) else (if q < 83219008 then (if q < 82639247 then (q == 82638669) else (q == 82639247)) else (if q < 83386204 then (q == 83219008) else (q == 83386204)))) else (if q < 84170709 then (if q < 83821733 then (if q < 83651635 then (q == 83423174) else (q == 83651635)) else (if q < 84105323 then (q == 83821733) else (q == 84105323))) else (if q < 84834121 then (if q < 84605660 then (q == 84170709) else (q == 84605660)) else (if q < 84852858 then (q == 84834121) else (q == 84852858)))))) else (if q < 91363963 then (if q < 87949055 then (if q < 86300775 then (if q < 85618626 then (if q < 85353195 then (q == 85185999) else (q == 85353195)) else (if q < 86189132 then (q == 85618626) else (q == 86189132))) else (if q < 86936667 then (if q < 86801112 then (q == 86300775) else (q == 86801112)) else (if q < 87201520 then (q == 86936667) else (q == 87201520)))) else (if q < 89726604 then (if q < 89168511 then (if q < 88384584 then (q == 87949055) else (q == 88384584)) else (if q < 89396972 then (q == 89168511) else (q == 89396972))) else (if q < 90474139 then (if q < 89916046 then (q == 89726604) else (q == 89916046)) else (if q < 90909090 then (q == 90474139) else (q == 90909090))))) else (if q < 96219476 then (if q < 94456651 then (if q < 91922056 then (if q < 91656625 then (q == 91363963) else (q == 91656625)) else (if q < 93104542 then (q == 91922056) else (q == 93104542))) else (if q < 95639137 then (if q < 95471941 then (q == 94456651) else (q == 95471941)) else (if q < 95904568 then (q == 95639137) else (q == 95904568)))) else (if q < 97834589 then (if q < 97087054 then (if q < 96652103 then (q == 96219476) else (q == 96652103)) else (if q < 97667393 then (q == 97087054) else (q == 97667393))) else (if q < 101649905 then (if q < 100201988 then (q == 97834589) else (q == 100201988)) else (if q < 102397440 then (q == 101649905) else (q == 102397440))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up2 : scan (rejectedDemand queries 239061468 656109 hit2) (upCost.drop 0) 2 107303906 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk0 : scan (hit2) (downCost.drop 21) 2 102397440 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk1 : scan (hit2) (downCost.drop 21) 1 82865487 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk2 : scan (hit2) (downCost.drop 20) 2 102397440 0 = false := by
  change scan (hit2) (19531953 :: downCost.drop 21) 2 102397440 0 = false
  exact scan_reassemble (hit2) 19531953 (downCost.drop 21) 2 102397440 0
    (by decide) (by decide) down2Chunk0 down2Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk3 : scan (hit2) (downCost.drop 20) 1 83165006 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk4 : scan (hit2) (downCost.drop 19) 2 102397440 0 = false := by
  change scan (hit2) (19232434 :: downCost.drop 20) 2 102397440 0 = false
  exact scan_reassemble (hit2) 19232434 (downCost.drop 20) 2 102397440 0
    (by decide) (by decide) down2Chunk2 down2Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk5 : scan (hit2) (downCost.drop 19) 1 83656459 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk6 : scan (hit2) (downCost.drop 18) 2 102397440 0 = false := by
  change scan (hit2) (18740981 :: downCost.drop 19) 2 102397440 0 = false
  exact scan_reassemble (hit2) 18740981 (downCost.drop 19) 2 102397440 0
    (by decide) (by decide) down2Chunk4 down2Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk7 : scan (hit2) (downCost.drop 18) 1 84201795 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk8 : scan (hit2) (downCost.drop 17) 2 102397440 0 = false := by
  change scan (hit2) (18195645 :: downCost.drop 18) 2 102397440 0 = false
  exact scan_reassemble (hit2) 18195645 (downCost.drop 18) 2 102397440 0
    (by decide) (by decide) down2Chunk6 down2Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk9 : scan (hit2) (downCost.drop 17) 1 84396201 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk10 : scan (hit2) (downCost.drop 16) 2 102397440 0 = false := by
  change scan (hit2) (18001239 :: downCost.drop 17) 2 102397440 0 = false
  exact scan_reassemble (hit2) 18001239 (downCost.drop 17) 2 102397440 0
    (by decide) (by decide) down2Chunk8 down2Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk11 : scan (hit2) (downCost.drop 16) 1 85469452 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk12 : scan (hit2) (downCost.drop 15) 2 102397440 0 = false := by
  change scan (hit2) (16927988 :: downCost.drop 16) 2 102397440 0 = false
  exact scan_reassemble (hit2) 16927988 (downCost.drop 16) 2 102397440 0
    (by decide) (by decide) down2Chunk10 down2Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk13 : scan (hit2) (downCost.drop 15) 1 85705388 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk14 : scan (hit2) (downCost.drop 14) 2 102397440 0 = false := by
  change scan (hit2) (16692052 :: downCost.drop 15) 2 102397440 0 = false
  exact scan_reassemble (hit2) 16692052 (downCost.drop 15) 2 102397440 0
    (by decide) (by decide) down2Chunk12 down2Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk15 : scan (hit2) (downCost.drop 14) 1 86199765 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk16 : scan (hit2) (downCost.drop 13) 2 102397440 0 = false := by
  change scan (hit2) (16197675 :: downCost.drop 14) 2 102397440 0 = false
  exact scan_reassemble (hit2) 16197675 (downCost.drop 14) 2 102397440 0
    (by decide) (by decide) down2Chunk14 down2Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk17 : scan (hit2) (downCost.drop 13) 1 86458518 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk18 : scan (hit2) (downCost.drop 12) 2 102397440 0 = false := by
  change scan (hit2) (15938922 :: downCost.drop 13) 2 102397440 0 = false
  exact scan_reassemble (hit2) 15938922 (downCost.drop 13) 2 102397440 0
    (by decide) (by decide) down2Chunk16 down2Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk19 : scan (hit2) (downCost.drop 12) 1 88183019 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk20 : scan (hit2) (downCost.drop 11) 2 102397440 0 = false := by
  change scan (hit2) (14214421 :: downCost.drop 12) 2 102397440 0 = false
  exact scan_reassemble (hit2) 14214421 (downCost.drop 12) 2 102397440 0
    (by decide) (by decide) down2Chunk18 down2Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk21 : scan (hit2) (downCost.drop 11) 1 90228244 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk22 : scan (hit2) (downCost.drop 10) 2 102397440 0 = false := by
  change scan (hit2) (12169196 :: downCost.drop 11) 2 102397440 0 = false
  exact scan_reassemble (hit2) 12169196 (downCost.drop 11) 2 102397440 0
    (by decide) (by decide) down2Chunk20 down2Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk23 : scan (hit2) (downCost.drop 10) 1 90987679 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk24 : scan (hit2) (downCost.drop 9) 2 102397440 0 = false := by
  change scan (hit2) (11409761 :: downCost.drop 10) 2 102397440 0 = false
  exact scan_reassemble (hit2) 11409761 (downCost.drop 10) 2 102397440 0
    (by decide) (by decide) down2Chunk22 down2Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk25 : scan (hit2) (downCost.drop 9) 1 91382765 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk26 : scan (hit2) (downCost.drop 8) 2 102397440 0 = false := by
  change scan (hit2) (11014675 :: downCost.drop 9) 2 102397440 0 = false
  exact scan_reassemble (hit2) 11014675 (downCost.drop 9) 2 102397440 0
    (by decide) (by decide) down2Chunk24 down2Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk27 : scan (hit2) (downCost.drop 8) 1 92204586 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk28 : scan (hit2) (downCost.drop 7) 2 102397440 0 = false := by
  change scan (hit2) (10192854 :: downCost.drop 8) 2 102397440 0 = false
  exact scan_reassemble (hit2) 10192854 (downCost.drop 8) 2 102397440 0
    (by decide) (by decide) down2Chunk26 down2Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk29 : scan (hit2) (downCost.drop 7) 1 93519224 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk30 : scan (hit2) (downCost.drop 6) 2 102397440 0 = false := by
  change scan (hit2) (8878216 :: downCost.drop 7) 2 102397440 0 = false
  exact scan_reassemble (hit2) 8878216 (downCost.drop 7) 2 102397440 0
    (by decide) (by decide) down2Chunk28 down2Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk31 : scan (hit2) (downCost.drop 6) 1 93980032 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk32 : scan (hit2) (downCost.drop 5) 2 102397440 0 = false := by
  change scan (hit2) (8417408 :: downCost.drop 6) 2 102397440 0 = false
  exact scan_reassemble (hit2) 8417408 (downCost.drop 6) 2 102397440 0
    (by decide) (by decide) down2Chunk30 down2Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk33 : scan (hit2) (downCost.drop 5) 1 96462213 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk34 : scan (hit2) (downCost.drop 4) 2 102397440 0 = false := by
  change scan (hit2) (5935227 :: downCost.drop 5) 2 102397440 0 = false
  exact scan_reassemble (hit2) 5935227 (downCost.drop 5) 2 102397440 0
    (by decide) (by decide) down2Chunk32 down2Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk35 : scan (hit2) (downCost.drop 4) 1 98101148 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk36 : scan (hit2) (downCost.drop 3) 2 102397440 0 = false := by
  change scan (hit2) (4296292 :: downCost.drop 4) 2 102397440 0 = false
  exact scan_reassemble (hit2) 4296292 (downCost.drop 4) 2 102397440 0
    (by decide) (by decide) down2Chunk34 down2Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk37 : scan (hit2) (downCost.drop 3) 1 99858982 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk38 : scan (hit2) (downCost.drop 2) 2 102397440 0 = false := by
  change scan (hit2) (2538458 :: downCost.drop 3) 2 102397440 0 = false
  exact scan_reassemble (hit2) 2538458 (downCost.drop 3) 2 102397440 0
    (by decide) (by decide) down2Chunk36 down2Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk39 : scan (hit2) (downCost.drop 2) 1 101741331 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk40 : scan (hit2) (downCost.drop 1) 2 102397440 0 = false := by
  change scan (hit2) (656109 :: downCost.drop 2) 2 102397440 0 = false
  exact scan_reassemble (hit2) 656109 (downCost.drop 2) 2 102397440 0
    (by decide) (by decide) down2Chunk38 down2Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk41 : scan (hit2) (downCost.drop 1) 1 102397440 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2 : scan (hit2) (downCost.drop 0) 2 102397440 0 = false := by
  change scan (hit2) (0 :: downCost.drop 1) 2 102397440 0 = false
  exact scan_reassemble (hit2) 0 (downCost.drop 1) 2 102397440 0
    (by decide) (by decide) down2Chunk40 down2Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 107960015 2 2 656109 5562575 downCost upCost queries hit2 downOrder upOrder qBound
  · exact floor ([0,656109] : List ℕ).toFinset downCost.toFinset 2 656109 656109
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246] : List ℕ).toFinset upCost.toFinset 2 3505246 5562575
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up2
  · simpa only [List.drop_zero] using down2
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro x y hx hy same lower upper q hq
  have ranks : y.card=1 ∨ y.card=2 := by omega
  rcases ranks with rank1 | rank2
  · exact row1 x y hx hy (by omega) rank1 hq
  · exact row2 x y hx hy (by omega) rank2 hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := SparseExchangePoints.answer
