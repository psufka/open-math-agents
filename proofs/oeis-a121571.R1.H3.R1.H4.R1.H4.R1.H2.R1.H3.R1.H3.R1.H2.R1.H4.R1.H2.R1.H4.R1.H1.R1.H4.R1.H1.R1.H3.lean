import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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



private def downCost : List ℕ := [10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 252235976+94785507 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 39912858 then (if q < 35368744 then (if q < 33846537 then (if q < 33161778 then (if q < 32834149 then (if q < 32830744 then (if q < 32719604 then (q == 32633514) else (q == 32719604)) else (if q < 32831247 then (q == 32830744) else (q == 32831247))) else (if q < 33001345 then (if q < 32985392 then (q == 32834149) else (q == 32985392)) else (if q < 33053076 then (q == 33001345) else (if q < 33096392 then (q == 33053076) else (q == 33096392))))) else (if q < 33418019 then (if q < 33263588 then (if q < 33213853 then (q == 33161778) else (q == 33213853)) else (if q < 33266198 then (q == 33263588) else (if q < 33401753 then (q == 33266198) else (q == 33401753)))) else (if q < 33732284 then (if q < 33596729 then (q == 33418019) else (q == 33596729)) else (if q < 33734894 then (q == 33732284) else (if q < 33843927 then (q == 33734894) else (q == 33843927)))))) else (if q < 34510598 then (if q < 34167521 then (if q < 34013733 then (if q < 33902090 then (q == 33846537) else (q == 33902090)) else (if q < 34100168 then (q == 34013733) else (if q < 34164911 then (q == 34100168) else (q == 34164911)))) else (if q < 34344264 then (if q < 34235562 then (q == 34167521) else (q == 34235562)) else (if q < 34433309 then (q == 34344264) else (if q < 34482429 then (q == 34433309) else (q == 34482429))))) else (if q < 35177299 then (if q < 34744672 then (if q < 34600505 then (q == 34510598) else (q == 34600505)) else (if q < 34849670 then (q == 34744672) else (if q < 34915056 then (q == 34849670) else (q == 34915056)))) else (if q < 35180844 then (if q < 35180201 then (q == 35177299) else (q == 35180201)) else (if q < 35347397 then (q == 35180844) else (if q < 35350007 then (q == 35347397) else (q == 35350007))))))) else (if q < 37826439 then (if q < 36711663 then (if q < 36097542 then (if q < 35926837 then (if q < 35597205 then (q == 35368744) else (q == 35597205)) else (if q < 35927736 then (q == 35926837) else (if q < 35930346 then (q == 35927736) else (q == 35930346)))) else (if q < 36192589 then (if q < 36183977 then (q == 36097542) else (q == 36183977)) else (if q < 36359785 then (q == 36192589) else (if q < 36381132 then (q == 36359785) else (q == 36381132))))) else (if q < 37144290 then (if q < 36939225 then (if q < 36816661 then (q == 36711663) else (q == 36816661)) else (if q < 36940124 then (q == 36939225) else (if q < 37109323 then (q == 36940124) else (q == 37109323)))) else (if q < 37374754 then (if q < 37196365 then (q == 37144290) else (q == 37196365)) else (if q < 37393595 then (q == 37374754) else (if q < 37564196 then (q == 37393595) else (q == 37564196)))))) else (if q < 38798413 then (if q < 38326776 then (if q < 38121711 then (if q < 37829049 then (q == 37826439) else (q == 37829049)) else (if q < 38122289 then (q == 38121711) else (if q < 38159580 then (q == 38122289) else (q == 38159580)))) else (if q < 38464941 then (if q < 38387142 then (q == 38326776) else (q == 38387142)) else (if q < 38557240 then (q == 38464941) else (if q < 38576584 then (q == 38557240) else (q == 38576584))))) else (if q < 39163356 then (if q < 38907115 then (if q < 38906216 then (q == 38798413) else (q == 38906216)) else (if q < 39023034 then (q == 38907115) else (if q < 39134677 then (q == 39023034) else (q == 39134677)))) else (if q < 39569628 then (if q < 39304775 then (q == 39163356) else (q == 39304775)) else (if q < 39721449 then (q == 39569628) else (if q < 39910248 then (q == 39721449) else (q == 39910248)))))))) else (if q < 44880014 then (if q < 42437942 then (if q < 41101668 then (if q < 40470951 then (if q < 40205520 then (if q < 40088702 then (q == 39912858) else (q == 40088702)) else (if q < 40317163 then (q == 40205520) else (if q < 40354133 then (q == 40317163) else (q == 40354133)))) else (if q < 40903935 then (if q < 40660393 then (q == 40470951) else (q == 40660393)) else (if q < 40922636 then (q == 40903935) else (if q < 40990025 then (q == 40922636) else (q == 40990025))))) else (if q < 42002413 then (if q < 41536619 then (if q < 41218486 then (q == 41101668) else (q == 41218486)) else (if q < 41653437 then (q == 41536619) else (if q < 41672174 then (q == 41653437) else (q == 41672174)))) else (if q < 42172511 then (if q < 42104801 then (q == 42002413) else (q == 42104801)) else (if q < 42284154 then (q == 42172511) else (if q < 42400972 then (q == 42284154) else (q == 42400972)))))) else (if q < 43620428 then (if q < 43184899 then (if q < 42889627 then (if q < 42684562 then (q == 42437942) else (q == 42684562)) else (if q < 43117189 then (q == 42889627) else (if q < 43120091 then (q == 43117189) else (q == 43120091)))) else (if q < 43287287 then (if q < 43185477 then (q == 43184899) else (q == 43185477)) else (if q < 43447720 then (q == 43287287) else (if q < 43450330 then (q == 43447720) else (q == 43450330))))) else (if q < 44367963 then (if q < 44132479 then (if q < 43867626 then (q == 43620428) else (q == 43867626)) else (if q < 44197865 then (q == 44132479) else (if q < 44299675 then (q == 44197865) else (q == 44299675)))) else (if q < 44632816 then (if q < 44630206 then (q == 44367963) else (q == 44630206)) else (if q < 44651553 then (q == 44632816) else (if q < 44768371 then (q == 44651553) else (q == 44768371))))))) else (if q < 49193057 then (if q < 46847005 then (if q < 46099470 then (if q < 45200998 then (if q < 45084180 then (q == 44880014) else (q == 45084180)) else (if q < 45380351 then (q == 45200998) else (if q < 45466786 then (q == 45380351) else (q == 45466786)))) else (if q < 46266666 then (if q < 46216288 then (q == 46099470) else (q == 46216288)) else (if q < 46383484 then (q == 46266666) else (if q < 46735362 then (q == 46383484) else (q == 46735362))))) else (if q < 48180377 then (if q < 47167989 then (if q < 46963823 then (q == 46847005) else (q == 46963823)) else (if q < 47747750 then (q == 47167989) else (if q < 47850138 then (q == 47747750) else (q == 47850138)))) else (if q < 48350475 then (if q < 48183279 then (q == 48180377) else (q == 48183279)) else (if q < 48862526 then (q == 48350475) else (if q < 48930814 then (q == 48862526) else (q == 48930814)))))) else (if q < 53925714 then (if q < 50946335 then (if q < 49362863 then (if q < 49195667 then (q == 49193057) else (q == 49195667)) else (if q < 49943202 then (q == 49362863) else (if q < 50829517 then (q == 49943202) else (q == 50829517)))) else (if q < 52570096 then (if q < 51387610 then (q == 50946335) else (q == 51387610)) else (if q < 52913326 then (q == 52570096) else (if q < 53471419 then (q == 52913326) else (q == 53471419))))) else (if q < 57132947 then (if q < 54653905 then (if q < 54483807 then (q == 53925714) else (q == 54483807)) else (if q < 55666293 then (q == 54653905) else (if q < 56450798 then (q == 55666293) else (q == 56450798)))) else (if q < 59216756 then (if q < 57633284 then (q == 57132947) else (q == 57633284)) else (if q < 60229144 then (q == 59216756) else (if q < 62196135 then (q == 60229144) else (q == 62196135)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 252235976 32617290 hit5) (upCost.drop 0) 5 62168217 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 11) 3 62196135 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 11) 2 44000490 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 10) 3 62196135 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 3 62196135 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 3 62196135 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 10) 2 44194896 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 9) 3 62196135 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 3 62196135 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 3 62196135 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 14) 2 45268147 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 14) 1 25736194 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 13) 2 45268147 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 45268147 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 45268147 16927988
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 13) 1 26035713 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 12) 2 45268147 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 45268147 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 45268147 16927988
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 12) 1 26527166 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 11) 2 45268147 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 45268147 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 45268147 16927988
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 11) 1 27072502 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 10) 2 45268147 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 45268147 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 45268147 16927988
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 10) 1 27266908 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 9) 2 45268147 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 45268147 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 45268147 16927988
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 8) 3 62196135 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 3 62196135 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 3 62196135 0
    (by decide) (by decide) down5Chunk4 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 14) 2 45504083 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 14) 1 25972130 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 13) 2 45504083 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 45504083 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 45504083 16692052
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 13) 1 26271649 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 12) 2 45504083 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 45504083 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 45504083 16692052
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 12) 1 26763102 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 11) 2 45504083 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 45504083 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 45504083 16692052
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 11) 1 27308438 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 10) 2 45504083 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 45504083 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 45504083 16692052
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 10) 1 27502844 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 9) 2 45504083 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 45504083 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 45504083 16692052
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 9) 1 28576095 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 8) 2 45504083 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 45504083 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 45504083 16692052
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 7) 3 62196135 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 3 62196135 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 3 62196135 0
    (by decide) (by decide) down5Chunk16 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 14) 2 45998460 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 14) 1 26466507 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 13) 2 45998460 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 45998460 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 45998460 16197675
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 13) 1 26766026 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 12) 2 45998460 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 45998460 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 45998460 16197675
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 12) 1 27257479 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 11) 2 45998460 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 45998460 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 45998460 16197675
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 11) 1 27802815 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 10) 2 45998460 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 45998460 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 45998460 16197675
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 10) 1 27997221 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 9) 2 45998460 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 45998460 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 45998460 16197675
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 9) 1 29070472 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 8) 2 45998460 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 45998460 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 45998460 16197675
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 8) 1 29306408 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 7) 2 45998460 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 45998460 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 45998460 16197675
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 6) 3 62196135 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 62196135 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 62196135 0
    (by decide) (by decide) down5Chunk30 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 14) 2 46257213 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 14) 1 26725260 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 13) 2 46257213 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 46257213 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 46257213 15938922
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 13) 1 27024779 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 12) 2 46257213 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 46257213 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 46257213 15938922
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 12) 1 27516232 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 11) 2 46257213 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 46257213 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 46257213 15938922
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 11) 1 28061568 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 10) 2 46257213 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 46257213 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 46257213 15938922
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 10) 1 28255974 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 9) 2 46257213 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 46257213 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 46257213 15938922
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 9) 1 29329225 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 8) 2 46257213 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 46257213 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 46257213 15938922
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 8) 1 29565161 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 7) 2 46257213 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 46257213 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 46257213 15938922
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 7) 1 30059538 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 6) 2 46257213 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 46257213 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 46257213 15938922
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 5) 3 62196135 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 62196135 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 62196135 0
    (by decide) (by decide) down5Chunk46 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 14) 2 47981714 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 14) 1 28449761 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 13) 2 47981714 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 47981714 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 47981714 14214421
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 13) 1 28749280 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 12) 2 47981714 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 47981714 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 47981714 14214421
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 12) 1 29240733 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 11) 2 47981714 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 47981714 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 47981714 14214421
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 11) 1 29786069 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 2 47981714 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 47981714 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 47981714 14214421
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 10) 1 29980475 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 2 47981714 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 47981714 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 47981714 14214421
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 9) 1 31053726 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 8) 2 47981714 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 47981714 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 47981714 14214421
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 8) 1 31289662 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 7) 2 47981714 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 47981714 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 47981714 14214421
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 7) 1 31784039 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 6) 2 47981714 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 47981714 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 47981714 14214421
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 6) 1 32042792 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 5) 2 47981714 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 47981714 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 47981714 14214421
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 4) 3 62196135 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 62196135 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 62196135 0
    (by decide) (by decide) down5Chunk64 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 14) 2 50026939 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 14) 1 30494986 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 13) 2 50026939 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 50026939 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 50026939 12169196
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 13) 1 30794505 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 12) 2 50026939 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 50026939 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 50026939 12169196
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 12) 1 31285958 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 11) 2 50026939 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 50026939 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 50026939 12169196
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 11) 1 31831294 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 10) 2 50026939 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 50026939 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 50026939 12169196
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 10) 1 32025700 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 9) 2 50026939 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 50026939 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 50026939 12169196
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 9) 1 33098951 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 8) 2 50026939 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 50026939 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 50026939 12169196
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 8) 1 33334887 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 7) 2 50026939 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 50026939 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 50026939 12169196
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 7) 1 33829264 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 6) 2 50026939 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 50026939 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 50026939 12169196
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 6) 1 34088017 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 5) 2 50026939 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 50026939 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 50026939 12169196
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 5) 1 35812518 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 4) 2 50026939 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 50026939 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 50026939 12169196
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 3) 3 62196135 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 3 62196135 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 3 62196135 0
    (by decide) (by decide) down5Chunk84 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 14) 2 50786374 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 14) 1 31254421 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 13) 2 50786374 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 50786374 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 50786374 11409761
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 13) 1 31553940 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 12) 2 50786374 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 50786374 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 50786374 11409761
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 12) 1 32045393 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 11) 2 50786374 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 50786374 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 50786374 11409761
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 11) 1 32590729 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 10) 2 50786374 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 50786374 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 50786374 11409761
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 10) 1 32785135 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 9) 2 50786374 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 50786374 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 50786374 11409761
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 9) 1 33858386 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 8) 2 50786374 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 50786374 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 50786374 11409761
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 8) 1 34094322 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 7) 2 50786374 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 50786374 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 50786374 11409761
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 7) 1 34588699 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 6) 2 50786374 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 50786374 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 50786374 11409761
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 6) 1 34847452 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 5) 2 50786374 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 50786374 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 50786374 11409761
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 5) 1 36571953 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 4) 2 50786374 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 50786374 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 50786374 11409761
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 4) 1 38617178 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 3) 2 50786374 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 50786374 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 50786374 11409761
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 2) 3 62196135 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 3 62196135 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 3 62196135 0
    (by decide) (by decide) down5Chunk106 down5Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 14) 2 51181460 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 14) 1 31649507 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 13) 2 51181460 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 51181460 11014675
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 13) 1 31949026 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 12) 2 51181460 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 51181460 11014675
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 12) 1 32440479 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 11) 2 51181460 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 51181460 11014675
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 11) 1 32985815 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 10) 2 51181460 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 51181460 11014675
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 10) 1 33180221 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 9) 2 51181460 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 51181460 11014675
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 9) 1 34253472 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 8) 2 51181460 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 51181460 11014675
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 8) 1 34489408 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 7) 2 51181460 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 51181460 11014675
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 7) 1 34983785 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 6) 2 51181460 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 51181460 11014675
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 6) 1 35242538 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 5) 2 51181460 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 51181460 11014675
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 5) 1 36967039 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 4) 2 51181460 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 51181460 11014675
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 4) 1 39012264 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 3) 2 51181460 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 51181460 11014675
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 3) 1 39771699 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 2) 2 51181460 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 51181460 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 51181460 11014675
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 1) 3 62196135 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 3 62196135 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 3 62196135 0
    (by decide) (by decide) down5Chunk130 down5Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 14) 2 52003281 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 14) 1 32471328 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 13) 2 52003281 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 52003281 10192854
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 13) 1 32770847 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 12) 2 52003281 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 52003281 10192854
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 12) 1 33262300 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 11) 2 52003281 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 52003281 10192854
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 11) 1 33807636 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 10) 2 52003281 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 52003281 10192854
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 10) 1 34002042 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 9) 2 52003281 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 52003281 10192854
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 9) 1 35075293 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 8) 2 52003281 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 52003281 10192854
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 8) 1 35311229 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 7) 2 52003281 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 52003281 10192854
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 7) 1 35805606 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 6) 2 52003281 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 52003281 10192854
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 6) 1 36064359 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 5) 2 52003281 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 52003281 10192854
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 5) 1 37788860 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 4) 2 52003281 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 52003281 10192854
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 4) 1 39834085 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 3) 2 52003281 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 52003281 10192854
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 3) 1 40593520 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 2) 2 52003281 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 52003281 10192854
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 2) 1 40988606 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 1) 2 52003281 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 52003281 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 52003281 10192854
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 62196135 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 3 62196135 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 3 62196135 0
    (by decide) (by decide) down5Chunk156 down5Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 252235976 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 252235976 94785507 3 5 32617290 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 3 11409761 32617290
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293,14538723] : List ℕ).toFinset upCost.toFinset 5 14538723 32589372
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := SparseExchangePoints.answer
