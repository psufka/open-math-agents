import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 249254322+80493359 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 40525042 then (if q < 36958238 then (if q < 35799528 then (if q < 35260525 then (if q < 34896574 then (if q < 34729004 then (if q < 34684752 then (if q < 34679884 then (q == 34612186) else (q == 34679884)) else (if q < 34703617 then (q == 34684752) else (q == 34703617))) else (if q < 34794186 then (if q < 34787140 then (q == 34729004) else (q == 34787140)) else (if q < 34800716 then (q == 34794186) else (if q < 34824996 then (q == 34800716) else (q == 34824996))))) else (if q < 35120281 then (if q < 35051993 then (if q < 34927384 then (q == 34896574) else (q == 34927384)) else (if q < 35087453 then (q == 35051993) else (q == 35087453))) else (if q < 35189841 then (if q < 35161427 then (q == 35120281) else (q == 35161427)) else (if q < 35192237 then (q == 35189841) else (if q < 35229715 then (q == 35192237) else (q == 35229715)))))) else (if q < 35522982 then (if q < 35454694 then (if q < 35382524 then (if q < 35273954 then (q == 35260525) else (q == 35273954)) else (if q < 35427419 then (q == 35382524) else (q == 35427419))) else (if q < 35487544 then (if q < 35461854 then (q == 35454694) else (q == 35461854)) else (if q < 35491958 then (q == 35487544) else (if q < 35522768 then (q == 35491958) else (q == 35522768))))) else (if q < 35687885 then (if q < 35571067 then (if q < 35548251 then (q == 35522982) else (q == 35548251)) else (if q < 35615319 then (q == 35571067) else (if q < 35680501 then (q == 35615319) else (q == 35680501)))) else (if q < 35785225 then (if q < 35711311 then (q == 35687885) else (q == 35711311)) else (if q < 35794995 then (q == 35785225) else (if q < 35797319 then (q == 35794995) else (q == 35797319))))))) else (if q < 36270303 then (if q < 35973768 then (if q < 35906638 then (if q < 35813104 then (if q < 35810494 then (q == 35799528) else (q == 35810494)) else (if q < 35828129 then (q == 35813104) else (q == 35828129))) else (if q < 35923073 then (if q < 35908962 then (q == 35906638) else (q == 35908962)) else (if q < 35939772 then (q == 35923073) else (if q < 35948460 then (q == 35939772) else (q == 35948460))))) else (if q < 36132669 then (if q < 36060103 then (if q < 36023456 then (q == 35973768) else (q == 36023456)) else (if q < 36090586 then (q == 36060103) else (if q < 36130059 then (q == 36090586) else (q == 36130059)))) else (if q < 36202229 then (if q < 36176921 then (q == 36132669) else (q == 36176921)) else (if q < 36239493 then (q == 36202229) else (if q < 36242103 then (q == 36239493) else (q == 36242103)))))) else (if q < 36560639 then (if q < 36495734 then (if q < 36386300 then (if q < 36272913 then (q == 36270303) else (q == 36272913)) else (if q < 36474242 then (q == 36386300) else (q == 36474242))) else (if q < 36532760 then (if q < 36526544 then (q == 36495734) else (q == 36526544)) else (if q < 36535370 then (q == 36532760) else (if q < 36542530 then (q == 36535370) else (q == 36542530))))) else (if q < 36804773 then (if q < 36670608 then (if q < 36627707 then (q == 36560639) else (q == 36627707)) else (if q < 36695995 then (q == 36670608) else (if q < 36789001 then (q == 36695995) else (q == 36789001)))) else (if q < 36909771 then (if q < 36807383 then (q == 36804773) else (q == 36807383)) else (if q < 36932851 then (q == 36909771) else (if q < 36935461 then (q == 36932851) else (q == 36935461)))))))) else (if q < 38667264 then (if q < 37795120 then (if q < 37421685 then (if q < 37128418 then (if q < 37018984 then (if q < 36960848 then (q == 36958238) else (q == 36960848)) else (if q < 37063236 then (q == 37018984) else (q == 37063236))) else (if q < 37159228 then (if q < 37135802 then (q == 37128418) else (q == 37135802)) else (if q < 37245236 then (q == 37159228) else (if q < 37276046 then (q == 37245236) else (q == 37276046))))) else (if q < 37657306 then (if q < 37554918 then (if q < 37538503 then (q == 37421685) else (q == 37538503)) else (if q < 37572420 then (q == 37554918) else (if q < 37654876 then (q == 37572420) else (q == 37654876)))) else (if q < 37708383 then (if q < 37682996 then (q == 37657306) else (q == 37682996)) else (if q < 37764310 then (q == 37708383) else (if q < 37766519 then (q == 37764310) else (q == 37766519)))))) else (if q < 38057577 then (if q < 37906763 then (if q < 37875953 then (if q < 37810771 then (q == 37795120) else (q == 37810771)) else (if q < 37883337 then (q == 37875953) else (q == 37883337))) else (if q < 37990447 then (if q < 37922159 then (q == 37906763) else (q == 37922159)) else (if q < 37992771 then (q == 37990447) else (if q < 38023581 then (q == 37992771) else (q == 38023581))))) else (if q < 38286038 then (if q < 38143912 then (if q < 38075624 then (q == 38057577) else (q == 38075624)) else (if q < 38169220 then (q == 38143912) else (if q < 38252690 then (q == 38169220) else (q == 38252690)))) else (if q < 38441233 then (if q < 38406155 then (q == 38286038) else (q == 38406155)) else (if q < 38558051 then (q == 38441233) else (if q < 38594698 then (q == 38558051) else (q == 38594698))))))) else (if q < 39656229 then (if q < 39020337 then (if q < 38776698 then (if q < 38694777 then (if q < 38669694 then (q == 38667264) else (q == 38669694)) else (if q < 38711516 then (q == 38694777) else (q == 38711516))) else (if q < 38823159 then (if q < 38807508 then (q == 38776698) else (q == 38807508)) else (if q < 39000225 then (q == 38823159) else (if q < 39002835 then (q == 39000225) else (q == 39002835))))) else (if q < 39212227 then (if q < 39102793 then (if q < 39069965 then (q == 39020337) else (q == 39069965)) else (if q < 39153690 then (q == 39102793) else (if q < 39156300 then (q == 39153690) else (q == 39156300)))) else (if q < 39256466 then (if q < 39243037 then (q == 39212227) else (q == 39243037)) else (if q < 39409931 then (q == 39256466) else (if q < 39505494 then (q == 39409931) else (q == 39505494)))))) else (if q < 40115181 then (if q < 39959762 then (if q < 39850328 then (if q < 39767872 then (q == 39656229) else (q == 39767872)) else (if q < 39889150 then (q == 39850328) else (q == 39889150))) else (if q < 40005968 then (if q < 39990572 then (q == 39959762) else (q == 39990572)) else (if q < 40042615 then (q == 40005968) else (if q < 40112571 then (q == 40042615) else (q == 40112571))))) else (if q < 40252815 then (if q < 40159433 then (if q < 40142694 then (q == 40115181) else (q == 40142694)) else (if q < 40222005 then (q == 40159433) else (if q < 40224615 then (q == 40222005) else (q == 40224615)))) else (if q < 40255425 then (if q < 40253029 then (q == 40252815) else (q == 40253029)) else (if q < 40515272 then (q == 40255425) else (if q < 40517882 then (q == 40515272) else (q == 40517882))))))))) else (if q < 46556459 then (if q < 43462658 then (if q < 41972959 then (if q < 40906968 then (if q < 40753503 then (if q < 40668617 then (if q < 40636685 then (q == 40525042) else (q == 40636685)) else (if q < 40678507 then (q == 40668617) else (q == 40678507))) else (if q < 40790150 then (if q < 40778586 then (q == 40753503) else (q == 40778586)) else (if q < 40862716 then (q == 40790150) else (if q < 40890229 then (q == 40862716) else (q == 40890229))))) else (if q < 41537430 then (if q < 41002960 then (if q < 40972150 then (q == 40906968) else (q == 40972150)) else (if q < 41104146 then (q == 41002960) else (if q < 41265417 then (q == 41104146) else (q == 41265417)))) else (if q < 41790974 then (if q < 41690895 then (q == 41537430) else (q == 41690895)) else (if q < 41851681 then (q == 41790974) else (if q < 41874497 then (q == 41851681) else (q == 41874497)))))) else (if q < 42864069 then (if q < 42126424 then (if q < 42014741 then (if q < 41983931 then (q == 41972959) else (q == 41983931)) else (if q < 42116534 then (q == 42014741) else (q == 42116534))) else (if q < 42277198 then (if q < 42226503 then (q == 42126424) else (q == 42226503)) else (if q < 42635608 then (q == 42277198) else (if q < 42720494 then (q == 42635608) else (q == 42720494))))) else (if q < 43136202 then (if q < 42974038 then (if q < 42873959 then (q == 42864069) else (q == 42873959)) else (if q < 42982737 then (q == 42974038) else (if q < 42985347 then (q == 42982737) else (q == 42985347)))) else (if q < 43238891 then (if q < 43138812 then (q == 43136202) else (q == 43138812)) else (if q < 43322414 then (q == 43238891) else (if q < 43431848 then (q == 43322414) else (q == 43431848))))))) else (if q < 44898128 then (if q < 44069949 then (if q < 43757965 then (if q < 43732882 then (if q < 43725115 then (q == 43462658) else (q == 43725115)) else (if q < 43750384 then (q == 43732882) else (q == 43750384))) else (if q < 43958306 then (if q < 43886347 then (q == 43757965) else (q == 43886347)) else (if q < 43986426 then (q == 43958306) else (if q < 44067740 then (q == 43986426) else (q == 44067740))))) else (if q < 44361007 then (if q < 44098550 then (if q < 44083525 then (q == 44069949) else (q == 44083525)) else (if q < 44179383 then (q == 44098550) else (if q < 44210193 then (q == 44179383) else (q == 44210193)))) else (if q < 44744663 then (if q < 44472650 then (q == 44361007) else (q == 44472650)) else (if q < 44831060 then (q == 44744663) else (if q < 44872741 then (q == 44831060) else (q == 44872741)))))) else (if q < 45808924 then (if q < 45205882 then (if q < 45080128 then (if q < 44970694 then (q == 44898128) else (q == 44970694)) else (if q < 45110938 then (q == 45080128) else (q == 45110938))) else (if q < 45406223 then (if q < 45373395 then (q == 45205882) else (q == 45373395)) else (if q < 45515657 then (q == 45406223) else (if q < 45546467 then (q == 45515657) else (q == 45546467))))) else (if q < 46263192 then (if q < 45953417 then (if q < 45834193 then (q == 45808924) else (q == 45834193)) else (if q < 46153758 then (q == 45953417) else (if q < 46192580 then (q == 46153758) else (q == 46192580)))) else (if q < 46346045 then (if q < 46294002 then (q == 46263192) else (q == 46294002)) else (if q < 46418611 then (q == 46346045) else (if q < 46528045 then (q == 46418611) else (q == 46528045)))))))) else (if q < 49535838 then (if q < 47994325 then (if q < 47047119 then (if q < 46846581 then (if q < 46821312 then (if q < 46558855 then (q == 46556459) else (q == 46558855)) else (if q < 46828472 then (q == 46821312) else (q == 46828472))) else (if q < 46940115 then (if q < 46937685 then (q == 46846581) else (q == 46937685)) else (if q < 46956550 then (q == 46940115) else (if q < 46981937 then (q == 46956550) else (q == 46981937))))) else (if q < 47306390 then (if q < 47093580 then (if q < 47077929 then (q == 47047119) else (q == 47077929)) else (if q < 47166146 then (q == 47093580) else (if q < 47275580 then (q == 47166146) else (q == 47275580)))) else (if q < 47568847 then (if q < 47340386 then (q == 47306390) else (q == 47340386)) else (if q < 47840860 then (q == 47568847) else (if q < 47968938 then (q == 47840860) else (q == 47968938)))))) else (if q < 48525846 then (if q < 48276389 then (if q < 48161895 then (if q < 48052461 then (q == 47994325) else (q == 48052461)) else (if q < 48192705 then (q == 48161895) else (q == 48192705))) else (if q < 48429854 then (if q < 48385602 then (q == 48276389) else (q == 48385602)) else (if q < 48455162 then (q == 48429854) else (if q < 48495036 then (q == 48455162) else (q == 48495036))))) else (if q < 49177389 then (if q < 48813572 then (if q < 48788303 then (q == 48525846) else (q == 48788303)) else (if q < 49023924 then (q == 48813572) else (if q < 49133137 then (q == 49023924) else (q == 49133137)))) else (if q < 49273381 then (if q < 49242571 then (q == 49177389) else (q == 49242571)) else (if q < 49288777 then (q == 49273381) else (if q < 49442242 then (q == 49288777) else (q == 49442242))))))) else (if q < 52156768 then (if q < 50538971 then (if q < 50036312 then (if q < 49935929 then (if q < 49807851 then (q == 49535838) else (q == 49807851)) else (if q < 49961316 then (q == 49935929) else (q == 49961316))) else (if q < 50189777 then (if q < 50136270 then (q == 50036312) else (q == 50136270)) else (if q < 50245704 then (q == 50189777) else (if q < 50276514 then (q == 50245704) else (q == 50276514))))) else (if q < 51258092 then (if q < 51076092 then (if q < 50922627 then (q == 50538971) else (q == 50922627)) else (if q < 51148658 then (q == 51076092) else (if q < 51255768 then (q == 51148658) else (q == 51255768)))) else (if q < 51409233 then (if q < 51288902 then (q == 51258092) else (q == 51288902)) else (if q < 51551359 then (q == 51409233) else (if q < 52003303 then (q == 51551359) else (q == 52003303)))))) else (if q < 55117002 then (if q < 53225083 then (if q < 53115649 then (if q < 53006436 then (q == 52156768) else (q == 53006436)) else (if q < 53159901 then (q == 53115649) else (q == 53159901))) else (if q < 53518350 then (if q < 53255893 then (q == 53225083) else (q == 53255893)) else (if q < 54018824 then (q == 53518350) else (if q < 54172289 then (q == 54018824) else (q == 54172289))))) else (if q < 59528513 then (if q < 56139280 then (if q < 55985815 then (q == 55117002) else (q == 55985815)) else (if q < 56239359 then (q == 56139280) else (if q < 59419079 then (q == 56239359) else (q == 59419079)))) else (if q < 59821780 then (if q < 59559323 then (q == 59528513) else (q == 59559323)) else (if q < 62289245 then (q == 59821780) else (if q < 62442710 then (q == 62289245) else (q == 62442710))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 249254322 34593632 hit4) (upCost.drop 0) 4 45899727 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 10) 3 62442710 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 10) 2 44247065 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 9) 3 62442710 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 3 62442710 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 3 62442710 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 9) 2 44441471 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 8) 3 62442710 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 3 62442710 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 3 62442710 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 2 45514722 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 13) 1 25982769 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 2 45514722 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 45514722 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 45514722 16927988
    (by decide) (by decide) down4Chunk5 down4Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 12) 1 26282288 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 11) 2 45514722 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 45514722 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 45514722 16927988
    (by decide) (by decide) down4Chunk7 down4Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 11) 1 26773741 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 10) 2 45514722 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 45514722 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 45514722 16927988
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 10) 1 27319077 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 9) 2 45514722 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 45514722 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 45514722 16927988
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 9) 1 27513483 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 8) 2 45514722 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 45514722 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 45514722 16927988
    (by decide) (by decide) down4Chunk13 down4Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 7) 3 62442710 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 3 62442710 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 3 62442710 0
    (by decide) (by decide) down4Chunk4 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 13) 2 45750658 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 13) 1 26218705 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 12) 2 45750658 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 45750658 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 45750658 16692052
    (by decide) (by decide) down4Chunk17 down4Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 12) 1 26518224 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 11) 2 45750658 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 45750658 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 45750658 16692052
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 11) 1 27009677 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 10) 2 45750658 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 45750658 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 45750658 16692052
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 10) 1 27555013 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 9) 2 45750658 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 45750658 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 45750658 16692052
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 9) 1 27749419 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 8) 2 45750658 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 45750658 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 45750658 16692052
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 8) 1 28822670 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 7) 2 45750658 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 45750658 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 45750658 16692052
    (by decide) (by decide) down4Chunk27 down4Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 6) 3 62442710 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 3 62442710 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 3 62442710 0
    (by decide) (by decide) down4Chunk16 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 13) 2 46245035 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 13) 1 26713082 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 12) 2 46245035 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 46245035 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 46245035 16197675
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 12) 1 27012601 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 11) 2 46245035 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 46245035 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 46245035 16197675
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 11) 1 27504054 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 10) 2 46245035 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 46245035 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 46245035 16197675
    (by decide) (by decide) down4Chunk35 down4Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 10) 1 28049390 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 9) 2 46245035 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 46245035 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 46245035 16197675
    (by decide) (by decide) down4Chunk37 down4Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 9) 1 28243796 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 8) 2 46245035 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 46245035 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 46245035 16197675
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 8) 1 29317047 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 7) 2 46245035 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 46245035 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 46245035 16197675
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 7) 1 29552983 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 6) 2 46245035 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 46245035 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 46245035 16197675
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 5) 3 62442710 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 3 62442710 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 3 62442710 0
    (by decide) (by decide) down4Chunk30 down4Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 13) 2 46503788 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 13) 1 26971835 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 12) 2 46503788 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 46503788 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 46503788 15938922
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 12) 1 27271354 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 11) 2 46503788 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 46503788 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 46503788 15938922
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 11) 1 27762807 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 10) 2 46503788 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 46503788 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 46503788 15938922
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 10) 1 28308143 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 9) 2 46503788 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 46503788 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 46503788 15938922
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 9) 1 28502549 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 8) 2 46503788 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 46503788 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 46503788 15938922
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 8) 1 29575800 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 7) 2 46503788 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 46503788 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 46503788 15938922
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 7) 1 29811736 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 6) 2 46503788 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 46503788 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 46503788 15938922
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 6) 1 30306113 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 5) 2 46503788 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 46503788 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 46503788 15938922
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 4) 3 62442710 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 3 62442710 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 3 62442710 0
    (by decide) (by decide) down4Chunk46 down4Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 13) 2 48228289 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 13) 1 28696336 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 12) 2 48228289 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 48228289 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 48228289 14214421
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 12) 1 28995855 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 11) 2 48228289 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 48228289 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 48228289 14214421
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 11) 1 29487308 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 10) 2 48228289 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 48228289 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 48228289 14214421
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 10) 1 30032644 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 9) 2 48228289 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 48228289 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 48228289 14214421
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 9) 1 30227050 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 8) 2 48228289 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 48228289 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 48228289 14214421
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 8) 1 31300301 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 7) 2 48228289 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 48228289 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 48228289 14214421
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 7) 1 31536237 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 6) 2 48228289 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 48228289 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 48228289 14214421
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 6) 1 32030614 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 5) 2 48228289 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 48228289 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 48228289 14214421
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 5) 1 32289367 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 4) 2 48228289 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 48228289 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 48228289 14214421
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 3) 3 62442710 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 3 62442710 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 3 62442710 0
    (by decide) (by decide) down4Chunk64 down4Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 13) 2 50273514 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 13) 1 30741561 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 12) 2 50273514 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 50273514 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 50273514 12169196
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 12) 1 31041080 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 11) 2 50273514 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 50273514 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 50273514 12169196
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 11) 1 31532533 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 10) 2 50273514 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 50273514 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 50273514 12169196
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 10) 1 32077869 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 9) 2 50273514 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 50273514 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 50273514 12169196
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 9) 1 32272275 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 8) 2 50273514 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 50273514 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 50273514 12169196
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 8) 1 33345526 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 7) 2 50273514 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 50273514 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 50273514 12169196
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 7) 1 33581462 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 6) 2 50273514 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 50273514 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 50273514 12169196
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 6) 1 34075839 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 5) 2 50273514 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 50273514 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 50273514 12169196
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 5) 1 34334592 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 4) 2 50273514 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 50273514 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 50273514 12169196
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 4) 1 36059093 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 3) 2 50273514 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 50273514 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 50273514 12169196
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 2) 3 62442710 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 3 62442710 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 3 62442710 0
    (by decide) (by decide) down4Chunk84 down4Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 13) 2 51032949 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 13) 1 31500996 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 12) 2 51032949 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 51032949 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 51032949 11409761
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 12) 1 31800515 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 11) 2 51032949 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 51032949 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 51032949 11409761
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 11) 1 32291968 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 10) 2 51032949 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 51032949 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 51032949 11409761
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 10) 1 32837304 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 9) 2 51032949 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 51032949 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 51032949 11409761
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 9) 1 33031710 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 8) 2 51032949 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 51032949 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 51032949 11409761
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 8) 1 34104961 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 7) 2 51032949 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 51032949 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 51032949 11409761
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 7) 1 34340897 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 6) 2 51032949 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 51032949 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 51032949 11409761
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 6) 1 34835274 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 5) 2 51032949 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 51032949 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 51032949 11409761
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 5) 1 35094027 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 4) 2 51032949 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 51032949 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 51032949 11409761
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 4) 1 36818528 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 3) 2 51032949 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 51032949 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 51032949 11409761
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 3) 1 38863753 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 2) 2 51032949 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 51032949 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 51032949 11409761
    (by decide) (by decide) down4Chunk127 down4Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 1) 3 62442710 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 3 62442710 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 3 62442710 0
    (by decide) (by decide) down4Chunk106 down4Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 13) 2 51428035 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 13) 1 31896082 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 12) 2 51428035 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 51428035 11014675
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 12) 1 32195601 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 11) 2 51428035 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 51428035 11014675
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 11) 1 32687054 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 10) 2 51428035 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 51428035 11014675
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 10) 1 33232390 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 9) 2 51428035 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 51428035 11014675
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 9) 1 33426796 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 8) 2 51428035 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 51428035 11014675
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 8) 1 34500047 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 7) 2 51428035 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 51428035 11014675
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 7) 1 34735983 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 6) 2 51428035 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 51428035 11014675
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 6) 1 35230360 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 5) 2 51428035 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 51428035 11014675
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 5) 1 35489113 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 4) 2 51428035 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 51428035 11014675
    (by decide) (by decide) down4Chunk147 down4Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 4) 1 37213614 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 3) 2 51428035 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 51428035 11014675
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 3) 1 39258839 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 2) 2 51428035 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 51428035 11014675
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 2) 1 40018274 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 1) 2 51428035 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 2 51428035 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 2 51428035 11014675
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 62442710 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 1) 3 62442710 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 1) 3 62442710 0
    (by decide) (by decide) down4Chunk130 down4Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249254322 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249254322 80493359 3 4 34593632 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11014675,11409761,12169196] : List ℕ).toFinset downCost.toFinset 3 12169196 34593632
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293] : List ℕ).toFinset upCost.toFinset 4 8235293 18050649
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := SparseExchangePoints.answer
