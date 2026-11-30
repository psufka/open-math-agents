import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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



private def downCost : List ℕ := [8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [300826816,301448189,305397408,305724604,308450574,309558226,313874798,317820142,319283240,319721795,320643716,322339319]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 247478876+74860443 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 35344805 then (if q < 32217973 then (if q < 31063079 then (if q < 30585074 then (if q < 30461076 then (if q < 30344258 then (if q < 30155715 then (q == 30134164) else (if q < 30315544 then (q == 30155715) else (q == 30315544))) else (if q < 30427187 then (if q < 30379864 then (q == 30344258) else (q == 30379864)) else (if q < 30439655 then (q == 30427187) else (q == 30439655)))) else (if q < 30482252 then (if q < 30464695 then (q == 30461076) else (if q < 30467305 then (q == 30464695) else (q == 30467305))) else (if q < 30544005 then (if q < 30526414 then (q == 30482252) else (q == 30526414)) else (if q < 30572719 then (q == 30544005) else (q == 30572719))))) else (if q < 30800691 then (if q < 30720936 then (if q < 30638057 then (q == 30585074) else (if q < 30668116 then (q == 30638057) else (q == 30668116))) else (if q < 30754875 then (if q < 30747105 then (q == 30720936) else (q == 30747105)) else (if q < 30763380 then (q == 30754875) else (q == 30763380)))) else (if q < 30905860 then (if q < 30815393 then (q == 30800691) else (if q < 30903250 then (q == 30815393) else (q == 30903250))) else (if q < 30994791 then (if q < 30912270 then (q == 30905860) else (q == 30912270)) else (if q < 31028233 then (q == 30994791) else (q == 31028233)))))) else (if q < 31597462 then (if q < 31382997 then (if q < 31266179 then (if q < 31077636 then (q == 31063079) else (if q < 31159491 then (q == 31077636) else (q == 31159491))) else (if q < 31327932 then (if q < 31325322 then (q == 31266179) else (q == 31325322)) else (if q < 31353620 then (q == 31327932) else (q == 31353620)))) else (if q < 31494640 then (if q < 31430320 then (q == 31382997) else (if q < 31470438 then (q == 31430320) else (q == 31470438))) else (if q < 31547307 then (if q < 31538802 then (q == 31494640) else (q == 31538802)) else (if q < 31554431 then (q == 31547307) else (q == 31554431))))) else (if q < 31924658 then (if q < 31825171 then (if q < 31775768 then (q == 31597462) else (if q < 31792175 then (q == 31775768) else (q == 31792175))) else (if q < 31887572 then (if q < 31827781 then (q == 31825171) else (q == 31827781)) else (if q < 31908993 then (q == 31887572) else (q == 31908993)))) else (if q < 32075467 then (if q < 31974331 then (q == 31924658) else (if q < 31989512 then (q == 31974331) else (q == 31989512))) else (if q < 32101155 then (if q < 32081412 then (q == 32075467) else (q == 32081412)) else (if q < 32177855 then (q == 32101155) else (q == 32177855))))))) else (if q < 33564453 then (if q < 32961782 then (if q < 32656528 then (if q < 32442708 then (if q < 32248608 then (q == 32217973) else (if q < 32428067 then (q == 32248608) else (q == 32428067))) else (if q < 32539710 then (if q < 32510996 then (q == 32442708) else (q == 32510996)) else (if q < 32635107 then (q == 32539710) else (q == 32635107)))) else (if q < 32721866 then (if q < 32662083 then (q == 32656528) else (if q < 32714096 then (q == 32662083) else (q == 32714096))) else (if q < 32830914 then (if q < 32773239 then (q == 32721866) else (q == 32773239)) else (if q < 32884500 then (q == 32830914) else (q == 32884500))))) else (if q < 33190243 then (if q < 32995224 then (if q < 32984109 then (q == 32961782) else (if q < 32986719 then (q == 32984109) else (q == 32986719))) else (if q < 33001900 then (if q < 32996143 then (q == 32995224) else (q == 32996143)) else (if q < 33078600 then (q == 33001900) else (q == 33078600)))) else (if q < 33440455 then (if q < 33349988 then (q == 33190243) else (if q < 33437429 then (q == 33349988) else (q == 33437429))) else (if q < 33520774 then (if q < 33461631 then (q == 33440455) else (q == 33461631)) else (if q < 33523384 then (q == 33520774) else (q == 33523384)))))) else (if q < 34449817 then (if q < 33891649 then (if q < 33734254 then (if q < 33578449 then (q == 33564453) else (if q < 33638240 then (q == 33578449) else (q == 33638240))) else (if q < 33777015 then (if q < 33742759 then (q == 33734254) else (q == 33742759)) else (if q < 33875984 then (q == 33777015) else (q == 33875984)))) else (if q < 34332417 then (if q < 33896888 then (q == 33891649) else (if q < 34184964 then (q == 33896888) else (q == 34184964))) else (if q < 34409699 then (if q < 34362376 then (q == 34332417) else (q == 34362376)) else (if q < 34447207 then (q == 34409699) else (q == 34447207))))) else (if q < 34885762 then (if q < 34650628 then (if q < 34526517 then (q == 34449817) else (if q < 34623519 then (q == 34526517) else (q == 34623519))) else (if q < 34746035 then (if q < 34745892 then (q == 34650628) else (q == 34745892)) else (if q < 34797905 then (q == 34746035) else (q == 34797905)))) else (if q < 35157234 then (if q < 35045591 then (if q < 34888372 then (q == 34885762) else (q == 34888372)) else (if q < 35079952 then (q == 35045591) else (q == 35079952))) else (if q < 35274052 then (if q < 35197352 then (q == 35157234) else (q == 35197352)) else (if q < 35297291 then (q == 35274052) else (q == 35297291)))))))) else (if q < 40926949 then (if q < 38095605 then (if q < 36617619 then (if q < 35918664 then (if q < 35758280 then (if q < 35545440 then (q == 35344805) else (if q < 35635907 then (q == 35545440) else (q == 35635907))) else (if q < 35810293 then (if q < 35807683 then (q == 35758280) else (q == 35807683)) else (if q < 35863879 then (q == 35810293) else (q == 35863879)))) else (if q < 36193952 then (if q < 36057979 then (q == 35918664) else (if q < 36092340 then (q == 36057979) else (q == 36092340))) else (if q < 36493508 then (if q < 36209133 then (q == 36193952) else (q == 36209133)) else (if q < 36557828 then (q == 36493508) else (q == 36557828))))) else (if q < 37503286 then (if q < 36941487 then (if q < 36647688 then (q == 36617619) else (if q < 36829844 then (q == 36647688) else (q == 36829844))) else (if q < 37241043 then (if q < 36978655 then (q == 36941487) else (q == 36978655)) else (if q < 37311796 then (q == 37241043) else (q == 37311796)))) else (if q < 37657050 then (if q < 37505896 then (q == 37503286) else (if q < 37569609 then (q == 37505896) else (q == 37569609))) else (if q < 37842232 then (if q < 37725271 then (q == 37657050) else (q == 37725271)) else (if q < 38059331 then (q == 37842232) else (q == 38059331)))))) else (if q < 39740859 then (if q < 39017526 then (if q < 38292942 then (if q < 38253431 then (q == 38095605) else (if q < 38277761 then (q == 38253431) else (q == 38277761))) else (if q < 38731497 then (if q < 38404585 then (q == 38292942) else (q == 38404585)) else (if q < 38843140 then (q == 38731497) else (q == 38843140)))) else (if q < 39265212 then (if q < 39025296 then (q == 39017526) else (if q < 39062464 then (q == 39025296) else (q == 39062464))) else (if q < 39305330 then (if q < 39290149 then (q == 39265212) else (q == 39290149)) else (if q < 39653418 then (q == 39305330) else (q == 39653418))))) else (if q < 40179414 then (if q < 39809223 then (if q < 39743885 then (q == 39740859) else (if q < 39765061 then (q == 39743885) else (q == 39765061))) else (if q < 40037684 then (if q < 39867883 then (q == 39809223) else (q == 39867883)) else (if q < 40074852 then (q == 40037684) else (q == 40074852)))) else (if q < 40665806 then (if q < 40195079 then (q == 40179414) else (if q < 40488394 then (q == 40195079) else (q == 40488394))) else (if q < 40753247 then (if q < 40713129 then (q == 40665806) else (q == 40713129)) else (if q < 40923999 then (q == 40753247) else (q == 40923999))))))) else (if q < 43906328 then (if q < 42361409 then (if q < 41500782 then (if q < 41257140 then (if q < 41101335 then (q == 40926949) else (if q < 41191802 then (q == 41101335) else (q == 41191802))) else (if q < 41349021 then (if q < 41272321 then (q == 41257140) else (q == 41272321)) else (if q < 41460664 then (q == 41349021) else (q == 41460664)))) else (if q < 41939337 then (if q < 41710876 then (q == 41500782) else (if q < 41848870 then (q == 41710876) else (q == 41848870))) else (if q < 42041843 then (if q < 42004675 then (q == 41939337) else (q == 42004675)) else (if q < 42113723 then (q == 42041843) else (q == 42113723))))) else (if q < 42921049 then (if q < 42720238 then (if q < 42387097 then (q == 42361409) else (if q < 42632797 then (q == 42387097) else (q == 42632797))) else (if q < 42825652 then (if q < 42796938 then (q == 42720238) else (q == 42796938)) else (if q < 42861258 then (q == 42825652) else (q == 42861258)))) else (if q < 43467773 then (if q < 43007808 then (q == 42921049) else (if q < 43158793 then (q == 43007808) else (q == 43158793))) else (if q < 43747573 then (if q < 43544473 then (q == 43467773) else (q == 43544473)) else (if q < 43809326 then (q == 43747573) else (q == 43809326)))))) else (if q < 45987187 then (if q < 44828249 then (if q < 44080714 then (if q < 44020196 then (q == 43906328) else (if q < 44028701 then (q == 44020196) else (q == 44028701))) else (if q < 44470906 then (if q < 44328400 then (q == 44080714) else (q == 44328400)) else (if q < 44556861 then (q == 44470906) else (q == 44556861)))) else (if q < 45483294 then (if q < 44909461 then (q == 44828249) else (if q < 45443176 then (q == 44909461) else (q == 45443176))) else (if q < 45831382 then (if q < 45776317 then (q == 45483294) else (q == 45776317)) else (if q < 45921849 then (q == 45831382) else (q == 45921849))))) else (if q < 48539373 then (if q < 47450285 then (if q < 46523852 then (q == 45987187) else (if q < 46843770 then (q == 46523852) else (q == 46843770))) else (if q < 47888840 then (if q < 47526985 then (q == 47450285) else (q == 47526985)) else (if q < 48345273 then (q == 47888840) else (q == 48345273)))) else (if q < 53753715 then (if q < 50506364 then (if q < 48810761 then (q == 48539373) else (q == 48810761)) else (if q < 52290617 then (q == 50506364) else (q == 52290617))) else (if q < 55114191 then (if q < 54192270 then (q == 53753715) else (q == 54192270)) else (if q < 56809794 then (q == 55114191) else (q == 56809794)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 247478876 30085745 hit4) (upCost.drop 0) 4 44774698 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 6) 3 56809794 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 6) 2 42595373 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 5) 3 56809794 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 3 56809794 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 3 56809794 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 9) 2 44640598 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 9) 1 27948546 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 8) 2 44640598 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 44640598 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 44640598 12169196
    (by decide) (by decide) down4Chunk3 down4Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 8) 1 28442923 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 7) 2 44640598 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 44640598 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 44640598 12169196
    (by decide) (by decide) down4Chunk5 down4Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 7) 1 28701676 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 6) 2 44640598 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 44640598 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 44640598 12169196
    (by decide) (by decide) down4Chunk7 down4Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 6) 1 30426177 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 5) 2 44640598 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 44640598 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 44640598 12169196
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 4) 3 56809794 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 3 56809794 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 3 56809794 0
    (by decide) (by decide) down4Chunk2 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 15) 2 45400033 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 15) 1 25868080 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 14) 2 45400033 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 45400033 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 45400033 11409761
    (by decide) (by decide) down4Chunk13 down4Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 14) 1 26167599 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 13) 2 45400033 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 45400033 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 45400033 11409761
    (by decide) (by decide) down4Chunk15 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 13) 1 26659052 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 12) 2 45400033 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 45400033 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 45400033 11409761
    (by decide) (by decide) down4Chunk17 down4Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 12) 1 27204388 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 11) 2 45400033 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 45400033 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 45400033 11409761
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 11) 1 27398794 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 10) 2 45400033 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 45400033 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 45400033 11409761
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 10) 1 28472045 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 9) 2 45400033 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 45400033 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 45400033 11409761
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 9) 1 28707981 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 8) 2 45400033 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 45400033 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 45400033 11409761
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 8) 1 29202358 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 7) 2 45400033 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 45400033 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 45400033 11409761
    (by decide) (by decide) down4Chunk27 down4Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 7) 1 29461111 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 6) 2 45400033 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 45400033 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 45400033 11409761
    (by decide) (by decide) down4Chunk29 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 6) 1 31185612 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 5) 2 45400033 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 45400033 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 45400033 11409761
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 5) 1 33230837 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 4) 2 45400033 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 45400033 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 45400033 11409761
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 3) 3 56809794 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 3 56809794 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 3 56809794 0
    (by decide) (by decide) down4Chunk12 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 15) 2 45795119 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 15) 1 26263166 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 14) 2 45795119 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 45795119 11014675
    (by decide) (by decide) down4Chunk37 down4Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 14) 1 26562685 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 13) 2 45795119 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 45795119 11014675
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 13) 1 27054138 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 12) 2 45795119 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 45795119 11014675
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 12) 1 27599474 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 11) 2 45795119 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 45795119 11014675
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 11) 1 27793880 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 10) 2 45795119 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 45795119 11014675
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 10) 1 28867131 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 9) 2 45795119 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 45795119 11014675
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 9) 1 29103067 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 8) 2 45795119 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 45795119 11014675
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 8) 1 29597444 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 7) 2 45795119 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 45795119 11014675
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 7) 1 29856197 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 6) 2 45795119 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 45795119 11014675
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 6) 1 31580698 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 5) 2 45795119 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 45795119 11014675
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 5) 1 33625923 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 4) 2 45795119 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 45795119 11014675
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 4) 1 34385358 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 3) 2 45795119 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 45795119 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 45795119 11014675
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 2) 3 56809794 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 3 56809794 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 3 56809794 0
    (by decide) (by decide) down4Chunk36 down4Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 15) 2 46616940 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 15) 1 27084987 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 14) 2 46616940 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 46616940 10192854
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 14) 1 27384506 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 13) 2 46616940 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 46616940 10192854
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 13) 1 27875959 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 12) 2 46616940 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 46616940 10192854
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 12) 1 28421295 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 11) 2 46616940 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 46616940 10192854
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 11) 1 28615701 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 10) 2 46616940 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 46616940 10192854
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 10) 1 29688952 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 9) 2 46616940 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 46616940 10192854
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 9) 1 29924888 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 8) 2 46616940 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 46616940 10192854
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 8) 1 30419265 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 7) 2 46616940 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 46616940 10192854
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 7) 1 30678018 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 6) 2 46616940 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 46616940 10192854
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 6) 1 32402519 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 5) 2 46616940 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 46616940 10192854
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 5) 1 34447744 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 4) 2 46616940 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 46616940 10192854
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 4) 1 35207179 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 3) 2 46616940 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 46616940 10192854
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 3) 1 35602265 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 2) 2 46616940 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 46616940 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 46616940 10192854
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 1) 3 56809794 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 3 56809794 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 3 56809794 0
    (by decide) (by decide) down4Chunk62 down4Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 15) 2 47931578 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 15) 1 28399625 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 14) 2 47931578 8878216 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 47931578 8878216
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 14) 1 28699144 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 13) 2 47931578 8878216 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 47931578 8878216
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 13) 1 29190597 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 12) 2 47931578 8878216 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 47931578 8878216
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 12) 1 29735933 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 11) 2 47931578 8878216 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 47931578 8878216
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 11) 1 29930339 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 10) 2 47931578 8878216 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 47931578 8878216
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 10) 1 31003590 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 9) 2 47931578 8878216 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 47931578 8878216
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 9) 1 31239526 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 8) 2 47931578 8878216 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 47931578 8878216
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 8) 1 31733903 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 7) 2 47931578 8878216 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 47931578 8878216
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 7) 1 31992656 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 6) 2 47931578 8878216 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 47931578 8878216
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 6) 1 33717157 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 5) 2 47931578 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 47931578 8878216
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 5) 1 35762382 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 4) 2 47931578 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 47931578 8878216
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 4) 1 36521817 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 3) 2 47931578 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 47931578 8878216
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 3) 1 36916903 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 2) 2 47931578 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 47931578 8878216
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 2) 1 37738724 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 1) 2 47931578 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 47931578 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 47931578 8878216
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 56809794 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 3 56809794 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 3 56809794 0
    (by decide) (by decide) down4Chunk90 down4Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247478876 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247478876 74860443 3 4 30085745 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := SparseExchangePoints.answer
