import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def queries : List ℕ := [239705651,239924441,240016768,240364972,240656835,241356885,241520870,242880316,243550779,244106788,244440576,244631469,245164266,245879898,246094280,246296391,247013458,247371002,247572627,248002212,248015251,248208133,248329955,248645010,249881953,251700998,251842444,251917968,252750748,252933606,252949229,253749333,254000503,254364734,254678649,254880864,255183873,255588973,256218901,256992856,257138703,257432435,257651956,257905222,258009534,258221915,259138545,259246393]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+20184925 := by decide +kernel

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
private def hit1 (q : ℕ) : Bool := (if q < 6078296 then (if q < 2597552 then (if q < 1126327 then (if q < 583014 then (if q < 313602 then (if q < 236530 then (if q < 74241 then (q == 21791) else (if q < 149142 then (q == 74241) else (q == 149142))) else (if q < 238088 then (q == 236530) else (if q < 275866 then (q == 238088) else (q == 275866)))) else (if q < 413286 then (if q < 400312 then (q == 313602) else (if q < 402073 then (q == 400312) else (q == 402073))) else (if q < 475166 then (q == 413286) else (if q < 559133 then (q == 475166) else (q == 559133))))) else (if q < 852865 then (if q < 718490 then (if q < 651719 then (q == 583014) else (if q < 705451 then (q == 651719) else (q == 705451))) else (if q < 764543 then (q == 718490) else (if q < 792539 then (q == 764543) else (q == 792539)))) else (if q < 1033194 then (if q < 911372 then (q == 852865) else (if q < 984065 then (q == 911372) else (q == 984065))) else (if q < 1072386 then (q == 1033194) else (if q < 1078458 then (q == 1072386) else (q == 1078458)))))) else (if q < 1850017 then (if q < 1429964 then (if q < 1325652 then (if q < 1280673 then (q == 1126327) else (if q < 1317220 then (q == 1280673) else (q == 1317220))) else (if q < 1348249 then (q == 1325652) else (if q < 1425674 then (q == 1348249) else (q == 1425674)))) else (if q < 1583682 then (if q < 1540074 then (q == 1429964) else (if q < 1571521 then (q == 1540074) else (q == 1571521))) else (if q < 1642345 then (q == 1583682) else (if q < 1761519 then (q == 1642345) else (q == 1761519))))) else (if q < 2338040 then (if q < 1988782 then (if q < 1865253 then (q == 1850017) else (if q < 1873862 then (q == 1865253) else (q == 1873862))) else (if q < 2064755 then (q == 1988782) else (if q < 2084774 then (q == 2064755) else (q == 2084774)))) else (if q < 2558975 then (if q < 2431982 then (q == 2338040) else (if q < 2442352 then (q == 2431982) else (q == 2442352))) else (if q < 2565649 then (q == 2558975) else (if q < 2585192 then (q == 2565649) else (q == 2585192))))))) else (if q < 4409343 then (if q < 3538512 then (if q < 2987991 then (if q < 2666823 then (if q < 2618710 then (q == 2597552) else (if q < 2654733 then (q == 2618710) else (q == 2654733))) else (if q < 2780031 then (q == 2666823) else (if q < 2982142 then (q == 2780031) else (q == 2982142)))) else (if q < 3392665 then (if q < 3313184 then (q == 2987991) else (if q < 3321779 then (q == 3313184) else (q == 3321779))) else (if q < 3512672 then (q == 3392665) else (if q < 3527566 then (q == 3512672) else (q == 3527566))))) else (if q < 4045469 then (if q < 3699209 then (if q < 3571363 then (q == 3538512) else (if q < 3679211 then (q == 3571363) else (q == 3679211))) else (if q < 3729677 then (q == 3699209) else (if q < 3832244 then (q == 3729677) else (q == 3832244)))) else (if q < 4258378 then (if q < 4051765 then (q == 4045469) else (if q < 4056753 then (q == 4051765) else (q == 4056753))) else (if q < 4305031 then (q == 4258378) else (if q < 4404237 then (q == 4305031) else (q == 4404237)))))) else (if q < 5015706 then (if q < 4701002 then (if q < 4621207 then (if q < 4446744 then (q == 4409343) else (if q < 4545683 then (q == 4446744) else (q == 4545683))) else (if q < 4621724 then (q == 4621207) else (if q < 4687963 then (q == 4621724) else (q == 4687963)))) else (if q < 4893884 then (if q < 4761101 then (q == 4701002) else (if q < 4804288 then (q == 4761101) else (q == 4804288))) else (if q < 4975483 then (q == 4893884) else (if q < 5005913 then (q == 4975483) else (q == 5005913))))) else (if q < 5538354 then (if q < 5435498 then (if q < 5177594 then (q == 5015706) else (if q < 5330761 then (q == 5177594) else (q == 5330761))) else (if q < 5448537 then (q == 5435498) else (if q < 5453987 then (q == 5448537) else (q == 5453987)))) else (if q < 5646202 then (if q < 5636845 then (q == 5538354) else (if q < 5641419 then (q == 5636845) else (q == 5641419))) else (if q < 5763241 then (if q < 5652468 then (q == 5646202) else (q == 5652468)) else (if q < 5894661 then (q == 5763241) else (q == 5894661)))))))) else (if q < 11631951 then (if q < 9351254 then (if q < 7381888 then (if q < 6883415 then (if q < 6453830 then (if q < 6252205 then (q == 6078296) else (if q < 6452572 then (q == 6252205) else (q == 6452572))) else (if q < 6567704 then (q == 6453830) else (if q < 6703742 then (q == 6567704) else (q == 6703742)))) else (if q < 7089336 then (if q < 6896454 then (q == 6883415) else (if q < 7067973 then (q == 6896454) else (q == 7067973))) else (if q < 7211158 then (q == 7089336) else (if q < 7315239 then (q == 7211158) else (q == 7315239))))) else (if q < 8528195 then (if q < 7887112 then (if q < 7526213 then (q == 7381888) else (if q < 7584103 then (q == 7526213) else (q == 7584103))) else (if q < 8292212 then (q == 7887112) else (if q < 8386749 then (q == 8292212) else (q == 8386749)))) else (if q < 8922140 then (if q < 8603719 then (q == 8528195) else (if q < 8763156 then (q == 8603719) else (q == 8763156))) else (if q < 9134284 then (q == 8922140) else (if q < 9275730 then (q == 9134284) else (q == 9275730)))))) else (if q < 10582201 then (if q < 10135674 then (if q < 9634980 then (if q < 9436499 then (q == 9351254) else (if q < 9619357 then (q == 9436499) else (q == 9619357))) else (if q < 9696095 then (q == 9634980) else (if q < 9841942 then (q == 9696095) else (q == 9841942)))) else (if q < 10366892 then (if q < 10184034 then (q == 10135674) else (if q < 10355195 then (q == 10184034) else (q == 10355195))) else (if q < 10382515 then (q == 10366892) else (if q < 10435084 then (q == 10382515) else (q == 10435084))))) else (if q < 10925154 then (if q < 10712773 then (if q < 10608461 then (q == 10582201) else (if q < 10686254 then (q == 10608461) else (q == 10686254))) else (if q < 10723647 then (q == 10712773) else (if q < 10799171 then (q == 10723647) else (q == 10799171)))) else (if q < 11364400 then (if q < 11050485 then (q == 10925154) else (if q < 11182619 then (q == 11050485) else (q == 11182619))) else (if q < 11433789 then (q == 11364400) else (if q < 11566615 then (q == 11433789) else (q == 11566615))))))) else (if q < 14426142 then (if q < 12881706 then (if q < 11949632 then (if q < 11830432 then (if q < 11798020 then (q == 11631951) else (if q < 11814809 then (q == 11798020) else (q == 11814809))) else (if q < 11841784 then (q == 11830432) else (if q < 11869624 then (q == 11841784) else (q == 11869624)))) else (if q < 12314150 then (if q < 12111935 then (q == 11949632) else (if q < 12274724 then (q == 12111935) else (q == 12274724))) else (if q < 12617159 then (q == 12314150) else (if q < 12630536 then (q == 12617159) else (q == 12630536))))) else (if q < 13678607 then (if q < 13245937 then (if q < 12904652 then (q == 12881706) else (if q < 13022259 then (q == 12904652) else (q == 13022259))) else (if q < 13559852 then (q == 13245937) else (if q < 13652187 then (q == 13559852) else (q == 13652187)))) else (if q < 14065076 then (if q < 13762067 then (q == 13678607) else (if q < 13824454 then (q == 13762067) else (q == 13824454))) else (if q < 14118186 then (q == 14065076) else (if q < 14337707 then (q == 14118186) else (q == 14337707)))))) else (if q < 15824296 then (if q < 14907666 then (if q < 14590973 then (if q < 14470176 then (q == 14426142) else (if q < 14571989 then (q == 14470176) else (q == 14571989))) else (if q < 14695285 then (q == 14590973) else (if q < 14865721 then (q == 14695285) else (q == 14865721)))) else (if q < 15338508 then (if q < 15085242 then (q == 14907666) else (if q < 15100104 then (q == 15085242) else (q == 15100104))) else (if q < 15442820 then (q == 15338508) else (if q < 15655201 then (q == 15442820) else (q == 15655201))))) else (if q < 16571831 then (if q < 16019906 then (if q < 15874059 then (q == 15824296) else (if q < 15932144 then (q == 15874059) else (q == 15932144))) else (if q < 16313638 then (q == 16019906) else (if q < 16533159 then (q == 16313638) else (q == 16533159)))) else (if q < 16890737 then (if q < 16679679 then (q == 16571831) else (if q < 16786425 then (q == 16679679) else (q == 16786425))) else (if q < 18019748 then (if q < 17103118 then (q == 16890737) else (q == 17103118)) else (if q < 18127596 then (q == 18019748) else (q == 18127596)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up1 : scan (rejectedDemand queries 239061468 0 hit1) (upCost.drop 0) 1 20184925 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down1 : scan (hit1) (downCost.drop 0) 1 18127596 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 20184925 1 1 0 2057329 downCost upCost queries hit1 downOrder upOrder qBound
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
private def hit2 (q : ℕ) : Bool := (if q < 5931253 then (if q < 2630634 then (if q < 1514034 then (if q < 1201206 then (if q < 924813 then (if q < 799785 then (if q < 753132 then (q == 722702) else (q == 753132)) else (if q < 898991 then (q == 799785) else (if q < 904097 then (q == 898991) else (q == 904097)))) else (if q < 1116478 then (if q < 1040437 then (q == 924813) else (if q < 1115961 then (q == 1040437) else (q == 1115961))) else (if q < 1182717 then (q == 1116478) else (if q < 1195756 then (q == 1182717) else (q == 1195756))))) else (if q < 1388638 then (if q < 1285573 then (if q < 1255855 then (q == 1201206) else (q == 1255855)) else (if q < 1335336 then (q == 1285573) else (if q < 1384064 then (q == 1335336) else (q == 1384064)))) else (if q < 1470237 then (if q < 1393421 then (q == 1388638) else (if q < 1399687 then (q == 1393421) else (q == 1399687))) else (if q < 1481183 then (q == 1470237) else (if q < 1510460 then (q == 1481183) else (q == 1510460)))))) else (if q < 2140956 then (if q < 1825515 then (if q < 1641880 then (if q < 1621882 then (q == 1514034) else (q == 1621882)) else (if q < 1672348 then (q == 1641880) else (if q < 1774915 then (q == 1672348) else (q == 1774915)))) else (if q < 1999424 then (if q < 1948741 then (q == 1825515) else (if q < 1994436 then (q == 1948741) else (q == 1994436))) else (if q < 2033108 then (q == 1999424) else (if q < 2131599 then (q == 2033108) else (q == 2131599))))) else (if q < 2352014 then (if q < 2201049 then (if q < 2147222 then (q == 2140956) else (if q < 2199791 then (q == 2147222) else (q == 2199791))) else (if q < 2247702 then (q == 2201049) else (if q < 2346908 then (q == 2247702) else (q == 2346908)))) else (if q < 2488354 then (if q < 2389415 then (q == 2352014) else (if q < 2450961 then (q == 2389415) else (q == 2450961))) else (if q < 2563878 then (q == 2488354) else (if q < 2564395 then (q == 2563878) else (q == 2564395))))))) else (if q < 3705912 then (if q < 3273432 then (if q < 2947326 then (if q < 2746959 then (if q < 2643673 then (q == 2630634) else (q == 2643673)) else (if q < 2815192 then (q == 2746959) else (if q < 2836555 then (q == 2815192) else (q == 2836555)))) else (if q < 3062458 then (if q < 2948584 then (q == 2947326) else (if q < 2958377 then (q == 2948584) else (q == 2958377))) else (if q < 3129107 then (q == 3062458) else (if q < 3198496 then (q == 3129107) else (q == 3198496))))) else (if q < 3562727 then (if q < 3391208 then (if q < 3331322 then (q == 3273432) else (if q < 3378169 then (q == 3331322) else (q == 3378169))) else (if q < 3396658 then (q == 3391208) else (if q < 3481025 then (q == 3396658) else (q == 3481025)))) else (if q < 3588873 then (if q < 3579516 then (q == 3562727) else (if q < 3584090 then (q == 3579516) else (q == 3584090))) else (if q < 3595139 then (q == 3588873) else (if q < 3634331 then (q == 3595139) else (q == 3634331)))))) else (if q < 4881503 then (if q < 4381866 then (if q < 4020967 then (if q < 3876642 then (q == 3705912) else (q == 3876642)) else (if q < 4039431 then (q == 4020967) else (if q < 4078857 then (q == 4039431) else (q == 4078857)))) else (if q < 4646413 then (if q < 4395243 then (q == 4381866) else (if q < 4510375 then (q == 4395243) else (q == 4510375))) else (if q < 4669359 then (q == 4646413) else (if q < 4786966 then (q == 4669359) else (q == 4786966))))) else (if q < 5416894 then (if q < 5098473 then (if q < 5010644 then (q == 4881503) else (if q < 5022949 then (q == 5010644) else (q == 5022949))) else (if q < 5257910 then (q == 5098473) else (if q < 5324559 then (q == 5257910) else (q == 5324559)))) else (if q < 5589161 then (if q < 5443314 then (q == 5416894) else (if q < 5526774 then (q == 5443314) else (q == 5526774))) else (if q < 5829783 then (q == 5589161) else (if q < 5882893 then (q == 5829783) else (q == 5882893)))))))) else (if q < 8769478 then (if q < 7379170 then (if q < 6546390 then (if q < 6234883 then (if q < 6114111 then (if q < 6102414 then (q == 5931253) else (q == 6102414)) else (if q < 6129734 then (q == 6114111) else (if q < 6190849 then (q == 6129734) else (q == 6190849)))) else (if q < 6355680 then (if q < 6329420 then (q == 6234883) else (if q < 6336696 then (q == 6329420) else (q == 6336696))) else (if q < 6459992 then (q == 6355680) else (if q < 6470866 then (q == 6459992) else (q == 6470866))))) else (if q < 7076955 then (if q < 6849949 then (if q < 6630428 then (q == 6546390) else (if q < 6672373 then (q == 6630428) else (q == 6672373))) else (if q < 6864811 then (q == 6849949) else (if q < 6929838 then (q == 6864811) else (q == 6929838)))) else (if q < 7207527 then (if q < 7103215 then (q == 7076955) else (if q < 7181008 then (q == 7103215) else (q == 7181008))) else (if q < 7218401 then (q == 7207527) else (if q < 7293925 then (q == 7218401) else (q == 7293925)))))) else (if q < 8078345 then (if q < 7589003 then (if q < 7545239 then (if q < 7419908 then (q == 7379170) else (q == 7419908)) else (if q < 7562028 then (q == 7545239) else (if q < 7577651 then (q == 7562028) else (q == 7577651)))) else (if q < 7784613 then (if q < 7638766 then (q == 7589003) else (if q < 7696851 then (q == 7638766) else (q == 7696851))) else (if q < 7859154 then (q == 7784613) else (if q < 8061369 then (q == 7859154) else (q == 8061369))))) else (if q < 8364378 then (if q < 8309563 then (if q < 8126705 then (q == 8078345) else (if q < 8297866 then (q == 8126705) else (q == 8297866))) else (if q < 8325186 then (q == 8309563) else (if q < 8336538 then (q == 8325186) else (q == 8336538)))) else (if q < 8551132 then (if q < 8377755 then (q == 8364378) else (if q < 8444386 then (q == 8377755) else (q == 8444386))) else (if q < 8628925 then (q == 8551132) else (if q < 8655444 then (q == 8628925) else (q == 8655444))))))) else (if q < 11190039 then (if q < 9892303 then (if q < 9376460 then (if q < 8993156 then (if q < 8867825 then (q == 8769478) else (q == 8867825)) else (if q < 9125290 then (q == 8993156) else (if q < 9307071 then (q == 9125290) else (q == 9307071)))) else (if q < 9740691 then (if q < 9399406 then (q == 9376460) else (if q < 9509286 then (q == 9399406) else (q == 9509286))) else (if q < 9784455 then (q == 9740691) else (if q < 9812295 then (q == 9784455) else (q == 9812295))))) else (if q < 10559830 then (if q < 10217395 then (if q < 10054606 then (q == 9892303) else (if q < 10173361 then (q == 10054606) else (q == 10173361))) else (if q < 10256821 then (q == 10217395) else (if q < 10319208 then (q == 10256821) else (q == 10319208)))) else (if q < 10847323 then (if q < 10612940 then (q == 10559830) else (if q < 10832461 then (q == 10612940) else (q == 10832461))) else (if q < 10964930 then (q == 10847323) else (if q < 11085727 then (q == 10964930) else (q == 11085727)))))) else (if q < 12533644 then (if q < 12060857 then (if q < 11594858 then (if q < 11402420 then (q == 11190039) else (q == 11402420)) else (if q < 11621278 then (q == 11594858) else (if q < 11767125 then (q == 11621278) else (q == 11767125)))) else (if q < 12368813 then (if q < 12280378 then (q == 12060857) else (if q < 12319050 then (q == 12280378) else (q == 12319050))) else (if q < 12426898 then (q == 12368813) else (if q < 12514660 then (q == 12426898) else (q == 12514660))))) else (if q < 13385491 then (if q < 12850337 then (if q < 12637956 then (q == 12533644) else (if q < 12808392 then (q == 12637956) else (q == 12808392))) else (if q < 13027913 then (q == 12850337) else (if q < 13281179 then (q == 13027913) else (q == 13281179)))) else (if q < 13874815 then (if q < 13597872 then (q == 13385491) else (if q < 13766967 then (q == 13597872) else (q == 13766967))) else (if q < 14514502 then (q == 13874815) else (if q < 14622350 then (q == 14514502) else (q == 14622350)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up2 : scan (rejectedDemand queries 239061468 656109 hit2) (upCost.drop 0) 2 19528816 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2 : scan (hit2) (downCost.drop 0) 2 14622350 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 20184925 2 2 656109 5562575 downCost upCost queries hit2 downOrder upOrder qBound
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
set_option maxHeartbeats 0 in
private def hit3 (q : ℕ) : Bool := (if q < 5150198 then (if q < 4191605 then (if q < 4045085 then (if q < 3531832 then (if q < 3385985 then (q == 3359565) else (q == 3385985)) else (if q < 3825564 then (q == 3531832) else (if q < 3873924 then (q == 3825564) else (q == 3873924)))) else (if q < 4072405 then (if q < 4056782 then (q == 4045085) else (q == 4056782)) else (if q < 4083757 then (q == 4072405) else (if q < 4133520 then (q == 4083757) else (q == 4133520))))) else (if q < 4615044 then (if q < 4298351 then (if q < 4279367 then (q == 4191605) else (q == 4279367)) else (if q < 4402663 then (q == 4298351) else (if q < 4573099 then (q == 4402663) else (q == 4573099)))) else (if q < 4872509 then (if q < 4792620 then (q == 4615044) else (q == 4792620)) else (if q < 5045886 then (q == 4872509) else (if q < 5123679 then (q == 5045886) else (q == 5123679)))))) else (if q < 6712149 then (if q < 5801825 then (if q < 5487910 then (if q < 5362579 then (q == 5150198) else (q == 5362579)) else (if q < 5531674 then (q == 5487910) else (if q < 5639522 then (q == 5531674) else (q == 5639522)))) else (if q < 6279209 then (if q < 6004040 then (q == 5801825) else (q == 6004040)) else (if q < 6307049 then (q == 6279209) else (if q < 6387057 then (q == 6307049) else (q == 6387057))))) else (if q < 8775132 then (if q < 8116032 then (if q < 7342077 then (q == 6712149) else (q == 7342077)) else (if q < 8261879 then (q == 8116032) else (if q < 8555611 then (q == 8261879) else (q == 8555611)))) else (if q < 9345091 then (if q < 9028398 then (q == 8775132) else (if q < 9132710 then (q == 9028398) else (q == 9132710))) else (if q < 10261721 then (q == 9345091) else (if q < 10369569 then (q == 10261721) else (q == 10369569)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 239061468 3194567 hit3) (upCost.drop 0) 3 16990358 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 3 10369569 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 20184925 3 3 3194567 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([0,656109,2538458] : List ℕ).toFinset downCost.toFinset 3 2538458 3194567
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781] : List ℕ).toFinset upCost.toFinset 3 4252781 9815356
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up3
  · simpa only [List.drop_zero] using down3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro q hq x y facts
  obtain ⟨hx,hy,card,lower,upper⟩ := facts
  have ranks : y.card=1 ∨ y.card=2 ∨ y.card=3 := by omega
  rcases ranks with rank1 | rank2 | rank3
  · exact row1 x y hx hy (card.trans rank1) rank1 hq
  · exact row2 x y hx hy (card.trans rank2) rank2 hq
  · exact row3 x y hx hy (card.trans rank3) rank3 hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := SparseExchangePoints.answer
