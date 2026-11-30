import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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



private def downCost : List ℕ := [5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 243357760+78981559 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 23657748 then (if q < 18580924 then (if q < 16361915 then (if q < 15376555 then (if q < 14762875 then (if q < 14557918 then (if q < 14470336 then (if q < 14417621 then (if q < 14394924 then (if q < 14364167 then (q == 14355824) else (q == 14364167)) else (if q < 14396549 then (q == 14394924) else (q == 14396549))) else (if q < 14457648 then (if q < 14446937 then (q == 14417621) else (q == 14446937)) else (if q < 14460549 then (q == 14457648) else (if q < 14466153 then (q == 14460549) else (q == 14466153))))) else (if q < 14515928 then (if q < 14475810 then (if q < 14472946 then (q == 14470336) else (q == 14472946)) else (if q < 14494910 then (q == 14475810) else (if q < 14503015 then (q == 14494910) else (q == 14503015)))) else (if q < 14518680 then (if q < 14518166 then (q == 14515928) else (q == 14518166)) else (if q < 14555308 then (q == 14518680) else (if q < 14556254 then (q == 14555308) else (q == 14556254)))))) else (if q < 14651232 then (if q < 14609111 then (if q < 14599378 then (if q < 14568353 then (q == 14557918) else (q == 14568353)) else (if q < 14605521 then (q == 14599378) else (q == 14605521))) else (if q < 14615043 then (if q < 14611721 then (q == 14609111) else (q == 14611721)) else (if q < 14627013 then (q == 14615043) else (if q < 14643695 then (q == 14627013) else (q == 14643695))))) else (if q < 14708080 then (if q < 14675434 then (if q < 14660306 then (q == 14651232) else (q == 14660306)) else (if q < 14684080 then (q == 14675434) else (if q < 14689010 then (q == 14684080) else (q == 14689010)))) else (if q < 14726022 then (if q < 14723745 then (q == 14708080) else (q == 14723745)) else (if q < 14728984 then (q == 14726022) else (if q < 14735189 then (q == 14728984) else (q == 14735189))))))) else (if q < 15085770 then (if q < 14864016 then (if q < 14808951 then (if q < 14778256 then (if q < 14765852 then (q == 14762875) else (q == 14765852)) else (if q < 14786468 then (q == 14778256) else (q == 14786468))) else (if q < 14830596 then (if q < 14830453 then (q == 14808951) else (q == 14830453)) else (if q < 14831096 then (q == 14830596) else (if q < 14833982 then (q == 14831096) else (q == 14833982))))) else (if q < 14960398 then (if q < 14948057 then (if q < 14908358 then (q == 14864016) else (q == 14908358)) else (if q < 14954209 then (q == 14948057) else (if q < 14954483 then (q == 14954209) else (q == 14954483)))) else (if q < 15019821 then (if q < 14985225 then (q == 14960398) else (q == 14985225)) else (if q < 15051321 then (q == 15019821) else (if q < 15082250 then (q == 15051321) else (q == 15082250)))))) else (if q < 15182455 then (if q < 15128869 then (if q < 15105452 then (if q < 15089787 then (q == 15085770) else (q == 15089787)) else (if q < 15119609 then (q == 15105452) else (q == 15119609))) else (if q < 15133093 then (if q < 15130152 then (q == 15128869) else (q == 15130152)) else (if q < 15164513 then (q == 15133093) else (if q < 15173211 then (q == 15164513) else (q == 15173211))))) else (if q < 15281913 then (if q < 15201430 then (if q < 15194472 then (q == 15182455) else (q == 15194472)) else (if q < 15241795 then (q == 15201430) else (if q < 15254263 then (q == 15241795) else (q == 15254263)))) else (if q < 15346913 then (if q < 15305453 then (q == 15281913) else (q == 15305453)) else (if q < 15353056 then (q == 15346913) else (if q < 15358613 then (q == 15353056) else (q == 15358613)))))))) else (if q < 15834372 then (if q < 15615299 then (if q < 15482724 then (if q < 15398767 then (if q < 15383586 then (if q < 15381852 then (q == 15376555) else (q == 15381852)) else (if q < 15391230 then (q == 15383586) else (q == 15391230))) else (if q < 15410940 then (if q < 15407841 then (q == 15398767) else (q == 15407841)) else (if q < 15420754 then (q == 15410940) else (if q < 15424936 then (q == 15420754) else (q == 15424936))))) else (if q < 15577988 then (if q < 15521299 then (if q < 15484727 then (q == 15482724) else (q == 15484727)) else (if q < 15527758 then (q == 15521299) else (if q < 15570395 then (q == 15527758) else (q == 15570395)))) else (if q < 15580598 then (if q < 15578131 then (q == 15577988) else (q == 15578131)) else (if q < 15580741 then (q == 15580598) else (if q < 15611766 then (q == 15580741) else (q == 15611766)))))) else (if q < 15687213 then (if q < 15639401 then (if q < 15623502 then (if q < 15617909 then (q == 15615299) else (q == 15617909)) else (if q < 15630001 then (q == 15623502) else (q == 15630001))) else (if q < 15663620 then (if q < 15647943 then (q == 15639401) else (q == 15647943)) else (if q < 15672694 then (q == 15663620) else (if q < 15677104 then (q == 15672694) else (q == 15677104))))) else (if q < 15740982 then (if q < 15720468 then (if q < 15692285 then (q == 15687213) else (q == 15692285)) else (if q < 15735384 then (q == 15720468) else (if q < 15738136 then (q == 15735384) else (q == 15738136)))) else (if q < 15798856 then (if q < 15768985 then (q == 15740982) else (q == 15768985)) else (if q < 15812084 then (q == 15798856) else (if q < 15829785 then (q == 15812084) else (q == 15829785))))))) else (if q < 16129387 then (if q < 15936195 then (if q < 15876404 then (if q < 15842841 then (if q < 15837322 then (q == 15834372) else (q == 15837322)) else (if q < 15854954 then (q == 15842841) else (q == 15854954))) else (if q < 15880628 then (if q < 15877687 then (q == 15876404) else (q == 15877687)) else (if q < 15908466 then (q == 15880628) else (if q < 15920746 then (q == 15908466) else (q == 15920746))))) else (if q < 16011708 then (if q < 15966597 then (if q < 15948440 then (q == 15936195) else (q == 15948440)) else (if q < 16003225 then (q == 15966597) else (if q < 16004171 then (q == 16003225) else (q == 16004171)))) else (if q < 16051427 then (if q < 16031451 then (q == 16011708) else (q == 16031451)) else (if q < 16102175 then (q == 16051427) else (if q < 16123351 then (q == 16102175) else (q == 16123351)))))) else (if q < 16213769 then (if q < 16167513 then (if q < 16131997 then (if q < 16130840 then (q == 16129387) else (q == 16130840)) else (if q < 16142540 then (q == 16131997) else (if q < 16158475 then (q == 16142540) else (q == 16158475)))) else (if q < 16173939 then (if q < 16168289 then (q == 16167513) else (q == 16168289)) else (if q < 16176901 then (q == 16173939) else (if q < 16191768 then (q == 16176901) else (q == 16191768))))) else (if q < 16268834 then (if q < 16232262 then (if q < 16226173 then (q == 16213769) else (q == 16226173)) else (if q < 16244802 then (q == 16232262) else (if q < 16251857 then (q == 16244802) else (q == 16251857)))) else (if q < 16293694 then (if q < 16275293 then (q == 16268834) else (q == 16275293)) else (if q < 16308586 then (q == 16293694) else (if q < 16359301 then (q == 16308586) else (q == 16359301))))))))) else (if q < 17572007 then (if q < 16915048 then (if q < 16592379 then (if q < 16470006 then (if q < 16395974 then (if q < 16371037 then (if q < 16365444 then (q == 16361915) else (q == 16365444)) else (if q < 16385628 then (q == 16371037) else (q == 16385628))) else (if q < 16420229 then (if q < 16411155 then (q == 16395974) else (q == 16411155)) else (if q < 16424639 then (q == 16420229) else (if q < 16433142 then (q == 16424639) else (q == 16433142))))) else (if q < 16553369 then (if q < 16485671 then (if q < 16482919 then (q == 16470006) else (q == 16482919)) else (if q < 16497115 then (q == 16485671) else (if q < 16533687 then (q == 16497115) else (q == 16533687)))) else (if q < 16583874 then (if q < 16559619 then (q == 16553369) else (q == 16559619)) else (if q < 16587273 then (q == 16583874) else (if q < 16590376 then (q == 16587273) else (q == 16590376)))))) else (if q < 16751706 then (if q < 16656001 then (if q < 16630372 then (if q < 16602489 then (q == 16592379) else (q == 16602489)) else (if q < 16642389 then (q == 16630372) else (q == 16642389))) else (if q < 16702180 then (if q < 16695975 then (q == 16656001) else (q == 16695975)) else (if q < 16732249 then (q == 16702180) else (if q < 16750760 then (q == 16732249) else (q == 16750760))))) else (if q < 16824472 then (if q < 16759243 then (if q < 16753370 then (q == 16751706) else (q == 16753370)) else (if q < 16781373 then (q == 16759243) else (if q < 16800973 then (q == 16781373) else (q == 16800973)))) else (if q < 16849710 then (if q < 16846684 then (q == 16824472) else (q == 16846684)) else (if q < 16890075 then (q == 16849710) else (if q < 16914405 then (q == 16890075) else (q == 16914405))))))) else (if q < 17216902 then (if q < 17043839 then (if q < 17007001 then (if q < 16952216 then (if q < 16921474 then (q == 16915048) else (q == 16921474)) else (if q < 16973708 then (q == 16952216) else (q == 16973708))) else (if q < 17024096 then (if q < 17018312 then (q == 17007001) else (q == 17018312)) else (if q < 17026048 then (q == 17024096) else (if q < 17041229 then (q == 17026048) else (q == 17041229))))) else (if q < 17120539 then (if q < 17052761 then (if q < 17043847 then (q == 17043839) else (q == 17043847)) else (if q < 17063216 then (q == 17052761) else (if q < 17095860 then (q == 17063216) else (q == 17095860)))) else (if q < 17140202 then (if q < 17135130 then (q == 17120539) else (q == 17135130)) else (if q < 17161608 then (q == 17140202) else (if q < 17180677 then (q == 17161608) else (q == 17180677)))))) else (if q < 17339914 then (if q < 17285239 then (if q < 17281222 then (if q < 17244650 then (q == 17216902) else (q == 17244650)) else (if q < 17282289 then (q == 17281222) else (q == 17282289))) else (if q < 17300904 then (if q < 17297470 then (q == 17285239) else (q == 17297470)) else (if q < 17325604 then (q == 17300904) else (if q < 17331409 then (q == 17325604) else (q == 17331409))))) else (if q < 17449715 then (if q < 17343546 then (if q < 17341013 then (q == 17339914) else (q == 17341013)) else (if q < 17377907 then (q == 17343546) else (if q < 17391927 then (q == 17377907) else (q == 17391927)))) else (if q < 17482394 then (if q < 17479784 then (q == 17449715) else (q == 17479784)) else (if q < 17488804 then (q == 17482394) else (if q < 17494749 then (q == 17488804) else (q == 17494749)))))))) else (if q < 18035190 then (if q < 17756503 then (if q < 17664550 then (if q < 17630611 then (if q < 17604767 then (if q < 17578757 then (q == 17572007) else (q == 17578757)) else (if q < 17606392 then (q == 17604767) else (q == 17606392))) else (if q < 17654170 then (if q < 17639685 then (q == 17630611) else (q == 17639685)) else (if q < 17654204 then (q == 17654170) else (if q < 17661940 then (q == 17654204) else (q == 17661940))))) else (if q < 17701718 then (if q < 17692719 then (if q < 17680179 then (q == 17664550) else (q == 17680179)) else (if q < 17699108 then (q == 17692719) else (if q < 17699774 then (q == 17699108) else (q == 17699774)))) else (if q < 17707900 then (if q < 17707311 then (q == 17701718) else (q == 17707311)) else (if q < 17723210 then (q == 17707900) else (if q < 17736025 then (q == 17723210) else (q == 17736025)))))) else (if q < 17843395 then (if q < 17810751 then (if q < 17771631 then (if q < 17765847 then (q == 17756503) else (q == 17765847)) else (if q < 17809832 then (q == 17771631) else (q == 17809832))) else (if q < 17818954 then (if q < 17813361 then (q == 17810751) else (q == 17813361)) else (if q < 17821945 then (q == 17818954) else (if q < 17831422 then (q == 17821945) else (q == 17831422))))) else (if q < 17918181 then (if q < 17882665 then (if q < 17859072 then (q == 17843395) else (q == 17859072)) else (if q < 17887737 then (q == 17882665) else (if q < 17910644 then (q == 17887737) else (q == 17910644)))) else (if q < 17933588 then (if q < 17926793 then (q == 17918181) else (q == 17926793)) else (if q < 17964437 then (q == 17933588) else (if q < 18029824 then (q == 17964437) else (q == 18029824))))))) else (if q < 18400133 then (if q < 18242284 then (if q < 18143892 then (if q < 18050406 then (if q < 18046972 then (q == 18035190) else (q == 18046972)) else (if q < 18069166 then (q == 18050406) else (q == 18069166))) else (if q < 18173996 then (if q < 18146455 then (q == 18143892) else (q == 18146455)) else (if q < 18207160 then (q == 18173996) else (if q < 18229290 then (q == 18207160) else (q == 18229290))))) else (if q < 18352302 then (if q < 18297627 then (if q < 18275577 then (q == 18242284) else (q == 18275577)) else (if q < 18326292 then (q == 18297627) else (if q < 18337992 then (q == 18326292) else (q == 18337992)))) else (if q < 18377503 then (if q < 18362965 then (q == 18352302) else (q == 18362965)) else (if q < 18378146 then (q == 18377503) else (if q < 18387220 then (q == 18378146) else (q == 18387220)))))) else (if q < 18485527 then (if q < 18448665 then (if q < 18404315 then (if q < 18401705 then (q == 18400133) else (q == 18401705)) else (if q < 18440254 then (q == 18404315) else (if q < 18447309 then (q == 18440254) else (q == 18447309)))) else (if q < 18454846 then (if q < 18449253 then (q == 18448665) else (q == 18449253)) else (if q < 18464106 then (q == 18454846) else (if q < 18477422 then (q == 18464106) else (q == 18477422))))) else (if q < 18504527 then (if q < 18500678 then (if q < 18489146 then (q == 18485527) else (q == 18489146)) else (if q < 18501192 then (q == 18500678) else (if q < 18504038 then (q == 18501192) else (q == 18504038)))) else (if q < 18550865 then (if q < 18507137 then (q == 18504527) else (q == 18507137)) else (if q < 18557367 then (q == 18550865) else (if q < 18569480 then (q == 18557367) else (q == 18569480)))))))))) else (if q < 21008560 then (if q < 19893784 then (if q < 19233062 then (if q < 18927701 then (if q < 18748364 then (if q < 18674328 then (if q < 18657946 then (if q < 18609525 then (q == 18580924) else (q == 18609525)) else (if q < 18666592 then (q == 18657946) else (q == 18666592))) else (if q < 18711496 then (if q < 18692567 then (q == 18674328) else (q == 18692567)) else (if q < 18719699 then (q == 18711496) else (if q < 18745387 then (q == 18719699) else (q == 18745387))))) else (if q < 18794507 then (if q < 18782725 then (if q < 18779326 then (q == 18748364) else (q == 18779326)) else (if q < 18787831 then (q == 18782725) else (if q < 18791463 then (q == 18787831) else (q == 18791463)))) else (if q < 18816701 then (if q < 18816058 then (q == 18794507) else (q == 18816058)) else (if q < 18831723 then (q == 18816701) else (if q < 18834333 then (q == 18831723) else (q == 18834333)))))) else (if q < 19109857 then (if q < 18976825 then (if q < 18936721 then (if q < 18930569 then (q == 18927701) else (q == 18930569)) else (if q < 18939074 then (q == 18936721) else (q == 18939074))) else (if q < 19068376 then (if q < 18991087 then (q == 18976825) else (q == 18991087)) else (if q < 19087530 then (q == 19068376) else (if q < 19102121 then (q == 19087530) else (q == 19102121))))) else (if q < 19147668 then (if q < 19127648 then (if q < 19125038 then (q == 19109857) else (q == 19125038)) else (if q < 19127799 then (q == 19127648) else (if q < 19147025 then (q == 19127799) else (q == 19147025)))) else (if q < 19183942 then (if q < 19155817 then (q == 19147668) else (q == 19155817)) else (if q < 19211641 then (q == 19183942) else (if q < 19219548 then (q == 19211641) else (q == 19219548))))))) else (if q < 19563593 then (if q < 19366098 then (if q < 19287965 then (if q < 19254672 then (if q < 19248213 then (q == 19233062) else (q == 19248213)) else (if q < 19279339 then (q == 19254672) else (q == 19279339))) else (if q < 19328459 then (if q < 19298400 then (q == 19287965) else (q == 19298400)) else (if q < 19349773 then (q == 19328459) else (if q < 19357060 then (q == 19349773) else (q == 19357060))))) else (if q < 19467234 then (if q < 19381279 then (if q < 19373742 then (q == 19366098) else (q == 19373742)) else (if q < 19389891 then (q == 19381279) else (if q < 19407448 then (q == 19389891) else (q == 19407448)))) else (if q < 19538998 then (if q < 19492922 then (q == 19467234) else (q == 19492922)) else (if q < 19560643 then (q == 19538998) else (if q < 19563253 then (q == 19560643) else (q == 19563253)))))) else (if q < 19723494 then (if q < 19594372 then (if q < 19571758 then (if q < 19566203 then (q == 19563593) else (q == 19566203)) else (if q < 19581868 then (q == 19571758) else (q == 19581868))) else (if q < 19684256 then (if q < 19621913 then (q == 19594372) else (q == 19621913)) else (if q < 19688576 then (q == 19684256) else (if q < 19690201 then (q == 19688576) else (q == 19690201))))) else (if q < 19819834 then (if q < 19738622 then (if q < 19737979 then (q == 19723494) else (q == 19737979)) else (if q < 19800219 then (q == 19738622) else (if q < 19812297 then (q == 19800219) else (q == 19812297)))) else (if q < 19828446 then (if q < 19826063 then (q == 19819834) else (q == 19826063)) else (if q < 19849622 then (q == 19828446) else (if q < 19849656 then (q == 19849622) else (q == 19849656)))))))) else (if q < 20468183 then (if q < 20140987 then (if q < 20017397 then (if q < 19903352 then (if q < 19897170 then (if q < 19894560 then (q == 19893784) else (q == 19894560)) else (if q < 19902763 then (q == 19897170) else (q == 19902763))) else (if q < 19949109 then (if q < 19931477 then (q == 19903352) else (q == 19931477)) else (if q < 19952444 then (q == 19949109) else (if q < 20013963 then (q == 19952444) else (q == 20013963))))) else (if q < 20111899 then (if q < 20097308 then (if q < 20026874 then (q == 20017397) else (q == 20026874)) else (if q < 20099918 then (q == 20097308) else (if q < 20105863 then (q == 20099918) else (q == 20105863)))) else (if q < 20114509 then (if q < 20113633 then (q == 20111899) else (q == 20113633)) else (if q < 20122245 then (q == 20114509) else (if q < 20137426 then (q == 20122245) else (q == 20137426)))))) else (if q < 20310788 then (if q < 20214774 then (if q < 20159413 then (if q < 20154983 then (q == 20140987) else (q == 20154983)) else (if q < 20196281 then (q == 20159413) else (q == 20196281))) else (if q < 20257805 then (if q < 20242424 then (q == 20214774) else (q == 20242424)) else (if q < 20264618 then (q == 20257805) else (if q < 20279640 then (q == 20264618) else (q == 20279640))))) else (if q < 20378486 then (if q < 20341907 then (if q < 20319293 then (q == 20310788) else (q == 20319293)) else (if q < 20353549 then (q == 20341907) else (if q < 20369448 then (q == 20353549) else (q == 20369448)))) else (if q < 20393667 then (if q < 20386991 then (q == 20378486) else (q == 20386991)) else (if q < 20436111 then (q == 20393667) else (if q < 20452518 then (q == 20436111) else (q == 20452518))))))) else (if q < 20702589 then (if q < 20575981 then (if q < 20516293 then (if q < 20485514 then (if q < 20471029 then (q == 20468183) else (q == 20471029)) else (if q < 20488124 then (q == 20485514) else (q == 20488124))) else (if q < 20547915 then (if q < 20532617 then (q == 20516293) else (q == 20532617)) else (if q < 20572955 then (q == 20547915) else (if q < 20575716 then (q == 20572955) else (q == 20575716))))) else (if q < 20678487 then (if q < 20590897 then (if q < 20585001 then (q == 20575981) else (q == 20585001)) else (if q < 20641319 then (q == 20590897) else (if q < 20659558 then (q == 20641319) else (q == 20659558)))) else (if q < 20686690 then (if q < 20680979 then (q == 20678487) else (q == 20680979)) else (if q < 20696644 then (q == 20686690) else (if q < 20699979 then (q == 20696644) else (q == 20699979)))))) else (if q < 20829196 then (if q < 20746317 then (if q < 20734218 then (if q < 20733272 then (q == 20702589) else (q == 20733272)) else (if q < 20735882 then (q == 20734218) else (if q < 20741755 then (q == 20735882) else (q == 20741755)))) else (if q < 20761498 then (if q < 20750367 then (q == 20746317) else (q == 20750367)) else (if q < 20763979 then (q == 20761498) else (if q < 20776376 then (q == 20763979) else (q == 20776376))))) else (if q < 20906948 then (if q < 20853398 then (if q < 20832222 then (q == 20829196) else (q == 20832222)) else (if q < 20862044 then (q == 20853398) else (if q < 20897560 then (q == 20862044) else (q == 20897560)))) else (if q < 20915151 then (if q < 20908951 then (q == 20906948) else (q == 20908951)) else (if q < 20943816 then (q == 20915151) else (if q < 20956220 then (q == 20943816) else (q == 20956220))))))))) else (if q < 22336439 then (if q < 21656486 then (if q < 21356882 then (if q < 21134526 then (if q < 21027175 then (if q < 21023741 then (if q < 21011510 then (q == 21008560) else (q == 21011510)) else (if q < 21026351 then (q == 21023741) else (q == 21026351))) else (if q < 21029785 then (if q < 21029452 then (q == 21027175) else (q == 21029452)) else (if q < 21103051 then (q == 21029785) else (if q < 21126021 then (q == 21103051) else (q == 21126021))))) else (if q < 21267751 then (if q < 21200053 then (if q < 21186539 then (q == 21134526) else (q == 21186539)) else (if q < 21227162 then (q == 21200053) else (if q < 21263828 then (q == 21227162) else (q == 21263828)))) else (if q < 21295450 then (if q < 21283416 then (q == 21267751) else (q == 21283416)) else (if q < 21322426 then (q == 21295450) else (if q < 21323251 then (q == 21322426) else (q == 21323251)))))) else (if q < 21545225 then (if q < 21434225 then (if q < 21374439 then (if q < 21360419 then (q == 21356882) else (q == 21360419)) else (if q < 21433582 then (q == 21374439) else (q == 21433582))) else (if q < 21464906 then (if q < 21462296 then (q == 21434225) else (q == 21462296)) else (if q < 21483417 then (q == 21464906) else (if q < 21497902 then (q == 21483417) else (q == 21497902))))) else (if q < 21588904 then (if q < 21560303 then (if q < 21557693 then (q == 21545225) else (q == 21557693)) else (if q < 21576731 then (q == 21560303) else (if q < 21585343 then (q == 21576731) else (q == 21585343)))) else (if q < 21644452 then (if q < 21602900 then (q == 21588904) else (q == 21602900)) else (if q < 21647062 then (q == 21644452) else (if q < 21655567 then (q == 21647062) else (q == 21655567))))))) else (if q < 21995715 then (if q < 21801466 then (if q < 21756095 then (if q < 21705722 then (if q < 21662691 then (q == 21656486) else (q == 21662691)) else (if q < 21754143 then (q == 21705722) else (q == 21754143))) else (if q < 21767210 then (if q < 21758705 then (q == 21756095) else (q == 21758705)) else (if q < 21773886 then (q == 21767210) else (if q < 21795437 then (q == 21773886) else (q == 21795437))))) else (if q < 21916100 then (if q < 21850586 then (if q < 21841584 then (q == 21801466) else (q == 21841584)) else (if q < 21873825 then (q == 21850586) else (if q < 21884028 then (q == 21873825) else (q == 21884028)))) else (if q < 21933431 then (if q < 21921339 then (q == 21916100) else (q == 21921339)) else (if q < 21951373 then (q == 21933431) else (if q < 21980534 then (q == 21951373) else (q == 21980534)))))) else (if q < 22181117 then (if q < 22038814 then (if q < 22023898 then (if q < 22015286 then (q == 21995715) else (q == 22015286)) else (if q < 22032918 then (q == 22023898) else (q == 22032918))) else (if q < 22104417 then (if q < 22089236 then (q == 22038814) else (q == 22089236)) else (if q < 22121974 then (q == 22104417) else (if q < 22126404 then (q == 22121974) else (q == 22126404))))) else (if q < 22212441 then (if q < 22189672 then (if q < 22183727 then (q == 22181117) else (q == 22183727)) else (if q < 22209415 then (q == 22189672) else (if q < 22211896 then (q == 22209415) else (q == 22211896)))) else (if q < 22280139 then (if q < 22224796 then (q == 22212441) else (q == 22224796)) else (if q < 22307838 then (q == 22280139) else (if q < 22334814 then (q == 22307838) else (q == 22334814)))))))) else (if q < 22910213 then (if q < 22551992 then (if q < 22429821 then (if q < 22386827 then (if q < 22360658 then (if q < 22345477 then (q == 22336439) else (q == 22345477)) else (if q < 22384217 then (q == 22360658) else (q == 22384217))) else (if q < 22403102 then (if q < 22394597 then (q == 22386827) else (q == 22394597)) else (if q < 22410226 then (q == 22403102) else (if q < 22422766 then (q == 22410226) else (q == 22422766))))) else (if q < 22471658 then (if q < 22437358 then (if q < 22434270 then (q == 22429821) else (q == 22434270)) else (if q < 22445970 then (q == 22437358) else (if q < 22453257 then (q == 22445970) else (q == 22453257)))) else (if q < 22495198 then (if q < 22477369 then (q == 22471658) else (q == 22477369)) else (if q < 22542972 then (q == 22495198) else (if q < 22549001 then (q == 22542972) else (q == 22549001)))))) else (if q < 22717358 then (if q < 22663635 then (if q < 22647970 then (if q < 22589119 then (q == 22551992) else (q == 22589119)) else (if q < 22656840 then (q == 22647970) else (q == 22656840))) else (if q < 22667955 then (if q < 22665345 then (q == 22663635) else (q == 22665345)) else (if q < 22668874 then (q == 22667955) else (if q < 22675079 then (q == 22668874) else (q == 22675079))))) else (if q < 22780453 then (if q < 22743367 then (if q < 22728069 then (q == 22717358) else (q == 22728069)) else (if q < 22765237 then (q == 22743367) else (if q < 22770343 then (q == 22765237) else (q == 22770343)))) else (if q < 22799213 then (if q < 22786349 then (q == 22780453) else (q == 22786349)) else (if q < 22873939 then (q == 22799213) else (if q < 22882142 then (q == 22873939) else (q == 22882142))))))) else (if q < 23237184 then (if q < 23104403 then (if q < 23005610 then (if q < 22945819 then (if q < 22937207 then (q == 22910213) else (q == 22937207)) else (if q < 22959431 then (q == 22945819) else (q == 22959431))) else (if q < 23070042 then (if q < 23027674 then (q == 23005610) else (q == 23027674)) else (if q < 23092369 then (q == 23070042) else (if q < 23093012 then (q == 23092369) else (q == 23093012))))) else (if q < 23194153 then (if q < 23110160 then (if q < 23107550 then (q == 23104403) else (q == 23107550)) else (if q < 23134362 then (q == 23110160) else (if q < 23193505 then (q == 23134362) else (q == 23193505)))) else (if q < 23219193 then (if q < 23202060 then (q == 23194153) else (q == 23202060)) else (if q < 23221803 then (q == 23219193) else (if q < 23224904 then (q == 23221803) else (q == 23224904)))))) else (if q < 23449746 then (if q < 23356191 then (if q < 23298503 then (if q < 23255646 then (q == 23237184) else (q == 23255646)) else (if q < 23310971 then (q == 23298503) else (if q < 23321742 then (q == 23310971) else (q == 23321742)))) else (if q < 23415490 then (if q < 23399290 then (q == 23356191) else (q == 23399290)) else (if q < 23422614 then (q == 23415490) else (if q < 23443632 then (q == 23422614) else (q == 23443632))))) else (if q < 23552334 then (if q < 23517878 then (if q < 23464893 then (q == 23449746) else (q == 23464893)) else (if q < 23546105 then (q == 23517878) else (if q < 23548715 then (q == 23546105) else (q == 23548715)))) else (if q < 23569891 then (if q < 23564380 then (q == 23552334) else (q == 23564380)) else (if q < 23629034 then (q == 23569891) else (if q < 23646976 then (q == 23629034) else (q == 23646976))))))))))) else (if q < 31720167 then (if q < 26984527 then (if q < 25051794 then (if q < 24412961 then (if q < 23949595 then (if q < 23832134 then (if q < 23753145 then (if q < 23672713 then (if q < 23660358 then (q == 23657748) else (q == 23660358)) else (if q < 23721134 then (q == 23672713) else (q == 23721134))) else (if q < 23782731 then (if q < 23755755 then (q == 23753145) else (q == 23755755)) else (if q < 23808575 then (q == 23782731) else (if q < 23817577 then (q == 23808575) else (q == 23817577))))) else (if q < 23882187 then (if q < 23842514 then (if q < 23839904 then (q == 23832134) else (q == 23839904)) else (if q < 23851019 then (q == 23842514) else (if q < 23857695 then (q == 23851019) else (q == 23857695)))) else (if q < 23885864 then (if q < 23885275 then (q == 23882187) else (q == 23885275)) else (if q < 23888330 then (q == 23885864) else (if q < 23943115 then (q == 23888330) else (q == 23943115)))))) else (if q < 24104757 then (if q < 24005148 then (if q < 23990889 then (if q < 23957634 then (q == 23949595) else (q == 23957634)) else (if q < 23999909 then (q == 23990889) else (q == 23999909))) else (if q < 24069277 then (if q < 24009386 then (q == 24005148) else (q == 24009386)) else (if q < 24079820 then (q == 24069277) else (if q < 24082430 then (q == 24079820) else (q == 24082430))))) else (if q < 24191167 then (if q < 24116791 then (if q < 24113262 then (q == 24104757) else (q == 24113262)) else (if q < 24119938 then (q == 24116791) else (if q < 24146825 then (q == 24119938) else (q == 24146825)))) else (if q < 24296250 then (if q < 24247130 then (q == 24191167) else (q == 24247130)) else (if q < 24301805 then (q == 24296250) else (if q < 24324419 then (q == 24301805) else (q == 24324419))))))) else (if q < 24685101 then (if q < 24579007 then (if q < 24470636 then (if q < 24420248 then (if q < 24418623 then (q == 24412961) else (q == 24418623)) else (if q < 24468026 then (q == 24420248) else (q == 24468026))) else (if q < 24555467 then (if q < 24530266 then (q == 24470636) else (q == 24530266)) else (if q < 24556110 then (q == 24555467) else (if q < 24558493 then (q == 24556110) else (q == 24558493))))) else (if q < 24632810 then (if q < 24582279 then (if q < 24579669 then (q == 24579007) else (q == 24579669)) else (if q < 24623831 then (q == 24582279) else (if q < 24629722 then (q == 24623831) else (q == 24629722)))) else (if q < 24641422 then (if q < 24635865 then (q == 24632810) else (q == 24635865)) else (if q < 24642070 then (q == 24641422) else (if q < 24682491 then (q == 24642070) else (q == 24682491)))))) else (if q < 24854295 then (if q < 24752683 then (if q < 24703563 then (if q < 24690650 then (q == 24685101) else (q == 24690650)) else (if q < 24747444 then (q == 24703563) else (q == 24747444))) else (if q < 24804108 then (if q < 24758888 then (q == 24752683) else (q == 24758888)) else (if q < 24829965 then (q == 24804108) else (if q < 24852292 then (q == 24829965) else (q == 24852292))))) else (if q < 24970022 then (if q < 24863407 then (if q < 24860797 then (q == 24854295) else (q == 24860797)) else (if q < 24897663 then (q == 24863407) else (if q < 24912810 then (q == 24897663) else (q == 24912810)))) else (if q < 24994665 then (if q < 24994022 then (q == 24970022) else (q == 24994022)) else (if q < 25009687 then (q == 24994665) else (if q < 25012297 then (q == 25009687) else (q == 25012297)))))))) else (if q < 26071748 then (if q < 25527737 then (if q < 25303002 then (if q < 25169051 then (if q < 25117038 then (if q < 25094893 then (q == 25051794) else (q == 25094893)) else (if q < 25160496 then (q == 25117038) else (q == 25160496))) else (if q < 25246340 then (if q < 25218171 then (q == 25169051) else (q == 25218171)) else (if q < 25265494 then (q == 25246340) else (if q < 25277962 then (q == 25265494) else (q == 25277962))))) else (if q < 25416737 then (if q < 25305763 then (if q < 25305612 then (q == 25303002) else (q == 25305612)) else (if q < 25389605 then (q == 25305763) else (if q < 25405551 then (q == 25389605) else (q == 25405551)))) else (if q < 25451098 then (if q < 25432636 then (q == 25416737) else (q == 25432636)) else (if q < 25480414 then (q == 25451098) else (if q < 25506423 then (q == 25480414) else (q == 25506423)))))) else (if q < 25749722 then (if q < 25601830 then (if q < 25567855 then (if q < 25551643 then (q == 25527737) else (q == 25551643)) else (if q < 25591395 then (q == 25567855) else (q == 25591395))) else (if q < 25645198 then (if q < 25638998 then (q == 25601830) else (q == 25638998)) else (if q < 25741557 then (q == 25645198) else (if q < 25744167 then (q == 25741557) else (q == 25744167))))) else (if q < 25915943 then (if q < 25842428 then (if q < 25759832 then (q == 25749722) else (q == 25759832)) else (if q < 25866540 then (q == 25842428) else (if q < 25866683 then (q == 25866540) else (q == 25866683)))) else (if q < 25972139 then (if q < 25916586 then (q == 25915943) else (q == 25916586)) else (if q < 26006410 then (q == 25972139) else (if q < 26026924 then (q == 26006410) else (q == 26026924))))))) else (if q < 26614075 then (if q < 26290350 then (if q < 26163629 then (if q < 26086929 then (if q < 26083782 then (q == 26071748) else (q == 26083782)) else (if q < 26153086 then (q == 26086929) else (q == 26153086))) else (if q < 26200600 then (if q < 26166239 then (q == 26163629) else (q == 26166239)) else (if q < 26275272 then (q == 26200600) else (if q < 26277882 then (q == 26275272) else (q == 26277882))))) else (if q < 26444417 then (if q < 26317393 then (if q < 26315390 then (q == 26290350) else (q == 26315390)) else (if q < 26385614 then (q == 26317393) else (if q < 26417939 then (q == 26385614) else (q == 26417939)))) else (if q < 26499711 then (if q < 26497257 then (q == 26444417) else (q == 26497257)) else (if q < 26525484 then (q == 26499711) else (if q < 26608413 then (q == 26525484) else (q == 26608413)))))) else (if q < 26768861 then (if q < 26710581 then (if q < 26651386 then (if q < 26614218 then (q == 26614075) else (q == 26614218)) else (if q < 26663478 then (q == 26651386) else (if q < 26666088 then (q == 26663478) else (q == 26666088)))) else (if q < 26725879 then (if q < 26719674 then (q == 26710581) else (q == 26719674)) else (if q < 26753945 then (q == 26725879) else (if q < 26755948 then (q == 26753945) else (q == 26755948))))) else (if q < 26913774 then (if q < 26774459 then (if q < 26771613 then (q == 26768861) else (q == 26771613)) else (if q < 26819283 then (q == 26774459) else (if q < 26864654 then (q == 26819283) else (q == 26864654)))) else (if q < 26937013 then (if q < 26928331 then (q == 26913774) else (q == 26928331)) else (if q < 26941943 then (q == 26937013) else (if q < 26981917 then (q == 26941943) else (q == 26981917))))))))) else (if q < 29296772 then (if q < 28173679 then (if q < 27675866 then (if q < 27247246 then (if q < 27086915 then (if q < 27049747 then (if q < 27039312 then (q == 26984527) else (q == 27039312)) else (if q < 27064928 then (q == 27049747) else (q == 27064928))) else (if q < 27176017 then (if q < 27165474 then (q == 27086915) else (q == 27165474)) else (if q < 27200990 then (q == 27176017) else (if q < 27207416 then (q == 27200990) else (q == 27207416))))) else (if q < 27503483 then (if q < 27398002 then (if q < 27329781 then (q == 27247246) else (q == 27329781)) else (if q < 27447405 then (q == 27398002) else (if q < 27473414 then (q == 27447405) else (q == 27473414)))) else (if q < 27558386 then (if q < 27534846 then (q == 27503483) else (q == 27534846)) else (if q < 27611546 then (q == 27558386) else (if q < 27612189 then (q == 27611546) else (q == 27612189)))))) else (if q < 27834450 then (if q < 27738267 then (if q < 27732062 then (if q < 27677869 then (q == 27675866) else (q == 27677869)) else (if q < 27735657 then (q == 27732062) else (q == 27735657))) else (if q < 27786847 then (if q < 27768336 then (q == 27738267) else (q == 27768336)) else (if q < 27833531 then (q == 27786847) else (if q < 27833674 then (q == 27833531) else (q == 27833674))))) else (if q < 28062135 then (if q < 27950492 then (if q < 27892334 then (q == 27834450) else (q == 27892334)) else (if q < 27973401 then (q == 27950492) else (if q < 28051789 then (q == 27973401) else (q == 28051789)))) else (if q < 28099303 then (if q < 28077316 then (q == 28062135) else (q == 28077316)) else (if q < 28129337 then (q == 28099303) else (if q < 28167591 then (q == 28129337) else (q == 28167591))))))) else (if q < 28664088 then (if q < 28512845 then (if q < 28361691 then (if q < 28282381 then (if q < 28219530 then (q == 28173679) else (q == 28219530)) else (if q < 28359081 then (q == 28282381) else (q == 28359081))) else (if q < 28425404 then (if q < 28384930 then (q == 28361691) else (q == 28384930)) else (if q < 28429834 then (q == 28425404) else (if q < 28485802 then (q == 28429834) else (q == 28485802))))) else (if q < 28612234 then (if q < 28528226 then (if q < 28515871 then (q == 28512845) else (q == 28515871)) else (if q < 28581066 then (q == 28528226) else (if q < 28581209 then (q == 28581066) else (q == 28581209)))) else (if q < 28623934 then (if q < 28618377 then (q == 28612234) else (q == 28618377)) else (if q < 28639869 then (q == 28623934) else (if q < 28648907 then (q == 28639869) else (q == 28648907)))))) else (if q < 28855422 then (if q < 28720936 then (if q < 28690257 then (if q < 28673162 then (q == 28664088) else (q == 28673162)) else (if q < 28698027 then (q == 28690257) else (q == 28698027))) else (if q < 28843309 then (if q < 28735195 then (q == 28720936) else (q == 28735195)) else (if q < 28845919 then (q == 28843309) else (if q < 28846838 then (q == 28845919) else (q == 28846838))))) else (if q < 29102643 then (if q < 28951400 then (if q < 28895322 then (q == 28855422) else (q == 28895322)) else (if q < 28967065 then (q == 28951400) else (if q < 29006303 then (q == 28967065) else (q == 29006303)))) else (if q < 29143008 then (if q < 29132465 then (q == 29102643) else (q == 29132465)) else (if q < 29177369 then (q == 29143008) else (if q < 29179979 then (q == 29177369) else (q == 29179979)))))))) else (if q < 30596730 then (if q < 29873321 then (if q < 29534155 then (if q < 29413590 then (if q < 29373472 then (if q < 29371469 then (q == 29296772) else (q == 29371469)) else (if q < 29396442 then (q == 29373472) else (q == 29396442))) else (if q < 29437792 then (if q < 29433610 then (q == 29413590) else (q == 29433610)) else (if q < 29497583 then (q == 29437792) else (if q < 29525233 then (q == 29497583) else (q == 29525233))))) else (if q < 29735327 then (if q < 29584342 then (if q < 29540614 then (q == 29534155) else (q == 29540614)) else (if q < 29593454 then (q == 29584342) else (if q < 29642857 then (q == 29593454) else (q == 29642857)))) else (if q < 29824940 then (if q < 29753838 then (q == 29735327) else (q == 29753838)) else (if q < 29852145 then (q == 29824940) else (if q < 29867810 then (q == 29852145) else (q == 29867810)))))) else (if q < 30121007 then (if q < 30024564 then (if q < 29963788 then (if q < 29917483 then (q == 29873321) else (q == 29917483)) else (if q < 29976143 then (q == 29963788) else (q == 29976143))) else (if q < 30044307 then (if q < 30029126 then (q == 30024564) else (q == 30029126)) else (if q < 30066294 then (q == 30044307) else (if q < 30112005 then (q == 30066294) else (q == 30112005))))) else (if q < 30303339 then (if q < 30145944 then (if q < 30135598 then (q == 30121007) else (q == 30135598)) else (if q < 30161125 then (q == 30145944) else (if q < 30183112 then (q == 30161125) else (q == 30183112)))) else (if q < 30482862 then (if q < 30385860 then (q == 30303339) else (q == 30385860)) else (if q < 30550560 then (q == 30482862) else (if q < 30590925 then (q == 30550560) else (q == 30590925))))))) else (if q < 31050874 then (if q < 30813829 then (if q < 30665018 then (if q < 30605235 then (if q < 30599680 then (q == 30596730) else (q == 30599680)) else (if q < 30657248 then (q == 30605235) else (q == 30657248))) else (if q < 30723678 then (if q < 30702186 then (q == 30665018) else (q == 30702186)) else (if q < 30756971 then (q == 30723678) else (if q < 30774066 then (q == 30756971) else (q == 30774066))))) else (if q < 30930647 then (if q < 30885709 then (if q < 30859540 then (q == 30813829) else (q == 30859540)) else (if q < 30927261 then (q == 30885709) else (if q < 30929871 then (q == 30927261) else (q == 30929871)))) else (if q < 30988531 then (if q < 30945500 then (q == 30930647) else (q == 30945500)) else (if q < 31032259 then (q == 30988531) else (if q < 31047440 then (q == 31032259) else (q == 31047440)))))) else (if q < 31485995 then (if q < 31315727 then (if q < 31147986 then (if q < 31133395 then (q == 31050874) else (q == 31133395)) else (if q < 31229758 then (q == 31147986) else (if q < 31298095 then (q == 31229758) else (q == 31298095)))) else (if q < 31380581 then (if q < 31338460 then (q == 31315727) else (q == 31338460)) else (if q < 31404783 then (q == 31380581) else (if q < 31472481 then (q == 31404783) else (q == 31472481))))) else (if q < 31581392 then (if q < 31507605 then (if q < 31492224 then (q == 31485995) else (q == 31492224)) else (if q < 31521601 then (q == 31507605) else (if q < 31568924 then (q == 31521601) else (q == 31568924)))) else (if q < 31677406 then (if q < 31609042 then (q == 31581392) else (q == 31609042)) else (if q < 31693035 then (q == 31677406) else (if q < 31714574 then (q == 31693035) else (q == 31714574)))))))))) else (if q < 37107835 then (if q < 34041697 then (if q < 32933912 then (if q < 32392969 then (if q < 32053152 then (if q < 31819136 then (if q < 31769359 then (if q < 31736066 then (q == 31720167) else (q == 31736066)) else (if q < 31779794 then (q == 31769359) else (q == 31779794))) else (if q < 31930779 then (if q < 31834801 then (q == 31819136) else (q == 31834801)) else (if q < 32044647 then (q == 31930779) else (if q < 32047597 then (q == 32044647) else (q == 32047597))))) else (if q < 32150103 then (if q < 32063262 then (if q < 32059828 then (q == 32053152) else (q == 32059828)) else (if q < 32112935 then (q == 32063262) else (if q < 32128116 then (q == 32112935) else (q == 32128116)))) else (if q < 32352851 then (if q < 32220016 then (q == 32150103) else (q == 32220016)) else (if q < 32375178 then (q == 32352851) else (if q < 32390359 then (q == 32375178) else (q == 32390359)))))) else (if q < 32622381 then (if q < 32498383 then (if q < 32469669 then (if q < 32407916 then (q == 32392969) else (q == 32407916)) else (if q < 32495357 then (q == 32469669) else (q == 32495357))) else (if q < 32566671 then (if q < 32563721 then (q == 32498383) else (q == 32563721)) else (if q < 32581312 then (q == 32566671) else (if q < 32593780 then (q == 32581312) else (q == 32593780))))) else (if q < 32800687 then (if q < 32689044 then (if q < 32680539 then (q == 32622381) else (q == 32680539)) else (if q < 32741057 then (q == 32689044) else (if q < 32792182 then (q == 32741057) else (q == 32792182)))) else (if q < 32831524 then (if q < 32828914 then (q == 32800687) else (q == 32828914)) else (if q < 32852700 then (q == 32831524) else (if q < 32897638 then (q == 32852700) else (q == 32897638))))))) else (if q < 33507745 then (if q < 33140504 then (if q < 33029309 then (if q < 32955522 then (if q < 32949577 then (q == 32933912) else (q == 32949577)) else (if q < 32969518 then (q == 32955522) else (q == 32969518))) else (if q < 33114977 then (if q < 33100386 then (q == 33029309) else (q == 33100386)) else (if q < 33122713 then (q == 33114977) else (if q < 33125323 then (q == 33122713) else (q == 33125323))))) else (if q < 33242892 then (if q < 33162491 then (if q < 33159881 then (q == 33140504) else (q == 33159881)) else (if q < 33168084 then (q == 33162491) else (if q < 33217204 then (q == 33168084) else (q == 33217204)))) else (if q < 33378954 then (if q < 33282718 then (q == 33242892) else (q == 33282718)) else (if q < 33420304 then (q == 33378954) else (if q < 33488592 then (q == 33420304) else (q == 33488592)))))) else (if q < 33776844 then (if q < 33701432 then (if q < 33579059 then (if q < 33576033 then (q == 33507745) else (q == 33576033)) else (if q < 33681447 then (q == 33579059) else (q == 33681447))) else (if q < 33736350 then (if q < 33703057 then (q == 33701432) else (q == 33703057)) else (if q < 33750835 then (q == 33736350) else (if q < 33753445 then (q == 33750835) else (q == 33753445))))) else (if q < 33946300 then (if q < 33855833 then (if q < 33838276 then (q == 33776844) else (q == 33838276)) else (if q < 33910026 then (q == 33855833) else (if q < 33915619 then (q == 33910026) else (q == 33915619)))) else (if q < 34014588 then (if q < 34011638 then (q == 33946300) else (q == 34011638)) else (if q < 34026819 then (q == 34014588) else (if q < 34030253 then (q == 34026819) else (q == 34030253)))))))) else (if q < 35449048 then (if q < 34706190 then (if q < 34500980 then (if q < 34143637 then (if q < 34128456 then (if q < 34103519 then (q == 34041697) else (q == 34103519)) else (if q < 34136961 then (q == 34128456) else (q == 34136961))) else (if q < 34276831 then (if q < 34255280 then (q == 34143637) else (q == 34255280)) else (if q < 34436660 then (q == 34276831) else (if q < 34465374 then (q == 34436660) else (q == 34465374))))) else (if q < 34588421 then (if q < 34560771 then (if q < 34548303 then (q == 34500980) else (q == 34548303)) else (if q < 34582192 then (q == 34560771) else (if q < 34585811 then (q == 34582192) else (q == 34585811)))) else (if q < 34647530 then (if q < 34603368 then (q == 34588421) else (q == 34603368)) else (if q < 34665121 then (q == 34647530) else (if q < 34693835 then (q == 34665121) else (q == 34693835)))))) else (if q < 35024366 then (if q < 34868221 then (if q < 34789232 then (if q < 34759173 then (q == 34706190) else (q == 34759173)) else (if q < 34842052 then (q == 34789232) else (q == 34842052))) else (if q < 34884496 then (if q < 34875991 then (q == 34868221) else (q == 34875991)) else (if q < 34921807 then (q == 34884496) else (if q < 34936509 then (q == 34921807) else (q == 34936509))))) else (if q < 35184195 then (if q < 35033386 then (if q < 35026976 then (q == 35024366) else (q == 35026976)) else (if q < 35115907 then (q == 35033386) else (if q < 35149349 then (q == 35115907) else (q == 35149349)))) else (if q < 35280607 then (if q < 35198752 then (q == 35184195) else (q == 35198752)) else (if q < 35387295 then (q == 35280607) else (if q < 35446438 then (q == 35387295) else (q == 35446438))))))) else (if q < 36196583 then (if q < 35718578 then (if q < 35591554 then (if q < 35504113 then (if q < 35474736 then (q == 35449048) else (q == 35474736)) else (if q < 35551436 then (q == 35504113) else (q == 35551436))) else (if q < 35659918 then (if q < 35615756 then (q == 35591554) else (q == 35615756)) else (if q < 35668423 then (q == 35659918) else (if q < 35675547 then (q == 35668423) else (q == 35675547))))) else (if q < 36008688 then (if q < 35913291 then (if q < 35896884 then (q == 35718578) else (q == 35896884)) else (if q < 35946287 then (q == 35913291) else (if q < 35948897 then (q == 35946287) else (q == 35948897)))) else (if q < 36045774 then (if q < 36030109 then (q == 36008688) else (q == 36030109)) else (if q < 36095447 then (q == 36045774) else (if q < 36110628 then (q == 36095447) else (q == 36110628)))))) else (if q < 36756223 then (if q < 36369724 then (if q < 36222271 then (if q < 36202528 then (q == 36196583) else (q == 36202528)) else (if q < 36298971 then (q == 36222271) else (if q < 36339089 then (q == 36298971) else (q == 36339089)))) else (if q < 36563824 then (if q < 36549183 then (q == 36369724) else (q == 36549183)) else (if q < 36632112 then (q == 36563824) else (if q < 36660826 then (q == 36632112) else (q == 36660826))))) else (if q < 36894355 then (if q < 36783199 then (if q < 36777644 then (q == 36756223) else (q == 36777644)) else (if q < 36835212 then (q == 36783199) else (if q < 36842982 then (q == 36835212) else (q == 36842982)))) else (if q < 37005616 then (if q < 36952030 then (q == 36894355) else (q == 36952030)) else (if q < 37082898 then (q == 37005616) else (if q < 37105225 then (q == 37082898) else (q == 37105225))))))))) else (if q < 43146412 then (if q < 39318468 then (if q < 38012765 then (if q < 37582747 then (if q < 37199716 then (if q < 37117259 then (if q < 37116340 then (q == 37107835) else (q == 37116340)) else (if q < 37123016 then (q == 37117259) else (q == 37123016))) else (if q < 37471104 then (if q < 37311359 then (q == 37199716) else (q == 37311359)) else (if q < 37558545 then (q == 37471104) else (if q < 37561571 then (q == 37558545) else (q == 37561571))))) else (if q < 37759356 then (if q < 37644500 then (if q < 37641890 then (q == 37582747) else (q == 37641890)) else (if q < 37685569 then (q == 37644500) else (if q < 37699565 then (q == 37685569) else (q == 37699565)))) else (if q < 37863875 then (if q < 37855370 then (q == 37759356) else (q == 37855370)) else (if q < 37898131 then (q == 37863875) else (if q < 37997100 then (q == 37898131) else (q == 37997100)))))) else (if q < 38744635 then (if q < 38483492 then (if q < 38306080 then (if q < 38018004 then (q == 38012765) else (q == 38018004)) else (if q < 38453533 then (q == 38306080) else (q == 38453533))) else (if q < 38568323 then (if q < 38530815 then (q == 38483492) else (q == 38530815)) else (if q < 38570933 then (q == 38568323) else (if q < 38647633 then (q == 38570933) else (q == 38647633))))) else (if q < 39006878 then (if q < 38867008 then (if q < 38771744 then (q == 38744635) else (q == 38771744)) else (if q < 38867151 then (q == 38867008) else (if q < 38919021 then (q == 38867151) else (q == 38919021)))) else (if q < 39166707 then (if q < 39009488 then (q == 39006878) else (q == 39009488)) else (if q < 39201068 then (q == 39166707) else (if q < 39278350 then (q == 39201068) else (q == 39278350))))))) else (if q < 40950960 then (if q < 39984995 then (if q < 39666556 then (if q < 39418407 then (if q < 39395168 then (q == 39318468) else (q == 39395168)) else (if q < 39465921 then (q == 39418407) else (q == 39465921))) else (if q < 39879396 then (if q < 39757023 then (q == 39666556) else (q == 39757023)) else (if q < 39928799 then (q == 39879396) else (if q < 39931409 then (q == 39928799) else (q == 39931409))))) else (if q < 40330249 then (if q < 40179095 then (if q < 40039780 then (q == 39984995) else (q == 40039780)) else (if q < 40213456 then (q == 40179095) else (if q < 40315068 then (q == 40213456) else (q == 40315068)))) else (if q < 40678944 then (if q < 40614624 then (q == 40330249) else (q == 40614624)) else (if q < 40738735 then (q == 40678944) else (if q < 40768804 then (q == 40738735) else (q == 40768804)))))) else (if q < 41963348 then (if q < 41624402 then (if q < 41099771 then (if q < 41062603 then (q == 40950960) else (q == 41062603)) else (if q < 41362159 then (q == 41099771) else (if q < 41432912 then (q == 41362159) else (q == 41432912)))) else (if q < 41690725 then (if q < 41627012 then (q == 41624402) else (q == 41627012)) else (if q < 41778166 then (q == 41690725) else (if q < 41846387 then (q == 41778166) else (q == 41846387))))) else (if q < 42414058 then (if q < 42216721 then (if q < 42180447 then (q == 41963348) else (q == 42180447)) else (if q < 42374547 then (q == 42216721) else (if q < 42398877 then (q == 42374547) else (q == 42398877)))) else (if q < 42852613 then (if q < 42525701 then (q == 42414058) else (q == 42525701)) else (if q < 42964256 then (q == 42852613) else (if q < 43138642 then (q == 42964256) else (q == 43138642)))))))) else (if q < 46918054 then (if q < 45045115 then (if q < 43930339 then (if q < 43426446 then (if q < 43386328 then (if q < 43183580 then (q == 43146412) else (q == 43183580)) else (if q < 43411265 then (q == 43386328) else (q == 43411265))) else (if q < 43861975 then (if q < 43774534 then (q == 43426446) else (q == 43774534)) else (if q < 43865001 then (q == 43861975) else (if q < 43886177 then (q == 43865001) else (q == 43886177))))) else (if q < 44316195 then (if q < 44158800 then (if q < 43988999 then (q == 43930339) else (q == 43988999)) else (if q < 44195968 then (q == 44158800) else (if q < 44300530 then (q == 44195968) else (q == 44300530)))) else (if q < 44786922 then (if q < 44609510 then (q == 44316195) else (q == 44609510)) else (if q < 44834245 then (q == 44786922) else (if q < 44874363 then (q == 44834245) else (q == 44874363)))))) else (if q < 45831992 then (if q < 45378256 then (if q < 45222451 then (if q < 45048065 then (q == 45045115) else (q == 45048065)) else (if q < 45312918 then (q == 45222451) else (q == 45312918))) else (if q < 45470137 then (if q < 45393437 then (q == 45378256) else (q == 45393437)) else (if q < 45581780 then (q == 45470137) else (if q < 45621898 then (q == 45581780) else (q == 45621898))))) else (if q < 46234839 then (if q < 46060453 then (if q < 45969986 then (q == 45831992) else (q == 45969986)) else (if q < 46125791 then (q == 46060453) else (if q < 46162959 then (q == 46125791) else (q == 46162959)))) else (if q < 46508213 then (if q < 46482525 then (q == 46234839) else (q == 46482525)) else (if q < 46753913 then (q == 46508213) else (if q < 46841354 then (q == 46753913) else (q == 46841354))))))) else (if q < 49564292 then (if q < 47930442 then (if q < 47128924 then (if q < 46982374 then (if q < 46946768 then (q == 46918054) else (q == 46946768)) else (if q < 47042165 then (q == 46982374) else (q == 47042165))) else (if q < 47588889 then (if q < 47279909 then (q == 47128924) else (q == 47279909)) else (if q < 47665589 then (q == 47588889) else (if q < 47868689 then (q == 47665589) else (q == 47868689))))) else (if q < 48449516 then (if q < 48141312 then (if q < 48027444 then (q == 47930442) else (q == 48027444)) else (if q < 48149817 then (q == 48141312) else (if q < 48201830 then (q == 48149817) else (q == 48201830)))) else (if q < 48677977 then (if q < 48592022 then (q == 48449516) else (q == 48592022)) else (if q < 48949365 then (q == 48677977) else (if q < 49030577 then (q == 48949365) else (q == 49030577)))))) else (if q < 52009956 then (if q < 50108303 then (if q < 49897433 then (if q < 49604410 then (q == 49564292) else (q == 49604410)) else (if q < 49952498 then (q == 49897433) else (if q < 50042965 then (q == 49952498) else (q == 50042965)))) else (if q < 50964886 then (if q < 50644968 then (q == 50108303) else (q == 50644968)) else (if q < 51571401 then (q == 50964886) else (if q < 51648101 then (q == 51571401) else (q == 51648101))))) else (if q < 56411733 then (if q < 52660489 then (if q < 52466389 then (q == 52009956) else (q == 52466389)) else (if q < 52931877 then (q == 52660489) else (if q < 54627480 then (q == 52931877) else (q == 54627480)))) else (if q < 58313386 then (if q < 57874831 then (q == 56411733) else (q == 57874831)) else (if q < 59235307 then (q == 58313386) else (if q < 60930910 then (q == 59235307) else (q == 60930910))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 243357760 14352635 hit4) (upCost.drop 0) 4 64628924 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 17) 2 60930910 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 17) 1 41398957 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 16) 2 60930910 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 60930910 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 60930910 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 16) 1 41698476 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 15) 2 60930910 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 60930910 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 60930910 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 15) 1 42189929 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 14) 2 60930910 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 60930910 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 60930910 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 14) 1 42735265 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 13) 2 60930910 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 60930910 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 60930910 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 13) 1 42929671 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 12) 2 60930910 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 60930910 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 60930910 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 12) 1 44002922 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 11) 2 60930910 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 60930910 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 60930910 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 11) 1 44238858 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 10) 2 60930910 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 60930910 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 60930910 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 10) 1 44733235 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 9) 2 60930910 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 60930910 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 60930910 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 9) 1 44991988 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 8) 2 60930910 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 60930910 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 60930910 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 8) 1 46716489 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 7) 2 60930910 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 60930910 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 60930910 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 7) 1 48761714 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 6) 2 60930910 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 60930910 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 60930910 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 6) 1 49521149 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 5) 2 60930910 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 60930910 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 60930910 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 5) 1 49916235 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 4) 2 60930910 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 2 60930910 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 2 60930910 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 4) 1 50738056 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 3) 2 60930910 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 4) 2 60930910 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 4) 2 60930910 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 3) 1 52052694 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 2) 2 60930910 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 3) 2 60930910 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 3) 2 60930910 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 2) 1 52513502 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 1) 2 60930910 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 2) 2 60930910 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 2) 2 60930910 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 1) 1 54995683 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 60930910 0 = false := by
  change scan (hit4) (5935227 :: downCost.drop 1) 2 60930910 0 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 1) 2 60930910 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 243357760 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 243357760 78981559 2 4 14352635 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([5935227,8417408] : List ℕ).toFinset downCost.toFinset 2 8417408 14352635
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := SparseExchangePoints.answer
