import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239717577+107303906 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 43154194 then (if q < 38316344 then (if q < 36331982 then (if q < 35585090 then (if q < 35063201 then (if q < 34865328 then (if q < 34698775 then (if q < 34696165 then (q == 34695266) else (q == 34696165)) else (if q < 34748510 then (q == 34698775) else (if q < 34776064 then (q == 34748510) else (q == 34776064)))) else (if q < 34884065 then (if q < 34865971 then (q == 34865328) else (if q < 34883848 then (q == 34865971) else (q == 34883848))) else (if q < 34886675 then (q == 34884065) else (if q < 34980230 then (q == 34886675) else (q == 34980230))))) else (if q < 35384402 then (if q < 35220147 then (if q < 35214304 then (q == 35063201) else (if q < 35217206 then (q == 35214304) else (q == 35217206))) else (if q < 35285533 then (q == 35220147) else (if q < 35328849 then (q == 35285533) else (q == 35328849)))) else (if q < 35445667 then (if q < 35387343 then (q == 35384402) else (if q < 35444768 then (q == 35387343) else (q == 35444768))) else (if q < 35463609 then (q == 35445667) else (if q < 35496045 then (q == 35463609) else (q == 35496045)))))) else (if q < 35964741 then (if q < 35720484 then (if q < 35649833 then (if q < 35612863 then (q == 35585090) else (if q < 35634210 then (q == 35612863) else (q == 35634210))) else (if q < 35662379 then (q == 35649833) else (if q < 35701908 then (q == 35662379) else (q == 35701908)))) else (if q < 35896236 then (if q < 35856039 then (q == 35720484) else (if q < 35877752 then (q == 35856039) else (q == 35877752))) else (if q < 35896453 then (q == 35896236) else (if q < 35899138 then (q == 35896453) else (q == 35899138))))) else (if q < 36162716 then (if q < 36066334 then (if q < 35967682 then (q == 35964741) else (if q < 35995520 then (q == 35967682) else (q == 35995520))) else (if q < 36138481 then (q == 36066334) else (if q < 36143183 then (q == 36138481) else (q == 36143183)))) else (if q < 36220982 then (if q < 36192303 then (q == 36162716) else (if q < 36213445 then (q == 36192303) else (q == 36213445))) else (if q < 36229594 then (q == 36220982) else (if q < 36288666 then (q == 36229594) else (q == 36288666))))))) else (if q < 37344370 then (if q < 36832319 then (if q < 36627254 then (if q < 36397368 then (if q < 36332625 then (q == 36331982) else (if q < 36396790 then (q == 36332625) else (q == 36396790))) else (if q < 36449443 then (q == 36397368) else (if q < 36468019 then (q == 36449443) else (q == 36468019)))) else (if q < 36743055 then (if q < 36646673 then (q == 36627254) else (if q < 36662221 then (q == 36646673) else (q == 36662221))) else (if q < 36771538 then (q == 36743055) else (if q < 36779075 then (q == 36771538) else (q == 36779075))))) else (if q < 37079517 then (if q < 36911526 then (if q < 36868427 then (q == 36832319) else (if q < 36890718 then (q == 36868427) else (q == 36890718))) else (if q < 36977129 then (q == 36911526) else (if q < 37078722 then (q == 36977129) else (q == 37078722)))) else (if q < 37301054 then (if q < 37082127 then (q == 37079517) else (if q < 37233370 then (q == 37082127) else (q == 37233370))) else (if q < 37303956 then (q == 37301054) else (if q < 37325669 then (q == 37303956) else (q == 37325669)))))) else (if q < 37791463 then (if q < 37471152 then (if q < 37411759 then (if q < 37374789 then (q == 37344370) else (if q < 37409756 then (q == 37374789) else (q == 37409756))) else (if q < 37412658 then (q == 37411759) else (if q < 37430600 then (q == 37412658) else (q == 37430600)))) else (if q < 37659061 then (if q < 37579854 then (q == 37471152) else (if q < 37640220 then (q == 37579854) else (q == 37640220))) else (if q < 37668899 then (q == 37659061) else (if q < 37746188 then (q == 37668899) else (q == 37746188))))) else (if q < 37980262 then (if q < 37863444 then (if q < 37844707 then (q == 37791463) else (if q < 37863227 then (q == 37844707) else (q == 37863227))) else (if q < 37954024 then (q == 37863444) else (if q < 37961561 then (q == 37954024) else (q == 37961561)))) else (if q < 38091905 then (if q < 38051491 then (q == 37980262) else (if q < 38073204 then (q == 38051491) else (q == 38073204))) else (if q < 38159294 then (q == 38091905) else (if q < 38226992 then (q == 38159294) else (q == 38226992)))))))) else (if q < 40619599 then (if q < 39409478 then (if q < 38822706 then (if q < 38545376 then (if q < 38424147 then (if q < 38416434 then (q == 38316344) else (if q < 38421537 then (q == 38416434) else (q == 38421537))) else (if q < 38425046 then (q == 38424147) else (if q < 38483540 then (q == 38425046) else (q == 38483540)))) else (if q < 38678677 then (if q < 38592242 then (q == 38545376) else (if q < 38594245 then (q == 38592242) else (q == 38594245))) else (if q < 38681287 then (q == 38678677) else (if q < 38758576 then (q == 38681287) else (q == 38758576))))) else (if q < 39063879 then (if q < 38973949 then (if q < 38835418 then (q == 38822706) else (if q < 38878517 then (q == 38835418) else (q == 38878517))) else (if q < 38974527 then (q == 38973949) else (if q < 39045713 then (q == 38974527) else (q == 39045713)))) else (if q < 39268045 then (if q < 39171682 then (q == 39063879) else (if q < 39239380 then (q == 39171682) else (q == 39239380))) else (if q < 39311361 then (q == 39268045) else (if q < 39341780 then (q == 39311361) else (q == 39341780)))))) else (if q < 40058896 then (if q < 39626052 then (if q < 39604023 then (if q < 39428179 then (q == 39409478) else (if q < 39428822 then (q == 39428179) else (q == 39428822))) else (if q < 39606633 then (q == 39604023) else (if q < 39607211 then (q == 39606633) else (q == 39607211)))) else (if q < 39947253 then (if q < 39758454 then (q == 39626052) else (if q < 39869454 then (q == 39758454) else (q == 39869454))) else (if q < 39950194 then (q == 39947253) else (if q < 39986915 then (q == 39950194) else (q == 39986915))))) else (if q < 40421866 then (if q < 40175714 then (if q < 40157013 then (q == 40058896) else (if q < 40174815 then (q == 40157013) else (q == 40174815))) else (if q < 40283335 then (q == 40175714) else (if q < 40354168 then (q == 40283335) else (q == 40354168)))) else (if q < 40505346 then (if q < 40440603 then (q == 40421866) else (if q < 40450531 then (q == 40440603) else (q == 40450531))) else (if q < 40507956 then (q == 40505346) else (if q < 40616989 then (q == 40507956) else (q == 40616989))))))) else (if q < 41937640 then (if q < 41255491 then (if q < 40959641 then (if q < 40789697 then (if q < 40629185 then (q == 40619599) else (if q < 40725567 then (q == 40629185) else (q == 40725567))) else (if q < 40873230 then (q == 40789697) else (if q < 40940940 then (q == 40873230) else (q == 40940940)))) else (if q < 41169401 then (if q < 41030870 then (q == 40959641) else (if q < 41051940 then (q == 41030870) else (q == 41051940))) else (if q < 41190105 then (q == 41169401) else (if q < 41206371 then (q == 41190105) else (q == 41206371))))) else (if q < 41641573 then (if q < 41395170 then (if q < 41283660 then (q == 41255491) else (if q < 41357301 then (q == 41283660) else (q == 41357301))) else (if q < 41517734 then (q == 41395170) else (if q < 41622732 then (q == 41517734) else (q == 41622732)))) else (if q < 41799475 then (if q < 41687832 then (q == 41641573) else (if q < 41690442 then (q == 41687832) else (q == 41690442))) else (if q < 41802085 then (q == 41799475) else (if q < 41888520 then (q == 41802085) else (q == 41888520)))))) else (if q < 42516875 then (if q < 42142705 then (if q < 42034003 then (if q < 41953263 then (q == 41937640) else (if q < 41953906 then (q == 41953263) else (q == 41953906))) else (if q < 42055716 then (q == 42034003) else (if q < 42141806 then (q == 42055716) else (q == 42141806)))) else (if q < 42407558 then (if q < 42370267 then (q == 42142705) else (if q < 42388857 then (q == 42370267) else (q == 42388857))) else (if q < 42437977 then (q == 42407558) else (if q < 42466146 then (q == 42437977) else (q == 42466146))))) else (if q < 42805218 then (if q < 42700220 then (if q < 42524412 then (q == 42516875) else (if q < 42636055 then (q == 42524412) else (q == 42636055))) else (if q < 42700798 then (q == 42700220) else (if q < 42703408 then (q == 42700798) else (q == 42703408)))) else (if q < 43046391 then (if q < 42957039 then (q == 42805218) else (if q < 42965651 then (q == 42957039) else (q == 42965651))) else (if q < 43135749 then (q == 43046391) else (if q < 43136392 then (q == 43135749) else (q == 43136392))))))))) else (if q < 50677979 then (if q < 46115128 then (if q < 44602111 then (if q < 43885894 then (if q < 43536800 then (if q < 43324292 then (if q < 43155093 then (q == 43154194) else (if q < 43157096 then (q == 43155093) else (q == 43157096))) else (if q < 43385557 then (q == 43324292) else (if q < 43484725 then (q == 43385557) else (q == 43484725)))) else (if q < 43608564 then (if q < 43552753 then (q == 43536800) else (if q < 43589723 then (q == 43552753) else (q == 43589723))) else (if q < 43713186 then (q == 43608564) else (if q < 43883284 then (q == 43713186) else (q == 43883284))))) else (if q < 44166657 then (if q < 43972329 then (if q < 43904631 then (q == 43885894) else (if q < 43969427 then (q == 43904631) else (q == 43969427))) else (if q < 44139525 then (q == 43972329) else (if q < 44148137 then (q == 44139525) else (q == 44148137)))) else (if q < 44336680 then (if q < 44166874 then (q == 44166657) else (if q < 44169484 then (q == 44166874) else (q == 44169484))) else (if q < 44337258 then (q == 44336680) else (if q < 44599501 then (q == 44337258) else (q == 44599501)))))) else (if q < 45349646 then (if q < 44932642 then (if q < 44772209 then (if q < 44667211 then (q == 44602111) else (if q < 44719864 then (q == 44667211) else (q == 44719864))) else (if q < 44895672 then (q == 44772209) else (if q < 44917019 then (q == 44895672) else (q == 44917019)))) else (if q < 45151913 then (if q < 44984717 then (q == 44932642) else (if q < 45013382 then (q == 44984717) else (q == 45013382))) else (if q < 45238003 then (q == 45151913) else (if q < 45349143 then (q == 45238003) else (q == 45349143))))) else (if q < 45680177 then (if q < 45519744 then (if q < 45352548 then (q == 45349646) else (if q < 45503791 then (q == 45352548) else (q == 45503791))) else (if q < 45571475 then (q == 45519744) else (if q < 45614791 then (q == 45571475) else (q == 45614791)))) else (if q < 45784597 then (if q < 45732252 then (q == 45680177) else (if q < 45781987 then (q == 45732252) else (q == 45781987))) else (if q < 45920152 then (q == 45784597) else (if q < 45936418 then (q == 45920152) else (q == 45936418))))))) else (if q < 47887143 then (if q < 46951708 then (if q < 46532132 then (if q < 46362326 then (if q < 46250683 then (q == 46115128) else (if q < 46253293 then (q == 46250683) else (q == 46253293))) else (if q < 46364936 then (q == 46362326) else (if q < 46420489 then (q == 46364936) else (q == 46420489)))) else (if q < 46685920 then (if q < 46618567 then (q == 46532132) else (if q < 46683310 then (q == 46618567) else (q == 46683310))) else (if q < 46753961 then (q == 46685920) else (if q < 46862663 then (q == 46753961) else (q == 46862663))))) else (if q < 47433455 then (if q < 47118904 then (if q < 47000828 then (q == 46951708) else (if q < 47028997 then (q == 47000828) else (q == 47028997))) else (if q < 47263071 then (q == 47118904) else (if q < 47368069 then (q == 47263071) else (q == 47368069)))) else (if q < 47699243 then (if q < 47695698 then (q == 47433455) else (if q < 47698600 then (q == 47695698) else (q == 47698600))) else (if q < 47865796 then (q == 47699243) else (if q < 47868406 then (q == 47865796) else (q == 47868406)))))) else (if q < 49457624 then (if q < 48702376 then (if q < 48446135 then (if q < 48115604 then (q == 47887143) else (if q < 48445236 then (q == 48115604) else (q == 48445236))) else (if q < 48448745 then (q == 48446135) else (if q < 48615941 then (q == 48448745) else (q == 48615941)))) else (if q < 48899531 then (if q < 48710988 then (q == 48702376) else (if q < 48878184 then (q == 48710988) else (q == 48878184))) else (if q < 49230062 then (q == 48899531) else (if q < 49335060 then (q == 49230062) else (q == 49335060))))) else (if q < 49911994 then (if q < 49662689 then (if q < 49458523 then (q == 49457624) else (if q < 49627722 then (q == 49458523) else (q == 49627722))) else (if q < 49714764 then (q == 49662689) else (if q < 49893153 then (q == 49714764) else (q == 49893153)))) else (if q < 50347448 then (if q < 50082595 then (q == 49911994) else (if q < 50344838 then (q == 50082595) else (q == 50344838))) else (if q < 50640110 then (q == 50347448) else (if q < 50640688 then (q == 50640110) else (q == 50640688)))))))) else (if q < 56650878 then (if q < 53441035 then (if q < 51823174 then (if q < 51316812 then (if q < 50983340 then (if q < 50845175 then (q == 50677979) else (if q < 50905541 then (q == 50845175) else (q == 50905541))) else (if q < 51075639 then (q == 50983340) else (if q < 51094983 then (q == 51075639) else (q == 51094983)))) else (if q < 51541433 then (if q < 51424615 then (q == 51316812) else (if q < 51425514 then (q == 51424615) else (q == 51425514))) else (if q < 51653076 then (q == 51541433) else (if q < 51681755 then (q == 51653076) else (q == 51681755))))) else (if q < 52723919 then (if q < 52428647 then (if q < 52088027 then (q == 51823174) else (if q < 52239848 then (q == 52088027) else (q == 52239848))) else (if q < 52431257 then (q == 52428647) else (if q < 52607101 then (q == 52431257) else (q == 52607101)))) else (if q < 52989350 then (if q < 52835562 then (q == 52723919) else (if q < 52872532 then (q == 52835562) else (q == 52872532))) else (if q < 53178792 then (q == 52989350) else (if q < 53422334 then (q == 53178792) else (q == 53422334)))))) else (if q < 54956341 then (if q < 54190573 then (if q < 53736885 then (if q < 53508424 then (q == 53441035) else (if q < 53620067 then (q == 53508424) else (q == 53620067))) else (if q < 54055018 then (q == 53736885) else (if q < 54171836 then (q == 54055018) else (q == 54171836)))) else (if q < 54690910 then (if q < 54520812 then (q == 54190573) else (if q < 54623200 then (q == 54520812) else (q == 54623200))) else (if q < 54802553 then (q == 54690910) else (if q < 54919371 then (q == 54802553) else (q == 54919371))))) else (if q < 55703876 then (if q < 55635588 then (if q < 55202961 then (q == 54956341) else (if q < 55408026 then (q == 55202961) else (q == 55408026))) else (if q < 55638490 then (q == 55635588) else (if q < 55703298 then (q == 55638490) else (q == 55703298)))) else (if q < 55968729 then (if q < 55805686 then (q == 55703876) else (if q < 55966119 then (q == 55805686) else (q == 55966119))) else (if q < 56138827 then (q == 55968729) else (if q < 56386025 then (q == 56138827) else (q == 56386025))))))) else (if q < 60701678 then (if q < 57985185 then (if q < 57169952 then (if q < 56886362 then (if q < 56716264 then (q == 56650878) else (if q < 56818074 then (q == 56716264) else (q == 56818074))) else (if q < 57148605 then (q == 56886362) else (if q < 57151215 then (q == 57148605) else (q == 57151215)))) else (if q < 57602579 then (if q < 57286770 then (q == 57169952) else (if q < 57398413 then (q == 57286770) else (q == 57398413))) else (if q < 57719397 then (q == 57602579) else (if q < 57898750 then (q == 57719397) else (q == 57898750))))) else (if q < 59365404 then (if q < 58785065 then (if q < 58617869 then (q == 57985185) else (if q < 58734687 then (q == 58617869) else (q == 58734687))) else (if q < 58901883 then (q == 58785065) else (if q < 59253761 then (q == 58901883) else (q == 59253761)))) else (if q < 60266149 then (if q < 59482222 then (q == 59365404) else (if q < 59686388 then (q == 59482222) else (q == 59686388))) else (if q < 60368537 then (q == 60266149) else (if q < 60698776 then (q == 60368537) else (q == 60698776)))))) else (if q < 65431725 then (if q < 61881262 then (if q < 61449213 then (if q < 60868874 then (q == 60701678) else (if q < 61380925 then (q == 60868874) else (q == 61380925))) else (if q < 61711456 then (q == 61449213) else (if q < 61714066 then (q == 61711456) else (q == 61714066)))) else (if q < 63464734 then (if q < 62461601 then (q == 61881262) else (if q < 63347916 then (q == 62461601) else (q == 63347916))) else (if q < 63906009 then (q == 63464734) else (if q < 65088495 then (q == 63906009) else (q == 65088495))))) else (if q < 68969197 then (if q < 67002206 then (if q < 65989818 then (q == 65431725) else (if q < 66444113 then (q == 65989818) else (q == 66444113))) else (if q < 67172304 then (q == 67002206) else (if q < 68184692 then (q == 67172304) else (q == 68184692)))) else (if q < 71735155 then (if q < 69651346 then (q == 68969197) else (if q < 70151683 then (q == 69651346) else (q == 70151683))) else (if q < 72747543 then (q == 71735155) else (if q < 74714534 then (q == 72747543) else (q == 74714534))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 239717577 34593632 hit5) (upCost.drop 0) 5 72710274 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 32) 3 74714534 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 32) 2 52325245 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 31) 3 74714534 0 = false := by
  change scan (hit5) (22389289 :: downCost.drop 32) 3 74714534 0 = false
  exact scan_reassemble (hit5) 22389289 (downCost.drop 32) 3 74714534 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 31) 2 52347164 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 30) 3 74714534 0 = false := by
  change scan (hit5) (22367370 :: downCost.drop 31) 3 74714534 0 = false
  exact scan_reassemble (hit5) 22367370 (downCost.drop 31) 3 74714534 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 30) 2 52359608 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 29) 3 74714534 0 = false := by
  change scan (hit5) (22354926 :: downCost.drop 30) 3 74714534 0 = false
  exact scan_reassemble (hit5) 22354926 (downCost.drop 30) 3 74714534 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 29) 2 52403574 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 28) 3 74714534 0 = false := by
  change scan (hit5) (22310960 :: downCost.drop 29) 3 74714534 0 = false
  exact scan_reassemble (hit5) 22310960 (downCost.drop 29) 3 74714534 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 28) 2 52439025 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 27) 3 74714534 0 = false := by
  change scan (hit5) (22275509 :: downCost.drop 28) 3 74714534 0 = false
  exact scan_reassemble (hit5) 22275509 (downCost.drop 28) 3 74714534 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 27) 2 52502708 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 26) 3 74714534 0 = false := by
  change scan (hit5) (22211826 :: downCost.drop 27) 3 74714534 0 = false
  exact scan_reassemble (hit5) 22211826 (downCost.drop 27) 3 74714534 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 26) 2 52610154 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 25) 3 74714534 0 = false := by
  change scan (hit5) (22104380 :: downCost.drop 26) 3 74714534 0 = false
  exact scan_reassemble (hit5) 22104380 (downCost.drop 26) 3 74714534 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 25) 2 52674867 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 24) 3 74714534 0 = false := by
  change scan (hit5) (22039667 :: downCost.drop 25) 3 74714534 0 = false
  exact scan_reassemble (hit5) 22039667 (downCost.drop 25) 3 74714534 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 24) 2 52710244 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 23) 3 74714534 0 = false := by
  change scan (hit5) (22004290 :: downCost.drop 24) 3 74714534 0 = false
  exact scan_reassemble (hit5) 22004290 (downCost.drop 24) 3 74714534 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 23) 2 52787447 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 22) 3 74714534 0 = false := by
  change scan (hit5) (21927087 :: downCost.drop 23) 3 74714534 0 = false
  exact scan_reassemble (hit5) 21927087 (downCost.drop 23) 3 74714534 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 22) 2 52829441 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 21) 3 74714534 0 = false := by
  change scan (hit5) (21885093 :: downCost.drop 22) 3 74714534 0 = false
  exact scan_reassemble (hit5) 21885093 (downCost.drop 22) 3 74714534 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 21) 2 52920646 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 20) 3 74714534 0 = false := by
  change scan (hit5) (21793888 :: downCost.drop 21) 3 74714534 0 = false
  exact scan_reassemble (hit5) 21793888 (downCost.drop 21) 3 74714534 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 20) 2 53325218 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 19) 3 74714534 0 = false := by
  change scan (hit5) (21389316 :: downCost.drop 20) 3 74714534 0 = false
  exact scan_reassemble (hit5) 21389316 (downCost.drop 20) 3 74714534 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 19) 2 53468365 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 18) 3 74714534 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 19) 3 74714534 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 19) 3 74714534 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 18) 2 53709096 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 17) 3 74714534 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 18) 3 74714534 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 18) 3 74714534 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 17) 2 53796703 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 16) 3 74714534 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 17) 3 74714534 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 17) 3 74714534 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 16) 2 54294967 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 15) 3 74714534 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 16) 3 74714534 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 16) 3 74714534 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 15) 2 54407472 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 14) 3 74714534 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 15) 3 74714534 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 15) 3 74714534 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 14) 2 54772837 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 13) 3 74714534 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 14) 3 74714534 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 14) 3 74714534 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 13) 2 55182581 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 3 74714534 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 3 74714534 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 3 74714534 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 13) 2 55482100 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 13) 1 35950147 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 12) 2 55482100 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 55482100 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 55482100 19232434
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 11) 3 74714534 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 3 74714534 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 3 74714534 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 13) 2 55973553 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 13) 1 36441600 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 12) 2 55973553 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 55973553 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 55973553 18740981
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 12) 1 36741119 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 11) 2 55973553 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 55973553 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 55973553 18740981
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 10) 3 74714534 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 3 74714534 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 3 74714534 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 13) 2 56518889 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 13) 1 36986936 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 12) 2 56518889 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 56518889 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 56518889 18195645
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 12) 1 37286455 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 11) 2 56518889 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 56518889 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 56518889 18195645
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 11) 1 37777908 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 10) 2 56518889 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 56518889 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 56518889 18195645
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 9) 3 74714534 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 3 74714534 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 3 74714534 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 13) 2 56713295 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 13) 1 37181342 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 12) 2 56713295 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 56713295 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 56713295 18001239
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 12) 1 37480861 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 11) 2 56713295 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 56713295 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 56713295 18001239
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 11) 1 37972314 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 10) 2 56713295 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 56713295 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 56713295 18001239
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 10) 1 38517650 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 9) 2 56713295 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 56713295 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 56713295 18001239
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 3 74714534 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 3 74714534 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 3 74714534 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 13) 2 57786546 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 13) 1 38254593 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 12) 2 57786546 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 57786546 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 57786546 16927988
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 12) 1 38554112 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 11) 2 57786546 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 57786546 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 57786546 16927988
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 11) 1 39045565 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 10) 2 57786546 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 57786546 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 57786546 16927988
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 10) 1 39590901 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 9) 2 57786546 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 57786546 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 57786546 16927988
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 9) 1 39785307 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 8) 2 57786546 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 57786546 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 57786546 16927988
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 7) 3 74714534 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 3 74714534 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 3 74714534 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 13) 2 58022482 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 13) 1 38490529 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 12) 2 58022482 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 58022482 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 58022482 16692052
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 12) 1 38790048 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 11) 2 58022482 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 58022482 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 58022482 16692052
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 11) 1 39281501 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 10) 2 58022482 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 58022482 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 58022482 16692052
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 10) 1 39826837 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 9) 2 58022482 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 58022482 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 58022482 16692052
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 9) 1 40021243 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 8) 2 58022482 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 58022482 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 58022482 16692052
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 8) 1 41094494 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 7) 2 58022482 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 58022482 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 58022482 16692052
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 6) 3 74714534 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 3 74714534 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 3 74714534 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 13) 2 58516859 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 13) 1 38984906 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 12) 2 58516859 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 58516859 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 58516859 16197675
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 12) 1 39284425 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 11) 2 58516859 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 58516859 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 58516859 16197675
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 11) 1 39775878 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 10) 2 58516859 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 58516859 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 58516859 16197675
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 10) 1 40321214 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 9) 2 58516859 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 58516859 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 58516859 16197675
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 9) 1 40515620 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 8) 2 58516859 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 58516859 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 58516859 16197675
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 8) 1 41588871 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 7) 2 58516859 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 58516859 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 58516859 16197675
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 7) 1 41824807 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 6) 2 58516859 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 58516859 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 58516859 16197675
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 5) 3 74714534 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 3 74714534 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 3 74714534 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 13) 2 58775612 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 13) 1 39243659 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 12) 2 58775612 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 58775612 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 58775612 15938922
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 12) 1 39543178 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 11) 2 58775612 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 58775612 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 58775612 15938922
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 11) 1 40034631 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 10) 2 58775612 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 58775612 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 58775612 15938922
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 10) 1 40579967 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 9) 2 58775612 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 58775612 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 58775612 15938922
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 9) 1 40774373 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 8) 2 58775612 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 58775612 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 58775612 15938922
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 8) 1 41847624 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 7) 2 58775612 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 58775612 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 58775612 15938922
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 7) 1 42083560 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 6) 2 58775612 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 58775612 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 58775612 15938922
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 6) 1 42577937 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 5) 2 58775612 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 58775612 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 58775612 15938922
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 4) 3 74714534 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 3 74714534 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 3 74714534 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 13) 2 60500113 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 13) 1 40968160 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 12) 2 60500113 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 60500113 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 60500113 14214421
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 12) 1 41267679 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 11) 2 60500113 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 60500113 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 60500113 14214421
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 11) 1 41759132 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 10) 2 60500113 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 60500113 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 60500113 14214421
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 10) 1 42304468 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 9) 2 60500113 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 60500113 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 60500113 14214421
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 9) 1 42498874 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 8) 2 60500113 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 60500113 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 60500113 14214421
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 8) 1 43572125 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 7) 2 60500113 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 60500113 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 60500113 14214421
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 7) 1 43808061 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 6) 2 60500113 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 60500113 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 60500113 14214421
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 6) 1 44302438 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 5) 2 60500113 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 60500113 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 60500113 14214421
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 5) 1 44561191 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 4) 2 60500113 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 60500113 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 60500113 14214421
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 3) 3 74714534 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 3 74714534 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 3 74714534 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 13) 2 62545338 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 13) 1 43013385 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 12) 2 62545338 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 62545338 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 62545338 12169196
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 12) 1 43312904 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 11) 2 62545338 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 62545338 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 62545338 12169196
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 11) 1 43804357 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 10) 2 62545338 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 62545338 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 62545338 12169196
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 10) 1 44349693 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 9) 2 62545338 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 62545338 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 62545338 12169196
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 9) 1 44544099 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 8) 2 62545338 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 62545338 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 62545338 12169196
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 8) 1 45617350 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 7) 2 62545338 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 62545338 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 62545338 12169196
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 7) 1 45853286 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 6) 2 62545338 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 62545338 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 62545338 12169196
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 6) 1 46347663 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 5) 2 62545338 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 62545338 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 62545338 12169196
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 5) 1 46606416 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 4) 2 62545338 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 62545338 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 62545338 12169196
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 4) 1 48330917 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 3) 2 62545338 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 62545338 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 62545338 12169196
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 2) 3 74714534 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 3 74714534 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 3 74714534 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 13) 2 63304773 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 13) 1 43772820 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 12) 2 63304773 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 63304773 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 63304773 11409761
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 12) 1 44072339 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 11) 2 63304773 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 63304773 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 63304773 11409761
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 11) 1 44563792 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 10) 2 63304773 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 63304773 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 63304773 11409761
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 10) 1 45109128 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 9) 2 63304773 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 63304773 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 63304773 11409761
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 9) 1 45303534 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 8) 2 63304773 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 63304773 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 63304773 11409761
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 8) 1 46376785 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 7) 2 63304773 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 63304773 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 63304773 11409761
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 7) 1 46612721 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 6) 2 63304773 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 63304773 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 63304773 11409761
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 6) 1 47107098 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 5) 2 63304773 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 63304773 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 63304773 11409761
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 5) 1 47365851 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 4) 2 63304773 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 63304773 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 63304773 11409761
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 4) 1 49090352 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 3) 2 63304773 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 63304773 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 63304773 11409761
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 3) 1 51135577 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 2) 2 63304773 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 63304773 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 63304773 11409761
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 1) 3 74714534 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 3 74714534 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 3 74714534 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 13) 2 63699859 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 13) 1 44167906 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 12) 2 63699859 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 63699859 11014675
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 12) 1 44467425 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 11) 2 63699859 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 63699859 11014675
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 11) 1 44958878 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 10) 2 63699859 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 63699859 11014675
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 10) 1 45504214 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 9) 2 63699859 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 63699859 11014675
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 9) 1 45698620 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 8) 2 63699859 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 63699859 11014675
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 8) 1 46771871 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 7) 2 63699859 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 63699859 11014675
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 7) 1 47007807 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 6) 2 63699859 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 63699859 11014675
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 6) 1 47502184 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 5) 2 63699859 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 63699859 11014675
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 5) 1 47760937 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 4) 2 63699859 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 63699859 11014675
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 4) 1 49485438 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 3) 2 63699859 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 63699859 11014675
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 3) 1 51530663 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 2) 2 63699859 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 63699859 11014675
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 2) 1 52290098 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 1) 2 63699859 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 2 63699859 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 2 63699859 11014675
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 74714534 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 1) 3 74714534 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 1) 3 74714534 0
    (by decide) (by decide) down5Chunk194 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239717577 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239717577 107303906 3 5 34593632 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([11014675,11409761,12169196] : List ℕ).toFinset downCost.toFinset 3 12169196 34593632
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := SparseExchangePoints.answer
