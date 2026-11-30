import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 243357760+103663723 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 35357888 then (if q < 23991973 then (if q < 19039089 then (if q < 16496599 then (if q < 15426231 then (if q < 14846470 then (if q < 14687386 then (if q < 14438877 then (if q < 14425064 then (if q < 14413843 then (q == 14410941) else (q == 14413843)) else (if q < 14436267 then (q == 14425064) else (q == 14436267))) else (if q < 14529608 then (if q < 14441322 then (q == 14438877) else (q == 14441322)) else (if q < 14581039 then (q == 14529608) else (q == 14581039)))) else (if q < 14738115 then (if q < 14699706 then (if q < 14690495 then (q == 14687386) else (q == 14690495)) else (if q < 14709164 then (q == 14699706) else (q == 14709164))) else (if q < 14796088 then (if q < 14771853 then (q == 14738115) else (q == 14771853)) else (if q < 14820807 then (q == 14796088) else (if q < 14845892 then (q == 14820807) else (q == 14845892)))))) else (if q < 15028094 then (if q < 14922038 then (if q < 14857295 then (if q < 14846817 then (q == 14846470) else (q == 14846817)) else (if q < 14876461 then (q == 14857295) else (q == 14876461))) else (if q < 14941659 then (if q < 14939049 then (q == 14922038) else (q == 14939049)) else (if q < 14996970 then (q == 14941659) else (q == 14996970)))) else (if q < 15244477 then (if q < 15167068 then (if q < 15074379 then (q == 15028094) else (q == 15074379)) else (if q < 15204480 then (q == 15167068) else (q == 15204480))) else (if q < 15321144 then (if q < 15267725 then (q == 15244477) else (q == 15267725)) else (if q < 15357632 then (q == 15321144) else (if q < 15404910 then (q == 15357632) else (q == 15404910))))))) else (if q < 15883285 then (if q < 15630397 then (if q < 15485650 then (if q < 15456699 then (if q < 15434921 then (q == 15426231) else (q == 15434921)) else (if q < 15478020 then (q == 15456699) else (q == 15478020))) else (if q < 15536286 then (if q < 15528749 then (q == 15485650) else (q == 15528749)) else (if q < 15593427 then (q == 15536286) else (q == 15593427)))) else (if q < 15712094 then (if q < 15661151 then (if q < 15632668 then (q == 15630397) else (q == 15632668)) else (if q < 15700352 then (q == 15661151) else (q == 15700352))) else (if q < 15775629 then (if q < 15721552 then (q == 15712094) else (q == 15721552)) else (if q < 15858858 then (q == 15775629) else (if q < 15872981 then (q == 15858858) else (q == 15872981)))))) else (if q < 16312546 then (if q < 16104524 then (if q < 15934426 then (if q < 15884184 then (q == 15883285) else (q == 15884184)) else (if q < 16028956 then (q == 15934426) else (q == 16028956))) else (if q < 16190761 then (if q < 16179456 then (q == 16104524) else (q == 16179456)) else (if q < 16256865 then (q == 16190761) else (q == 16256865)))) else (if q < 16386966 then (if q < 16377932 then (if q < 16324378 then (q == 16312546) else (q == 16324378)) else (if q < 16379560 then (q == 16377932) else (q == 16379560))) else (if q < 16408313 then (if q < 16387897 then (q == 16386966) else (q == 16387897)) else (if q < 16408686 then (q == 16408313) else (if q < 16469087 then (q == 16408686) else (q == 16469087)))))))) else (if q < 17813306 then (if q < 17071913 then (if q < 16904616 then (if q < 16630820 then (if q < 16548674 then (if q < 16525131 then (q == 16496599) else (q == 16525131)) else (if q < 16587396 then (q == 16548674) else (q == 16587396))) else (if q < 16843637 then (if q < 16812883 then (q == 16630820) else (q == 16812883)) else (if q < 16882838 then (q == 16843637) else (q == 16882838)))) else (if q < 16966406 then (if q < 16941104 then (if q < 16933567 then (q == 16904616) else (q == 16933567)) else (if q < 16963961 then (q == 16941104) else (q == 16963961))) else (if q < 17041370 then (if q < 17041344 then (q == 16966406) else (q == 17041344)) else (if q < 17060081 then (q == 17041370) else (if q < 17065771 then (q == 17060081) else (q == 17065771)))))) else (if q < 17391948 then (if q < 17178748 then (if q < 17135432 then (if q < 17116912 then (q == 17071913) else (q == 17116912)) else (if q < 17158188 then (q == 17135432) else (q == 17158188))) else (if q < 17225090 then (if q < 17223546 then (q == 17178748) else (q == 17223546)) else (if q < 17373247 then (q == 17225090) else (q == 17373247)))) else (if q < 17570383 then (if q < 17423976 then (if q < 17393222 then (q == 17391948) else (q == 17393222)) else (if q < 17560418 then (q == 17423976) else (q == 17560418))) else (if q < 17646110 then (if q < 17591172 then (q == 17570383) else (q == 17591172)) else (if q < 17679085 then (q == 17646110) else (if q < 17688543 then (q == 17679085) else (q == 17688543))))))) else (if q < 18396355 then (if q < 18078737 then (if q < 17901417 then (if q < 17845419 then (if q < 17825849 then (q == 17813306) else (q == 17825849)) else (if q < 17856603 then (q == 17845419) else (q == 17856603))) else (if q < 17953492 then (if q < 17917004 then (q == 17901417) else (q == 17917004)) else (if q < 17967094 then (q == 17953492) else (q == 17967094)))) else (if q < 18223856 then (if q < 18148892 then (if q < 18146447 then (q == 18078737) else (q == 18146447)) else (if q < 18150722 then (q == 18148892) else (q == 18150722))) else (if q < 18246636 then (if q < 18240380 then (q == 18223856) else (q == 18240380)) else (if q < 18317918 then (q == 18246636) else (if q < 18340674 then (q == 18317918) else (q == 18340674)))))) else (if q < 18583566 then (if q < 18507998 then (if q < 18436078 then (if q < 18407576 then (q == 18396355) else (q == 18407576)) else (if q < 18492122 then (q == 18436078) else (q == 18492122))) else (if q < 18574113 then (if q < 18515665 then (q == 18507998) else (q == 18515665)) else (if q < 18583349 then (q == 18574113) else (q == 18583349)))) else (if q < 18754365 then (if q < 18673007 then (if q < 18592954 then (q == 18583566) else (q == 18592954)) else (if q < 18714629 then (q == 18673007) else (q == 18714629))) else (if q < 18987915 then (if q < 18979482 then (q == 18754365) else (q == 18979482)) else (if q < 18994171 then (q == 18987915) else (if q < 19008335 then (q == 18994171) else (q == 19008335))))))))) else (if q < 21406488 then (if q < 20156278 then (if q < 19506602 then (if q < 19261223 then (if q < 19125179 then (if q < 19073758 then (if q < 19050215 then (q == 19039089) else (q == 19050215)) else (if q < 19083903 then (q == 19073758) else (q == 19083903))) else (if q < 19149580 then (if q < 19143890 then (q == 19125179) else (q == 19143890)) else (if q < 19250237 then (q == 19149580) else (q == 19250237)))) else (if q < 19408743 then (if q < 19358939 then (if q < 19262557 then (q == 19261223) else (q == 19262557)) else (if q < 19387422 then (q == 19358939) else (q == 19387422))) else (if q < 19429122 then (if q < 19420542 then (q == 19408743) else (q == 19420542)) else (if q < 19501900 then (q == 19429122) else (if q < 19504510 then (q == 19501900) else (q == 19504510)))))) else (if q < 19883995 then (if q < 19756599 then (if q < 19727017 then (if q < 19586501 then (q == 19506602) else (q == 19586501)) else (if q < 19729919 then (q == 19727017) else (q == 19729919))) else (if q < 19807328 then (if q < 19765835 then (q == 19756599) else (q == 19765835)) else (if q < 19855493 then (q == 19807328) else (q == 19855493)))) else (if q < 19997772 then (if q < 19917032 then (if q < 19897115 then (q == 19883995) else (q == 19897115)) else (if q < 19920483 then (q == 19917032) else (q == 19920483))) else (if q < 20062603 then (if q < 20040871 then (q == 19997772) else (q == 20040871)) else (if q < 20134957 then (q == 20062603) else (if q < 20137567 then (q == 20134957) else (q == 20137567))))))) else (if q < 20742307 then (if q < 20307665 then (if q < 20176657 then (if q < 20162546 then (if q < 20161968 then (q == 20156278) else (q == 20161968)) else (if q < 20173273 then (q == 20162546) else (q == 20173273))) else (if q < 20256244 then (if q < 20232701 then (q == 20176657) else (q == 20232701)) else (if q < 20274945 then (q == 20256244) else (q == 20274945)))) else (if q < 20569908 then (if q < 20442088 then (if q < 20435832 then (q == 20307665) else (q == 20435832)) else (if q < 20478576 then (q == 20442088) else (q == 20478576))) else (if q < 20603028 then (if q < 20591807 then (q == 20569908) else (q == 20591807)) else (if q < 20667375 then (q == 20603028) else (if q < 20689088 then (q == 20667375) else (q == 20689088)))))) else (if q < 21099518 then (if q < 20920808 then (if q < 20819716 then (if q < 20768987 then (q == 20742307) else (q == 20768987)) else (if q < 20909503 then (q == 20819716) else (q == 20909503))) else (if q < 20948918 then (if q < 20946473 then (q == 20920808) else (q == 20946473)) else (if q < 20949817 then (q == 20948918) else (q == 20949817)))) else (if q < 21317443 then (if q < 21174934 then (if q < 21150247 then (q == 21099518) else (q == 21150247)) else (if q < 21245089 then (q == 21174934) else (q == 21245089))) else (if q < 21345032 then (if q < 21320053 then (q == 21317443) else (q == 21320053)) else (if q < 21355759 then (q == 21345032) else (if q < 21375734 then (q == 21355759) else (q == 21375734)))))))) else (if q < 22765360 then (if q < 22103294 then (if q < 21628622 then (if q < 21582874 then (if q < 21457110 then (if q < 21445689 then (q == 21406488) else (q == 21445689)) else (if q < 21553492 then (q == 21457110) else (q == 21553492))) else (if q < 21604195 then (if q < 21590411 then (q == 21582874) else (q == 21590411)) else (if q < 21624574 then (q == 21604195) else (q == 21624574)))) else (if q < 21694008 then (if q < 21670310 then (if q < 21661062 then (q == 21628622) else (q == 21661062)) else (if q < 21679763 then (q == 21670310) else (q == 21679763))) else (if q < 21933827 then (if q < 21696453 then (q == 21694008) else (q == 21696453)) else (if q < 21936098 then (q == 21933827) else (if q < 22029594 then (q == 21936098) else (q == 22029594)))))) else (if q < 22368725 then (if q < 22133234 then (if q < 22128959 then (if q < 22123269 then (q == 22103294) else (q == 22123269)) else (if q < 22131404 then (q == 22128959) else (q == 22131404))) else (if q < 22241936 then (if q < 22154023 then (q == 22133234) else (q == 22154023)) else (if q < 22357420 then (q == 22241936) else (q == 22357420)))) else (if q < 22639596 then (if q < 22469498 then (if q < 22376157 then (q == 22368725) else (q == 22376157)) else (if q < 22602799 then (q == 22469498) else (q == 22602799))) else (if q < 22709298 then (if q < 22681362 then (q == 22639596) else (q == 22681362)) else (if q < 22711743 then (q == 22709298) else (if q < 22735978 then (q == 22711743) else (q == 22735978))))))) else (if q < 23212080 then (if q < 22880769 then (if q < 22852796 then (if q < 22786707 then (if q < 22772897 then (q == 22765360) else (q == 22772897)) else (if q < 22800029 then (q == 22786707) else (q == 22800029))) else (if q < 22876494 then (if q < 22861928 then (q == 22852796) else (q == 22861928)) else (if q < 22878939 then (q == 22876494) else (q == 22878939)))) else (if q < 23032727 then (if q < 22970427 then (if q < 22903525 then (q == 22880769) else (q == 22903525)) else (if q < 22976683 then (q == 22970427) else (q == 22976683))) else (if q < 23116313 then (if q < 23056270 then (q == 23032727) else (q == 23056270)) else (if q < 23141925 then (q == 23116313) else (if q < 23144370 then (q == 23141925) else (q == 23144370)))))) else (if q < 23712431 then (if q < 23601940 then (if q < 23551211 then (if q < 23344800 then (q == 23212080) else (q == 23344800)) else (if q < 23571186 then (q == 23551211) else (q == 23571186))) else (if q < 23646754 then (if q < 23637301 then (q == 23601940) else (q == 23637301)) else (if q < 23651984 then (q == 23646754) else (q == 23651984)))) else (if q < 23824074 then (if q < 23785285 then (if q < 23780262 then (q == 23712431) else (q == 23780262)) else (if q < 23803805 then (q == 23785285) else (q == 23803805))) else (if q < 23874316 then (if q < 23863848 then (q == 23824074) else (q == 23863848)) else (if q < 23899544 then (q == 23874316) else (if q < 23982515 then (q == 23899544) else (q == 23982515)))))))))) else (if q < 29179924 then (if q < 26391109 then (if q < 25165879 then (if q < 24527286 then (if q < 24319450 then (if q < 24159169 then (if q < 24045115 then (if q < 24044414 then (q == 23991973) else (q == 24044414)) else (if q < 24129279 then (q == 24045115) else (q == 24129279))) else (if q < 24215213 then (if q < 24204847 then (q == 24159169) else (q == 24204847)) else (if q < 24238756 then (q == 24215213) else (q == 24238756)))) else (if q < 24418344 then (if q < 24326856 then (if q < 24324411 then (q == 24319450) else (q == 24324411)) else (if q < 24328686 then (q == 24326856) else (q == 24328686))) else (if q < 24436489 then (if q < 24424600 then (q == 24418344) else (q == 24424600)) else (if q < 24459966 then (q == 24436489) else (if q < 24461088 then (q == 24459966) else (q == 24461088)))))) else (if q < 24795552 then (if q < 24649689 then (if q < 24569790 then (if q < 24553307 then (q == 24527286) else (q == 24553307)) else (if q < 24647079 then (q == 24569790) else (q == 24647079))) else (if q < 24739508 then (if q < 24724819 then (q == 24649689) else (q == 24724819)) else (if q < 24792650 then (q == 24739508) else (q == 24792650)))) else (if q < 24962748 then (if q < 24819787 then (if q < 24819095 then (q == 24795552) else (q == 24819095)) else (if q < 24870516 then (q == 24819787) else (q == 24870516))) else (if q < 25056802 then (if q < 24986291 then (q == 24962748) else (q == 24986291)) else (if q < 25082030 then (q == 25056802) else (if q < 25132759 then (q == 25082030) else (q == 25132759))))))) else (if q < 25752276 then (if q < 25331838 then (if q < 25228179 then (if q < 25208623 then (if q < 25172135 then (q == 25165879) else (q == 25172135)) else (if q < 25227601 then (q == 25208623) else (q == 25227601))) else (if q < 25251939 then (if q < 25251722 then (q == 25228179) else (q == 25251722)) else (if q < 25311765 then (q == 25251939) else (q == 25311765)))) else (if q < 25607086 then (if q < 25428609 then (if q < 25387333 then (q == 25331838) else (q == 25387333)) else (if q < 25472354 then (q == 25428609) else (q == 25472354))) else (if q < 25643574 then (if q < 25618975 then (q == 25607086) else (q == 25618975)) else (if q < 25662369 then (q == 25643574) else (if q < 25735793 then (q == 25662369) else (q == 25735793)))))) else (if q < 25918610 then (if q < 25841307 then (if q < 25829565 then (if q < 25807940 then (q == 25752276) else (q == 25807940)) else (if q < 25832175 then (q == 25829565) else (q == 25832175))) else (if q < 25882904 then (if q < 25880294 then (q == 25841307) else (q == 25880294)) else (if q < 25907883 then (q == 25882904) else (q == 25907883)))) else (if q < 26094996 then (if q < 25975136 then (if q < 25958125 then (q == 25918610) else (q == 25958125)) else (if q < 26012106 then (q == 25975136) else (q == 26012106))) else (if q < 26223913 then (if q < 26187425 then (q == 26094996) else (q == 26187425)) else (if q < 26240567 then (q == 26223913) else (if q < 26354621 then (q == 26240567) else (q == 26354621)))))))) else (if q < 27839026 then (if q < 27202447 then (if q < 26666145 then (if q < 26520298 then (if q < 26434208 then (if q < 26410665 then (q == 26391109) else (q == 26410665)) else (if q < 26440997 then (q == 26434208) else (q == 26440997))) else (if q < 26656540 then (if q < 26611095 then (q == 26520298) else (q == 26611095)) else (if q < 26663874 then (q == 26656540) else (q == 26663874)))) else (if q < 26782541 then (if q < 26694255 then (if q < 26691810 then (q == 26666145) else (q == 26691810)) else (if q < 26759641 then (q == 26694255) else (q == 26759641))) else (if q < 27023793 then (if q < 26920271 then (q == 26782541) else (q == 26920271)) else (if q < 27140611 then (q == 27023793) else (if q < 27194592 then (q == 27140611) else (q == 27194592)))))) else (if q < 27423053 then (if q < 27327312 then (if q < 27277482 then (if q < 27249903 then (q == 27202447) else (q == 27249903)) else (if q < 27298829 then (q == 27277482) else (q == 27298829))) else (if q < 27335748 then (if q < 27328211 then (q == 27327312) else (q == 27328211)) else (if q < 27415647 then (q == 27335748) else (q == 27415647)))) else (if q < 27532686 then (if q < 27441790 then (if q < 27439345 then (q == 27423053) else (q == 27439345)) else (if q < 27530076 then (q == 27441790) else (q == 27530076))) else (if q < 27679164 then (if q < 27623483 then (q == 27532686) else (q == 27623483)) else (if q < 27702784 then (q == 27679164) else (if q < 27774931 then (q == 27702784) else (q == 27774931))))))) else (if q < 28509798 then (if q < 28111791 then (if q < 27942127 then (if q < 27856922 then (if q < 27846360 then (q == 27839026) else (q == 27846360)) else (if q < 27925116 then (q == 27856922) else (q == 27925116))) else (if q < 27997438 then (if q < 27965027 then (q == 27942127) else (q == 27965027)) else (if q < 28074847 then (q == 27997438) else (q == 28074847)))) else (if q < 28214835 then (if q < 28187359 then (if q < 28114062 then (q == 28111791) else (q == 28114062)) else (if q < 28207558 then (q == 28187359) else (q == 28207558))) else (if q < 28407988 then (if q < 28348136 then (q == 28214835) else (q == 28348136)) else (if q < 28426699 then (q == 28407988) else (if q < 28432389 then (q == 28426699) else (q == 28432389)))))) else (if q < 28859326 then (if q < 28715172 then (if q < 28607265 then (if q < 28545366 then (q == 28509798) else (q == 28545366)) else (if q < 28712562 then (q == 28607265) else (q == 28712562))) else (if q < 28778064 then (if q < 28722020 then (q == 28715172) else (q == 28722020)) else (if q < 28801607 then (q == 28778064) else (q == 28801607)))) else (if q < 28937504 then (if q < 28889707 then (if q < 28887262 then (q == 28859326) else (q == 28887262)) else (if q < 28934894 then (q == 28889707) else (q == 28934894))) else (if q < 29039408 then (if q < 28977993 then (q == 28937504) else (q == 28977993)) else (if q < 29090137 then (q == 29039408) else (if q < 29107602 then (q == 29090137) else (q == 29107602))))))))) else (if q < 32353530 then (if q < 30542689 then (if q < 29940731 then (if q < 29522764 then (if q < 29382638 then (if q < 29294277 then (if q < 29257333 then (q == 29179924) else (q == 29257333)) else (if q < 29369845 then (q == 29294277) else (q == 29369845))) else (if q < 29411121 then (if q < 29390044 then (q == 29382638) else (q == 29390044)) else (if q < 29445355 then (q == 29411121) else (q == 29445355)))) else (if q < 29590474 then (if q < 29530301 then (if q < 29525599 then (q == 29522764) else (q == 29525599)) else (if q < 29549142 then (q == 29530301) else (q == 29549142))) else (if q < 29644881 then (if q < 29619653 then (q == 29590474) else (q == 29619653)) else (if q < 29790452 then (q == 29644881) else (if q < 29874616 then (q == 29790452) else (q == 29874616)))))) else (if q < 30181826 then (if q < 30119990 then (if q < 30041812 then (if q < 29950184 then (q == 29940731) else (q == 29950184)) else (if q < 30117380 then (q == 30041812) else (q == 30117380))) else (if q < 30160479 then (if q < 30158656 then (q == 30119990) else (q == 30158656)) else (if q < 30169937 then (q == 30160479) else (q == 30169937)))) else (if q < 30382811 then (if q < 30298644 then (if q < 30206425 then (q == 30181826) else (q == 30206425)) else (if q < 30315127 then (q == 30298644) else (q == 30315127))) else (if q < 30395026 then (if q < 30392416 then (q == 30382811) else (q == 30392416)) else (if q < 30423509 then (q == 30395026) else (if q < 30537987 then (q == 30423509) else (q == 30537987))))))) else (if q < 31586644 then (if q < 30953119 then (if q < 30712787 then (if q < 30627841 then (if q < 30593607 then (q == 30542689) else (q == 30593607)) else (if q < 30705250 then (q == 30627841) else (q == 30705250))) else (if q < 30873220 then (if q < 30739919 then (q == 30712787) else (q == 30739919)) else (if q < 30917472 then (q == 30873220) else (q == 30917472)))) else (if q < 31123217 then (if q < 30973516 then (if q < 30953960 then (q == 30953119) else (q == 30953960)) else (if q < 30997059 then (q == 30973516) else (q == 30997059))) else (if q < 31173946 then (if q < 31171044 then (q == 31123217) else (q == 31171044)) else (if q < 31341142 then (q == 31173946) else (if q < 31565297 then (q == 31341142) else (q == 31565297)))))) else (if q < 31922405 then (if q < 31725175 then (if q < 31606573 then (if q < 31605995 then (q == 31586644) else (q == 31605995)) else (if q < 31703462 then (q == 31606573) else (q == 31703462))) else (if q < 31839434 then (if q < 31757443 then (q == 31725175) else (q == 31757443)) else (if q < 31840333 then (q == 31839434) else (q == 31840333)))) else (if q < 32135605 then (if q < 31985904 then (if q < 31979950 then (q == 31922405) else (q == 31979950)) else (if q < 32055706 then (q == 31985904) else (q == 32055706))) else (if q < 32186334 then (if q < 32144737 then (q == 32135605) else (q == 32144737)) else (if q < 32265635 then (q == 32186334) else (if q < 32315536 then (q == 32265635) else (q == 32315536)))))))) else (if q < 33836116 then (if q < 33138035 then (if q < 32618961 then (if q < 32504978 then (if q < 32401877 then (if q < 32390500 then (q == 32353530) else (q == 32390500)) else (if q < 32409211 then (q == 32401877) else (q == 32409211))) else (if q < 32527878 then (if q < 32509680 then (q == 32504978) else (q == 32509680)) else (if q < 32586969 then (q == 32527878) else (q == 32586969)))) else (if q < 32920110 then (if q < 32789059 then (if q < 32626498 then (q == 32618961) else (q == 32626498)) else (if q < 32823728 then (q == 32789059) else (q == 32823728))) else (if q < 33021920 then (if q < 32995240 then (q == 32920110) else (q == 32995240)) else (if q < 33063071 then (q == 33021920) else (if q < 33072649 then (q == 33063071) else (q == 33072649)))))) else (if q < 33572986 then (if q < 33278023 then (if q < 33256572 then (if q < 33162436 then (q == 33138035) else (q == 33162436)) else (if q < 33275413 then (q == 33256572) else (q == 33275413))) else (if q < 33427867 then (if q < 33327223 then (q == 33278023) else (q == 33327223)) else (if q < 33498022 then (q == 33427867) else (q == 33498022)))) else (if q < 33742775 then (if q < 33670453 then (if q < 33602259 then (q == 33572986) else (q == 33602259)) else (if q < 33692166 then (q == 33670453) else (q == 33692166))) else (if q < 33801447 then (if q < 33769455 then (q == 33742775) else (q == 33769455)) else (if q < 33808984 then (q == 33801447) else (if q < 33820184 then (q == 33808984) else (q == 33820184))))))) else (if q < 34593489 then (if q < 34153325 then (if q < 33952895 then (if q < 33923243 then (if q < 33857128 then (q == 33836116) else (q == 33857128)) else (if q < 33932696 then (q == 33923243) else (q == 33932696))) else (if q < 34034886 then (if q < 34006214 then (q == 33952895) else (q == 34006214)) else (if q < 34102596 then (q == 34034886) else (q == 34102596)))) else (if q < 34268960 then (if q < 34228546 then (if q < 34175402 then (q == 34153325) else (q == 34175402)) else (if q < 34245557 then (q == 34228546) else (q == 34245557))) else (if q < 34439058 then (if q < 34320521 then (q == 34268960) else (q == 34320521)) else (if q < 34510988 then (q == 34439058) else (if q < 34585952 then (q == 34510988) else (q == 34585952)))))) else (if q < 34935631 then (if q < 34680231 then (if q < 34610353 then (if q < 34604663 then (q == 34593489) else (q == 34604663)) else (if q < 34670778 then (q == 34610353) else (q == 34670778))) else (if q < 34722431 then (if q < 34682841 then (q == 34680231) else (q == 34682841)) else (if q < 34723330 then (q == 34722431) else (if q < 34855732 then (q == 34723330) else (q == 34855732))))) else (if q < 35190692 then (if q < 35105729 then (if q < 35018602 then (q == 34935631) else (q == 35018602)) else (if q < 35156458 then (q == 35105729) else (q == 35156458))) else (if q < 35240934 then (if q < 35217372 then (q == 35190692) else (q == 35217372)) else (if q < 35268101 then (q == 35240934) else (if q < 35275638 then (q == 35268101) else (q == 35275638))))))))))) else (if q < 49899831 then (if q < 41715640 then (if q < 38371835 then (if q < 36902622 then (if q < 36118695 then (if q < 35693474 then (if q < 35603267 then (if q < 35451446 then (if q < 35411032 then (q == 35357888) else (q == 35411032)) else (if q < 35469966 then (q == 35451446) else (q == 35469966))) else (if q < 35683166 then (if q < 35605877 then (q == 35603267) else (q == 35605877)) else (if q < 35686068 then (q == 35683166) else (q == 35686068)))) else (if q < 35853264 then (if q < 35775975 then (if q < 35768438 then (q == 35693474) else (q == 35768438)) else (if q < 35803107 then (q == 35775975) else (q == 35803107))) else (if q < 35904917 then (if q < 35903993 then (q == 35853264) else (q == 35903993)) else (if q < 36038218 then (q == 35904917) else (if q < 36118117 then (q == 36038218) else (q == 36118117)))))) else (if q < 36485256 then (if q < 36235951 then (if q < 36128148 then (if q < 36127249 then (q == 36118695) else (q == 36127249)) else (if q < 36168846 then (q == 36128148) else (q == 36168846))) else (if q < 36352769 then (if q < 36288026 then (q == 36235951) else (q == 36288026)) else (if q < 36423420 then (q == 36352769) else (q == 36423420)))) else (if q < 36785753 then (if q < 36652452 then (if q < 36618557 then (q == 36485256) else (q == 36618557)) else (if q < 36698456 then (q == 36652452) else (q == 36698456))) else (if q < 36806240 then (if q < 36788363 then (q == 36785753) else (q == 36788363)) else (if q < 36865652 then (q == 36806240) else (if q < 36874784 then (q == 36865652) else (q == 36874784))))))) else (if q < 37818628 then (if q < 37301181 then (if q < 37045583 then (if q < 36917883 then (if q < 36916381 then (q == 36902622) else (q == 36916381)) else (if q < 36985593 then (q == 36917883) else (q == 36985593))) else (if q < 37131083 then (if q < 37051184 then (q == 37045583) else (q == 37051184)) else (if q < 37207925 then (q == 37131083) else (q == 37207925)))) else (if q < 37535255 then (if q < 37351910 then (if q < 37309735 then (q == 37301181) else (q == 37309735)) else (if q < 37418437 then (q == 37351910) else (q == 37418437))) else (if q < 37584771 then (if q < 37553775 then (q == 37535255) else (q == 37553775)) else (if q < 37650157 then (q == 37584771) else (if q < 37725287 then (q == 37650157) else (q == 37725287)))))) else (if q < 38211058 then (if q < 38060873 then (if q < 37988726 then (if q < 37890074 then (q == 37818628) else (q == 37890074)) else (if q < 38057270 then (q == 37988726) else (q == 38057270))) else (if q < 38100369 then (if q < 38085108 then (q == 38060873) else (q == 38085108)) else (if q < 38135837 then (q == 38100369) else (q == 38135837)))) else (if q < 38313569 then (if q < 38233670 then (if q < 38228069 then (q == 38211058) else (q == 38228069)) else (if q < 38255017 then (q == 38233670) else (q == 38255017))) else (if q < 38322701 then (if q < 38319760 then (q == 38313569) else (q == 38319760)) else (if q < 38332306 then (q == 38322701) else (if q < 38364298 then (q == 38332306) else (q == 38364298)))))))) else (if q < 39973883 then (if q < 39173204 then (if q < 38808408 then (if q < 38569065 then (if q < 38493500 then (if q < 38390411 then (q == 38371835) else (q == 38390411)) else (if q < 38566163 then (q == 38493500) else (q == 38566163))) else (if q < 38693930 then (if q < 38665447 then (q == 38569065) else (q == 38665447)) else (if q < 38736261 then (q == 38693930) else (q == 38736261)))) else (if q < 38958593 then (if q < 38832643 then (if q < 38813110 then (q == 38808408) else (q == 38813110)) else (if q < 38883372 then (q == 38832643) else (q == 38883372))) else (if q < 39001692 then (if q < 39001114 then (q == 38958593) else (q == 39001114)) else (if q < 39001909 then (q == 39001692) else (if q < 39098074 then (q == 39001909) else (q == 39098074)))))) else (if q < 39581453 then (if q < 39393544 then (if q < 39241035 then (if q < 39223446 then (q == 39173204) else (q == 39223446)) else (if q < 39332148 then (q == 39241035) else (q == 39332148))) else (if q < 39502246 then (if q < 39441465 then (q == 39393544) else (q == 39441465)) else (if q < 39505187 then (q == 39502246) else (q == 39505187)))) else (if q < 39780223 then (if q < 39675986 then (if q < 39668580 then (q == 39581453) else (q == 39668580)) else (if q < 39748649 then (q == 39675986) else (q == 39748649))) else (if q < 39876416 then (if q < 39785619 then (q == 39780223) else (q == 39785619)) else (if q < 39920739 then (q == 39876416) else (if q < 39970981 then (q == 39920739) else (q == 39970981))))))) else (if q < 40601069 then (if q < 40331289 then (if q < 40141079 then (if q < 40014080 then (if q < 39995596 then (q == 39973883) else (q == 39995596)) else (if q < 40014297 then (q == 40014080) else (q == 40014297))) else (if q < 40256325 then (if q < 40184178 then (q == 40141079) else (q == 40184178)) else (if q < 40280560 then (q == 40256325) else (q == 40280560)))) else (if q < 40416115 then (if q < 40405932 then (if q < 40338826 then (q == 40331289) else (q == 40338826)) else (if q < 40406510 then (q == 40405932) else (q == 40406510))) else (if q < 40467768 then (if q < 40423521 then (q == 40416115) else (q == 40423521)) else (if q < 40514634 then (q == 40467768) else (if q < 40533154 then (q == 40514634) else (q == 40533154)))))) else (if q < 41190437 then (if q < 40896919 then (if q < 40680968 then (if q < 40623951 then (q == 40601069) else (q == 40623951)) else (if q < 40889382 then (q == 40680968) else (q == 40889382))) else (if q < 40986271 then (if q < 40968105 then (q == 40896919) else (q == 40968105)) else (if q < 41153467 then (q == 40986271) else (q == 41153467)))) else (if q < 41351214 then (if q < 41215303 then (if q < 41196566 then (q == 41190437) else (q == 41196566)) else (if q < 41348604 then (q == 41215303) else (q == 41348604))) else (if q < 41428503 then (if q < 41418898 then (q == 41351214) else (q == 41418898)) else (if q < 41548444 then (q == 41428503) else (if q < 41588996 then (q == 41548444) else (q == 41588996))))))))) else (if q < 45759417 then (if q < 43953587 then (if q < 42790920 then (if q < 42079405 then (if q < 41937972 then (if q < 41872586 then (if q < 41864032 then (q == 41715640) else (q == 41864032)) else (if q < 41909307 then (q == 41872586) else (q == 41909307))) else (if q < 41981288 then (if q < 41981071 then (q == 41937972) else (q == 41981071)) else (if q < 42071868 then (q == 41981288) else (q == 42071868)))) else (if q < 42551577 then (if q < 42372923 then (if q < 42098106 then (q == 42079405) else (q == 42098106)) else (if q < 42539381 then (q == 42372923) else (q == 42539381))) else (if q < 42620121 then (if q < 42601384 then (q == 42551577) else (q == 42601384)) else (if q < 42647959 then (q == 42620121) else (if q < 42663220 then (q == 42647959) else (q == 42663220)))))) else (if q < 43206052 then (if q < 42953262 then (if q < 42796521 then (if q < 42795622 then (q == 42790920) else (q == 42795622)) else (if q < 42876420 then (q == 42796521) else (q == 42876420))) else (if q < 43120458 then (if q < 43091793 then (q == 42953262) else (q == 43091793)) else (if q < 43163557 then (q == 43120458) else (q == 43163557)))) else (if q < 43423977 then (if q < 43385889 then (if q < 43299112 then (q == 43206052) else (q == 43299112)) else (if q < 43395494 then (q == 43385889) else (q == 43395494))) else (if q < 43563965 then (if q < 43543157 then (q == 43423977) else (q == 43543157)) else (if q < 43721867 then (q == 43563965) else (if q < 43876298 then (q == 43721867) else (q == 43876298))))))) else (if q < 44843411 then (if q < 44388538 then (if q < 44068038 then (if q < 43978108 then (if q < 43956395 then (q == 43953587) else (q == 43956395)) else (if q < 44065097 then (q == 43978108) else (q == 44065097))) else (if q < 44292659 then (if q < 44238837 then (q == 44068038) else (q == 44238837)) else (if q < 44311500 then (q == 44292659) else (q == 44311500)))) else (if q < 44606463 then (if q < 44558447 then (if q < 44439267 then (q == 44388538) else (q == 44439267)) else (if q < 44568375 then (q == 44558447) else (q == 44568375))) else (if q < 44703930 then (if q < 44623190 then (q == 44606463) else (q == 44623190)) else (if q < 44725643 then (q == 44703930) else (if q < 44747029 then (q == 44725643) else (q == 44747029)))))) else (if q < 45136073 then (if q < 44986372 then (if q < 44879431 then (if q < 44871894 then (q == 44843411) else (q == 44871894)) else (if q < 44968783 then (q == 44879431) else (q == 44968783))) else (if q < 45058784 then (if q < 44991074 then (q == 44986372) else (q == 44991074)) else (if q < 45077485 then (q == 45058784) else (q == 45077485)))) else (if q < 45530956 then (if q < 45401504 then (if q < 45186802 then (q == 45136073) else (q == 45186802)) else (if q < 45475145 then (q == 45401504) else (q == 45475145))) else (if q < 45626966 then (if q < 45619429 then (q == 45530956) else (q == 45619429)) else (if q < 45635578 then (q == 45626966) else (if q < 45716318 then (q == 45635578) else (q == 45716318)))))))) else (if q < 47858810 then (if q < 46818064 then (if q < 46259650 then (if q < 46061917 then (if q < 45891819 then (if q < 45805676 then (q == 45759417) else (q == 45805676)) else (if q < 46054380 then (q == 45891819) else (q == 46054380))) else (if q < 46151847 then (if q < 46089049 then (q == 46061917) else (q == 46089049)) else (if q < 46173560 then (q == 46151847) else (q == 46173560)))) else (if q < 46634719 then (if q < 46521893 then (if q < 46278491 then (q == 46259650) else (q == 46278491)) else (if q < 46583990 then (q == 46521893) else (q == 46583990))) else (if q < 46642256 then (if q < 46639354 then (q == 46634719) else (q == 46639354)) else (if q < 46801915 then (q == 46642256) else (if q < 46809452 then (q == 46801915) else (q == 46809452)))))) else (if q < 47272038 then (if q < 47074883 then (if q < 46935774 then (if q < 46836584 then (q == 46818064) else (q == 46836584)) else (if q < 47074305 then (q == 46935774) else (q == 47074305))) else (if q < 47269428 then (if q < 47164235 then (q == 47074883) else (q == 47164235)) else (if q < 47271535 then (q == 47269428) else (q == 47271535)))) else (if q < 47654644 then (if q < 47493867 then (if q < 47442136 then (q == 47272038) else (q == 47442136)) else (if q < 47602569 then (q == 47493867) else (q == 47602569))) else (if q < 47704379 then (if q < 47683309 then (q == 47654644) else (q == 47683309)) else (if q < 47726408 then (q == 47704379) else (if q < 47821840 then (q == 47726408) else (q == 47821840))))))) else (if q < 49041296 then (if q < 48451914 then (if q < 48241402 then (if q < 48019070 then (if q < 47936099 then (q == 47858810) else (q == 47936099)) else (if q < 48087271 then (q == 48019070) else (q == 48087271))) else (if q < 48284501 then (if q < 48257369 then (q == 48241402) else (q == 48257369)) else (if q < 48284718 then (q == 48284501) else (q == 48284718)))) else (if q < 48606345 then (if q < 48540959 then (if q < 48454524 then (q == 48451914) else (q == 48454524)) else (if q < 48605702 then (q == 48540959) else (q == 48605702))) else (if q < 48717345 then (if q < 48676353 then (q == 48606345) else (q == 48676353)) else (if q < 48785055 then (q == 48717345) else (if q < 48951389 then (q == 48785055) else (q == 48951389)))))) else (if q < 49384016 then (if q < 49269757 then (if q < 49131226 then (if q < 49118585 then (q == 49041296) else (q == 49118585)) else (if q < 49169314 then (q == 49131226) else (q == 49169314))) else (if q < 49353237 then (if q < 49288494 then (q == 49269757) else (q == 49288494)) else (if q < 49355847 then (q == 49353237) else (q == 49355847)))) else (if q < 49621635 then (if q < 49466987 then (if q < 49423888 then (q == 49384016) else (q == 49423888)) else (if q < 49618090 then (q == 49466987) else (q == 49618090))) else (if q < 49698924 then (if q < 49689319 then (q == 49621635) else (q == 49689319)) else (if q < 49788188 then (q == 49698924) else (if q < 49788831 then (q == 49788188) else (q == 49788831)))))))))) else (if q < 61608780 then (if q < 55101184 then (if q < 52384691 then (if q < 51236748 then (if q < 50566502 then (if q < 50365625 then (if q < 50054262 then (if q < 50037996 then (q == 49899831) else (q == 50037996)) else (if q < 50131551 then (q == 50054262) else (q == 50131551))) else (if q < 50535723 then (if q < 50368527 then (q == 50365625) else (q == 50368527)) else (if q < 50538333 then (q == 50535723) else (q == 50538333)))) else (if q < 50800576 then (if q < 50624768 then (if q < 50617231 then (q == 50566502) else (q == 50617231)) else (if q < 50736411 then (q == 50624768) else (q == 50736411))) else (if q < 50819096 then (if q < 50801154 then (q == 50800576) else (q == 50801154)) else (if q < 50871805 then (q == 50819096) else (if q < 51146841 then (q == 50871805) else (q == 51146841)))))) else (if q < 51813542 then (if q < 51380915 then (if q < 51364766 then (if q < 51314037 then (q == 51236748) else (q == 51314037)) else (if q < 51372303 then (q == 51364766) else (q == 51372303))) else (if q < 51585081 then (if q < 51548111 then (q == 51380915) else (q == 51548111)) else (if q < 51637156 then (q == 51585081) else (q == 51637156)))) else (if q < 52004987 then (if q < 51983640 then (if q < 51834386 then (q == 51813542) else (q == 51834386)) else (if q < 52001582 then (q == 51983640) else (q == 52001582))) else (if q < 52267013 then (if q < 52223914 then (q == 52004987) else (q == 52223914)) else (if q < 52267230 then (q == 52267013) else (if q < 52332616 then (q == 52267230) else (q == 52332616))))))) else (if q < 53681436 then (if q < 53017375 then (if q < 52820220 then (if q < 52581921 then (if q < 52563080 then (q == 52384691) else (q == 52563080)) else (if q < 52767567 then (q == 52581921) else (q == 52767567))) else (if q < 53014548 then (if q < 52996028 then (q == 52820220) else (q == 52996028)) else (if q < 53014765 then (q == 53014548) else (q == 53014765)))) else (if q < 53449499 then (if q < 53347906 then (if q < 53239204 then (q == 53017375) else (q == 53239204)) else (if q < 53406400 then (q == 53347906) else (q == 53406400))) else (if q < 53575468 then (if q < 53515102 then (q == 53449499) else (q == 53515102)) else (if q < 53604147 then (q == 53575468) else (if q < 53671831 then (q == 53604147) else (q == 53671831)))))) else (if q < 54351039 then (if q < 53986739 then (if q < 53780533 then (if q < 53745566 then (q == 53681436) else (q == 53745566)) else (if q < 53832608 then (q == 53780533) else (q == 53832608))) else (if q < 54162240 then (if q < 54029838 then (q == 53986739) else (q == 54029838)) else (if q < 54197034 then (q == 54162240) else (q == 54197034)))) else (if q < 54757954 then (if q < 54419366 then (if q < 54351682 then (q == 54351039) else (q == 54351682)) else (if q < 54462682 then (q == 54419366) else (q == 54462682))) else (if q < 54909775 then (if q < 54854317 then (q == 54757954) else (q == 54854317)) else (if q < 54963019 then (q == 54909775) else (if q < 55098574 then (q == 54963019) else (q == 55098574)))))))) else (if q < 58740466 then (if q < 56841763 then (if q < 55799599 then (if q < 55434656 then (if q < 55344726 then (if q < 55129353 then (q == 55101184) else (q == 55129353)) else (if q < 55363427 then (q == 55344726) else (q == 55363427))) else (if q < 55601852 then (if q < 55542459 then (q == 55434656) else (q == 55542459)) else (if q < 55659277 then (q == 55601852) else (q == 55659277)))) else (if q < 56357692 then (if q < 56092261 then (if q < 55876888 then (q == 55799599) else (q == 55876888)) else (if q < 56110962 then (q == 56092261) else (q == 56110962))) else (if q < 56546491 then (if q < 56545592 then (q == 56357692) else (q == 56545592)) else (if q < 56564433 then (q == 56546491) else (if q < 56724945 then (q == 56564433) else (q == 56724945)))))) else (if q < 57888511 then (if q < 57557980 then (if q < 57330418 then (if q < 57293127 then (q == 56841763) else (q == 57293127)) else (if q < 57540178 then (q == 57330418) else (q == 57540178))) else (if q < 57626268 then (if q < 57558879 then (q == 57557980) else (q == 57558879)) else (if q < 57728078 then (q == 57626268) else (q == 57728078)))) else (if q < 58305515 then (if q < 58012350 then (if q < 57969251 then (q == 57888511) else (q == 57969251)) else (if q < 58077953 then (q == 58012350) else (q == 58077953))) else (if q < 58475613 then (if q < 58308417 then (q == 58305515) else (q == 58308417)) else (if q < 58636046 then (q == 58475613) else (if q < 58638656 then (q == 58636046) else (q == 58638656))))))) else (if q < 60074773 then (if q < 59488001 then (if q < 58892287 then (if q < 58759885 then (if q < 58741044 then (q == 58740466) else (q == 58741044)) else (if q < 58808754 then (q == 58759885) else (q == 58808754))) else (if q < 59320805 then (if q < 59070997 then (q == 58892287) else (q == 59070997)) else (if q < 59417168 then (q == 59320805) else (q == 59417168)))) else (if q < 59753432 then (if q < 59525870 then (if q < 59524971 then (q == 59488001) else (q == 59524971)) else (if q < 59641789 then (q == 59525870) else (q == 59641789))) else (if q < 59821142 then (if q < 59818532 then (q == 59753432) else (q == 59818532)) else (if q < 59907577 then (q == 59821142) else (if q < 59923530 then (q == 59907577) else (q == 59923530)))))) else (if q < 60824275 then (if q < 60340204 then (if q < 60164703 then (if q < 60083963 then (q == 60074773) else (q == 60083963)) else (if q < 60272506 then (q == 60164703) else (q == 60272506))) else (if q < 60655112 then (if q < 60389324 then (q == 60340204) else (q == 60389324)) else (if q < 60707457 then (q == 60655112) else (q == 60707457)))) else (if q < 61287796 then (if q < 61087739 then (if q < 60935918 then (q == 60824275) else (q == 60935918)) else (if q < 61266449 then (q == 61087739) else (q == 61266449))) else (if q < 61454992 then (if q < 61404614 then (q == 61287796) else (q == 61404614)) else (if q < 61522690 then (q == 61454992) else (if q < 61571810 then (q == 61522690) else (q == 61571810))))))))) else (if q < 70854619 then (if q < 65498769 then (if q < 63633848 then (if q < 62621168 then (if q < 62270225 then (if q < 61837241 then (if q < 61720423 then (q == 61608780) else (q == 61720423)) else (if q < 62103029 then (q == 61837241) else (q == 62103029))) else (if q < 62356315 then (if q < 62290929 then (q == 62270225) else (q == 62290929)) else (if q < 62618558 then (q == 62356315) else (q == 62618558)))) else (if q < 63038464 then (if q < 62902909 then (if q < 62791266 then (q == 62621168) else (q == 62791266)) else (if q < 63019727 then (q == 62902909) else (q == 63019727))) else (if q < 63368703 then (if q < 63303317 then (q == 63038464) else (q == 63303317)) else (if q < 63371605 then (q == 63368703) else (if q < 63538801 then (q == 63371605) else (q == 63538801)))))) else (if q < 64486381 then (if q < 64050852 then (if q < 63803654 then (if q < 63801044 then (q == 63633848) else (q == 63801044)) else (if q < 63804232 then (q == 63803654) else (q == 63804232))) else (if q < 64381383 then (if q < 64066475 then (q == 64050852) else (q == 64066475)) else (if q < 64383993 then (q == 64381383) else (q == 64383993)))) else (if q < 64816620 then (if q < 64637624 then (if q < 64551189 then (q == 64486381) else (q == 64551189)) else (if q < 64814010 then (q == 64637624) else (q == 64814010))) else (if q < 65248961 then (if q < 64986718 then (q == 64816620) else (q == 64986718)) else (if q < 65270308 then (q == 65248961) else (if q < 65387126 then (q == 65270308) else (q == 65387126))))))) else (if q < 68101652 then (if q < 66575936 then (if q < 65999106 then (if q < 65829300 then (if q < 65828401 then (q == 65498769) else (q == 65828401)) else (if q < 65996496 then (q == 65829300) else (q == 65996496))) else (if q < 66085541 then (if q < 66017843 then (q == 65999106) else (q == 66017843)) else (if q < 66134661 then (q == 66085541) else (q == 66134661)))) else (if q < 67465760 then (if q < 67010887 then (if q < 66833076 then (q == 66575936) else (q == 66833076)) else (if q < 67354117 then (q == 67010887) else (q == 67354117))) else (if q < 67758422 then (if q < 67582578 then (q == 67465760) else (q == 67582578)) else (if q < 67912210 then (q == 67758422) else (if q < 68023853 then (q == 67912210) else (q == 68023853)))))) else (if q < 69549569 then (if q < 68924598 then (if q < 68366505 then (if q < 68363895 then (q == 68101652) else (q == 68363895)) else (if q < 68659745 then (q == 68366505) else (q == 68659745))) else (if q < 69114040 then (if q < 69094696 then (q == 68924598) else (q == 69094696)) else (if q < 69206339 then (q == 69114040) else (q == 69206339)))) else (if q < 70107084 then (if q < 69811812 then (if q < 69672133 then (q == 69549569) else (q == 69672133)) else (if q < 69842231 then (q == 69811812) else (q == 69842231))) else (if q < 70558448 then (if q < 70107662 then (q == 70107084) else (q == 70107662)) else (if q < 70559347 then (q == 70558448) else (if q < 70561957 then (q == 70559347) else (q == 70561957)))))))) else (if q < 76285048 then (if q < 73657547 then (if q < 72074075 then (if q < 71573738 then (if q < 71120050 then (if q < 70891589 then (q == 70854619) else (q == 70891589)) else (if q < 71290148 then (q == 71120050) else (q == 71290148))) else (if q < 71740934 then (if q < 71639124 then (q == 71573738) else (q == 71639124)) else (if q < 72006365 then (q == 71740934) else (q == 72006365)))) else (if q < 72753900 then (if q < 72321273 then (if q < 72302536 then (q == 72074075) else (q == 72302536)) else (if q < 72642257 then (q == 72321273) else (q == 72642257))) else (if q < 73087041 then (if q < 72821610 then (q == 72753900) else (q == 72821610)) else (if q < 73188851 then (q == 73087041) else (if q < 73654645 then (q == 73188851) else (q == 73654645)))))) else (if q < 74837131 then (if q < 74090174 then (if q < 73824743 then (if q < 73769190 then (q == 73657547) else (q == 73769190)) else (if q < 73936386 then (q == 73824743) else (q == 73936386))) else (if q < 74405082 then (if q < 74269527 then (q == 74090174) else (q == 74269527)) else (if q < 74669935 then (q == 74405082) else (q == 74669935)))) else (if q < 75417470 then (if q < 75102562 then (if q < 74837709 then (q == 74837131) else (q == 74837709)) else (if q < 75272660 then (q == 75102562) else (q == 75272660))) else (if q < 75850097 then (if q < 75621636 then (q == 75417470) else (q == 75621636)) else (if q < 75852999 then (q == 75850097) else (if q < 76020195 then (q == 75852999) else (q == 76020195))))))) else (if q < 80583046 then (if q < 77751702 then (if q < 76865387 then (if q < 76636926 then (if q < 76303785 then (q == 76285048) else (q == 76303785)) else (if q < 76804122 then (q == 76636926) else (q == 76804122))) else (if q < 77069553 then (if q < 77032583 then (q == 76865387) else (q == 77032583)) else (if q < 77384461 then (q == 77069553) else (q == 77384461)))) else (if q < 78499237 then (if q < 78252039 then (if q < 77817088 then (q == 77751702) else (q == 77817088)) else (if q < 78387594 then (q == 78252039) else (q == 78387594))) else (if q < 78999574 then (if q < 78832378 then (q == 78499237) else (q == 78832378)) else (if q < 79399982 then (q == 78999574) else (if q < 79835511 then (q == 79399982) else (q == 79835511)))))) else (if q < 84120518 then (if q < 81925066 then (if q < 81366973 then (if q < 80847899 then (q == 80583046) else (q == 80847899)) else (if q < 81595434 then (q == 81366973) else (q == 81595434))) else (if q < 83107552 then (if q < 82814890 then (q == 81925066) else (q == 82814890)) else (if q < 83372983 then (q == 83107552) else (if q < 83562425 then (q == 83372983) else (q == 83562425))))) else (if q < 88103030 then (if q < 85303004 then (if q < 84555469 then (q == 84120518) else (q == 84555469)) else (if q < 87670403 then (q == 85303004) else (q == 87670403))) else (if q < 89285516 then (if q < 89118320 then (q == 88103030) else (q == 89118320)) else (if q < 89865855 then (q == 89285516) else (if q < 93848367 then (q == 89865855) else (q == 93848367))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 243357760 14352635 hit3) (upCost.drop 0) 3 89311088 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 17) 2 93848367 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 17) 1 74316414 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 16) 2 93848367 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 17) 2 93848367 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 17) 2 93848367 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 16) 1 74615933 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 15) 2 93848367 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 16) 2 93848367 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 16) 2 93848367 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 15) 1 75107386 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 14) 2 93848367 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 15) 2 93848367 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 15) 2 93848367 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 14) 1 75652722 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 13) 2 93848367 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 14) 2 93848367 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 14) 2 93848367 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 13) 1 75847128 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 12) 2 93848367 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 13) 2 93848367 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 13) 2 93848367 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 12) 1 76920379 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 11) 2 93848367 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 12) 2 93848367 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 12) 2 93848367 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 11) 1 77156315 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 10) 2 93848367 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 11) 2 93848367 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 11) 2 93848367 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 10) 1 77650692 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 9) 2 93848367 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 10) 2 93848367 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 10) 2 93848367 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 9) 1 77909445 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 8) 2 93848367 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 9) 2 93848367 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 9) 2 93848367 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 8) 1 79633946 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 7) 2 93848367 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 8) 2 93848367 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 8) 2 93848367 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 7) 1 81679171 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 6) 2 93848367 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 7) 2 93848367 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 7) 2 93848367 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 6) 1 82438606 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 5) 2 93848367 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 6) 2 93848367 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 6) 2 93848367 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 5) 1 82833692 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 4) 2 93848367 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 5) 2 93848367 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 5) 2 93848367 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 4) 1 83655513 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 3) 2 93848367 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 4) 2 93848367 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 4) 2 93848367 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 3) 1 84970151 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 2) 2 93848367 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 3) 2 93848367 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 3) 2 93848367 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 2) 1 85430959 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk32 : scan (hit3) (downCost.drop 1) 2 93848367 0 = false := by
  change scan (hit3) (8417408 :: downCost.drop 2) 2 93848367 0 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 2) 2 93848367 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk33 : scan (hit3) (downCost.drop 1) 1 87913140 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 2 93848367 0 = false := by
  change scan (hit3) (5935227 :: downCost.drop 1) 2 93848367 0 = false
  exact scan_reassemble (hit3) 5935227 (downCost.drop 1) 2 93848367 0
    (by decide) (by decide) down3Chunk32 down3Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 243357760 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 243357760 103663723 2 3 14352635 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([5935227,8417408] : List ℕ).toFinset downCost.toFinset 2 8417408 14352635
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
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := SparseExchangePoints.answer
