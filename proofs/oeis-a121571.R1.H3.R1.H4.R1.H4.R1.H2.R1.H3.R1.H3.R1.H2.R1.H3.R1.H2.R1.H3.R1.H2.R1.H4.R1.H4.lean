import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 239717577+90030104 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 43543522 then (if q < 38520208 then (if q < 36311817 then (if q < 35310365 then (if q < 34966201 then (if q < 34742761 then (if q < 34677579 then (if q < 34634059 then (if q < 34633327 then (q == 34593854) else (q == 34633327)) else (if q < 34664869 then (q == 34634059) else (if q < 34670134 then (q == 34664869) else (q == 34670134)))) else (if q < 34702887 then (if q < 34695521 then (q == 34677579) else (q == 34695521)) else (if q < 34705497 then (q == 34702887) else (if q < 34712657 then (q == 34705497) else (q == 34712657))))) else (if q < 34889568 then (if q < 34780355 then (if q < 34773571 then (q == 34742761) else (q == 34773571)) else (if q < 34856232 then (q == 34780355) else (if q < 34866122 then (q == 34856232) else (q == 34866122)))) else (if q < 34933820 then (if q < 34927326 then (q == 34889568) else (q == 34927326)) else (if q < 34938688 then (q == 34933820) else (if q < 34952595 then (q == 34938688) else (q == 34952595)))))) else (if q < 35078932 then (if q < 35029812 then (if q < 34974900 then (if q < 34966857 then (q == 34966201) else (q == 34966857)) else (if q < 34977510 then (q == 34974900) else (if q < 34999002 then (q == 34977510) else (q == 34999002)))) else (if q < 35048122 then (if q < 35036028 then (q == 35029812) else (q == 35036028)) else (if q < 35061297 then (q == 35048122) else (if q < 35076291 then (q == 35061297) else (q == 35076291))))) else (if q < 35231054 then (if q < 35128365 then (if q < 35107101 then (q == 35078932) else (q == 35107101)) else (if q < 35130975 then (q == 35128365) else (if q < 35200931 then (q == 35130975) else (q == 35200931)))) else (if q < 35291761 then (if q < 35272160 then (q == 35231054) else (q == 35272160)) else (if q < 35292269 then (q == 35291761) else (if q < 35308041 then (q == 35292269) else (q == 35308041))))))) else (if q < 35776704 then (if q < 35536502 then (if q < 35412404 then (if q < 35341389 then (if q < 35341175 then (q == 35310365) else (q == 35341175)) else (if q < 35369558 then (q == 35341389) else (if q < 35381594 then (q == 35369558) else (q == 35381594)))) else (if q < 35443004 then (if q < 35436119 then (q == 35412404) else (q == 35436119)) else (if q < 35461506 then (q == 35443004) else (if q < 35527890 then (q == 35461506) else (q == 35527890))))) else (if q < 35681355 then (if q < 35636460 then (if q < 35603632 then (q == 35536502) else (q == 35603632)) else (if q < 35637103 then (q == 35636460) else (if q < 35674861 then (q == 35637103) else (q == 35674861)))) else (if q < 35725045 then (if q < 35689967 then (q == 35681355) else (q == 35689967)) else (if q < 35745894 then (q == 35725045) else (if q < 35746537 then (q == 35745894) else (q == 35746537)))))) else (if q < 36055576 then (if q < 35946874 then (if q < 35792743 then (if q < 35777347 then (q == 35776704) else (q == 35777347)) else (if q < 35878510 then (q == 35792743) else (if q < 35946208 then (q == 35878510) else (q == 35946208)))) else (if q < 35989973 then (if q < 35978589 then (q == 35946874) else (q == 35978589)) else (if q < 36039161 then (q == 35989973) else (if q < 36039804 then (q == 36039161) else (q == 36039804))))) else (if q < 36160574 then (if q < 36075688 then (if q < 36074952 then (q == 36055576) else (q == 36074952)) else (if q < 36100339 then (q == 36075688) else (if q < 36143438 then (q == 36100339) else (q == 36143438)))) else (if q < 36192506 then (if q < 36183654 then (q == 36160574) else (q == 36183654)) else (if q < 36209041 then (q == 36192506) else (if q < 36304149 then (q == 36209041) else (q == 36304149)))))))) else (if q < 37396383 then (if q < 36789306 then (if q < 36526849 then (if q < 36422817 then (if q < 36383995 then (if q < 36314039 then (q == 36311817) else (q == 36314039)) else (if q < 36386605 then (q == 36383995) else (if q < 36414118 then (q == 36386605) else (q == 36414118)))) else (if q < 36493429 then (if q < 36465282 then (q == 36422817) else (q == 36465282)) else (if q < 36496039 then (q == 36493429) else (if q < 36524239 then (q == 36496039) else (q == 36524239))))) else (if q < 36693743 then (if q < 36565361 then (if q < 36540278 then (q == 36526849) else (q == 36540278)) else (if q < 36576282 then (q == 36565361) else (if q < 36648848 then (q == 36576282) else (q == 36648848)))) else (if q < 36758282 then (if q < 36737508 then (q == 36693743) else (q == 36737508)) else (if q < 36786696 then (q == 36758282) else (if q < 36789092 then (q == 36786696) else (q == 36789092)))))) else (if q < 37172962 then (if q < 37051549 then (if q < 36890921 then (if q < 36823223 then (q == 36789306) else (q == 36823223)) else (if q < 36890973 then (q == 36890921) else (if q < 36940041 then (q == 36890973) else (q == 36940041)))) else (if q < 37061319 then (if q < 37058709 then (q == 37051549) else (q == 37058709)) else (if q < 37167922 then (q == 37061319) else (if q < 37170352 then (q == 37167922) else (q == 37170352))))) else (if q < 37308166 then (if q < 37212174 then (if q < 37198045 then (q == 37172962) else (q == 37198045)) else (if q < 37214784 then (q == 37212174) else (if q < 37277356 then (q == 37214784) else (q == 37277356)))) else (if q < 37323817 then (if q < 37314863 then (q == 37308166) else (q == 37314863)) else (if q < 37326427 then (q == 37323817) else (if q < 37394791 then (q == 37326427) else (q == 37394791))))))) else (if q < 37945580 then (if q < 37638456 then (if q < 37507820 then (if q < 37426506 then (if q < 37398386 then (q == 37396383) else (q == 37398386)) else (if q < 37503493 then (q == 37426506) else (if q < 37505817 then (q == 37503493) else (q == 37505817)))) else (if q < 37538630 then (if q < 37536627 then (q == 37507820) else (q == 37536627)) else (if q < 37548256 then (q == 37538630) else (if q < 37570623 then (q == 37548256) else (q == 37570623))))) else (if q < 37808854 then (if q < 37759734 then (if q < 37656958 then (q == 37638456) else (q == 37656958)) else (if q < 37799084 then (q == 37759734) else (if q < 37801087 then (q == 37799084) else (q == 37801087)))) else (if q < 37837023 then (if q < 37826356 then (q == 37808854) else (q == 37826356)) else (if q < 37849854 then (q == 37837023) else (if q < 37913199 then (q == 37849854) else (q == 37913199)))))) else (if q < 38159497 then (if q < 38013278 then (if q < 37962319 then (if q < 37959288 then (q == 37945580) else (q == 37959288)) else (if q < 37990098 then (q == 37962319) else (if q < 37990488 then (q == 37990098) else (q == 37990488)))) else (if q < 38071097 then (if q < 38062398 then (q == 38013278) else (q == 38062398)) else (if q < 38142326 then (q == 38071097) else (if q < 38145921 then (q == 38142326) else (q == 38145921))))) else (if q < 38286165 then (if q < 38252555 then (if q < 38224562 then (q == 38159497) else (q == 38224562)) else (if q < 38255355 then (q == 38252555) else (if q < 38271140 then (q == 38255355) else (q == 38271140)))) else (if q < 38410774 then (if q < 38295791 then (q == 38286165) else (if q < 38387958 then (q == 38295791) else (q == 38387958))) else (if q < 38506626 then (q == 38410774) else (if q < 38507269 then (q == 38506626) else (q == 38507269))))))))) else (if q < 41041777 then (if q < 39745081 then (if q < 39267743 then (if q < 38838744 then (if q < 38660734 then (if q < 38551018 then (if q < 38548622 then (q == 38520208) else (q == 38548622)) else (if q < 38615839 then (q == 38551018) else (if q < 38660091 then (q == 38615839) else (q == 38660091)))) else (if q < 38756083 then (if q < 38725273 then (q == 38660734) else (q == 38725273)) else (if q < 38760813 then (q == 38756083) else (if q < 38813475 then (q == 38760813) else (q == 38813475))))) else (if q < 39169275 then (if q < 38948713 then (if q < 38907032 then (q == 38838744) else (q == 38907032)) else (if q < 39018540 then (q == 38948713) else (if q < 39158309 then (q == 39018540) else (q == 39158309)))) else (if q < 39254161 then (if q < 39171885 then (q == 39169275) else (q == 39171885)) else (if q < 39254672 then (q == 39254161) else (if q < 39256771 then (q == 39254672) else (q == 39256771)))))) else (if q < 39472808 then (if q < 39364106 then (if q < 39281854 then (if q < 39274273 then (q == 39267743) else (q == 39274273)) else (if q < 39298553 then (q == 39281854) else (if q < 39363374 then (q == 39298553) else (q == 39363374)))) else (if q < 39394916 then (if q < 39393497 then (q == 39364106) else (q == 39393497)) else (if q < 39407626 then (q == 39394916) else (if q < 39410236 then (q == 39407626) else (q == 39410236))))) else (if q < 39593838 then (if q < 39510315 then (if q < 39503618 then (q == 39472808) else (q == 39503618)) else (if q < 39519014 then (q == 39510315) else (if q < 39561010 then (q == 39519014) else (q == 39561010)))) else (if q < 39672479 then (if q < 39657373 then (q == 39593838) else (q == 39657373)) else (if q < 39703272 then (q == 39672479) else (if q < 39734082 then (q == 39703272) else (q == 39734082))))))) else (if q < 40420014 then (if q < 40147782 then (if q < 39961101 then (if q < 39854515 then (if q < 39766075 then (q == 39745081) else (q == 39766075)) else (if q < 39885325 then (q == 39854515) else (if q < 39919420 then (q == 39885325) else (q == 39919420)))) else (if q < 40021808 then (if q < 39996539 then (q == 39961101) else (q == 39996539)) else (if q < 40029389 then (q == 40021808) else (if q < 40038088 then (q == 40029389) else (q == 40038088))))) else (if q < 40291632 then (if q < 40266549 then (if q < 40191553 then (q == 40147782) else (q == 40191553)) else (if q < 40268552 then (q == 40266549) else (if q < 40286661 then (q == 40268552) else (q == 40286661)))) else (if q < 40354949 then (if q < 40294242 then (q == 40291632) else (q == 40294242)) else (if q < 40377765 then (q == 40354949) else (if q < 40396630 then (q == 40377765) else (q == 40396630)))))) else (if q < 40720020 then (if q < 40604017 then (if q < 40487199 then (if q < 40422017 then (q == 40420014) else (q == 40422017)) else (if q < 40494583 then (q == 40487199) else (if q < 40518009 then (q == 40494583) else (q == 40518009)))) else (if q < 40617192 then (if q < 40606226 then (q == 40604017) else (q == 40606226)) else (if q < 40634827 then (q == 40617192) else (if q < 40715660 then (q == 40634827) else (q == 40715660))))) else (if q < 40897284 then (if q < 40780466 then (if q < 40746470 then (q == 40720020) else (q == 40746470)) else (if q < 40805735 then (q == 40780466) else (if q < 40873485 then (q == 40805735) else (q == 40873485)))) else (if q < 41008927 then (if q < 40922553 then (q == 40897284) else (q == 40922553)) else (if q < 41016087 then (q == 41008927) else (if q < 41034196 then (q == 41016087) else (q == 41034196)))))))) else (if q < 42343234 then (if q < 41595699 then (if q < 41333242 then (if q < 41234734 then (if q < 41144165 then (if q < 41125300 then (q == 41041777) else (q == 41125300)) else (if q < 41169552 then (q == 41144165) else (if q < 41192998 then (q == 41169552) else (q == 41192998)))) else (if q < 41265544 then (if q < 41242118 then (q == 41234734) else (q == 41242118)) else (if q < 41280940 then (q == 41265544) else (if q < 41302432 then (q == 41280940) else (q == 41302432))))) else (if q < 41409018 then (if q < 41364727 then (if q < 41351552 then (q == 41333242) else (q == 41351552)) else (if q < 41367337 then (q == 41364727) else (if q < 41382362 then (q == 41367337) else (q == 41382362)))) else (if q < 41477306 then (if q < 41434405 then (q == 41409018) else (q == 41434405)) else (if q < 41486005 then (q == 41477306) else (if q < 41528001 then (q == 41486005) else (q == 41528001)))))) else (if q < 42080777 then (if q < 41928092 then (if q < 41639470 then (if q < 41620968 then (q == 41595699) else (q == 41620968)) else (if q < 41644819 then (q == 41639470) else (if q < 41739549 then (q == 41644819) else (q == 41739549)))) else (if q < 42028475 then (if q < 41940533 then (q == 41928092) else (q == 41940533)) else (if q < 42044910 then (q == 42028475) else (if q < 42049967 then (q == 42044910) else (q == 42049967))))) else (if q < 42233540 then (if q < 42128433 then (if q < 42124838 then (q == 42080777) else (q == 42124838)) else (if q < 42156553 then (q == 42128433) else (if q < 42181940 then (q == 42156553) else (q == 42181940)))) else (if q < 42253652 then (if q < 42237867 then (q == 42233540) else (q == 42237867)) else (if q < 42268677 then (q == 42253652) else (if q < 42278303 then (q == 42268677) else (q == 42278303))))))) else (if q < 42864275 then (if q < 42601818 then (if q < 42487084 then (if q < 42387005 then (if q < 42370470 then (q == 42343234) else (q == 42370470)) else (if q < 42461574 then (q == 42387005) else (if q < 42464004 then (q == 42461574) else (q == 42464004)))) else (if q < 42531134 then (if q < 42489694 then (q == 42487084) else (q == 42489694)) else (if q < 42571008 then (q == 42531134) else (if q < 42573217 then (q == 42571008) else (q == 42573217))))) else (if q < 42713461 then (if q < 42617469 then (if q < 42615247 then (q == 42601818) else (q == 42615247)) else (if q < 42682651 then (q == 42617469) else (if q < 42690035 then (q == 42682651) else (q == 42690035)))) else (if q < 42768712 then (if q < 42743325 then (q == 42713461) else (q == 42743325)) else (if q < 42799469 then (q == 42768712) else (if q < 42830279 then (q == 42799469) else (q == 42830279)))))) else (if q < 43281065 then (if q < 43118005 then (if q < 42975918 then (if q < 42889544 then (q == 42864275) else (q == 42889544)) else (if q < 43001187 then (q == 42975918) else (if q < 43092736 then (q == 43001187) else (q == 43092736)))) else (if q < 43209109 then (if q < 43140821 then (q == 43118005) else (q == 43140821)) else (if q < 43247931 then (q == 43209109) else (if q < 43250255 then (q == 43247931) else (q == 43250255))))) else (if q < 43401396 then (if q < 43349353 then (if q < 43318543 then (q == 43281065) else (q == 43318543)) else (if q < 43364749 then (q == 43349353) else (if q < 43376009 then (q == 43364749) else (q == 43376009)))) else (if q < 43476392 then (if q < 43471352 then (q == 43401396) else (if q < 43473962 then (q == 43471352) else (q == 43473962))) else (if q < 43492827 then (q == 43476392) else (if q < 43518214 then (q == 43492827) else (q == 43518214)))))))))) else (if q < 49679439 then (if q < 46063289 then (if q < 44964164 then (if q < 44216629 then (if q < 43874053 then (if q < 43611810 then (if q < 43580786 then (if q < 43576350 then (q == 43543522) else (q == 43576350)) else (if q < 43583396 then (q == 43580786) else (if q < 43611596 then (q == 43583396) else (q == 43611596)))) else (if q < 43629857 then (if q < 43614206 then (q == 43611810) else (q == 43614206)) else (if q < 43685784 then (q == 43629857) else (if q < 43716594 then (q == 43685784) else (q == 43716594))))) else (if q < 44011901 then (if q < 43901932 then (if q < 43876663 then (q == 43874053) else (q == 43876663)) else (if q < 43979051 then (q == 43901932) else (if q < 43995466 then (q == 43979051) else (q == 43995466)))) else (if q < 44112284 then (if q < 44063164 then (q == 44011901) else (q == 44063164)) else (if q < 44123544 then (q == 44112284) else (if q < 44148931 then (q == 44123544) else (q == 44148931)))))) else (if q < 44588738 then (if q < 44330931 then (if q < 44240362 then (if q < 44221497 then (q == 44216629) else (q == 44221497)) else (if q < 44265749 then (q == 44240362) else (if q < 44323885 then (q == 44265749) else (q == 44323885)))) else (if q < 44361741 then (if q < 44337461 then (q == 44330931) else (q == 44337461)) else (if q < 44433319 then (q == 44361741) else (if q < 44464129 then (q == 44433319) else (q == 44464129))))) else (if q < 44728982 then (if q < 44657026 then (if q < 44624198 then (q == 44588738) else (q == 44624198)) else (if q < 44698172 then (q == 44657026) else (if q < 44726586 then (q == 44698172) else (q == 44726586)))) else (if q < 44797270 then (if q < 44766460 then (q == 44728982) else (q == 44766460)) else (if q < 44810699 then (q == 44797270) else (if q < 44919269 then (q == 44810699) else (q == 44919269))))))) else (if q < 45443383 then (if q < 45217246 then (if q < 45059513 then (if q < 44998599 then (if q < 44991439 then (q == 44964164) else (q == 44991439)) else (if q < 45024289 then (q == 44998599) else (if q < 45028703 then (q == 45024289) else (q == 45028703)))) else (if q < 45084996 then (if q < 45059727 then (q == 45059513) else (q == 45059727)) else (if q < 45107812 then (q == 45084996) else (if q < 45152064 then (q == 45107812) else (q == 45152064))))) else (if q < 45334064 then (if q < 45248056 then (if q < 45224630 then (q == 45217246) else (q == 45224630)) else (if q < 45321970 then (q == 45248056) else (if q < 45331740 then (q == 45321970) else (q == 45331740)))) else (if q < 45347239 then (if q < 45336273 then (q == 45334064) else (q == 45336273)) else (if q < 45349849 then (q == 45347239) else (if q < 45364874 then (q == 45349849) else (q == 45364874)))))) else (if q < 45669414 then (if q < 45510513 then (if q < 45459818 then (if q < 45445707 then (q == 45443383) else (q == 45445707)) else (if q < 45476517 then (q == 45459818) else (if q < 45485205 then (q == 45476517) else (q == 45485205)))) else (if q < 45596848 then (if q < 45560201 then (q == 45510513) else (q == 45560201)) else (if q < 45627331 then (q == 45596848) else (if q < 45666804 then (q == 45627331) else (q == 45666804))))) else (if q < 45807048 then (if q < 45738974 then (if q < 45713666 then (q == 45669414) else (q == 45713666)) else (if q < 45776238 then (q == 45738974) else (if q < 45778848 then (q == 45776238) else (q == 45778848)))) else (if q < 45923045 then (if q < 45809658 then (q == 45807048) else (q == 45809658)) else (if q < 46010987 then (q == 45923045) else (if q < 46032479 then (q == 46010987) else (q == 46032479)))))))) else (if q < 47529516 then (if q < 46695973 then (if q < 46344128 then (if q < 46164452 then (if q < 46072115 then (if q < 46069505 then (q == 46063289) else (q == 46069505)) else (if q < 46079275 then (q == 46072115) else (if q < 46097384 then (q == 46079275) else (q == 46097384)))) else (if q < 46232740 then (if q < 46207353 then (q == 46164452) else (q == 46207353)) else (if q < 46325746 then (q == 46232740) else (if q < 46341518 then (q == 46325746) else (q == 46341518))))) else (if q < 46497593 then (if q < 46469596 then (if q < 46446516 then (q == 46344128) else (q == 46446516)) else (if q < 46472206 then (q == 46469596) else (if q < 46494983 then (q == 46472206) else (q == 46494983)))) else (if q < 46599981 then (if q < 46555729 then (q == 46497593) else (q == 46555729)) else (if q < 46665163 then (q == 46599981) else (if q < 46672547 then (q == 46665163) else (q == 46672547)))))) else (if q < 47245128 then (if q < 47091663 then (if q < 46812791 then (if q < 46781981 then (q == 46695973) else (q == 46781981)) else (if q < 46958430 then (q == 46812791) else (if q < 47075248 then (q == 46958430) else (q == 47075248)))) else (if q < 47191621 then (if q < 47109165 then (q == 47091663) else (q == 47109165)) else (if q < 47194051 then (q == 47191621) else (if q < 47219741 then (q == 47194051) else (q == 47219741))))) else (if q < 47412698 then (if q < 47303264 then (if q < 47301055 then (q == 47245128) else (q == 47301055)) else (if q < 47331865 then (q == 47303264) else (if q < 47347516 then (q == 47331865) else (q == 47347516)))) else (if q < 47443508 then (if q < 47420082 then (q == 47412698) else (q == 47420082)) else (if q < 47458904 then (q == 47443508) else (if q < 47527192 then (q == 47458904) else (q == 47527192))))))) else (if q < 48539580 then (if q < 48094796 then (if q < 47705965 then (if q < 47594322 then (if q < 47560326 then (q == 47529516) else (q == 47560326)) else (if q < 47612369 then (q == 47594322) else (if q < 47680657 then (q == 47612369) else (q == 47680657)))) else (if q < 47822783 then (if q < 47789435 then (q == 47705965) else (q == 47789435)) else (if q < 47942900 then (q == 47822783) else (if q < 47977978 then (q == 47942900) else (q == 47977978))))) else (if q < 48248261 then (if q < 48204009 then (if q < 48131443 then (q == 48094796) else (q == 48131443)) else (if q < 48206439 then (q == 48204009) else (if q < 48231522 then (q == 48206439) else (q == 48231522)))) else (if q < 48344253 then (if q < 48313443 then (q == 48248261) else (q == 48313443)) else (if q < 48359904 then (q == 48344253) else (if q < 48536970 then (q == 48359904) else (q == 48536970)))))) else (if q < 49042239 then (if q < 48693045 then (if q < 48606710 then (if q < 48557082 then (q == 48539580) else (q == 48557082)) else (if q < 48639538 then (q == 48606710) else (if q < 48690435 then (q == 48639538) else (q == 48690435)))) else (if q < 48779782 then (if q < 48748972 then (q == 48693045) else (q == 48748972)) else (if q < 48793211 then (q == 48779782) else (if q < 48946676 then (q == 48793211) else (q == 48946676))))) else (if q < 49496507 then (if q < 49304617 then (if q < 49192974 then (q == 49042239) else (q == 49192974)) else (if q < 49387073 then (q == 49304617) else (if q < 49425895 then (q == 49387073) else (q == 49425895)))) else (if q < 49579360 then (if q < 49527317 then (q == 49496507) else (if q < 49542713 then (q == 49527317) else (q == 49542713))) else (if q < 49649316 then (q == 49579360) else (if q < 49651926 then (q == 49649316) else (q == 49651926))))))))) else (if q < 55799937 then (if q < 52519482 then (if q < 50539705 then (if q < 50173430 then (if q < 49789774 then (if q < 49758750 then (if q < 49696178 then (q == 49679439) else (q == 49696178)) else (if q < 49761360 then (q == 49758750) else (if q < 49789560 then (q == 49761360) else (q == 49789560)))) else (if q < 50052017 then (if q < 49792170 then (q == 49789774) else (q == 49792170)) else (if q < 50054627 then (q == 50052017) else (if q < 50061787 then (q == 50054627) else (q == 50061787))))) else (if q < 50326895 then (if q < 50215252 then (if q < 50205362 then (q == 50173430) else (q == 50205362)) else (if q < 50290248 then (q == 50215252) else (if q < 50315331 then (q == 50290248) else (q == 50315331)))) else (if q < 50426974 then (if q < 50399461 then (q == 50326895) else (q == 50399461)) else (if q < 50443713 then (q == 50426974) else (if q < 50508895 then (q == 50443713) else (q == 50508895)))))) else (if q < 51551486 then (if q < 51327719 then (if q < 50802162 then (if q < 50640891 then (q == 50539705) else (q == 50640891)) else (if q < 51074175 then (q == 50802162) else (if q < 51227640 then (q == 51074175) else (q == 51227640)))) else (if q < 51411242 then (if q < 51388426 then (q == 51327719) else (q == 51388426)) else (if q < 51509704 then (q == 51411242) else (if q < 51520676 then (q == 51509704) else (q == 51520676))))) else (if q < 52172353 then (if q < 51663169 then (if q < 51653279 then (q == 51551486) else (q == 51653279)) else (if q < 51763248 then (q == 51663169) else (if q < 51813943 then (q == 51763248) else (q == 51813943)))) else (if q < 52400814 then (if q < 52257239 then (q == 52172353) else (q == 52257239)) else (if q < 52410704 then (q == 52400814) else (if q < 52510783 then (q == 52410704) else (q == 52510783))))))) else (if q < 53746938 then (if q < 53287129 then (if q < 52859159 then (if q < 52672947 then (if q < 52522092 then (q == 52519482) else (q == 52522092)) else (if q < 52675557 then (q == 52672947) else (if q < 52775636 then (q == 52675557) else (q == 52775636)))) else (if q < 52999403 then (if q < 52968593 then (q == 52859159) else (q == 52968593)) else (if q < 53261860 then (q == 52999403) else (if q < 53269627 then (q == 53261860) else (q == 53269627))))) else (if q < 53604485 then (if q < 53423092 then (if q < 53294710 then (q == 53287129) else (q == 53294710)) else (if q < 53495051 then (q == 53423092) else (if q < 53523171 then (q == 53495051) else (q == 53523171)))) else (if q < 53620270 then (if q < 53606694 then (q == 53604485) else (q == 53606694)) else (if q < 53635295 then (q == 53620270) else (if q < 53716128 then (q == 53635295) else (q == 53716128)))))) else (if q < 54742627 then (if q < 54409486 then (if q < 54009395 then (if q < 53897752 then (q == 53746938) else (q == 53897752)) else (if q < 54281408 then (q == 54009395) else (if q < 54367805 then (q == 54281408) else (q == 54367805)))) else (if q < 54507439 then (if q < 54434873 then (q == 54409486) else (q == 54434873)) else (if q < 54616873 then (q == 54507439) else (if q < 54647683 then (q == 54616873) else (q == 54647683))))) else (if q < 55345669 then (if q < 54942968 then (if q < 54910140 then (q == 54742627) else (q == 54910140)) else (if q < 55052402 then (q == 54942968) else (if q < 55083212 then (q == 55052402) else (q == 55083212)))) else (if q < 55490162 then (if q < 55370938 then (q == 55345669) else (q == 55370938)) else (if q < 55690503 then (q == 55490162) else (if q < 55729325 then (q == 55690503) else (q == 55729325)))))))) else (if q < 58810126 then (if q < 56877131 then (if q < 56474430 then (if q < 56093204 then (if q < 55882790 then (if q < 55830747 then (q == 55799937) else (q == 55830747)) else (if q < 55955356 then (q == 55882790) else (if q < 56064790 then (q == 55955356) else (q == 56064790)))) else (if q < 56358057 then (if q < 56095600 then (q == 56093204) else (q == 56095600)) else (if q < 56365217 then (q == 56358057) else (if q < 56383326 then (q == 56365217) else (q == 56383326))))) else (if q < 56614674 then (if q < 56493295 then (if q < 56476860 then (q == 56474430) else (q == 56476860)) else (if q < 56518682 then (q == 56493295) else (if q < 56583864 then (q == 56518682) else (q == 56583864)))) else (if q < 56702891 then (if q < 56630325 then (q == 56614674) else (q == 56630325)) else (if q < 56812325 then (q == 56702891) else (if q < 56843135 then (q == 56812325) else (q == 56843135)))))) else (if q < 57966599 then (if q < 57589206 then (if q < 57377605 then (if q < 57105592 then (q == 56877131) else (q == 57105592)) else (if q < 57505683 then (q == 57377605) else (if q < 57531070 then (q == 57505683) else (q == 57531070)))) else (if q < 57729450 then (if q < 57698640 then (q == 57589206) else (q == 57698640)) else (if q < 57813134 then (q == 57729450) else (if q < 57922347 then (q == 57813134) else (q == 57922347))))) else (if q < 58350317 then (if q < 58031781 then (if q < 57991907 then (q == 57966599) else (q == 57991907)) else (if q < 58062591 then (q == 58031781) else (if q < 58325048 then (q == 58062591) else (q == 58325048)))) else (if q < 58669882 then (if q < 58560669 then (q == 58350317) else (q == 58560669)) else (if q < 58714134 then (q == 58669882) else (if q < 58779316 then (q == 58714134) else (q == 58779316))))))) else (if q < 61088104 then (if q < 59782449 then (if q < 59472674 then (if q < 58978987 then (if q < 58825522 then (q == 58810126) else (q == 58825522)) else (if q < 59072583 then (q == 58978987) else (if q < 59344596 then (q == 59072583) else (q == 59344596)))) else (if q < 59573057 then (if q < 59498061 then (q == 59472674) else (q == 59498061)) else (if q < 59673015 then (q == 59573057) else (if q < 59726522 then (q == 59673015) else (q == 59726522))))) else (if q < 60685403 then (if q < 60075716 then (if q < 59813259 then (q == 59782449) else (q == 59813259)) else (if q < 60459372 then (q == 60075716) else (if q < 60612837 then (q == 60459372) else (q == 60612837)))) else (if q < 60794837 then (if q < 60792513 then (q == 60685403) else (q == 60792513)) else (if q < 60825647 then (q == 60794837) else (if q < 60945978 then (q == 60825647) else (q == 60945978)))))) else (if q < 63709034 then (if q < 62696646 then (if q < 61693513 then (if q < 61540048 then (q == 61088104) else (q == 61540048)) else (if q < 62543181 then (q == 61693513) else (if q < 62652394 then (q == 62543181) else (q == 62652394)))) else (if q < 62792638 then (if q < 62761828 then (q == 62696646) else (q == 62761828)) else (if q < 63055095 then (q == 62792638) else (if q < 63555569 then (q == 63055095) else (q == 63555569))))) else (if q < 68955824 then (if q < 65522560 then (if q < 64653747 then (q == 63709034) else (q == 64653747)) else (if q < 65676025 then (q == 65522560) else (if q < 65776104 then (q == 65676025) else (q == 65776104)))) else (if q < 69358525 then (if q < 69065258 then (q == 68955824) else (if q < 69096068 then (q == 69065258) else (q == 69096068))) else (if q < 71825990 then (q == 69358525) else (if q < 71979455 then (q == 71825990) else (q == 71979455)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 239717577 34593632 hit4) (upCost.drop 0) 4 55436472 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 32) 3 71979455 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 32) 2 49590166 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 31) 3 71979455 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 32) 3 71979455 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 32) 3 71979455 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 31) 2 49612085 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 30) 3 71979455 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 31) 3 71979455 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 31) 3 71979455 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 30) 2 49624529 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 29) 3 71979455 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 30) 3 71979455 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 30) 3 71979455 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 29) 2 49668495 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 28) 3 71979455 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 29) 3 71979455 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 29) 3 71979455 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 28) 2 49703946 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 27) 3 71979455 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 28) 3 71979455 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 28) 3 71979455 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 27) 2 49767629 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 26) 3 71979455 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 27) 3 71979455 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 27) 3 71979455 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 26) 2 49875075 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 25) 3 71979455 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 26) 3 71979455 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 26) 3 71979455 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 25) 2 49939788 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 24) 3 71979455 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 25) 3 71979455 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 25) 3 71979455 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 24) 2 49975165 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 23) 3 71979455 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 24) 3 71979455 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 24) 3 71979455 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 23) 2 50052368 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 22) 3 71979455 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 23) 3 71979455 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 23) 3 71979455 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 22) 2 50094362 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 21) 3 71979455 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 22) 3 71979455 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 22) 3 71979455 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 21) 2 50185567 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 20) 3 71979455 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 21) 3 71979455 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 21) 3 71979455 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 20) 2 50590139 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 19) 3 71979455 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 20) 3 71979455 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 20) 3 71979455 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 19) 2 50733286 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 18) 3 71979455 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 19) 3 71979455 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 19) 3 71979455 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 18) 2 50974017 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 17) 3 71979455 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 18) 3 71979455 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 18) 3 71979455 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 17) 2 51061624 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 16) 3 71979455 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 17) 3 71979455 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 17) 3 71979455 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 16) 2 51559888 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 15) 3 71979455 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 16) 3 71979455 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 16) 3 71979455 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 15) 2 51672393 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 14) 3 71979455 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 15) 3 71979455 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 15) 3 71979455 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 14) 2 52037758 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 13) 3 71979455 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 14) 3 71979455 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 14) 3 71979455 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 13) 2 52447502 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 12) 3 71979455 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 3 71979455 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 3 71979455 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 13) 2 52747021 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 13) 1 33215068 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 12) 2 52747021 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 52747021 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 52747021 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 11) 3 71979455 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 3 71979455 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 3 71979455 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 13) 2 53238474 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 13) 1 33706521 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 12) 2 53238474 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 53238474 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 53238474 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 12) 1 34006040 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 11) 2 53238474 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 53238474 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 53238474 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 10) 3 71979455 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 3 71979455 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 3 71979455 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 13) 2 53783810 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 13) 1 34251857 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 12) 2 53783810 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 53783810 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 53783810 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 12) 1 34551376 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 11) 2 53783810 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 53783810 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 53783810 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 11) 1 35042829 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 10) 2 53783810 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 53783810 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 53783810 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 9) 3 71979455 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 3 71979455 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 3 71979455 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 13) 2 53978216 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 13) 1 34446263 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 12) 2 53978216 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 53978216 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 53978216 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 12) 1 34745782 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 11) 2 53978216 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 53978216 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 53978216 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 11) 1 35237235 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 10) 2 53978216 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 53978216 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 53978216 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 10) 1 35782571 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 9) 2 53978216 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 53978216 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 53978216 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 8) 3 71979455 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 3 71979455 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 3 71979455 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 13) 2 55051467 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 13) 1 35519514 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 12) 2 55051467 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 55051467 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 55051467 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 12) 1 35819033 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 11) 2 55051467 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 55051467 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 55051467 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 11) 1 36310486 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 10) 2 55051467 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 55051467 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 55051467 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 10) 1 36855822 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 9) 2 55051467 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 55051467 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 55051467 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 9) 1 37050228 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 8) 2 55051467 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 55051467 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 55051467 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 7) 3 71979455 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 3 71979455 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 3 71979455 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 13) 2 55287403 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 13) 1 35755450 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 12) 2 55287403 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 55287403 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 55287403 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 12) 1 36054969 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 11) 2 55287403 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 55287403 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 55287403 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 11) 1 36546422 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 10) 2 55287403 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 55287403 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 55287403 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 10) 1 37091758 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 9) 2 55287403 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 55287403 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 55287403 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 9) 1 37286164 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 8) 2 55287403 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 55287403 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 55287403 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 8) 1 38359415 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 7) 2 55287403 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 55287403 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 55287403 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 6) 3 71979455 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 3 71979455 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 3 71979455 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 13) 2 55781780 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 13) 1 36249827 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 12) 2 55781780 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 55781780 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 55781780 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 12) 1 36549346 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 11) 2 55781780 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 55781780 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 55781780 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 11) 1 37040799 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 10) 2 55781780 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 55781780 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 55781780 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 10) 1 37586135 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 9) 2 55781780 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 55781780 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 55781780 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 9) 1 37780541 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 8) 2 55781780 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 55781780 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 55781780 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 8) 1 38853792 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 7) 2 55781780 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 55781780 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 55781780 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 7) 1 39089728 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 6) 2 55781780 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 55781780 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 55781780 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 5) 3 71979455 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 3 71979455 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 3 71979455 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 13) 2 56040533 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 13) 1 36508580 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 12) 2 56040533 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 56040533 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 56040533 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 12) 1 36808099 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 11) 2 56040533 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 56040533 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 56040533 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 11) 1 37299552 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 10) 2 56040533 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 56040533 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 56040533 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 10) 1 37844888 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 9) 2 56040533 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 56040533 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 56040533 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 9) 1 38039294 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 8) 2 56040533 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 56040533 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 56040533 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 8) 1 39112545 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 7) 2 56040533 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 56040533 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 56040533 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 7) 1 39348481 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 6) 2 56040533 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 56040533 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 56040533 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 6) 1 39842858 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 5) 2 56040533 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 56040533 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 56040533 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 4) 3 71979455 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 3 71979455 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 3 71979455 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 13) 2 57765034 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 13) 1 38233081 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 12) 2 57765034 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 57765034 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 57765034 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 12) 1 38532600 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 11) 2 57765034 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 57765034 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 57765034 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 11) 1 39024053 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 10) 2 57765034 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 57765034 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 57765034 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 10) 1 39569389 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 9) 2 57765034 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 57765034 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 57765034 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 9) 1 39763795 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 8) 2 57765034 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 57765034 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 57765034 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 8) 1 40837046 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 7) 2 57765034 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 57765034 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 57765034 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 7) 1 41072982 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 6) 2 57765034 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 57765034 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 57765034 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 6) 1 41567359 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 5) 2 57765034 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 57765034 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 57765034 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 5) 1 41826112 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 4) 2 57765034 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 57765034 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 57765034 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 3) 3 71979455 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 3 71979455 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 3 71979455 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 13) 2 59810259 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 13) 1 40278306 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 12) 2 59810259 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 59810259 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 59810259 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 12) 1 40577825 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 11) 2 59810259 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 59810259 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 59810259 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 11) 1 41069278 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 10) 2 59810259 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 59810259 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 59810259 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 10) 1 41614614 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 9) 2 59810259 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 59810259 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 59810259 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 9) 1 41809020 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 8) 2 59810259 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 59810259 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 59810259 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 8) 1 42882271 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 7) 2 59810259 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 59810259 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 59810259 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 7) 1 43118207 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 6) 2 59810259 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 59810259 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 59810259 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 6) 1 43612584 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 5) 2 59810259 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 59810259 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 59810259 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 5) 1 43871337 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 4) 2 59810259 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 59810259 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 59810259 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 4) 1 45595838 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 3) 2 59810259 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 59810259 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 59810259 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 2) 3 71979455 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 3 71979455 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 3 71979455 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 13) 2 60569694 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 13) 1 41037741 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 12) 2 60569694 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 60569694 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 60569694 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 12) 1 41337260 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 11) 2 60569694 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 60569694 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 60569694 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 11) 1 41828713 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 10) 2 60569694 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 60569694 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 60569694 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 10) 1 42374049 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 9) 2 60569694 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 60569694 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 60569694 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 9) 1 42568455 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 8) 2 60569694 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 60569694 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 60569694 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 8) 1 43641706 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 7) 2 60569694 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 60569694 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 60569694 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 7) 1 43877642 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 6) 2 60569694 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 60569694 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 60569694 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 6) 1 44372019 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 5) 2 60569694 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 60569694 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 60569694 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 5) 1 44630772 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 4) 2 60569694 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 60569694 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 60569694 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 4) 1 46355273 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 3) 2 60569694 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 60569694 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 60569694 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 3) 1 48400498 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 2) 2 60569694 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 60569694 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 60569694 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 1) 3 71979455 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 3 71979455 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 3 71979455 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 13) 2 60964780 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 13) 1 41432827 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 12) 2 60964780 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 60964780 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 12) 1 41732346 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 11) 2 60964780 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 60964780 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 11) 1 42223799 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 10) 2 60964780 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 60964780 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 10) 1 42769135 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 9) 2 60964780 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 60964780 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 9) 1 42963541 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 8) 2 60964780 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 60964780 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 8) 1 44036792 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 7) 2 60964780 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 60964780 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 7) 1 44272728 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 6) 2 60964780 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 60964780 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 6) 1 44767105 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 5) 2 60964780 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 60964780 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 5) 1 45025858 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 4) 2 60964780 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 60964780 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 4) 1 46750359 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 3) 2 60964780 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 60964780 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 3) 1 48795584 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 2) 2 60964780 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 60964780 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 2) 1 49555019 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 1) 2 60964780 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 2 60964780 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 2 60964780 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 71979455 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 1) 3 71979455 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 1) 3 71979455 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239717577 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239717577 90030104 3 4 34593632 18050649 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := SparseExchangePoints.answer
