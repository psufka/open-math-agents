import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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



private def downCost : List ℕ := [8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 249292987+97728496 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 30228107 then (if q < 23383255 then (if q < 20127119 then (if q < 18701699 then (if q < 17895275 then (if q < 17669813 then (if q < 17514776 then (if q < 17416124 then (if q < 17344678 then (if q < 17342068 then (q == 17339282) else (q == 17342068)) else (if q < 17394777 then (q == 17344678) else (q == 17394777))) else (if q < 17436053 then (if q < 17435475 then (q == 17416124) else (q == 17435475)) else (if q < 17479798 then (q == 17436053) else (q == 17479798)))) else (if q < 17586923 then (if q < 17554655 then (if q < 17532942 then (q == 17514776) else (q == 17532942)) else (if q < 17583320 then (q == 17554655) else (q == 17583320))) else (if q < 17651018 then (if q < 17626419 then (q == 17586923) else (q == 17626419)) else (if q < 17668914 then (q == 17651018) else (q == 17668914))))) else (if q < 17815384 then (if q < 17754119 then (if q < 17737108 then (if q < 17700138 then (q == 17669813) else (q == 17700138)) else (if q < 17743237 then (q == 17737108) else (q == 17743237))) else (if q < 17761974 then (if q < 17759720 then (q == 17754119) else (q == 17759720)) else (if q < 17809430 then (q == 17761974) else (q == 17809430)))) else (if q < 17858356 then (if q < 17839619 then (if q < 17837009 then (q == 17815384) else (q == 17837009)) else (if q < 17848751 then (q == 17839619) else (q == 17848751))) else (if q < 17887738 then (if q < 17886839 then (q == 17858356) else (q == 17886839)) else (if q < 17890348 then (q == 17887738) else (q == 17890348)))))) else (if q < 18334458 then (if q < 18092213 then (if q < 17975174 then (if q < 17926054 then (if q < 17897885 then (q == 17895275) else (q == 17897885)) else (if q < 17965569 then (q == 17926054) else (q == 17965569))) else (if q < 18019550 then (if q < 17982580 then (q == 17975174) else (q == 17982580)) else (if q < 18026827 then (q == 18019550) else (q == 18026827)))) else (if q < 18219980 then (if q < 18160128 then (if q < 18095115 then (q == 18092213) else (q == 18095115)) else (if q < 18183010 then (q == 18160128) else (q == 18183010))) else (if q < 18238691 then (if q < 18231357 then (q == 18219980) else (q == 18231357)) else (if q < 18262311 then (q == 18238691) else (q == 18262311))))) else (if q < 18484643 then (if q < 18416449 then (if q < 18357358 then (if q < 18339160 then (q == 18334458) else (q == 18339160)) else (if q < 18398553 then (q == 18357358) else (q == 18398553))) else (if q < 18448441 then (if q < 18419257 then (q == 18416449) else (q == 18419257)) else (if q < 18455978 then (q == 18448441) else (q == 18455978)))) else (if q < 18527959 then (if q < 18527164 then (if q < 18524554 then (q == 18484643) else (q == 18524554)) else (if q < 18527742 then (q == 18527164) else (q == 18527742))) else (if q < 18671318 then (if q < 18618539 then (q == 18527959) else (q == 18618539)) else (if q < 18673589 then (q == 18671318) else (if q < 18699254 then (q == 18673589) else (q == 18699254)))))))) else (if q < 19446789 then (if q < 19107503 then (if q < 18907663 then (if q < 18774362 then (if q < 18749496 then (if q < 18746886 then (q == 18701699) else (q == 18746886)) else (if q < 18767085 then (q == 18749496) else (q == 18767085))) else (if q < 18851400 then (if q < 18789985 then (q == 18774362) else (q == 18789985)) else (if q < 18902129 then (q == 18851400) else (q == 18902129)))) else (if q < 19031237 then (if q < 18967515 then (if q < 18919594 then (q == 18907663) else (q == 18919594)) else (if q < 18991916 then (q == 18967515) else (q == 18991916))) else (if q < 19086052 then (if q < 19069325 then (q == 19031237) else (q == 19069325)) else (if q < 19104893 then (q == 19086052) else (q == 19104893))))) else (if q < 19306273 then (if q < 19202036 then (if q < 19166792 then (if q < 19148055 then (q == 19107503) else (q == 19148055)) else (if q < 19194630 then (q == 19166792) else (q == 19194630))) else (if q < 19257347 then (if q < 19209891 then (q == 19202036) else (q == 19209891)) else (if q < 19274699 then (q == 19257347) else (q == 19274699)))) else (if q < 19343192 then (if q < 19337591 then (if q < 19334756 then (q == 19306273) else (q == 19334756)) else (if q < 19342293 then (q == 19337591) else (q == 19342293))) else (if q < 19402466 then (if q < 19361134 then (q == 19343192) else (q == 19361134)) else (if q < 19423091 then (q == 19402466) else (if q < 19431645 then (q == 19423091) else (q == 19431645))))))) else (if q < 19762176 then (if q < 19598935 then (if q < 19521646 then (if q < 19497031 then (if q < 19449234 then (q == 19446789) else (q == 19449234)) else (if q < 19499933 then (q == 19497031) else (q == 19499933))) else (if q < 19540130 then (if q < 19537520 then (q == 19521646) else (q == 19537520)) else (if q < 19540347 then (q == 19540130) else (q == 19540347)))) else (if q < 19667129 then (if q < 19638464 then (if q < 19630927 then (q == 19598935) else (q == 19630927)) else (if q < 19649664 then (q == 19638464) else (q == 19649664))) else (if q < 19710228 then (if q < 19686608 then (q == 19667129) else (q == 19686608)) else (if q < 19752723 then (q == 19710228) else (q == 19752723))))) else (if q < 19949571 then (if q < 19929372 then (if q < 19853804 then (if q < 19782375 then (q == 19762176) else (q == 19782375)) else (if q < 19864366 then (q == 19853804) else (q == 19864366))) else (if q < 19932560 then (if q < 19931982 then (q == 19929372) else (q == 19931982)) else (if q < 19942165 then (q == 19932560) else (q == 19942165)))) else (if q < 20004882 then (if q < 19972471 then (if q < 19970648 then (q == 19949571) else (q == 19970648)) else (if q < 19993818 then (q == 19972471) else (q == 19993818))) else (if q < 20089828 then (if q < 20082291 then (q == 20004882) else (q == 20082291)) else (if q < 20098440 then (q == 20089828) else (if q < 20110636 then (q == 20098440) else (q == 20110636))))))))) else (if q < 21624156 then (if q < 20858171 then (if q < 20509711 then (if q < 20349979 then (if q < 20204408 then (if q < 20179180 then (if q < 20150001 then (q == 20127119) else (q == 20150001)) else (if q < 20194803 then (q == 20179180) else (q == 20194803))) else (if q < 20222279 then (if q < 20207018 then (q == 20204408) else (q == 20207018)) else (if q < 20268538 then (q == 20222279) else (q == 20268538)))) else (if q < 20422969 then (if q < 20355580 then (if q < 20354681 then (q == 20349979) else (q == 20354681)) else (if q < 20415432 then (q == 20355580) else (q == 20415432))) else (if q < 20439833 then (if q < 20434143 then (q == 20422969) else (q == 20434143)) else (if q < 20500258 then (q == 20439833) else (q == 20500258))))) else (if q < 20685212 then (if q < 20551911 then (if q < 20517242 then (if q < 20512321 then (q == 20509711) else (q == 20512321)) else (if q < 20524779 then (q == 20517242) else (q == 20524779))) else (if q < 20614709 then (if q < 20552810 then (q == 20551911) else (q == 20552810)) else (if q < 20679517 then (q == 20614709) else (q == 20679517)))) else (if q < 20741353 then (if q < 20722616 then (if q < 20720006 then (q == 20685212) else (q == 20720006)) else (if q < 20729464 then (q == 20722616) else (q == 20729464))) else (if q < 20765952 then (if q < 20765111 then (q == 20741353) else (q == 20765111)) else (if q < 20785508 then (q == 20765952) else (if q < 20809051 then (q == 20785508) else (q == 20809051))))))) else (if q < 21272314 then (if q < 21046852 then (if q < 20944948 then (if q < 20935209 then (if q < 20874654 then (q == 20858171) else (q == 20874654)) else (if q < 20942338 then (q == 20935209) else (q == 20942338))) else (if q < 20983036 then (if q < 20954553 then (q == 20944948) else (q == 20954553)) else (if q < 20985938 then (q == 20983036) else (q == 20985938)))) else (if q < 21115046 then (if q < 21102216 then (if q < 21097581 then (q == 21046852) else (q == 21097581)) else (if q < 21105118 then (q == 21102216) else (q == 21105118))) else (if q < 21187368 then (if q < 21153134 then (q == 21115046) else (q == 21153134)) else (if q < 21264777 then (q == 21187368) else (q == 21264777))))) else (if q < 21435357 then (if q < 21390082 then (if q < 21299446 then (if q < 21280926 then (q == 21272314) else (q == 21280926)) else (if q < 21377289 then (q == 21299446) else (q == 21377289))) else (if q < 21418565 then (if q < 21398636 then (q == 21390082) else (q == 21398636)) else (if q < 21432747 then (q == 21418565) else (q == 21432747)))) else (if q < 21537167 then (if q < 21515454 then (if q < 21512646 then (q == 21435357) else (q == 21512646)) else (if q < 21533043 then (q == 21515454) else (q == 21533043))) else (if q < 21556586 then (if q < 21537745 then (q == 21537167) else (q == 21537745)) else (if q < 21597918 then (q == 21556586) else (if q < 21605455 then (q == 21597918) else (q == 21605455)))))))) else (if q < 22430953 then (if q < 22124824 then (if q < 21947597 then (if q < 21733473 then (if q < 21652325 then (if q < 21627097 then (q == 21624156) else (q == 21627097)) else (if q < 21682744 then (q == 21652325) else (q == 21682744))) else (if q < 21797896 then (if q < 21734397 then (q == 21733473) else (q == 21734397)) else (if q < 21867698 then (q == 21797896) else (q == 21867698)))) else (if q < 21998326 then (if q < 21956729 then (if q < 21948175 then (q == 21947597) else (q == 21948175)) else (if q < 21957628 then (q == 21956729) else (q == 21957628))) else (if q < 22077627 then (if q < 22065431 then (q == 21998326) else (q == 22065431)) else (if q < 22117506 then (q == 22077627) else (q == 22117506))))) else (if q < 22262989 then (if q < 22166100 then (if q < 22146171 then (if q < 22127434 then (q == 22124824) else (q == 22127434)) else (if q < 22165522 then (q == 22146171) else (q == 22165522))) else (if q < 22189270 then (if q < 22182249 then (q == 22166100) else (q == 22182249)) else (if q < 22213869 then (q == 22189270) else (q == 22213869)))) else (if q < 22321672 then (if q < 22306088 then (if q < 22284702 then (q == 22262989) else (q == 22284702)) else (if q < 22316970 then (q == 22306088) else (q == 22316970))) else (if q < 22398961 then (if q < 22322571 then (q == 22321672) else (q == 22322571)) else (if q < 22399860 then (q == 22398961) else (if q < 22402470 then (q == 22399860) else (q == 22402470))))))) else (if q < 22875063 then (if q < 22635720 then (if q < 22550133 then (if q < 22481932 then (if q < 22438490 then (q == 22430953) else (q == 22438490)) else (if q < 22545431 then (q == 22481932) else (q == 22545431))) else (if q < 22615233 then (if q < 22601051 then (q == 22550133) else (q == 22601051)) else (if q < 22617843 then (q == 22615233) else (q == 22617843)))) else (if q < 22732102 then (if q < 22704264 then (if q < 22695132 then (q == 22635720) else (q == 22695132)) else (if q < 22720231 then (q == 22704264) else (q == 22720231))) else (if q < 22747363 then (if q < 22745861 then (q == 22732102) else (q == 22745861)) else (if q < 22825162 then (q == 22747363) else (q == 22825162))))) else (if q < 23090015 then (if q < 22961404 then (if q < 22950027 then (if q < 22880664 then (q == 22875063) else (q == 22880664)) else (if q < 22960563 then (q == 22950027) else (q == 22960563))) else (if q < 23069207 then (if q < 23068564 then (q == 22961404) else (q == 23068564)) else (if q < 23087405 then (q == 23069207) else (q == 23087405)))) else (if q < 23181390 then (if q < 23139215 then (if q < 23130661 then (q == 23090015) else (q == 23130661)) else (if q < 23178488 then (q == 23139215) else (q == 23178488))) else (if q < 23247917 then (if q < 23186025 then (q == 23181390) else (q == 23186025)) else (if q < 23348586 then (q == 23247917) else (if q < 23364735 then (q == 23348586) else (q == 23364735)))))))))) else (if q < 26464444 then (if q < 25001195 then (if q < 24152181 then (if q < 23818206 then (if q < 23613439 then (if q < 23504158 then (if q < 23479637 then (if q < 23414251 then (q == 23383255) else (q == 23414251)) else (if q < 23482445 then (q == 23479637) else (q == 23482445))) else (if q < 23581447 then (if q < 23554767 then (q == 23504158) else (q == 23554767)) else (if q < 23594088 then (q == 23581447) else (q == 23594088)))) else (if q < 23710906 then (if q < 23632176 then (if q < 23620976 then (q == 23613439) else (q == 23620976)) else (if q < 23648108 then (q == 23632176) else (q == 23648108))) else (if q < 23764887 then (if q < 23732619 then (q == 23710906) else (q == 23732619)) else (if q < 23816099 then (q == 23764887) else (q == 23816099))))) else (if q < 23987394 then (if q < 23886750 then (if q < 23837550 then (if q < 23818709 then (q == 23818206) else (q == 23818709)) else (if q < 23846878 then (q == 23837550) else (q == 23846878))) else (if q < 23929849 then (if q < 23914588 then (q == 23886750) else (q == 23914588)) else (if q < 23965317 then (q == 23929849) else (q == 23965317)))) else (if q < 24080952 then (if q < 24057549 then (if q < 24040538 then (q == 23987394) else (q == 24040538)) else (if q < 24063150 then (q == 24057549) else (q == 24063150))) else (if q < 24132513 then (if q < 24084497 then (q == 24080952) else (q == 24084497)) else (if q < 24143049 then (q == 24132513) else (if q < 24149240 then (q == 24143049) else (q == 24149240))))))) else (if q < 24492223 then (if q < 24322980 then (if q < 24229980 then (if q < 24193778 then (if q < 24161786 then (q == 24152181) else (q == 24161786)) else (if q < 24201315 then (q == 24193778) else (q == 24201315))) else (if q < 24251693 then (if q < 24251050 then (q == 24229980) else (q == 24251050)) else (if q < 24273079 then (q == 24251693) else (q == 24273079)))) else (if q < 24397944 then (if q < 24368511 then (if q < 24360974 then (q == 24322980) else (q == 24360974)) else (if q < 24395643 then (q == 24368511) else (q == 24395643))) else (if q < 24416655 then (if q < 24405481 then (q == 24397944) else (q == 24405481)) else (if q < 24482770 then (q == 24416655) else (q == 24482770))))) else (if q < 24662123 then (if q < 24535322 then (if q < 24512422 then (if q < 24494833 then (q == 24492223) else (q == 24494833)) else (if q < 24517124 then (q == 24512422) else (q == 24517124))) else (if q < 24594413 then (if q < 24565741 then (q == 24535322) else (q == 24565741)) else (if q < 24633942 then (q == 24594413) else (q == 24633942)))) else (if q < 24830594 then (if q < 24788073 then (if q < 24712852 then (q == 24662123) else (q == 24712852)) else (if q < 24828487 then (q == 24788073) else (q == 24828487))) else (if q < 24831389 then (if q < 24831172 then (q == 24830594) else (q == 24831172)) else (if q < 24927554 then (q == 24831389) else (if q < 24998585 then (q == 24927554) else (q == 24998585)))))))) else (if q < 25715985 then (if q < 25282857 then (if q < 25153016 then (if q < 25070515 then (if q < 25029364 then (if q < 25002684 then (q == 25001195) else (q == 25002684)) else (if q < 25052926 then (q == 25029364) else (q == 25052926))) else (if q < 25087630 then (if q < 25080093 then (q == 25070515) else (q == 25080093)) else (if q < 25145479 then (q == 25087630) else (q == 25145479)))) else (if q < 25242368 then (if q < 25169880 then (if q < 25161628 then (q == 25153016) else (q == 25161628)) else (if q < 25223024 then (q == 25169880) else (q == 25223024))) else (if q < 25264016 then (if q < 25263438 then (q == 25242368) else (q == 25263438)) else (if q < 25281958 then (q == 25264016) else (q == 25281958))))) else (if q < 25505466 then (if q < 25415259 then (if q < 25331726 then (if q < 25285467 then (q == 25282857) else (q == 25285467)) else (if q < 25334667 then (q == 25331726) else (q == 25334667))) else (if q < 25495158 then (if q < 25417869 then (q == 25415259) else (q == 25417869)) else (if q < 25498060 then (q == 25495158) else (q == 25498060)))) else (if q < 25609703 then (if q < 25580430 then (if q < 25578129 then (q == 25505466) else (q == 25578129)) else (if q < 25587967 then (q == 25580430) else (q == 25587967))) else (if q < 25665256 then (if q < 25615099 then (q == 25609703) else (q == 25615099)) else (if q < 25677897 then (q == 25665256) else (if q < 25699610 then (q == 25677897) else (q == 25699610))))))) else (if q < 26110040 then (if q < 25843777 then (if q < 25816428 then (if q < 25776899 then (if q < 25750219 then (q == 25715985) else (q == 25750219)) else (if q < 25800461 then (q == 25776899) else (q == 25800461))) else (if q < 25835165 then (if q < 25827628 then (q == 25816428) else (q == 25827628)) else (if q < 25843560 then (q == 25835165) else (q == 25843560)))) else (if q < 26010973 then (if q < 25940140 then (if q < 25930687 then (q == 25843777) else (q == 25930687)) else (if q < 25970559 then (q == 25940140) else (q == 25970559))) else (if q < 26047943 then (if q < 26013658 then (q == 26010973) else (q == 26013658)) else (if q < 26100018 then (q == 26047943) else (q == 26100018))))) else (if q < 26253001 then (if q < 26168306 then (if q < 26164761 then (if q < 26160769 then (q == 26110040) else (q == 26160769)) else (if q < 26165404 then (q == 26164761) else (q == 26165404))) else (if q < 26235990 then (if q < 26235412 then (q == 26168306) else (q == 26235412)) else (if q < 26245595 then (q == 26235990) else (q == 26245595)))) else (if q < 26335502 then (if q < 26297248 then (if q < 26276404 then (q == 26253001) else (q == 26276404)) else (if q < 26327965 then (q == 26297248) else (q == 26327965))) else (if q < 26362634 then (if q < 26344114 then (q == 26335502) else (q == 26344114)) else (if q < 26430549 then (q == 26362634) else (if q < 26446502 then (q == 26430549) else (q == 26446502))))))))) else (if q < 28378155 then (if q < 27418476 then (if q < 26912296 then (if q < 26687675 then (if q < 26600933 then (if q < 26597745 then (if q < 26510448 then (q == 26464444) else (q == 26510448)) else (if q < 26600355 then (q == 26597745) else (q == 26600355))) else (if q < 26678222 then (if q < 26677644 then (q == 26600933) else (q == 26677644)) else (if q < 26686776 then (q == 26678222) else (q == 26686776)))) else (if q < 26795478 then (if q < 26728373 then (if q < 26690285 then (q == 26687675) else (q == 26690285)) else (if q < 26729875 then (q == 26728373) else (q == 26729875))) else (if q < 26847553 then (if q < 26797585 then (q == 26795478) else (q == 26797585)) else (if q < 26863176 then (q == 26847553) else (q == 26863176))))) else (if q < 27178084 then (if q < 27026046 then (if q < 26982947 then (if q < 26943075 then (q == 26912296) else (q == 26943075)) else (if q < 27019917 then (q == 26982947) else (q == 27019917))) else (if q < 27113173 then (if q < 27044783 then (q == 27026046) else (q == 27044783)) else (if q < 27163902 then (q == 27113173) else (q == 27163902)))) else (if q < 27257983 then (if q < 27230429 then (if q < 27180694 then (q == 27178084) else (q == 27180694)) else (if q < 27248378 then (q == 27230429) else (q == 27248378))) else (if q < 27347247 then (if q < 27283082 then (q == 27257983) else (q == 27283082)) else (if q < 27347890 then (q == 27347247) else (if q < 27365767 then (q == 27347890) else (q == 27365767))))))) else (if q < 27911437 then (if q < 27693512 then (if q < 27545120 then (if q < 27462149 then (if q < 27458890 then (q == 27418476) else (q == 27458890)) else (if q < 27477410 then (q == 27462149) else (q == 27477410))) else (if q < 27613321 then (if q < 27610711 then (q == 27545120) else (q == 27610711)) else (if q < 27690610 then (q == 27613321) else (q == 27690610)))) else (if q < 27810551 then (if q < 27767452 then (if q < 27702066 then (q == 27693512) else (q == 27702066)) else (if q < 27783419 then (q == 27767452) else (q == 27783419))) else (if q < 27860708 then (if q < 27810768 then (q == 27810551) else (q == 27810768)) else (if q < 27869262 then (q == 27860708) else (q == 27869262))))) else (if q < 28131752 then (if q < 28045662 then (if q < 27927586 then (if q < 27912361 then (q == 27911437) else (q == 27912361)) else (if q < 27977964 then (q == 27927586) else (q == 27977964))) else (if q < 28094782 then (if q < 28067009 then (q == 28045662) else (q == 28067009)) else (if q < 28125561 then (q == 28094782) else (q == 28125561)))) else (if q < 28183827 then (if q < 28144298 then (if q < 28134693 then (q == 28131752) else (q == 28134693)) else (if q < 28176290 then (q == 28144298) else (q == 28176290))) else (if q < 28243395 then (if q < 28202403 then (q == 28183827) else (q == 28202403)) else (if q < 28295470 then (q == 28243395) else (if q < 28360213 then (q == 28295470) else (q == 28360213)))))))) else (if q < 29253457 then (if q < 28795807 then (if q < 28625102 then (if q < 28477439 then (if q < 28430864 then (if q < 28381057 then (q == 28378155) else (q == 28381057)) else (if q < 28449601 then (q == 28430864) else (q == 28449601))) else (if q < 28548253 then (if q < 28492700 then (q == 28477439) else (q == 28492700)) else (if q < 28620400 then (q == 28548253) else (q == 28620400)))) else (if q < 28695364 then (if q < 28644635 then (if q < 28626001 then (q == 28625102) else (q == 28626001)) else (if q < 28659896 then (q == 28644635) else (q == 28659896))) else (if q < 28770585 then (if q < 28705900 then (q == 28695364) else (q == 28705900)) else (if q < 28793197 then (q == 28770585) else (q == 28793197))))) else (if q < 28923825 then (if q < 28873096 then (if q < 28813901 then (if q < 28813684 then (q == 28795807) else (q == 28813684)) else (if q < 28814544 then (q == 28813901) else (q == 28814544))) else (if q < 28882228 then (if q < 28879287 then (q == 28873096) else (q == 28879287)) else (if q < 28910066 then (q == 28882228) else (q == 28910066)))) else (if q < 29053027 then (if q < 28949938 then (if q < 28931362 then (q == 28923825) else (q == 28931362)) else (if q < 28993037 then (q == 28949938) else (q == 28993037))) else (if q < 29144140 then (if q < 29128592 then (q == 29053027) else (q == 29128592)) else (if q < 29215369 then (q == 29144140) else (if q < 29224974 then (q == 29215369) else (q == 29224974))))))) else (if q < 29807588 then (if q < 29561219 then (if q < 29393445 then (if q < 29317179 then (if q < 29314238 then (q == 29253457) else (q == 29314238)) else (if q < 29372637 then (q == 29317179) else (q == 29372637))) else (if q < 29542699 then (if q < 29425881 then (q == 29393445) else (q == 29425881)) else (if q < 29560641 then (q == 29542699) else (q == 29560641)))) else (if q < 29657601 then (if q < 29564046 then (if q < 29561436 then (q == 29561219) else (q == 29561436)) else (if q < 29592215 then (q == 29564046) else (q == 29592215))) else (if q < 29782973 then (if q < 29732731 then (q == 29657601) else (q == 29732731)) else (if q < 29785875 then (q == 29782973) else (q == 29785875))))) else (if q < 30061773 then (if q < 29894577 then (if q < 29826289 then (if q < 29826072 then (q == 29807588) else (q == 29826072)) else (if q < 29891675 then (q == 29826289) else (q == 29891675))) else (if q < 29953071 then (if q < 29897518 then (q == 29894577) else (q == 29897518)) else (if q < 29996170 then (q == 29953071) else (q == 29996170)))) else (if q < 30122139 then (if q < 30068317 then (if q < 30064714 then (q == 30061773) else (q == 30064714)) else (if q < 30092552 then (q == 30068317) else (q == 30092552))) else (if q < 30143281 then (if q < 30140980 then (q == 30122139) else (q == 30140980)) else (if q < 30150818 then (q == 30143281) else (if q < 30218502 then (q == 30150818) else (q == 30218502))))))))))) else (if q < 40683797 then (if q < 34998794 then (if q < 32423559 then (if q < 31163206 then (if q < 30701374 then (if q < 30397855 then (if q < 30327204 then (if q < 30262461 then (if q < 30235513 then (q == 30228107) else (q == 30235513)) else (if q < 30326626 then (q == 30262461) else (q == 30326626))) else (if q < 30345146 then (if q < 30339750 then (q == 30327204) else (q == 30339750)) else (if q < 30379279 then (q == 30345146) else (q == 30379279)))) else (if q < 30573607 then (if q < 30533410 then (if q < 30435943 then (q == 30397855) else (q == 30435943)) else (if q < 30555123 then (q == 30533410) else (q == 30555123))) else (if q < 30576509 then (if q < 30573824 then (q == 30573607) else (q == 30573824)) else (if q < 30672891 then (q == 30576509) else (q == 30672891))))) else (if q < 30898353 then (if q < 30815852 then (if q < 30743705 then (if q < 30708911 then (q == 30701374) else (q == 30708911)) else (if q < 30798263 then (q == 30743705) else (q == 30798263))) else (if q < 30840087 then (if q < 30820554 then (q == 30815852) else (q == 30820554)) else (if q < 30890816 then (q == 30840087) else (q == 30890816)))) else (if q < 31008558 then (if q < 30965459 then (if q < 30906965 then (q == 30898353) else (q == 30906965)) else (if q < 30966037 then (q == 30965459) else (q == 30966037))) else (if q < 31027295 then (if q < 31009353 then (q == 31008558) else (q == 31009353)) else (if q < 31074161 then (q == 31027295) else (if q < 31160596 then (q == 31074161) else (q == 31160596))))))) else (if q < 31756093 then (if q < 31456446 then (if q < 31339592 then (if q < 31240495 then (if q < 31230890 then (q == 31163206) else (q == 31230890)) else (if q < 31304625 then (q == 31240495) else (q == 31304625))) else (if q < 31400988 then (if q < 31360436 then (q == 31339592) else (q == 31360436)) else (if q < 31448909 then (q == 31400988) else (q == 31448909)))) else (if q < 31588897 then (if q < 31527632 then (if q < 31509690 then (q == 31456446) else (q == 31509690)) else (if q < 31545798 then (q == 31527632) else (q == 31545798))) else (if q < 31721299 then (if q < 31676024 then (q == 31588897) else (q == 31676024)) else (if q < 31749964 then (q == 31721299) else (q == 31749964))))) else (if q < 31981327 then (if q < 31891397 then (if q < 31793280 then (if q < 31793063 then (q == 31756093) else (q == 31793063)) else (if q < 31883860 then (q == 31793280) else (q == 31883860))) else (if q < 31910741 then (if q < 31910098 then (q == 31891397) else (q == 31910098)) else (if q < 31978425 then (q == 31910741) else (q == 31978425)))) else (if q < 32107971 then (if q < 32021741 then (if q < 32003040 then (q == 31981327) else (q == 32003040)) else (if q < 32089130 then (q == 32021741) else (q == 32089130))) else (if q < 32346270 then (if q < 32148523 then (q == 32107971) else (q == 32148523)) else (if q < 32351373 then (q == 32346270) else (if q < 32413376 then (q == 32351373) else (q == 32413376)))))))) else (if q < 33651320 then (if q < 32975549 then (if q < 32631395 then (if q < 32522078 then (if q < 32468834 then (if q < 32432113 then (q == 32423559) else (q == 32432113)) else (if q < 32475212 then (q == 32468834) else (q == 32475212))) else (if q < 32540815 then (if q < 32540598 then (q == 32522078) else (q == 32540598)) else (if q < 32608513 then (q == 32540815) else (q == 32608513)))) else (if q < 32765254 then (if q < 32657633 then (if q < 32638932 then (q == 32631395) else (q == 32638932)) else (if q < 32688412 then (q == 32657633) else (q == 32688412))) else (if q < 32904363 then (if q < 32903785 then (q == 32765254) else (q == 32903785)) else (if q < 32932450 then (q == 32904363) else (q == 32932450))))) else (if q < 33222747 then (if q < 33111104 then (if q < 33098908 then (if q < 32993715 then (q == 32975549) else (q == 32993715)) else (if q < 33101518 then (q == 33098908) else (q == 33101518))) else (if q < 33197881 then (if q < 33160911 then (q == 33111104) else (q == 33160911)) else (if q < 33207486 then (q == 33197881) else (q == 33207486)))) else (if q < 33358658 then (if q < 33355149 then (if q < 33271616 then (q == 33222747) else (q == 33271616)) else (if q < 33356048 then (q == 33355149) else (q == 33356048))) else (if q < 33512789 then (if q < 33435947 then (q == 33358658) else (q == 33435947)) else (if q < 33533859 then (q == 33512789) else (if q < 33555888 then (q == 33533859) else (q == 33555888))))))) else (if q < 34380367 then (if q < 33988732 then (if q < 33877089 then (if q < 33723084 then (if q < 33688290 then (q == 33651320) else (q == 33688290)) else (if q < 33765579 then (q == 33723084) else (q == 33765579))) else (if q < 33916751 then (if q < 33880030 then (q == 33877089) else (q == 33880030)) else (if q < 33945416 then (q == 33916751) else (q == 33945416)))) else (if q < 34123492 then (if q < 34104651 then (if q < 34086849 then (q == 33988732) else (q == 34086849)) else (if q < 34105550 then (q == 34104651) else (q == 34105550))) else (if q < 34284004 then (if q < 34281394 then (q == 34123492) else (q == 34281394)) else (if q < 34370439 then (q == 34284004) else (q == 34370439))))) else (if q < 34627565 then (if q < 34537635 then (if q < 34435825 then (if q < 34435182 then (q == 34380367) else (q == 34435182)) else (if q < 34515922 then (q == 34435825) else (q == 34515922))) else (if q < 34559021 then (if q < 34546825 then (q == 34537635) else (q == 34546825)) else (if q < 34624624 then (q == 34559021) else (q == 34624624)))) else (if q < 34852186 then (if q < 34798364 then (if q < 34655403 then (q == 34627565) else (q == 34655403)) else (if q < 34803066 then (q == 34798364) else (q == 34803066))) else (if q < 34889477 then (if q < 34870776 then (q == 34852186) else (q == 34870776)) else (if q < 34948065 then (q == 34889477) else (if q < 34960706 then (q == 34948065) else (q == 34960706))))))))) else (if q < 37723762 then (if q < 36367813 then (if q < 35617668 then (if q < 35306556 then (if q < 35182717 then (if q < 35117974 then (if q < 35099237 then (q == 34998794) else (q == 35099237)) else (if q < 35127902 then (q == 35117974) else (q == 35127902))) else (if q < 35213496 then (if q < 35185327 then (q == 35182717) else (q == 35185327)) else (if q < 35287137 then (q == 35213496) else (q == 35287137)))) else (if q < 35447570 then (if q < 35431421 then (if q < 35402938 then (q == 35306556) else (q == 35402938)) else (if q < 35438958 then (q == 35431421) else (q == 35438958))) else (if q < 35550601 then (if q < 35528310 then (q == 35447570) else (q == 35528310)) else (if q < 35571409 then (q == 35550601) else (q == 35571409))))) else (if q < 35985552 then (if q < 35867476 then (if q < 35637012 then (if q < 35618311 then (q == 35617668) else (q == 35618311)) else (if q < 35729311 then (q == 35637012) else (q == 35729311))) else (if q < 35961031 then (if q < 35883742 then (q == 35867476) else (q == 35883742)) else (if q < 35963839 then (q == 35961031) else (q == 35963839)))) else (if q < 36090483 then (if q < 36071642 then (if q < 36034672 then (q == 35985552) else (q == 36034672)) else (if q < 36072541 then (q == 36071642) else (q == 36072541))) else (if q < 36300103 then (if q < 36195105 then (q == 36090483) else (q == 36195105)) else (if q < 36318944 then (q == 36300103) else (if q < 36365203 then (q == 36318944) else (q == 36365203))))))) else (if q < 37066228 then (if q < 36630056 then (if q < 36454248 then (if q < 36446711 then (if q < 36395982 then (q == 36367813) else (q == 36395982)) else (if q < 36451346 then (q == 36446711) else (q == 36451346))) else (if q < 36613907 then (if q < 36565891 then (q == 36454248) else (q == 36565891)) else (if q < 36621444 then (q == 36613907) else (q == 36621444)))) else (if q < 36733087 then (if q < 36648576 then (if q < 36630634 then (q == 36630056) else (q == 36630634)) else (if q < 36711374 then (q == 36648576) else (q == 36711374))) else (if q < 36886875 then (if q < 36819177 then (q == 36733087) else (q == 36819177)) else (if q < 36976227 then (q == 36886875) else (q == 36976227))))) else (if q < 37377591 then (if q < 37143517 then (if q < 37084030 then (if q < 37081420 then (q == 37066228) else (q == 37081420)) else (if q < 37084929 then (q == 37084030) else (q == 37084929))) else (if q < 37201783 then (if q < 37194246 then (q == 37143517) else (q == 37194246)) else (if q < 37254128 then (q == 37201783) else (q == 37254128)))) else (if q < 37495301 then (if q < 37466636 then (if q < 37414561 then (q == 37377591) else (q == 37414561)) else (if q < 37482589 then (q == 37466636) else (q == 37482589))) else (if q < 37633832 then (if q < 37538400 then (q == 37495301) else (q == 37538400)) else (if q < 37634410 then (q == 37633832) else (if q < 37643022 then (q == 37634410) else (q == 37643022)))))))) else (if q < 39235880 then (if q < 38285935 then (if q < 38069361 then (if q < 37834467 then (if q < 37831062 then (if q < 37813120 then (q == 37723762) else (q == 37813120)) else (if q < 37831565 then (q == 37831062) else (q == 37831565))) else (if q < 38001663 then (if q < 37899263 then (q == 37834467) else (q == 37899263)) else (if q < 38053394 then (q == 38001663) else (q == 38053394)))) else (if q < 38214171 then (if q < 38096710 then (if q < 38096493 then (q == 38069361) else (q == 38096493)) else (if q < 38162096 then (q == 38096710) else (q == 38162096))) else (if q < 38266516 then (if q < 38263906 then (q == 38214171) else (q == 38263906)) else (if q < 38267094 then (q == 38266516) else (q == 38267094))))) else (if q < 38844028 then (if q < 38646798 then (if q < 38529337 then (if q < 38418337 then (q == 38285935) else (q == 38418337)) else (if q < 38597047 then (q == 38529337) else (q == 38597047))) else (if q < 38816896 then (if q < 38649700 then (q == 38646798) else (q == 38649700)) else (if q < 38825508 then (q == 38816896) else (q == 38825508)))) else (if q < 39014051 then (if q < 38846855 then (if q < 38844245 then (q == 38844028) else (q == 38844245)) else (if q < 38943218 then (q == 38846855) else (q == 38943218))) else (if q < 39100486 then (if q < 39081749 then (q == 39014051) else (q == 39081749)) else (if q < 39165229 then (q == 39100486) else (if q < 39167839 then (q == 39165229) else (q == 39167839))))))) else (if q < 39866254 then (if q < 39510916 then (if q < 39344582 then (if q < 39278979 then (if q < 39276872 then (q == 39235880) else (q == 39276872)) else (if q < 39279482 then (q == 39278979) else (q == 39279482))) else (if q < 39449580 then (if q < 39433627 then (q == 39344582) else (q == 39433627)) else (if q < 39501311 then (q == 39449580) else (q == 39501311)))) else (if q < 39690753 then (if q < 39610013 then (if q < 39600823 then (q == 39510916) else (q == 39600823)) else (if q < 39662088 then (q == 39610013) else (q == 39662088))) else (if q < 39829284 then (if q < 39711823 then (q == 39690753) else (q == 39711823)) else (if q < 39849988 then (q == 39829284) else (q == 39849988))))) else (if q < 40292162 then (if q < 40177617 then (if q < 39943543 then (if q < 39915374 then (q == 39866254) else (q == 39915374)) else (if q < 40026514 then (q == 39943543) else (q == 40026514))) else (if q < 40181162 then (if q < 40180519 then (q == 40177617) else (q == 40180519)) else (if q < 40248846 then (q == 40181162) else (q == 40248846)))) else (if q < 40461968 then (if q < 40350325 then (if q < 40347715 then (q == 40292162) else (q == 40347715)) else (if q < 40459358 then (q == 40350325) else (q == 40459358))) else (if q < 40597523 then (if q < 40548403 then (q == 40461968) else (q == 40548403)) else (if q < 40613146 then (q == 40597523) else (if q < 40613789 then (q == 40613146) else (q == 40613789)))))))))) else (if q < 49976695 then (if q < 44910566 then (if q < 42632212 then (if q < 41625534 then (if q < 41176758 then (if q < 40958833 then (if q < 40928054 then (if q < 40792499 then (q == 40683797) else (q == 40792499)) else (if q < 40930664 then (q == 40928054) else (q == 40930664))) else (if q < 41097860 then (if q < 41048740 then (q == 40958833) else (q == 41048740)) else (if q < 41126029 then (q == 41097860) else (q == 41126029)))) else (if q < 41360103 then (if q < 41192907 then (if q < 41184295 then (q == 41176758) else (q == 41184295)) else (if q < 41295938 then (q == 41192907) else (q == 41295938))) else (if q < 41363291 then (if q < 41360681 then (q == 41360103) else (q == 41360681)) else (if q < 41431332 then (q == 41363291) else (q == 41431332))))) else (if q < 42144608 then (if q < 41796275 then (if q < 41706368 then (if q < 41629079 then (q == 41625534) else (q == 41629079)) else (if q < 41795632 then (q == 41706368) else (q == 41795632))) else (if q < 41940442 then (if q < 41816979 then (q == 41796275) else (q == 41816979)) else (if q < 42045440 then (q == 41940442) else (q == 42045440)))) else (if q < 42375971 then (if q < 42373069 then (if q < 42196683 then (q == 42144608) else (q == 42196683)) else (if q < 42375072 then (q == 42373069) else (q == 42375072))) else (if q < 42543167 then (if q < 42393913 then (q == 42375971) else (q == 42393913)) else (if q < 42545777 then (q == 42543167) else (if q < 42564514 then (q == 42545777) else (q == 42564514))))))) else (if q < 43798731 then (if q < 43379747 then (if q < 42829367 then (if q < 42826540 then (if q < 42808020 then (q == 42632212) else (q == 42808020)) else (if q < 42826757 then (q == 42826540) else (q == 42826757))) else (if q < 43159898 then (if q < 43122607 then (q == 42829367) else (q == 43122607)) else (if q < 43327094 then (q == 43159898) else (q == 43327094)))) else (if q < 43557558 then (if q < 43388359 then (if q < 43387460 then (q == 43379747) else (q == 43387460)) else (if q < 43555555 then (q == 43388359) else (q == 43555555))) else (if q < 43592525 then (if q < 43576902 then (q == 43557558) else (q == 43576902)) else (if q < 43644600 then (q == 43592525) else (q == 43644600))))) else (if q < 44274674 then (if q < 44012431 then (if q < 43907433 then (if q < 43841830 then (q == 43798731) else (q == 43841830)) else (if q < 44009026 then (q == 43907433) else (q == 44009026))) else (if q < 44163674 then (if q < 44134995 then (q == 44012431) else (q == 44134995)) else (if q < 44231358 then (q == 44163674) else (q == 44231358)))) else (if q < 44569946 then (if q < 44340060 then (if q < 44305093 then (q == 44274674) else (q == 44305093)) else (if q < 44392135 then (q == 44340060) else (q == 44392135))) else (if q < 44589365 then (if q < 44570524 then (q == 44569946) else (q == 44570524)) else (if q < 44721767 then (q == 44589365) else (if q < 44775011 then (q == 44721767) else (q == 44775011)))))))) else (if q < 47370871 then (if q < 45904253 then (if q < 45413844 then (if q < 45246648 then (if q < 45022209 then (if q < 44913176 then (q == 44910566) else (q == 44913176)) else (if q < 45024819 then (q == 45022209) else (q == 45024819))) else (if q < 45354451 then (if q < 45317481 then (q == 45246648) else (q == 45317481)) else (if q < 45355350 then (q == 45354451) else (q == 45355350)))) else (if q < 45611591 then (if q < 45522546 then (if q < 45471269 then (q == 45413844) else (q == 45471269)) else (if q < 45582912 then (q == 45522546) else (q == 45582912))) else (if q < 45688880 then (if q < 45660711 then (q == 45611591) else (q == 45660711)) else (if q < 45753010 then (q == 45688880) else (q == 45753010))))) else (if q < 46536937 then (if q < 46169684 then (if q < 45994183 then (if q < 45922954 then (q == 45904253) else (q == 45922954)) else (if q < 46101986 then (q == 45994183) else (q == 46101986))) else (if q < 46358483 then (if q < 46218804 then (q == 46169684) else (q == 46218804)) else (if q < 46359126 then (q == 46358483) else (q == 46359126)))) else (if q < 47105119 then (if q < 46765398 then (if q < 46653755 then (q == 46536937) else (q == 46653755)) else (if q < 46917219 then (q == 46765398) else (q == 46917219))) else (if q < 47108628 then (if q < 47106018 then (q == 47105119) else (q == 47106018)) else (if q < 47284472 then (q == 47108628) else (if q < 47352170 then (q == 47284472) else (q == 47352170))))))) else (if q < 48620746 then (if q < 48118406 then (if q < 47666721 then (if q < 47438260 then (if q < 47401290 then (q == 47370871) else (q == 47401290)) else (if q < 47549903 then (q == 47438260) else (q == 47549903))) else (if q < 48099705 then (if q < 47889945 then (q == 47666721) else (q == 47889945)) else (if q < 48117507 then (q == 48099705) else (q == 48117507)))) else (if q < 48448038 then (if q < 48185795 then (if q < 48120409 then (q == 48118406) else (q == 48120409)) else (if q < 48287605 then (q == 48185795) else (q == 48287605))) else (if q < 48553036 then (if q < 48450648 then (q == 48448038) else (q == 48450648)) else (if q < 48571877 then (q == 48553036) else (q == 48571877))))) else (if q < 49337862 then (if q < 49132797 then (if q < 48849207 then (if q < 48732389 then (q == 48620746) else (q == 48732389)) else (if q < 48867944 then (q == 48849207) else (q == 48867944))) else (if q < 49299993 then (if q < 49198183 then (q == 49132797) else (q == 49198183)) else (if q < 49300571 then (q == 49299993) else (q == 49300571)))) else (if q < 49633134 then (if q < 49565424 then (if q < 49368281 then (q == 49337862) else (q == 49368281)) else (if q < 49630524 then (q == 49565424) else (q == 49630524))) else (if q < 49735522 then (if q < 49633712 then (q == 49633134) else (q == 49633712)) else (if q < 49880332 then (q == 49735522) else (if q < 49895955 then (q == 49880332) else (q == 49895955))))))))) else (if q < 56387928 then (if q < 52714901 then (if q < 51216606 then (if q < 50483057 then (if q < 50312959 then (if q < 50085397 then (if q < 50084498 then (q == 49976695) else (q == 50084498)) else (if q < 50201316 then (q == 50085397) else (q == 50201316))) else (if q < 50380669 then (if q < 50315861 then (q == 50312959) else (q == 50315861)) else (if q < 50467104 then (q == 50380669) else (q == 50467104)))) else (if q < 50816198 then (if q < 50646100 then (if q < 50643490 then (q == 50483057) else (q == 50643490)) else (if q < 50747910 then (q == 50646100) else (q == 50747910))) else (if q < 51078441 then (if q < 50899731 then (q == 50816198) else (q == 50899731)) else (if q < 51099788 then (q == 51078441) else (q == 51099788))))) else (if q < 51828586 then (if q < 51495445 then (if q < 51328249 then (if q < 51266984 then (q == 51216606) else (q == 51266984)) else (if q < 51383802 then (q == 51328249) else (q == 51383802))) else (if q < 51649233 then (if q < 51532415 then (q == 51495445) else (q == 51532415)) else (if q < 51825976 then (q == 51649233) else (q == 51825976)))) else (if q < 52082217 then (if q < 51915021 then (if q < 51847323 then (q == 51828586) else (q == 51847323)) else (if q < 51964141 then (q == 51915021) else (q == 51964141))) else (if q < 52279950 then (if q < 52168307 then (q == 52082217) else (q == 52168307)) else (if q < 52396768 then (q == 52279950) else (if q < 52662556 then (q == 52396768) else (q == 52662556))))))) else (if q < 54363181 then (if q < 53462436 then (if q < 53183597 then (if q < 52850456 then (if q < 52831719 then (q == 52714901) else (q == 52831719)) else (if q < 53180695 then (q == 52850456) else (q == 53180695))) else (if q < 53350793 then (if q < 53295240 then (q == 53183597) else (q == 53295240)) else (if q < 53412058 then (q == 53350793) else (q == 53412058)))) else (if q < 53931132 then (if q < 53616224 then (if q < 53579254 then (q == 53462436) else (q == 53579254)) else (if q < 53862844 then (q == 53616224) else (q == 53862844))) else (if q < 54195985 then (if q < 54193375 then (q == 53931132) else (q == 54193375)) else (if q < 54298373 then (q == 54195985) else (q == 54298373))))) else (if q < 55376147 then (if q < 54798710 then (if q < 54626002 then (if q < 54363759 then (q == 54363181) else (q == 54363759)) else (if q < 54628612 then (q == 54626002) else (q == 54628612))) else (if q < 55045908 then (if q < 54943520 then (q == 54798710) else (q == 54943520)) else (if q < 55310761 then (q == 55045908) else (q == 55310761)))) else (if q < 55808488 then (if q < 55546245 then (if q < 55379049 then (q == 55376147) else (q == 55379049)) else (if q < 55641292 then (q == 55546245) else (q == 55641292))) else (if q < 55829835 then (if q < 55811098 then (q == 55808488) else (q == 55811098)) else (if q < 55946653 then (q == 55829835) else (if q < 56058296 then (q == 55946653) else (q == 56058296)))))))) else (if q < 62133265 then (if q < 59361561 then (if q < 57835845 then (if q < 56645068 then (if q < 56391437 then (if q < 56388827 then (q == 56387928) else (q == 56388827)) else (if q < 56558633 then (q == 56391437) else (q == 56558633))) else (if q < 57394570 then (if q < 57277752 then (q == 56645068) else (q == 57277752)) else (if q < 57570414 then (q == 57394570) else (q == 57570414)))) else (if q < 58471737 then (if q < 58025287 then (if q < 57913644 then (q == 57835845) else (q == 57913644)) else (if q < 58142105 then (q == 58025287) else (q == 58142105))) else (if q < 58926032 then (if q < 58583380 then (q == 58471737) else (q == 58583380)) else (if q < 59018331 then (q == 58926032) else (q == 59018331))))) else (if q < 60666611 then (if q < 59919654 then (if q < 59654223 then (if q < 59484125 then (q == 59361561) else (q == 59484125)) else (if q < 59765866 then (q == 59654223) else (q == 59765866))) else (if q < 60371339 then (if q < 60109096 then (q == 59919654) else (q == 60109096)) else (if q < 60373949 then (q == 60371339) else (q == 60373949)))) else (if q < 61121484 then (if q < 60932042 then (if q < 60667189 then (q == 60666611) else (q == 60667189)) else (if q < 61102140 then (q == 60932042) else (q == 61102140))) else (if q < 61679577 then (if q < 61451116 then (q == 61121484) else (q == 61451116)) else (if q < 61849675 then (q == 61679577) else (if q < 62114528 then (q == 61849675) else (q == 62114528))))))) else (if q < 65832187 then (if q < 64081519 then (if q < 62899033 then (if q < 62633602 then (if q < 62565892 then (q == 62133265) else (q == 62565892)) else (if q < 62862063 then (q == 62633602) else (q == 62862063))) else (if q < 63646568 then (if q < 63581182 then (q == 62899033) else (q == 63581182)) else (if q < 63748378 then (q == 63646568) else (q == 63748378)))) else (if q < 64829054 then (if q < 64328717 then (if q < 64217074 then (q == 64081519) else (q == 64217074)) else (if q < 64649701 then (q == 64328717) else (q == 64649701))) else (if q < 65662089 then (if q < 65229462 then (q == 64829054) else (q == 65229462)) else (if q < 65664991 then (q == 65662089) else (q == 65664991))))) else (if q < 68644370 then (if q < 67196453 then (if q < 66677379 then (if q < 66412526 then (q == 65832187) else (q == 66412526)) else (if q < 66844575 then (q == 66677379) else (q == 66844575))) else (if q < 67629080 then (if q < 67424914 then (q == 67196453) else (q == 67424914)) else (if q < 68311229 then (q == 67629080) else (q == 68311229)))) else (if q < 71407426 then (if q < 69391905 then (if q < 68811566 then (q == 68644370) else (q == 68811566)) else (if q < 70395038 then (q == 69391905) else (q == 70395038))) else (if q < 73932510 then (if q < 73374417 then (q == 71407426) else (q == 73374417)) else (if q < 75114996 then (q == 73932510) else (if q < 79677847 then (q == 75114996) else (q == 79677847))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 249292987 17295624 hit4) (upCost.drop 0) 4 80432872 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 16) 2 79677847 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 16) 1 60145894 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 15) 2 79677847 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 79677847 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 79677847 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 15) 1 60445413 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 14) 2 79677847 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 79677847 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 79677847 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 14) 1 60936866 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 13) 2 79677847 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 79677847 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 79677847 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 13) 1 61482202 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 12) 2 79677847 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 79677847 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 79677847 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 12) 1 61676608 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 11) 2 79677847 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 79677847 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 79677847 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 11) 1 62749859 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 10) 2 79677847 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 79677847 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 79677847 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 10) 1 62985795 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 9) 2 79677847 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 79677847 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 79677847 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 9) 1 63480172 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 8) 2 79677847 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 79677847 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 79677847 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 8) 1 63738925 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 7) 2 79677847 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 79677847 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 79677847 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 7) 1 65463426 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 6) 2 79677847 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 79677847 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 79677847 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 6) 1 67508651 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 5) 2 79677847 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 79677847 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 79677847 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 5) 1 68268086 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 4) 2 79677847 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 79677847 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 79677847 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 4) 1 68663172 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 3) 2 79677847 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 79677847 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 79677847 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 3) 1 69484993 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 2) 2 79677847 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 2 79677847 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 2 79677847 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 2) 1 70799631 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 1) 2 79677847 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 2) 2 79677847 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 2) 2 79677847 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 1) 1 71260439 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 79677847 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 1) 2 79677847 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 1) 2 79677847 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249292987 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249292987 97728496 2 4 17295624 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := SparseExchangePoints.answer
