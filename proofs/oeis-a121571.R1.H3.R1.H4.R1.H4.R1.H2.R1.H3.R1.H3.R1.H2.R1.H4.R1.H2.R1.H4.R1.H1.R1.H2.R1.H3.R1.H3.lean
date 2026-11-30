import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 255845658+91175825 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 30234245 then (if q < 26013725 then (if q < 24293785 then (if q < 23281397 then (if q < 22845868 then (if q < 22630495 then (if q < 22550596 then (if q < 22466164 then (q == 22464161) else (q == 22466164)) else (if q < 22553206 then (q == 22550596) else (q == 22553206))) else (if q < 22707337 then (if q < 22694625 then (q == 22630495) else (q == 22694625)) else (if q < 22750436 then (q == 22707337) else (q == 22750436)))) else (if q < 23043601 then (if q < 22917632 then (if q < 22846446 then (q == 22845868) else (q == 22846446)) else (if q < 22935798 then (q == 22917632) else (q == 22935798))) else (if q < 23139964 then (if q < 23111299 then (q == 23043601) else (q == 23111299)) else (if q < 23183280 then (q == 23139964) else (if q < 23213699 then (q == 23183280) else (q == 23213699)))))) else (if q < 23819172 then (if q < 23478552 then (if q < 23300741 then (if q < 23300098 then (q == 23281397) else (q == 23300098)) else (if q < 23475942 then (q == 23300741) else (q == 23475942))) else (if q < 23497971 then (if q < 23479130 then (q == 23478552) else (q == 23479130)) else (if q < 23630373 then (q == 23497971) else (if q < 23741373 then (q == 23630373) else (q == 23741373))))) else (if q < 24028932 then (if q < 23858834 then (if q < 23822113 then (q == 23819172) else (q == 23822113)) else (if q < 23930815 then (q == 23858834) else (q == 23930815))) else (if q < 24047633 then (if q < 24046734 then (q == 24028932) else (q == 24046734)) else (if q < 24155254 then (q == 24047633) else (if q < 24226087 then (q == 24155254) else (q == 24226087))))))) else (if q < 25078290 then (if q < 24597486 then (if q < 24379875 then (if q < 24322450 then (if q < 24312522 then (q == 24293785) else (q == 24312522)) else (if q < 24377265 then (q == 24322450) else (q == 24377265))) else (if q < 24491518 then (if q < 24488908 then (q == 24379875) else (q == 24488908)) else (if q < 24501104 then (q == 24491518) else (q == 24501104)))) else (if q < 24831560 then (if q < 24745149 then (if q < 24661616 then (q == 24597486) else (q == 24661616)) else (if q < 24812859 then (q == 24745149) else (q == 24812859))) else (if q < 24923859 then (if q < 24902789 then (q == 24831560) else (q == 24902789)) else (if q < 25041320 then (q == 24923859) else (if q < 25062024 then (q == 25041320) else (q == 25062024)))))) else (if q < 25562361 then (if q < 25267089 then (if q < 25155579 then (if q < 25127410 then (q == 25078290) else (q == 25127410)) else (if q < 25229220 then (q == 25155579) else (q == 25229220))) else (if q < 25494651 then (if q < 25389653 then (q == 25267089) else (q == 25389653)) else (if q < 25513492 then (q == 25494651) else (if q < 25559751 then (q == 25513492) else (q == 25559751))))) else (if q < 25809559 then (if q < 25674004 then (if q < 25671394 then (q == 25562361) else (q == 25671394)) else (if q < 25760439 then (q == 25674004) else (q == 25760439))) else (if q < 25825825 then (if q < 25825182 then (q == 25809559) else (q == 25825182)) else (if q < 25905922 then (q == 25825825) else (if q < 25927635 then (q == 25905922) else (q == 25927635)))))))) else (if q < 28011444 then (if q < 27007668 then (if q < 26396331 then (if q < 26279477 then (if q < 26242186 then (if q < 26014624 then (q == 26013725) else (q == 26014624)) else (if q < 26260776 then (q == 26242186) else (q == 26260776))) else (if q < 26338065 then (if q < 26309896 then (q == 26279477) else (q == 26309896)) else (if q < 26388794 then (q == 26338065) else (q == 26388794)))) else (if q < 26575327 then (if q < 26572139 then (if q < 26507974 then (q == 26396331) else (q == 26507974)) else (if q < 26572717 then (q == 26572139) else (q == 26572717))) else (if q < 26828958 then (if q < 26677137 then (q == 26575327) else (q == 26677137)) else (if q < 26837570 then (q == 26828958) else (if q < 26918310 then (q == 26837570) else (q == 26918310)))))) else (if q < 27424672 then (if q < 27029015 then (if q < 27026113 then (if q < 27008311 then (q == 27007668) else (q == 27008311)) else (if q < 27027012 then (q == 27026113) else (q == 27027012))) else (if q < 27257476 then (if q < 27196211 then (q == 27029015) else (q == 27196211)) else (if q < 27356644 then (q == 27257476) else (if q < 27408719 then (q == 27356644) else (q == 27408719))))) else (if q < 27755203 then (if q < 27480483 then (if q < 27461642 then (q == 27424672) else (q == 27461642)) else (if q < 27585105 then (q == 27480483) else (q == 27585105))) else (if q < 27776550 then (if q < 27757813 then (q == 27755203) else (q == 27757813)) else (if q < 27841346 then (q == 27776550) else (if q < 27844248 then (q == 27841346) else (q == 27844248))))))) else (if q < 29023832 then (if q < 28474030 then (if q < 28041403 then (if q < 28038576 then (if q < 28020056 then (q == 28011444) else (q == 28020056)) else (if q < 28038793 then (q == 28038576) else (q == 28038793))) else (if q < 28209177 then (if q < 28208599 then (q == 28041403) else (q == 28208599)) else (if q < 28471420 then (q == 28209177) else (q == 28471420)))) else (if q < 28767591 then (if q < 28591783 then (if q < 28539130 then (q == 28474030) else (q == 28539130)) else (if q < 28644128 then (q == 28591783) else (q == 28644128))) else (if q < 28804561 then (if q < 28788938 then (q == 28767591) else (q == 28788938)) else (if q < 28856636 then (q == 28804561) else (if q < 28885301 then (q == 28856636) else (q == 28885301)))))) else (if q < 29552096 then (if q < 29224467 then (if q < 29221062 then (if q < 29109922 then (q == 29023832) else (q == 29109922)) else (if q < 29221565 then (q == 29221062) else (q == 29221565))) else (if q < 29391663 then (if q < 29375710 then (q == 29224467) else (q == 29375710)) else (if q < 29443394 then (q == 29391663) else (if q < 29486710 then (q == 29443394) else (q == 29486710))))) else (if q < 29792071 then (if q < 29653906 then (if q < 29604171 then (q == 29552096) else (q == 29604171)) else (if q < 29656516 then (q == 29653906) else (q == 29656516))) else (if q < 29987047 then (if q < 29808337 then (q == 29792071) else (q == 29808337)) else (if q < 30122602 then (q == 29987047) else (if q < 30125212 then (q == 30122602) else (q == 30125212))))))))) else (if q < 37380343 then (if q < 33499641 then (if q < 31570519 then (if q < 30734582 then (if q < 30490486 then (if q < 30292408 then (if q < 30236855 then (q == 30234245) else (q == 30236855)) else (if q < 30404051 then (q == 30292408) else (q == 30404051))) else (if q < 30557839 then (if q < 30555229 then (q == 30490486) else (q == 30555229)) else (if q < 30625880 then (q == 30557839) else (q == 30625880)))) else (if q < 30990823 then (if q < 30872747 then (if q < 30823627 then (q == 30734582) else (q == 30823627)) else (if q < 30900916 then (q == 30872747) else (q == 30900916))) else (if q < 31239988 then (if q < 31134990 then (q == 30990823) else (q == 31134990)) else (if q < 31305374 then (q == 31239988) else (if q < 31567617 then (q == 31305374) else (q == 31567617)))))) else (if q < 32487860 then (if q < 31759062 then (if q < 31737715 then (if q < 31571162 then (q == 31570519) else (q == 31571162)) else (if q < 31740325 then (q == 31737715) else (q == 31740325))) else (if q < 32317155 then (if q < 31987523 then (q == 31759062) else (q == 31987523)) else (if q < 32318054 then (q == 32317155) else (if q < 32320664 then (q == 32318054) else (q == 32320664))))) else (if q < 32771450 then (if q < 32582907 then (if q < 32574295 then (q == 32487860) else (q == 32574295)) else (if q < 32750103 then (q == 32582907) else (q == 32750103))) else (if q < 33206979 then (if q < 33101981 then (q == 32771450) else (q == 33101981)) else (if q < 33329543 then (q == 33206979) else (if q < 33330442 then (q == 33329543) else (q == 33330442))))))) else (if q < 35296534 then (if q < 34512029 then (if q < 33783913 then (if q < 33586683 then (if q < 33534608 then (q == 33499641) else (q == 33534608)) else (if q < 33765072 then (q == 33586683) else (q == 33765072))) else (if q < 34216757 then (if q < 33954514 then (q == 33783913) else (q == 33954514)) else (if q < 34219367 then (q == 34216757) else (q == 34219367)))) else (if q < 34777460 then (if q < 34549898 then (if q < 34512607 then (q == 34512029) else (q == 34512607)) else (if q < 34717094 then (q == 34549898) else (q == 34717094))) else (if q < 34947558 then (if q < 34855259 then (q == 34777460) else (q == 34855259)) else (if q < 34966902 then (q == 34947558) else (if q < 35188731 then (q == 34966902) else (q == 35188731)))))) else (if q < 36303176 then (if q < 35553674 then (if q < 35413352 then (if q < 35297433 then (q == 35296534) else (q == 35297433)) else (if q < 35524995 then (q == 35413352) else (q == 35524995))) else (if q < 35959946 then (if q < 35695093 then (q == 35553674) else (q == 35695093)) else (if q < 36111767 then (q == 35959946) else (if q < 36300566 then (q == 36111767) else (q == 36300566))))) else (if q < 36744451 then (if q < 36595838 then (if q < 36479020 then (q == 36303176) else (q == 36479020)) else (if q < 36707481 then (q == 36595838) else (q == 36707481))) else (if q < 37050711 then (if q < 36861269 then (q == 36744451) else (q == 36861269)) else (if q < 37294253 then (q == 37050711) else (if q < 37312954 then (q == 37294253) else (q == 37312954)))))))) else (if q < 41857104 then (if q < 39575795 then (if q < 38562829 then (if q < 38043755 then (if q < 37608804 then (if q < 37491986 then (q == 37380343) else (q == 37491986)) else (if q < 37926937 then (q == 37608804) else (q == 37926937))) else (if q < 38392731 then (if q < 38062492 then (q == 38043755) else (q == 38062492)) else (if q < 38495119 then (q == 38392731) else (q == 38495119)))) else (if q < 39074880 then (if q < 38791290 then (if q < 38674472 then (q == 38562829) else (q == 38674472)) else (if q < 38828260 then (q == 38791290) else (q == 38828260))) else (if q < 39507507 then (if q < 39279945 then (q == 39074880) else (q == 39279945)) else (if q < 39510409 then (q == 39507507) else (if q < 39575217 then (q == 39510409) else (q == 39575217)))))) else (if q < 40758281 then (if q < 40010746 then (if q < 39838038 then (if q < 39677605 then (q == 39575795) else (q == 39677605)) else (if q < 39840648 then (q == 39838038) else (q == 39840648))) else (if q < 40522797 then (if q < 40257944 then (q == 40010746) else (q == 40257944)) else (if q < 40588183 then (q == 40522797) else (if q < 40689993 then (q == 40588183) else (q == 40689993))))) else (if q < 41158689 then (if q < 41023134 then (if q < 41020524 then (q == 40758281) else (q == 41020524)) else (if q < 41041871 then (q == 41023134) else (q == 41041871))) else (if q < 41474498 then (if q < 41270332 then (q == 41158689) else (q == 41270332)) else (if q < 41591316 then (q == 41474498) else (if q < 41770669 then (q == 41591316) else (q == 41770669))))))) else (if q < 45753181 then (if q < 44138068 then (if q < 42773802 then (if q < 42606606 then (if q < 42489788 then (q == 41857104) else (q == 42489788)) else (if q < 42656984 then (q == 42606606) else (q == 42656984))) else (if q < 43237323 then (if q < 43125680 then (q == 42773802) else (q == 43125680)) else (if q < 43354141 then (q == 43237323) else (if q < 43558307 then (q == 43354141) else (q == 43558307))))) else (if q < 44740793 then (if q < 44570695 then (if q < 44240456 then (q == 44138068) else (q == 44240456)) else (if q < 44573597 then (q == 44570695) else (q == 44573597))) else (if q < 45321132 then (if q < 45252844 then (q == 44740793) else (q == 45252844)) else (if q < 45583375 then (q == 45321132) else (if q < 45585985 then (q == 45583375) else (q == 45585985)))))) else (if q < 50874125 then (if q < 47777928 then (if q < 47219835 then (if q < 46333520 then (q == 45753181) else (q == 46333520)) else (if q < 47336653 then (q == 47219835) else (q == 47336653))) else (if q < 49303644 then (if q < 48960414 then (q == 47777928) else (q == 48960414)) else (if q < 49861737 then (q == 49303644) else (if q < 50316032 then (q == 49861737) else (q == 50316032))))) else (if q < 53523265 then (if q < 52056611 then (if q < 51044223 then (q == 50874125) else (q == 51044223)) else (if q < 52841116 then (q == 52056611) else (q == 52841116))) else (if q < 55607074 then (if q < 54023602 then (q == 53523265) else (q == 54023602)) else (if q < 56619462 then (q == 55607074) else (if q < 58586453 then (q == 56619462) else (q == 58586453))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 255845658 22424436 hit5) (upCost.drop 0) 5 68751389 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 13) 2 58586453 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 13) 1 39054500 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 12) 2 58586453 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 58586453 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 58586453 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 12) 1 39354019 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 11) 2 58586453 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 58586453 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 58586453 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 11) 1 39845472 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 10) 2 58586453 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 58586453 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 58586453 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 10) 1 40390808 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 9) 2 58586453 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 58586453 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 58586453 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 9) 1 40585214 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 8) 2 58586453 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 58586453 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 58586453 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 8) 1 41658465 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 7) 2 58586453 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 58586453 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 58586453 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 7) 1 41894401 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 6) 2 58586453 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 58586453 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 58586453 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 6) 1 42388778 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 5) 2 58586453 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 58586453 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 58586453 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 5) 1 42647531 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 4) 2 58586453 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 58586453 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 58586453 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 4) 1 44372032 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 3) 2 58586453 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 58586453 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 58586453 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 3) 1 46417257 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 2) 2 58586453 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 58586453 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 58586453 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 2) 1 47176692 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 1) 2 58586453 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 2 58586453 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 2 58586453 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 1) 1 47571778 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 58586453 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 1) 2 58586453 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 1) 2 58586453 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 255845658 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 255845658 91175825 2 5 22424436 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([11014675,11409761] : List ℕ).toFinset downCost.toFinset 2 11409761 22424436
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := SparseExchangePoints.answer
