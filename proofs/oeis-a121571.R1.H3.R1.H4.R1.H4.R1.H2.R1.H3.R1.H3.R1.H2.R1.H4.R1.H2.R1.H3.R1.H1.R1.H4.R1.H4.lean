import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+107960015 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 44601958 then (if q < 37844840 then (if q < 35234203 then (if q < 34047618 then (if q < 33300726 then (if q < 32926651 then (if q < 32776950 then (if q < 32662472 then (if q < 32631379 then (q == 32630480) else (if q < 32633989 then (q == 32631379) else (q == 32633989))) else (if q < 32670009 then (q == 32662472) else (if q < 32713451 then (q == 32670009) else (q == 32713451)))) else (if q < 32846752 then (if q < 32781652 then (q == 32776950) else (if q < 32832570 then (q == 32781652) else (q == 32832570))) else (if q < 32849362 then (q == 32846752) else (if q < 32867239 then (q == 32849362) else (q == 32867239))))) else (if q < 33056681 then (if q < 32963621 then (if q < 32935783 then (q == 32926651) else (if q < 32951750 then (q == 32935783) else (q == 32951750))) else (if q < 32977380 then (q == 32963621) else (if q < 32978882 then (q == 32977380) else (q == 32978882)))) else (if q < 33181546 then (if q < 33106582 then (q == 33056681) else (if q < 33112183 then (q == 33106582) else (q == 33112183))) else (if q < 33192923 then (if q < 33192082 then (q == 33181546) else (q == 33192082)) else (if q < 33300083 then (q == 33192923) else (q == 33300083)))))) else (if q < 33711156 then (if q < 33412909 then (if q < 33362180 then (if q < 33318924 then (q == 33300726) else (if q < 33321534 then (q == 33318924) else (q == 33321534))) else (if q < 33370734 then (q == 33362180) else (if q < 33410007 then (q == 33370734) else (q == 33410007)))) else (if q < 33580105 then (if q < 33417544 then (q == 33412909) else (if q < 33479436 then (q == 33417544) else (q == 33479436))) else (if q < 33614774 then (if q < 33596254 then (q == 33580105) else (q == 33596254)) else (if q < 33645770 then (q == 33614774) else (q == 33645770))))) else (if q < 33844958 then (if q < 33786286 then (if q < 33713964 then (q == 33711156) else (if q < 33735677 then (q == 33713964) else (q == 33735677))) else (if q < 33812966 then (q == 33786286) else (if q < 33825607 then (q == 33812966) else (q == 33825607)))) else (if q < 33879627 then (if q < 33852495 then (q == 33844958) else (if q < 33863695 then (q == 33852495) else (q == 33863695))) else (if q < 33964138 then (if q < 33942425 then (q == 33879627) else (q == 33942425)) else (if q < 33996406 then (q == 33964138) else (q == 33996406))))))) else (if q < 34554499 then (if q < 34312471 then (if q < 34146107 then (if q < 34069069 then (if q < 34049725 then (q == 34047618) else (if q < 34050228 then (q == 34049725) else (q == 34050228))) else (if q < 34078397 then (q == 34069069) else (if q < 34118269 then (q == 34078397) else (q == 34118269)))) else (if q < 34218913 then (if q < 34161368 then (q == 34146107) else (if q < 34196836 then (q == 34161368) else (q == 34196836))) else (if q < 34289068 then (if q < 34272057 then (q == 34218913) else (q == 34272057)) else (if q < 34294669 then (q == 34289068) else (q == 34294669))))) else (if q < 34393305 then (if q < 34374568 then (if q < 34316016 then (q == 34312471) else (if q < 34364032 then (q == 34316016) else (q == 34364032))) else (if q < 34380759 then (q == 34374568) else (if q < 34383700 then (q == 34380759) else (q == 34383700)))) else (if q < 34461499 then (if q < 34425297 then (q == 34393305) else (if q < 34432834 then (q == 34425297) else (q == 34432834))) else (if q < 34483212 then (if q < 34482569 then (q == 34461499) else (q == 34482569)) else (if q < 34504598 then (q == 34483212) else (q == 34504598)))))) else (if q < 34797260 then (if q < 34648174 then (if q < 34627162 then (if q < 34592493 then (q == 34554499) else (if q < 34600030 then (q == 34592493) else (q == 34600030))) else (if q < 34629463 then (q == 34627162) else (if q < 34637000 then (q == 34629463) else (q == 34637000)))) else (if q < 34726352 then (if q < 34714289 then (q == 34648174) else (if q < 34723742 then (q == 34714289) else (q == 34723742))) else (if q < 34748643 then (if q < 34743941 then (q == 34726352) else (q == 34743941)) else (if q < 34766841 then (q == 34748643) else (q == 34766841))))) else (if q < 35060006 then (if q < 34893642 then (if q < 34825932 then (q == 34797260) else (if q < 34865461 then (q == 34825932) else (q == 34865461))) else (if q < 34944371 then (q == 34893642) else (if q < 35019592 then (q == 34944371) else (q == 35019592)))) else (if q < 35062908 then (if q < 35062113 then (q == 35060006) else (if q < 35062691 then (q == 35062113) else (q == 35062691))) else (if q < 35230104 then (if q < 35159073 then (q == 35062908) else (q == 35159073)) else (if q < 35232714 then (q == 35230104) else (q == 35232714)))))))) else (if q < 36399825 then (if q < 35819486 then (if q < 35495535 then (if q < 35376998 then (if q < 35302034 then (if q < 35260883 then (q == 35234203) else (if q < 35284445 then (q == 35260883) else (q == 35284445))) else (if q < 35311612 then (q == 35302034) else (if q < 35319149 then (q == 35311612) else (q == 35319149)))) else (if q < 35401399 then (if q < 35384535 then (q == 35376998) else (if q < 35393147 then (q == 35384535) else (q == 35393147))) else (if q < 35473887 then (if q < 35454543 then (q == 35401399) else (q == 35454543)) else (if q < 35494957 then (q == 35473887) else (q == 35494957))))) else (if q < 35646778 then (if q < 35516986 then (if q < 35513477 then (q == 35495535) else (if q < 35514376 then (q == 35513477) else (q == 35514376))) else (if q < 35563245 then (q == 35516986) else (if q < 35566186 then (q == 35563245) else (q == 35566186)))) else (if q < 35729579 then (if q < 35649388 then (q == 35646778) else (if q < 35726677 then (q == 35649388) else (q == 35726677))) else (if q < 35809648 then (if q < 35736985 then (q == 35729579) else (q == 35736985)) else (if q < 35811949 then (q == 35809648) else (q == 35811949)))))) else (if q < 36075079 then (if q < 35947504 then (if q < 35896775 then (if q < 35841222 then (q == 35819486) else (if q < 35846618 then (q == 35841222) else (q == 35846618))) else (if q < 35909416 then (q == 35896775) else (if q < 35931129 then (q == 35909416) else (q == 35931129)))) else (if q < 36031980 then (if q < 35981738 then (q == 35947504) else (if q < 36008418 then (q == 35981738) else (q == 36008418))) else (if q < 36059147 then (if q < 36047947 then (q == 36031980) else (q == 36047947)) else (if q < 36066684 then (q == 36059147) else (q == 36066684))))) else (if q < 36245177 then (if q < 36171659 then (if q < 36075296 then (q == 36075079) else (if q < 36162206 then (q == 36075296) else (q == 36162206))) else (if q < 36202078 then (q == 36171659) else (if q < 36242492 then (q == 36202078) else (q == 36242492)))) else (if q < 36341559 then (if q < 36279462 then (q == 36245177) else (if q < 36331537 then (q == 36279462) else (q == 36331537))) else (if q < 36396280 then (if q < 36392288 then (q == 36341559) else (q == 36392288)) else (if q < 36396923 then (q == 36396280) else (q == 36396923))))))) else (if q < 37029104 then (if q < 36695963 then (if q < 36528767 then (if q < 36477114 then (if q < 36466931 then (q == 36399825) else (if q < 36467509 then (q == 36466931) else (q == 36467509))) else (if q < 36484520 then (q == 36477114) else (if q < 36507923 then (q == 36484520) else (q == 36507923)))) else (if q < 36575633 then (if q < 36559484 then (q == 36528767) else (if q < 36567021 then (q == 36559484) else (q == 36567021))) else (if q < 36662068 then (if q < 36594153 then (q == 36575633) else (q == 36594153)) else (if q < 36678021 then (q == 36662068) else (q == 36678021))))) else (if q < 36909741 then (if q < 36831874 then (if q < 36741967 then (q == 36695963) else (if q < 36829264 then (q == 36741967) else (q == 36829264))) else (if q < 36832452 then (q == 36831874) else (if q < 36909163 then (q == 36832452) else (q == 36909163)))) else (if q < 36921804 then (if q < 36918295 then (q == 36909741) else (if q < 36919194 then (q == 36918295) else (q == 36919194))) else (if q < 36961394 then (if q < 36959892 then (q == 36921804) else (q == 36959892)) else (if q < 37026997 then (q == 36961394) else (q == 37026997)))))) else (if q < 37461948 then (if q < 37251436 then (if q < 37143815 then (if q < 37079072 then (q == 37029104) else (if q < 37094695 then (q == 37079072) else (q == 37094695))) else (if q < 37174594 then (q == 37143815) else (if q < 37214466 then (q == 37174594) else (q == 37214466)))) else (if q < 37344692 then (if q < 37257565 then (q == 37251436) else (if q < 37276302 then (q == 37257565) else (q == 37276302))) else (if q < 37409603 then (if q < 37395421 then (q == 37344692) else (q == 37395421)) else (if q < 37412213 then (q == 37409603) else (q == 37412213))))) else (if q < 37597286 then (if q < 37514601 then (if q < 37479897 then (q == 37461948) else (if q < 37489502 then (q == 37479897) else (q == 37489502))) else (if q < 37578766 then (q == 37514601) else (if q < 37579409 then (q == 37578766) else (q == 37579409)))) else (if q < 37693668 then (if q < 37649995 then (q == 37597286) else (if q < 37690409 then (q == 37649995) else (q == 37690409))) else (if q < 37776639 then (if q < 37708929 then (q == 37693668) else (q == 37708929)) else (if q < 37842230 then (q == 37776639) else (q == 37842230))))))))) else (if q < 40764929 then (if q < 39155344 then (if q < 38526989 then (if q < 38159105 then (if q < 38042070 then (if q < 37933585 then (if q < 37922129 then (q == 37844840) else (if q < 37925031 then (q == 37922129) else (q == 37925031))) else (if q < 37998971 then (q == 37933585) else (if q < 38014938 then (q == 37998971) else (q == 38014938)))) else (if q < 38100781 then (if q < 38042287 then (q == 38042070) else (if q < 38092227 then (q == 38042287) else (q == 38092227))) else (if q < 38142956 then (q == 38100781) else (if q < 38143880 then (q == 38142956) else (q == 38143880))))) else (if q < 38363271 then (if q < 38298528 then (if q < 38209483 then (q == 38159105) else (if q < 38277181 then (q == 38209483) else (q == 38277181))) else (if q < 38326301 then (q == 38298528) else (if q < 38357080 then (q == 38326301) else (q == 38357080)))) else (if q < 38407809 then (if q < 38366212 then (q == 38363271) else (if q < 38375817 then (q == 38366212) else (q == 38375817))) else (if q < 38433922 then (if q < 38415346 then (q == 38407809) else (q == 38415346)) else (if q < 38474914 then (q == 38433922) else (q == 38474914)))))) else (if q < 38891415 then (if q < 38708958 then (if q < 38612576 then (if q < 38591732 then (q == 38526989) else (if q < 38609674 then (q == 38591732) else (q == 38609674))) else (if q < 38662383 then (q == 38612576) else (if q < 38681120 then (q == 38662383) else (q == 38681120)))) else (if q < 38851919 then (if q < 38724219 then (q == 38708958) else (if q < 38779772 then (q == 38724219) else (q == 38779772))) else (if q < 38857520 then (if q < 38856621 then (q == 38851919) else (q == 38856621)) else (if q < 38876154 then (q == 38857520) else (q == 38876154))))) else (if q < 39045203 then (if q < 39002104 then (if q < 38926883 then (q == 38891415) else (if q < 38937419 then (q == 38926883) else (q == 38937419))) else (if q < 39024716 then (q == 39002104) else (if q < 39027326 then (q == 39024716) else (q == 39027326)))) else (if q < 39104615 then (if q < 39045420 then (q == 39045203) else (if q < 39046063 then (q == 39045420) else (q == 39046063))) else (if q < 39113747 then (if q < 39110806 then (q == 39104615) else (q == 39110806)) else (if q < 39141585 then (q == 39113747) else (q == 39141585))))))) else (if q < 40057591 then (if q < 39624964 then (if q < 39375659 then (if q < 39224556 then (if q < 39162881 then (q == 39155344) else (if q < 39181457 then (q == 39162881) else (q == 39181457))) else (if q < 39284546 then (q == 39224556) else (if q < 39360111 then (q == 39284546) else (q == 39360111)))) else (if q < 39484976 then (if q < 39446888 then (q == 39375659) else (if q < 39456493 then (q == 39446888) else (q == 39456493))) else (if q < 39548698 then (if q < 39545757 then (q == 39484976) else (q == 39545757)) else (if q < 39604156 then (q == 39548698) else (q == 39604156))))) else (if q < 39795565 then (if q < 39792160 then (if q < 39657400 then (q == 39624964) else (if q < 39774218 then (q == 39657400) else (q == 39774218))) else (if q < 39792738 then (q == 39792160) else (if q < 39792955 then (q == 39792738) else (q == 39792955)))) else (if q < 39964250 then (if q < 39823734 then (q == 39795565) else (if q < 39889120 then (q == 39823734) else (q == 39889120))) else (if q < 40017394 then (if q < 40014492 then (q == 39964250) else (q == 40014492)) else (if q < 40039107 then (q == 40017394) else (q == 40039107)))))) else (if q < 40374800 then (if q < 40227689 then (if q < 40126096 then (if q < 40057808 then (q == 40057591) else (if q < 40123194 then (q == 40057808) else (q == 40123194))) else (if q < 40129037 then (q == 40126096) else (if q < 40184590 then (q == 40129037) else (q == 40184590)))) else (if q < 40299836 then (if q < 40293292 then (q == 40227689) else (if q < 40296233 then (q == 40293292) else (q == 40296233))) else (if q < 40353658 then (if q < 40324071 then (q == 40299836) else (q == 40324071)) else (if q < 40372499 then (q == 40353658) else (q == 40372499))))) else (if q < 40558145 then (if q < 40459626 then (if q < 40382337 then (q == 40374800) else (if q < 40450021 then (q == 40382337) else (q == 40450021))) else (if q < 40467032 then (q == 40459626) else (if q < 40493980 then (q == 40467032) else (q == 40493980)))) else (if q < 40576665 then (if q < 40558723 then (q == 40558145) else (if q < 40571269 then (q == 40558723) else (q == 40571269))) else (if q < 40629374 then (if q < 40610798 then (q == 40576665) else (q == 40610798)) else (if q < 40667462 then (q == 40629374) else (q == 40667462)))))))) else (if q < 42380042 then (if q < 41536144 then (if q < 41122335 then (if q < 40932893 then (if q < 40805343 then (if q < 40786642 then (q == 40764929) else (if q < 40805126 then (q == 40786642) else (q == 40805126))) else (if q < 40808028 then (q == 40805343) else (if q < 40904410 then (q == 40808028) else (q == 40904410)))) else (if q < 41029782 then (if q < 40940430 then (q == 40932893) else (if q < 40975224 then (q == 40940430) else (q == 40975224))) else (if q < 41052073 then (if q < 41047371 then (q == 41029782) else (q == 41047371)) else (if q < 41071606 then (q == 41052073) else (q == 41071606))))) else (if q < 41240872 then (if q < 41196978 then (if q < 41129872 then (q == 41122335) else (if q < 41138484 then (q == 41129872) else (q == 41138484))) else (if q < 41197556 then (q == 41196978) else (if q < 41240077 then (q == 41197556) else (q == 41240077)))) else (if q < 41392115 then (if q < 41258814 then (q == 41240872) else (if q < 41305680 then (q == 41258814) else (q == 41305680))) else (if q < 41462409 then (if q < 41394725 then (q == 41392115) else (q == 41394725)) else (if q < 41472014 then (q == 41462409) else (q == 41472014)))))) else (if q < 41987612 then (if q < 41741209 then (if q < 41632507 then (if q < 41571111 then (q == 41536144) else (if q < 41591955 then (q == 41571111) else (q == 41591955))) else (if q < 41680428 then (q == 41632507) else (if q < 41687965 then (q == 41680428) else (q == 41687965)))) else (if q < 41820416 then (if q < 41759151 then (q == 41741209) else (if q < 41777317 then (q == 41759151) else (q == 41777317))) else (if q < 41952818 then (if q < 41907543 then (q == 41820416) else (q == 41907543)) else (if q < 41981483 then (q == 41952818) else (q == 41981483))))) else (if q < 42142260 then (if q < 42115379 then (if q < 42024582 then (q == 41987612) else (if q < 42024799 then (q == 42024582) else (q == 42024799))) else (if q < 42122916 then (q == 42115379) else (if q < 42141617 then (q == 42122916) else (q == 42141617)))) else (if q < 42234559 then (if q < 42209944 then (q == 42142260) else (if q < 42212846 then (q == 42209944) else (q == 42212846))) else (if q < 42320649 then (if q < 42253260 then (q == 42234559) else (q == 42253260)) else (if q < 42339490 then (q == 42320649) else (q == 42339490))))))) else (if q < 43429400 then (if q < 42870451 then (if q < 42700353 then (if q < 42644895 then (if q < 42577789 then (q == 42380042) else (if q < 42582892 then (q == 42577789) else (q == 42582892))) else (if q < 42655078 then (q == 42644895) else (if q < 42663632 then (q == 42655078) else (q == 42663632)))) else (if q < 42772117 then (if q < 42706731 then (q == 42700353) else (if q < 42753597 then (q == 42706731) else (q == 42753597))) else (if q < 42840032 then (if q < 42772334 then (q == 42772117) else (q == 42772334)) else (if q < 42862914 then (q == 42840032) else (q == 42862914))))) else (if q < 43163969 then (if q < 42996773 then (if q < 42889152 then (q == 42870451) else (if q < 42919931 then (q == 42889152) else (q == 42919931))) else (if q < 43135304 then (q == 42996773) else (if q < 43135882 then (q == 43135304) else (q == 43135882)))) else (if q < 43330427 then (if q < 43207068 then (q == 43163969) else (if q < 43225234 then (q == 43207068) else (q == 43225234))) else (if q < 43342623 then (if q < 43333037 then (q == 43330427) else (q == 43333037)) else (if q < 43392430 then (q == 43342623) else (q == 43392430)))))) else (if q < 43954603 then (if q < 43590177 then (if q < 43503135 then (if q < 43439005 then (q == 43429400) else (if q < 43454266 then (q == 43439005) else (q == 43454266))) else (if q < 43586668 then (q == 43503135) else (if q < 43587567 then (q == 43586668) else (q == 43587567)))) else (if q < 43765378 then (if q < 43667466 then (q == 43590177) else (if q < 43744308 then (q == 43667466) else (q == 43744308))) else (if q < 43882839 then (if q < 43787407 then (q == 43765378) else (q == 43787407)) else (if q < 43919809 then (q == 43882839) else (q == 43919809))))) else (if q < 44220251 then (if q < 44111549 then (if q < 43997098 then (q == 43954603) else (if q < 44108608 then (q == 43997098) else (q == 44108608))) else (if q < 44148270 then (q == 44111549) else (if q < 44176935 then (q == 44148270) else (q == 44176935)))) else (if q < 44337069 then (if q < 44318368 then (q == 44220251) else (if q < 44336170 then (q == 44318368) else (q == 44336170))) else (if q < 44512913 then (if q < 44355011 then (q == 44337069) else (q == 44355011)) else (if q < 44515523 then (q == 44512913) else (q == 44515523)))))))))) else (if q < 54506193 then (if q < 48828566 then (if q < 46599332 then (if q < 45518656 then (if q < 45034585 then (if q < 44778344 then (if q < 44667344 then (if q < 44611886 then (q == 44601958) else (if q < 44666701 then (q == 44611886) else (q == 44666701))) else (if q < 44747441 then (q == 44667344) else (if q < 44769154 then (q == 44747441) else (q == 44769154)))) else (if q < 44859084 then (if q < 44790540 then (q == 44778344) else (if q < 44856143 then (q == 44790540) else (q == 44856143))) else (if q < 44886922 then (q == 44859084) else (if q < 45029883 then (q == 44886922) else (q == 45029883))))) else (if q < 45230313 then (if q < 45120996 then (if q < 45083705 then (q == 45034585) else (if q < 45102295 then (q == 45083705) else (q == 45102295))) else (if q < 45179584 then (q == 45120996) else (if q < 45192225 then (q == 45179584) else (q == 45192225)))) else (if q < 45359421 then (if q < 45330756 then (q == 45230313) else (if q < 45349493 then (q == 45330756) else (q == 45349493))) else (if q < 45416846 then (if q < 45414236 then (q == 45359421) else (q == 45414236)) else (if q < 45445015 then (q == 45416846) else (q == 45445015)))))) else (if q < 46098995 then (if q < 45759829 then (if q < 45662940 then (if q < 45538075 then (q == 45518656) else (if q < 45634457 then (q == 45538075) else (q == 45634457))) else (if q < 45670477 then (q == 45662940) else (if q < 45679089 then (q == 45670477) else (q == 45679089)))) else (if q < 45849187 then (if q < 45782120 then (q == 45759829) else (if q < 45802928 then (q == 45782120) else (q == 45802928))) else (if q < 45868531 then (if q < 45849830 then (q == 45849187) else (q == 45849830)) else (if q < 45960830 then (q == 45868531) else (q == 45960830))))) else (if q < 46303161 then (if q < 46195358 then (if q < 46115261 then (q == 46098995) else (if q < 46192550 then (q == 46115261) else (q == 46192550))) else (if q < 46217071 then (q == 46195358) else (if q < 46266191 then (q == 46217071) else (q == 46266191)))) else (if q < 46426624 then (if q < 46304060 then (q == 46303161) else (if q < 46322002 then (q == 46304060) else (q == 46322002))) else (if q < 46550463 then (if q < 46531622 then (q == 46426624) else (q == 46531622)) else (if q < 46596722 then (q == 46550463) else (q == 46596722))))))) else (if q < 47698155 then (if q < 47050696 then (if q < 46845426 then (if q < 46682865 then (if q < 46627501 then (q == 46599332) else (if q < 46678230 then (q == 46627501) else (q == 46678230))) else (if q < 46685767 then (q == 46682865) else (if q < 46797410 then (q == 46685767) else (q == 46797410)))) else (if q < 46862153 then (if q < 46852963 then (q == 46845426) else (if q < 46861575 then (q == 46852963) else (q == 46861575))) else (if q < 46942893 then (if q < 46880095 then (q == 46862153) else (q == 46880095)) else (if q < 46964606 then (q == 46942893) else (q == 46964606))))) else (if q < 47316448 then (if q < 47297747 then (if q < 47118394 then (q == 47050696) else (if q < 47207746 then (q == 47118394) else (q == 47207746))) else (if q < 47312939 then (q == 47297747) else (if q < 47315549 then (q == 47312939) else (q == 47315549)))) else (if q < 47433302 then (if q < 47375036 then (q == 47316448) else (if q < 47425765 then (q == 47375036) else (q == 47425765))) else (if q < 47609110 then (if q < 47485647 then (q == 47433302) else (q == 47485647)) else (if q < 47646080 then (q == 47609110) else (q == 47646080)))))) else (if q < 48233182 then (if q < 47874541 then (if q < 47769919 then (if q < 47714108 then (q == 47698155) else (if q < 47726820 then (q == 47714108) else (q == 47726820))) else (if q < 47865351 then (q == 47769919) else (if q < 47865929 then (q == 47865351) else (q == 47865929)))) else (if q < 48062581 then (if q < 47955281 then (q == 47874541) else (if q < 48044639 then (q == 47955281) else (q == 48044639))) else (if q < 48065986 then (if q < 48063084 then (q == 48062581) else (q == 48063084)) else (if q < 48130782 then (q == 48065986) else (q == 48130782))))) else (if q < 48445690 then (if q < 48328012 then (if q < 48284913 then (q == 48233182) else (if q < 48300880 then (q == 48284913) else (q == 48300880))) else (if q < 48328229 then (q == 48328012) else (if q < 48393615 then (q == 48328229) else (q == 48393615)))) else (if q < 48498613 then (if q < 48495425 then (q == 48445690) else (if q < 48498035 then (q == 48495425) else (q == 48498035))) else (if q < 48649856 then (if q < 48517454 then (q == 48498613) else (q == 48517454)) else (if q < 48760856 then (q == 48649856) else (q == 48760856)))))))) else (if q < 51280259 then (if q < 49922272 then (if q < 49399358 then (if q < 49075764 then (if q < 49048415 then (if q < 48878317 then (q == 48828566) else (if q < 48881219 then (q == 48878317) else (q == 48881219))) else (if q < 49057027 then (q == 49048415) else (if q < 49075547 then (q == 49057027) else (q == 49075547)))) else (if q < 49245570 then (if q < 49078374 then (q == 49075764) else (if q < 49174737 then (q == 49078374) else (q == 49174737))) else (if q < 49332005 then (if q < 49313268 then (q == 49245570) else (q == 49313268)) else (if q < 49396748 then (q == 49332005) else (q == 49396748))))) else (if q < 49665146 then (if q < 49510498 then (if q < 49467399 then (q == 49399358) else (if q < 49508391 then (q == 49467399) else (q == 49508391))) else (if q < 49511001 then (q == 49510498) else (if q < 49576101 then (q == 49511001) else (q == 49576101)))) else (if q < 49742435 then (if q < 49681099 then (q == 49665146) else (if q < 49732830 then (q == 49681099) else (q == 49732830))) else (if q < 49841532 then (if q < 49832342 then (q == 49742435) else (q == 49832342)) else (if q < 49893607 then (q == 49841532) else (q == 49893607)))))) else (if q < 50579234 then (if q < 50175062 then (if q < 50081507 then (if q < 49943342 then (q == 49922272) else (if q < 50060803 then (q == 49943342) else (q == 50060803))) else (if q < 50097773 then (q == 50081507) else (if q < 50146893 then (q == 50097773) else (q == 50146893)))) else (if q < 50412038 then (if q < 50258033 then (q == 50175062) else (if q < 50409136 then (q == 50258033) else (q == 50409136))) else (if q < 50480365 then (if q < 50412681 then (q == 50412038) else (q == 50412681)) else (if q < 50523681 then (q == 50480365) else (q == 50523681))))) else (if q < 50844665 then (if q < 50693487 then (if q < 50581844 then (q == 50579234) else (if q < 50690877 then (q == 50581844) else (q == 50690877))) else (if q < 50779922 then (q == 50693487) else (if q < 50829042 then (q == 50779922) else (q == 50829042)))) else (if q < 51024018 then (if q < 50845308 then (q == 50844665) else (if q < 50915316 then (q == 50845308) else (q == 50915316))) else (if q < 51162183 then (if q < 51159573 then (q == 51024018) else (q == 51159573)) else (if q < 51190352 then (q == 51162183) else (q == 51190352))))))) else (if q < 52777296 then (if q < 51937887 then (if q < 51527457 then (if q < 51408277 then (if q < 51329379 then (q == 51280259) else (if q < 51357548 then (q == 51329379) else (q == 51357548))) else (if q < 51415814 then (q == 51408277) else (if q < 51424426 then (q == 51415814) else (q == 51424426)))) else (if q < 51594810 then (if q < 51591622 then (q == 51527457) else (if q < 51592200 then (q == 51591622) else (q == 51592200))) else (if q < 51857053 then (if q < 51662851 then (q == 51594810) else (q == 51662851)) else (if q < 51860598 then (q == 51857053) else (q == 51860598))))) else (if q < 52376127 then (if q < 52048498 then (if q < 52027151 then (q == 51937887) else (if q < 52027794 then (q == 52027151) else (q == 52027794))) else (if q < 52171961 then (q == 52048498) else (if q < 52276959 then (q == 52171961) else (q == 52276959)))) else (if q < 52606591 then (if q < 52428202 then (q == 52376127) else (if q < 52604588 then (q == 52428202) else (q == 52604588))) else (if q < 52625432 then (if q < 52607490 then (q == 52606591) else (q == 52607490)) else (if q < 52774686 then (q == 52625432) else (q == 52774686)))))) else (if q < 53787074 then (if q < 53060886 then (if q < 53039539 then (if q < 52796033 then (q == 52777296) else (if q < 52863731 then (q == 52796033) else (q == 52863731))) else (if q < 53058059 then (q == 53039539) else (if q < 53058276 then (q == 53058059) else (q == 53058276)))) else (if q < 53558613 then (if q < 53354126 then (q == 53060886) else (if q < 53391417 then (q == 53354126) else (q == 53391417))) else (if q < 53618979 then (if q < 53611266 then (q == 53558613) else (q == 53611266)) else (if q < 53619878 then (q == 53618979) else (q == 53619878))))) else (if q < 54073349 then (if q < 53824044 then (if q < 53789077 then (q == 53787074) else (if q < 53808421 then (q == 53789077) else (q == 53808421))) else (if q < 53876119 then (q == 53824044) else (if q < 54030250 then (q == 53876119) else (q == 54030250)))) else (if q < 54243950 then (if q < 54138952 then (q == 54073349) else (if q < 54240545 then (q == 54138952) else (q == 54240545))) else (if q < 54395193 then (if q < 54366514 then (q == 54243950) else (q == 54366514)) else (if q < 54462877 then (q == 54395193) else (q == 54462877))))))))) else (if q < 62313736 then (if q < 58351928 then (if q < 56135772 then (if q < 55256338 then (if q < 54820884 then (if q < 54623654 then (if q < 54536612 then (q == 54506193) else (if q < 54571579 then (q == 54536612) else (q == 54571579))) else (if q < 54801465 then (q == 54623654) else (if q < 54802043 then (q == 54801465) else (q == 54802043)))) else (if q < 55142085 then (if q < 54953286 then (q == 54820884) else (if q < 55006530 then (q == 54953286) else (q == 55006530))) else (if q < 55144695 then (q == 55142085) else (if q < 55253728 then (q == 55144695) else (q == 55253728))))) else (if q < 55702788 then (if q < 55585970 then (if q < 55478167 then (q == 55256338) else (if q < 55549000 then (q == 55478167) else (q == 55549000))) else (if q < 55586869 then (q == 55585970) else (if q < 55645363 then (q == 55586869) else (q == 55645363)))) else (if q < 55843110 then (if q < 55754065 then (q == 55702788) else (if q < 55814431 then (q == 55754065) else (q == 55814431))) else (if q < 55920399 then (if q < 55892230 then (q == 55843110) else (q == 55892230)) else (if q < 55984529 then (q == 55920399) else (q == 55984529)))))) else (if q < 57337537 then (if q < 56590002 then (if q < 56333505 then (if q < 56154473 then (q == 56135772) else (if q < 56225702 then (q == 56154473) else (q == 56225702))) else (if q < 56401203 then (q == 56333505) else (if q < 56450323 then (q == 56401203) else (q == 56450323)))) else (if q < 56885274 then (if q < 56590645 then (q == 56590002) else (if q < 56768456 then (q == 56590645) else (q == 56768456))) else (if q < 57148738 then (if q < 56996917 then (q == 56885274) else (q == 56996917)) else (if q < 57336638 then (q == 57148738) else (q == 57336638))))) else (if q < 57669779 then (if q < 57583689 then (if q < 57340147 then (q == 57337537) else (if q < 57515991 then (q == 57340147) else (q == 57515991))) else (if q < 57602390 then (q == 57583689) else (if q < 57632809 then (q == 57602390) else (q == 57632809)))) else (if q < 58121464 then (if q < 57781422 then (q == 57669779) else (if q < 57898240 then (q == 57781422) else (q == 57898240))) else (if q < 58349026 then (if q < 58331224 then (q == 58121464) else (q == 58331224)) else (if q < 58349925 then (q == 58349026) else (q == 58349925))))))) else (if q < 60316916 then (if q < 59531512 then (if q < 58803396 then (if q < 58679557 then (if q < 58417314 then (q == 58351928) else (if q < 58519124 then (q == 58417314) else (q == 58519124))) else (if q < 58682167 then (q == 58679557) else (if q < 58784555 then (q == 58682167) else (q == 58784555)))) else (if q < 59080726 then (if q < 58852265 then (q == 58803396) else (if q < 58963908 then (q == 58852265) else (q == 58963908))) else (if q < 59364316 then (if q < 59099463 then (q == 59080726) else (q == 59099463)) else (if q < 59429702 then (q == 59364316) else (q == 59429702))))) else (if q < 59864653 then (if q < 59599800 then (if q < 59532090 then (q == 59531512) else (if q < 59569381 then (q == 59532090) else (q == 59569381))) else (if q < 59796943 then (q == 59599800) else (if q < 59862043 then (q == 59796943) else (q == 59862043)))) else (if q < 60111851 then (if q < 59865231 then (q == 59864653) else (if q < 59967041 then (q == 59865231) else (q == 59967041))) else (if q < 60208214 then (if q < 60127474 then (q == 60111851) else (q == 60127474)) else (if q < 60316017 then (q == 60208214) else (q == 60316017)))))) else (if q < 61331307 then (if q < 60714576 then (if q < 60547380 then (if q < 60432835 then (q == 60316916) else (if q < 60544478 then (q == 60432835) else (q == 60544478))) else (if q < 60612188 then (q == 60547380) else (if q < 60698623 then (q == 60612188) else (q == 60698623)))) else (if q < 60979429 then (if q < 60875009 then (q == 60714576) else (if q < 60877619 then (q == 60875009) else (q == 60877619))) else (if q < 61131250 then (if q < 61047717 then (q == 60979429) else (q == 61047717)) else (if q < 61309960 then (q == 61131250) else (q == 61309960))))) else (if q < 61763934 then (if q < 61559768 then (if q < 61448125 then (q == 61331307) else (if q < 61498503 then (q == 61448125) else (q == 61498503))) else (if q < 61615321 then (q == 61559768) else (if q < 61726964 then (q == 61615321) else (q == 61726964)))) else (if q < 62060105 then (if q < 61880752 then (q == 61763934) else (if q < 62057495 then (q == 61880752) else (q == 62057495))) else (if q < 62146540 then (if q < 62078842 then (q == 62060105) else (q == 62078842)) else (if q < 62195660 then (q == 62146540) else (q == 62195660)))))))) else (if q < 69157551 then (if q < 65175039 then (if q < 63693955 then (if q < 63063238 then (if q < 62628287 then (if q < 62399826 then (q == 62313736) else (if q < 62511469 then (q == 62399826) else (q == 62511469))) else (if q < 62894075 then (q == 62628287) else (if q < 62946420 then (q == 62894075) else (q == 62946420)))) else (if q < 63415116 then (if q < 63081975 then (q == 63063238) else (if q < 63412214 then (q == 63081975) else (q == 63412214))) else (if q < 63582312 then (if q < 63526759 then (q == 63415116) else (q == 63526759)) else (if q < 63643577 then (q == 63582312) else (q == 63643577))))) else (if q < 64427504 then (if q < 64094363 then (if q < 63810773 then (q == 63693955) else (if q < 63847743 then (q == 63810773) else (q == 63847743))) else (if q < 64162651 then (q == 64094363) else (if q < 64424894 then (q == 64162651) else (q == 64424894)))) else (if q < 64595278 then (if q < 64529892 then (q == 64427504) else (if q < 64594700 then (q == 64529892) else (q == 64594700))) else (if q < 64860131 then (if q < 64857521 then (q == 64595278) else (q == 64857521)) else (if q < 65030229 then (q == 64860131) else (q == 65030229)))))) else (if q < 66620346 then (if q < 65872811 then (if q < 65607666 then (if q < 65277427 then (q == 65175039) else (if q < 65542280 then (q == 65277427) else (q == 65542280))) else (if q < 65610568 then (q == 65607666) else (if q < 65777764 then (q == 65610568) else (q == 65777764)))) else (if q < 66061354 then (if q < 66040007 then (q == 65872811) else (if q < 66042617 then (q == 66040007) else (q == 66042617))) else (if q < 66289815 then (if q < 66178172 then (q == 66061354) else (q == 66178172)) else (if q < 66619447 then (q == 66289815) else (q == 66619447))))) else (if q < 67801933 then (if q < 66876587 then (if q < 66622956 then (q == 66620346) else (if q < 66790152 then (q == 66622956) else (q == 66790152))) else (if q < 67509271 then (q == 66876587) else (if q < 67626089 then (q == 67509271) else (q == 67626089)))) else (if q < 68256806 then (if q < 68067364 then (q == 67801933) else (if q < 68145163 then (q == 68067364) else (q == 68145163))) else (if q < 68703256 then (if q < 68373624 then (q == 68256806) else (q == 68373624)) else (if q < 68814899 then (q == 68703256) else (q == 68814899))))))) else (if q < 73979897 then (if q < 71333659 then (if q < 70151173 then (if q < 69715644 then (if q < 69249850 then (q == 69157551) else (if q < 69593080 then (q == 69249850) else (q == 69593080))) else (if q < 69885742 then (q == 69715644) else (if q < 69997385 then (q == 69885742) else (q == 69997385)))) else (if q < 70605468 then (if q < 70340615 then (q == 70151173) else (if q < 70602858 then (q == 70340615) else (q == 70602858))) else (if q < 70898708 then (if q < 70898130 then (q == 70605468) else (q == 70898130)) else (if q < 71163561 then (q == 70898708) else (q == 71163561))))) else (if q < 72364784 then (if q < 71911096 then (if q < 71353003 then (q == 71333659) else (if q < 71682635 then (q == 71353003) else (q == 71682635))) else (if q < 72081194 then (q == 71911096) else (if q < 72346047 then (q == 72081194) else (q == 72346047)))) else (if q < 73093582 then (if q < 72797411 then (q == 72364784) else (if q < 72865121 then (q == 72797411) else (q == 72865121))) else (if q < 73812701 then (if q < 73130552 then (q == 73093582) else (q == 73130552)) else (if q < 73878087 then (q == 73812701) else (q == 73878087)))))) else (if q < 77427972 then (if q < 75460981 then (if q < 74560236 then (if q < 74313038 then (q == 73979897) else (if q < 74448593 then (q == 74313038) else (q == 74448593))) else (if q < 74881220 then (q == 74560236) else (if q < 75060573 then (q == 74881220) else (q == 75060573)))) else (if q < 76063706 then (if q < 75893608 then (q == 75460981) else (if q < 75896510 then (q == 75893608) else (q == 75896510))) else (if q < 76908898 then (if q < 76644045 then (q == 76063706) else (q == 76644045)) else (if q < 77076094 then (q == 76908898) else (q == 77076094))))) else (if q < 79623424 then (if q < 78542748 then (if q < 77656433 then (q == 77427972) else (if q < 77860599 then (q == 77656433) else (q == 77860599))) else (if q < 78875889 then (q == 78542748) else (if q < 79043085 then (q == 78875889) else (q == 79043085)))) else (if q < 83605936 then (if q < 80626557 then (q == 79623424) else (if q < 81638945 then (q == 80626557) else (q == 81638945))) else (if q < 85346515 then (if q < 84164029 then (q == 83605936) else (q == 84164029)) else (if q < 89909366 then (q == 85346515) else (q == 89909366)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 239061468 32617290 hit4) (upCost.drop 0) 4 75342725 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 33) 3 89909366 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 33) 2 67520077 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 32) 3 89909366 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 33) 3 89909366 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 33) 3 89909366 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 32) 2 67541996 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 31) 3 89909366 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 32) 3 89909366 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 32) 3 89909366 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 31) 2 67554440 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 30) 3 89909366 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 31) 3 89909366 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 31) 3 89909366 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 30) 2 67598406 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 29) 3 89909366 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 30) 3 89909366 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 30) 3 89909366 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 29) 2 67633857 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 28) 3 89909366 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 29) 3 89909366 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 29) 3 89909366 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 28) 2 67697540 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 27) 3 89909366 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 28) 3 89909366 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 28) 3 89909366 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 27) 2 67804986 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 26) 3 89909366 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 27) 3 89909366 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 27) 3 89909366 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 26) 2 67869699 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 25) 3 89909366 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 26) 3 89909366 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 26) 3 89909366 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 25) 2 67905076 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 24) 3 89909366 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 25) 3 89909366 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 25) 3 89909366 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 24) 2 67982279 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 23) 3 89909366 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 24) 3 89909366 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 24) 3 89909366 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 23) 2 68024273 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 22) 3 89909366 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 23) 3 89909366 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 23) 3 89909366 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 22) 2 68115478 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 21) 3 89909366 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 22) 3 89909366 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 22) 3 89909366 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 21) 2 68520050 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 20) 3 89909366 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 21) 3 89909366 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 21) 3 89909366 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 20) 2 68663197 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 19) 3 89909366 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 20) 3 89909366 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 20) 3 89909366 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 19) 2 68903928 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 18) 3 89909366 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 19) 3 89909366 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 19) 3 89909366 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 18) 2 68991535 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 17) 3 89909366 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 18) 3 89909366 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 18) 3 89909366 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 17) 2 69489799 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 16) 3 89909366 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 17) 3 89909366 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 17) 3 89909366 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 16) 2 69602304 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 15) 3 89909366 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 16) 3 89909366 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 16) 3 89909366 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 15) 2 69967669 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 14) 3 89909366 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 15) 3 89909366 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 15) 3 89909366 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 14) 2 70377413 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 13) 3 89909366 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 3 89909366 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 3 89909366 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 14) 2 70676932 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 14) 1 51144979 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 13) 2 70676932 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 70676932 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 70676932 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 12) 3 89909366 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 3 89909366 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 3 89909366 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 14) 2 71168385 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 14) 1 51636432 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 13) 2 71168385 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 71168385 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 71168385 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 13) 1 51935951 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 12) 2 71168385 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 71168385 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 71168385 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 11) 3 89909366 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 3 89909366 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 3 89909366 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 14) 2 71713721 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 14) 1 52181768 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 13) 2 71713721 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 71713721 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 71713721 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 13) 1 52481287 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 12) 2 71713721 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 71713721 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 71713721 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 12) 1 52972740 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 11) 2 71713721 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 71713721 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 71713721 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 10) 3 89909366 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 3 89909366 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 3 89909366 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 14) 2 71908127 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 14) 1 52376174 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 13) 2 71908127 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 71908127 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 71908127 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 13) 1 52675693 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 12) 2 71908127 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 71908127 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 71908127 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 12) 1 53167146 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 11) 2 71908127 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 71908127 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 71908127 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 11) 1 53712482 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 10) 2 71908127 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 71908127 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 71908127 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 9) 3 89909366 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 3 89909366 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 3 89909366 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 14) 2 72981378 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 14) 1 53449425 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 13) 2 72981378 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 72981378 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 72981378 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 13) 1 53748944 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 12) 2 72981378 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 72981378 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 72981378 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 12) 1 54240397 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 11) 2 72981378 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 72981378 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 72981378 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 11) 1 54785733 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 10) 2 72981378 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 72981378 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 72981378 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 10) 1 54980139 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 9) 2 72981378 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 72981378 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 72981378 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 8) 3 89909366 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 3 89909366 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 3 89909366 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 14) 2 73217314 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 14) 1 53685361 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 13) 2 73217314 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 73217314 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 73217314 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 13) 1 53984880 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 12) 2 73217314 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 73217314 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 73217314 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 12) 1 54476333 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 11) 2 73217314 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 73217314 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 73217314 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 11) 1 55021669 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 10) 2 73217314 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 73217314 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 73217314 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 10) 1 55216075 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 9) 2 73217314 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 73217314 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 73217314 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 9) 1 56289326 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 8) 2 73217314 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 73217314 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 73217314 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 7) 3 89909366 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 3 89909366 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 3 89909366 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 14) 2 73711691 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 14) 1 54179738 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 13) 2 73711691 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 73711691 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 73711691 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 13) 1 54479257 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 12) 2 73711691 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 73711691 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 73711691 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 12) 1 54970710 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 11) 2 73711691 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 73711691 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 73711691 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 11) 1 55516046 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 10) 2 73711691 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 73711691 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 73711691 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 10) 1 55710452 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 9) 2 73711691 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 73711691 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 73711691 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 9) 1 56783703 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 8) 2 73711691 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 73711691 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 73711691 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 8) 1 57019639 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 7) 2 73711691 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 73711691 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 73711691 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 6) 3 89909366 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 3 89909366 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 3 89909366 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 14) 2 73970444 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 14) 1 54438491 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 13) 2 73970444 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 73970444 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 73970444 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 13) 1 54738010 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 12) 2 73970444 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 73970444 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 73970444 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 12) 1 55229463 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 11) 2 73970444 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 73970444 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 73970444 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 11) 1 55774799 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 10) 2 73970444 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 73970444 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 73970444 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 10) 1 55969205 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 9) 2 73970444 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 73970444 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 73970444 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 9) 1 57042456 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 8) 2 73970444 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 73970444 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 73970444 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 8) 1 57278392 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 7) 2 73970444 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 73970444 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 73970444 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 7) 1 57772769 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 6) 2 73970444 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 73970444 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 73970444 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 5) 3 89909366 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 3 89909366 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 3 89909366 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 14) 2 75694945 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 14) 1 56162992 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 13) 2 75694945 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 75694945 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 75694945 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 13) 1 56462511 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 12) 2 75694945 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 75694945 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 75694945 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 12) 1 56953964 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 11) 2 75694945 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 75694945 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 75694945 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 11) 1 57499300 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 10) 2 75694945 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 75694945 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 75694945 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 10) 1 57693706 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 9) 2 75694945 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 75694945 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 75694945 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 9) 1 58766957 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 8) 2 75694945 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 75694945 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 75694945 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 8) 1 59002893 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 7) 2 75694945 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 75694945 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 75694945 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 7) 1 59497270 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 6) 2 75694945 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 75694945 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 75694945 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 6) 1 59756023 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 5) 2 75694945 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 75694945 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 75694945 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 4) 3 89909366 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 3 89909366 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 3 89909366 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 14) 2 77740170 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 14) 1 58208217 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 13) 2 77740170 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 77740170 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 77740170 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 13) 1 58507736 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 12) 2 77740170 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 77740170 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 77740170 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 12) 1 58999189 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 11) 2 77740170 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 77740170 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 77740170 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 11) 1 59544525 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 10) 2 77740170 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 77740170 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 77740170 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 10) 1 59738931 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 9) 2 77740170 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 77740170 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 77740170 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 9) 1 60812182 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 8) 2 77740170 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 77740170 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 77740170 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 8) 1 61048118 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 7) 2 77740170 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 77740170 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 77740170 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 7) 1 61542495 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 6) 2 77740170 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 77740170 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 77740170 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 6) 1 61801248 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 5) 2 77740170 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 77740170 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 77740170 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 5) 1 63525749 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 4) 2 77740170 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 77740170 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 77740170 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 3) 3 89909366 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 3 89909366 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 3 89909366 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 14) 2 78499605 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 14) 1 58967652 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 13) 2 78499605 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 78499605 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 78499605 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 13) 1 59267171 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 12) 2 78499605 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 78499605 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 78499605 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 12) 1 59758624 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 11) 2 78499605 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 78499605 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 78499605 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 11) 1 60303960 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 10) 2 78499605 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 78499605 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 78499605 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 10) 1 60498366 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 9) 2 78499605 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 78499605 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 78499605 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 9) 1 61571617 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 8) 2 78499605 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 78499605 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 78499605 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 8) 1 61807553 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 7) 2 78499605 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 78499605 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 78499605 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 7) 1 62301930 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 6) 2 78499605 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 78499605 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 78499605 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 6) 1 62560683 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 5) 2 78499605 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 78499605 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 78499605 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 5) 1 64285184 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 4) 2 78499605 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 78499605 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 78499605 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 4) 1 66330409 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 3) 2 78499605 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 78499605 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 78499605 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 2) 3 89909366 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 3 89909366 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 3 89909366 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 14) 2 78894691 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 14) 1 59362738 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 13) 2 78894691 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 78894691 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 13) 1 59662257 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 12) 2 78894691 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 78894691 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 12) 1 60153710 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 11) 2 78894691 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 78894691 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 11) 1 60699046 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 10) 2 78894691 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 78894691 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 10) 1 60893452 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 9) 2 78894691 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 78894691 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 9) 1 61966703 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 8) 2 78894691 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 78894691 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 8) 1 62202639 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 7) 2 78894691 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 78894691 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 7) 1 62697016 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 6) 2 78894691 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 78894691 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 6) 1 62955769 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 5) 2 78894691 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 78894691 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 5) 1 64680270 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 4) 2 78894691 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 78894691 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 4) 1 66725495 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 3) 2 78894691 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 78894691 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 3) 1 67484930 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 2) 2 78894691 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 78894691 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 78894691 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 1) 3 89909366 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 3 89909366 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 3 89909366 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 14) 2 79716512 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 14) 1 60184559 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 13) 2 79716512 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 79716512 10192854
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 13) 1 60484078 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 12) 2 79716512 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 79716512 10192854
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 12) 1 60975531 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 11) 2 79716512 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 79716512 10192854
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 11) 1 61520867 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 10) 2 79716512 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 79716512 10192854
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 10) 1 61715273 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 9) 2 79716512 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 79716512 10192854
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 9) 1 62788524 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 8) 2 79716512 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 79716512 10192854
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 8) 1 63024460 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 7) 2 79716512 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 79716512 10192854
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 7) 1 63518837 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 6) 2 79716512 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 79716512 10192854
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 6) 1 63777590 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 5) 2 79716512 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 79716512 10192854
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 5) 1 65502091 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 4) 2 79716512 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 79716512 10192854
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 4) 1 67547316 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 3) 2 79716512 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 79716512 10192854
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 3) 1 68306751 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 2) 2 79716512 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 79716512 10192854
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 2) 1 68701837 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 1) 2 79716512 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 79716512 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 79716512 10192854
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 89909366 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 3 89909366 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 3 89909366 0
    (by decide) (by decide) down4Chunk220 down4Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 107960015 3 4 32617290 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 3 11409761 32617290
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := SparseExchangePoints.answer
