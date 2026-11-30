import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 245896218+101125265 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 40353491 then (if q < 36228917 then (if q < 34329315 then (if q < 33428570 then (if q < 33060739 then (if q < 32795886 then (if q < 32699876 then (if q < 32656777 then (q == 32644065) else (q == 32656777)) else (if q < 32795308 then (q == 32699876) else (q == 32795308))) else (if q < 32885238 then (if q < 32867072 then (q == 32795886) else (q == 32867072)) else (if q < 32993041 then (q == 32885238) else (q == 32993041)))) else (if q < 33230837 then (if q < 33132720 then (if q < 33089404 then (q == 33060739) else (q == 33089404)) else (if q < 33163139 then (q == 33132720) else (q == 33163139))) else (if q < 33250181 then (if q < 33249538 then (q == 33230837) else (q == 33249538)) else (if q < 33425382 then (q == 33250181) else (if q < 33427992 then (q == 33425382) else (q == 33427992)))))) else (if q < 33978372 then (if q < 33768612 then (if q < 33579813 then (if q < 33447411 then (q == 33428570) else (q == 33447411)) else (if q < 33690813 then (q == 33579813) else (q == 33690813))) else (if q < 33808274 then (if q < 33771553 then (q == 33768612) else (q == 33771553)) else (if q < 33880255 then (q == 33808274) else (q == 33880255)))) else (if q < 34175527 then (if q < 33997073 then (if q < 33996174 then (q == 33978372) else (q == 33996174)) else (if q < 34104694 then (q == 33997073) else (q == 34104694))) else (if q < 34261962 then (if q < 34243225 then (q == 34175527) else (q == 34243225)) else (if q < 34271890 then (q == 34261962) else (if q < 34326705 then (q == 34271890) else (q == 34326705))))))) else (if q < 35216529 then (if q < 34781000 then (if q < 34546926 then (if q < 34440958 then (if q < 34438348 then (q == 34329315) else (q == 34438348)) else (if q < 34450544 then (q == 34440958) else (q == 34450544))) else (if q < 34694589 then (if q < 34611056 then (q == 34546926) else (q == 34611056)) else (if q < 34762299 then (q == 34694589) else (q == 34762299)))) else (if q < 35011464 then (if q < 34873299 then (if q < 34852229 then (q == 34781000) else (q == 34852229)) else (if q < 34990760 then (q == 34873299) else (q == 34990760))) else (if q < 35076850 then (if q < 35027730 then (q == 35011464) else (q == 35027730)) else (if q < 35105019 then (q == 35076850) else (if q < 35178660 then (q == 35105019) else (q == 35178660)))))) else (if q < 35758999 then (if q < 35509191 then (if q < 35444091 then (if q < 35339093 then (q == 35216529) else (q == 35339093)) else (if q < 35462932 then (q == 35444091) else (q == 35462932))) else (if q < 35620834 then (if q < 35511801 then (q == 35509191) else (q == 35511801)) else (if q < 35623444 then (q == 35620834) else (if q < 35709879 then (q == 35623444) else (q == 35709879))))) else (if q < 35877075 then (if q < 35775265 then (if q < 35774622 then (q == 35758999) else (q == 35774622)) else (if q < 35855362 then (q == 35775265) else (q == 35855362))) else (if q < 35964064 then (if q < 35963165 then (q == 35877075) else (q == 35963165)) else (if q < 36191626 then (q == 35964064) else (if q < 36210216 then (q == 36191626) else (q == 36210216)))))))) else (if q < 37988233 then (if q < 36978455 then (if q < 36524767 then (if q < 36345771 then (if q < 36287505 then (if q < 36259336 then (q == 36228917) else (q == 36259336)) else (if q < 36338234 then (q == 36287505) else (q == 36338234))) else (if q < 36521579 then (if q < 36457414 then (q == 36345771) else (q == 36457414)) else (if q < 36522157 then (q == 36521579) else (q == 36522157)))) else (if q < 36867750 then (if q < 36778398 then (if q < 36626577 then (q == 36524767) else (q == 36626577)) else (if q < 36787010 then (q == 36778398) else (q == 36787010))) else (if q < 36957751 then (if q < 36957108 then (q == 36867750) else (q == 36957108)) else (if q < 36975553 then (q == 36957751) else (if q < 36976452 then (q == 36975553) else (q == 36976452)))))) else (if q < 37534545 then (if q < 37358159 then (if q < 37206916 then (if q < 37145651 then (q == 36978455) else (q == 37145651)) else (if q < 37306084 then (q == 37206916) else (q == 37306084))) else (if q < 37411082 then (if q < 37374112 then (q == 37358159) else (q == 37374112)) else (if q < 37429923 then (q == 37411082) else (q == 37429923)))) else (if q < 37790786 then (if q < 37707253 then (if q < 37704643 then (q == 37534545) else (q == 37704643)) else (if q < 37725990 then (q == 37707253) else (q == 37725990))) else (if q < 37960884 then (if q < 37793688 then (q == 37790786) else (q == 37793688)) else (if q < 37969496 then (q == 37960884) else (if q < 37988016 then (q == 37969496) else (q == 37988016))))))) else (if q < 39171005 then (if q < 38593568 then (if q < 38420860 then (if q < 38158039 then (if q < 37990843 then (q == 37988233) else (q == 37990843)) else (if q < 38158617 then (q == 38158039) else (q == 38158617))) else (if q < 38488570 then (if q < 38423470 then (q == 38420860) else (q == 38423470)) else (if q < 38541223 then (q == 38488570) else (q == 38541223)))) else (if q < 38806076 then (if q < 38738378 then (if q < 38717031 then (q == 38593568) else (q == 38717031)) else (if q < 38754001 then (q == 38738378) else (q == 38754001))) else (if q < 38973272 then (if q < 38834741 then (q == 38806076) else (q == 38834741)) else (if q < 39059362 then (q == 38973272) else (if q < 39170502 then (q == 39059362) else (q == 39170502)))))) else (if q < 39605956 then (if q < 39392834 then (if q < 39325150 then (if q < 39173907 then (q == 39171005) else (q == 39173907)) else (if q < 39341103 then (q == 39325150) else (q == 39341103))) else (if q < 39501536 then (if q < 39436150 then (q == 39392834) else (q == 39436150)) else (if q < 39553611 then (q == 39501536) else (if q < 39603346 then (q == 39553611) else (q == 39603346))))) else (if q < 40072042 then (if q < 39757777 then (if q < 39741511 then (q == 39605956) else (q == 39741511)) else (if q < 39936487 then (q == 39757777) else (q == 39936487))) else (if q < 40183685 then (if q < 40074652 then (q == 40072042) else (q == 40074652)) else (if q < 40186295 then (q == 40183685) else (if q < 40241848 then (q == 40186295) else (q == 40241848))))))))) else (if q < 47558244 then (if q < 43536123 then (if q < 41689765 then (if q < 40850356 then (if q < 40575320 then (if q < 40504669 then (if q < 40439926 then (q == 40353491) else (q == 40439926)) else (if q < 40507279 then (q == 40504669) else (q == 40507279))) else (if q < 40773067 then (if q < 40684022 then (q == 40575320) else (q == 40684022)) else (if q < 40822187 then (q == 40773067) else (q == 40822187)))) else (if q < 41254814 then (if q < 41084430 then (if q < 40940263 then (q == 40850356) else (q == 40940263)) else (if q < 41189428 then (q == 41084430) else (q == 41189428))) else (if q < 41519959 then (if q < 41517057 then (q == 41254814) else (q == 41517057)) else (if q < 41520602 then (q == 41519959) else (if q < 41687155 then (q == 41520602) else (q == 41687155)))))) else (if q < 42532347 then (if q < 42267494 then (if q < 41936963 then (if q < 41708502 then (q == 41689765) else (q == 41708502)) else (if q < 42266595 then (q == 41936963) else (q == 42266595))) else (if q < 42437300 then (if q < 42270104 then (q == 42267494) else (q == 42270104)) else (if q < 42523735 then (q == 42437300) else (q == 42523735)))) else (if q < 43156419 then (if q < 42720890 then (if q < 42699543 then (q == 42532347) else (q == 42699543)) else (if q < 43051421 then (q == 42720890) else (q == 43051421))) else (if q < 43279882 then (if q < 43278983 then (q == 43156419) else (q == 43278983)) else (if q < 43449081 then (q == 43279882) else (if q < 43484048 then (q == 43449081) else (q == 43484048))))))) else (if q < 45362792 then (if q < 44499338 then (if q < 44166197 then (if q < 43733353 then (if q < 43714512 then (q == 43536123) else (q == 43714512)) else (if q < 43903954 then (q == 43733353) else (q == 43903954))) else (if q < 44461469 then (if q < 44168807 then (q == 44166197) else (q == 44168807)) else (if q < 44462047 then (q == 44461469) else (q == 44462047)))) else (if q < 44896998 then (if q < 44726900 then (if q < 44666534 then (q == 44499338) else (q == 44666534)) else (if q < 44804699 then (q == 44726900) else (q == 44804699))) else (if q < 45138171 then (if q < 44916342 then (q == 44896998) else (q == 44916342)) else (if q < 45245974 then (q == 45138171) else (if q < 45246873 then (q == 45245974) else (q == 45246873)))))) else (if q < 46545278 then (if q < 45909386 then (if q < 45503114 then (if q < 45474435 then (q == 45362792) else (q == 45474435)) else (if q < 45644533 then (q == 45503114) else (q == 45644533))) else (if q < 46250006 then (if q < 46061207 then (q == 45909386) else (q == 46061207)) else (if q < 46252616 then (q == 46250006) else (if q < 46428460 then (q == 46252616) else (q == 46428460))))) else (if q < 47000151 then (if q < 46693891 then (if q < 46656921 then (q == 46545278) else (q == 46656921)) else (if q < 46810709 then (q == 46693891) else (q == 46810709))) else (if q < 47262394 then (if q < 47243693 then (q == 47000151) else (q == 47243693)) else (if q < 47329783 then (q == 47262394) else (if q < 47441426 then (q == 47329783) else (q == 47441426)))))))) else (if q < 52439228 then (if q < 49787478 then (if q < 48740730 then (if q < 48342171 then (if q < 47993195 then (if q < 47876377 then (q == 47558244) else (q == 47876377)) else (if q < 48011932 then (q == 47993195) else (q == 48011932))) else (if q < 48512269 then (if q < 48444559 then (q == 48342171) else (q == 48444559)) else (if q < 48623912 then (q == 48512269) else (q == 48623912)))) else (if q < 49456947 then (if q < 49024320 then (if q < 48777700 then (q == 48740730) else (q == 48777700)) else (if q < 49229385 then (q == 49024320) else (q == 49229385))) else (if q < 49524657 then (if q < 49459849 then (q == 49456947) else (q == 49459849)) else (if q < 49525235 then (q == 49524657) else (if q < 49627045 then (q == 49525235) else (q == 49627045)))))) else (if q < 50969964 then (if q < 50472237 then (if q < 49960186 then (if q < 49790088 then (q == 49787478) else (q == 49790088)) else (if q < 50207384 then (q == 49960186) else (q == 50207384))) else (if q < 50639433 then (if q < 50537623 then (q == 50472237) else (q == 50537623)) else (if q < 50707721 then (q == 50639433) else (q == 50707721)))) else (if q < 51219772 then (if q < 50991311 then (if q < 50972574 then (q == 50969964) else (q == 50972574)) else (if q < 51108129 then (q == 50991311) else (q == 51108129))) else (if q < 51540756 then (if q < 51423938 then (q == 51219772) else (q == 51423938)) else (if q < 51720109 then (q == 51540756) else (if q < 51806544 then (q == 51720109) else (q == 51806544))))))) else (if q < 55702621 then (if q < 54087508 then (if q < 53075120 then (if q < 52606424 then (if q < 52556046 then (q == 52439228) else (q == 52556046)) else (if q < 52723242 then (q == 52606424) else (q == 52723242))) else (if q < 53303581 then (if q < 53186763 then (q == 53075120) else (q == 53186763)) else (if q < 53507747 then (q == 53303581) else (q == 53507747)))) else (if q < 54690233 then (if q < 54520135 then (if q < 54189896 then (q == 54087508) else (q == 54189896)) else (if q < 54523037 then (q == 54520135) else (q == 54523037))) else (if q < 55270572 then (if q < 55202284 then (q == 54690233) else (q == 55202284)) else (if q < 55532815 then (q == 55270572) else (if q < 55535425 then (q == 55532815) else (q == 55535425)))))) else (if q < 60823565 then (if q < 57727368 then (if q < 57169275 then (if q < 56282960 then (q == 55702621) else (q == 56282960)) else (if q < 57286093 then (q == 57169275) else (q == 57286093))) else (if q < 59253084 then (if q < 58909854 then (q == 57727368) else (q == 58909854)) else (if q < 59811177 then (q == 59253084) else (if q < 60265472 then (q == 59811177) else (q == 60265472))))) else (if q < 63472705 then (if q < 62006051 then (if q < 60993663 then (q == 60823565) else (q == 60993663)) else (if q < 62790556 then (q == 62006051) else (q == 62790556))) else (if q < 65556514 then (if q < 63973042 then (q == 63472705) else (q == 63973042)) else (if q < 66568902 then (q == 65556514) else (if q < 68535893 then (q == 66568902) else (q == 68535893))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 245896218 32617290 hit5) (upCost.drop 0) 5 68507975 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 33) 3 68535893 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 33) 2 46146604 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 32) 3 68535893 0 = false := by
  change scan (hit5) (22389289 :: downCost.drop 33) 3 68535893 0 = false
  exact scan_reassemble (hit5) 22389289 (downCost.drop 33) 3 68535893 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 32) 2 46168523 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 31) 3 68535893 0 = false := by
  change scan (hit5) (22367370 :: downCost.drop 32) 3 68535893 0 = false
  exact scan_reassemble (hit5) 22367370 (downCost.drop 32) 3 68535893 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 31) 2 46180967 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 30) 3 68535893 0 = false := by
  change scan (hit5) (22354926 :: downCost.drop 31) 3 68535893 0 = false
  exact scan_reassemble (hit5) 22354926 (downCost.drop 31) 3 68535893 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 30) 2 46224933 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 29) 3 68535893 0 = false := by
  change scan (hit5) (22310960 :: downCost.drop 30) 3 68535893 0 = false
  exact scan_reassemble (hit5) 22310960 (downCost.drop 30) 3 68535893 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 29) 2 46260384 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 28) 3 68535893 0 = false := by
  change scan (hit5) (22275509 :: downCost.drop 29) 3 68535893 0 = false
  exact scan_reassemble (hit5) 22275509 (downCost.drop 29) 3 68535893 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 28) 2 46324067 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 27) 3 68535893 0 = false := by
  change scan (hit5) (22211826 :: downCost.drop 28) 3 68535893 0 = false
  exact scan_reassemble (hit5) 22211826 (downCost.drop 28) 3 68535893 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 27) 2 46431513 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 26) 3 68535893 0 = false := by
  change scan (hit5) (22104380 :: downCost.drop 27) 3 68535893 0 = false
  exact scan_reassemble (hit5) 22104380 (downCost.drop 27) 3 68535893 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 26) 2 46496226 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 25) 3 68535893 0 = false := by
  change scan (hit5) (22039667 :: downCost.drop 26) 3 68535893 0 = false
  exact scan_reassemble (hit5) 22039667 (downCost.drop 26) 3 68535893 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 25) 2 46531603 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 24) 3 68535893 0 = false := by
  change scan (hit5) (22004290 :: downCost.drop 25) 3 68535893 0 = false
  exact scan_reassemble (hit5) 22004290 (downCost.drop 25) 3 68535893 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 24) 2 46608806 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 23) 3 68535893 0 = false := by
  change scan (hit5) (21927087 :: downCost.drop 24) 3 68535893 0 = false
  exact scan_reassemble (hit5) 21927087 (downCost.drop 24) 3 68535893 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 23) 2 46650800 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 22) 3 68535893 0 = false := by
  change scan (hit5) (21885093 :: downCost.drop 23) 3 68535893 0 = false
  exact scan_reassemble (hit5) 21885093 (downCost.drop 23) 3 68535893 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 22) 2 46742005 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 21) 3 68535893 0 = false := by
  change scan (hit5) (21793888 :: downCost.drop 22) 3 68535893 0 = false
  exact scan_reassemble (hit5) 21793888 (downCost.drop 22) 3 68535893 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 21) 2 47146577 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 20) 3 68535893 0 = false := by
  change scan (hit5) (21389316 :: downCost.drop 21) 3 68535893 0 = false
  exact scan_reassemble (hit5) 21389316 (downCost.drop 21) 3 68535893 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 20) 2 47289724 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 19) 3 68535893 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 20) 3 68535893 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 20) 3 68535893 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 19) 2 47530455 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 18) 3 68535893 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 19) 3 68535893 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 19) 3 68535893 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 18) 2 47618062 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 17) 3 68535893 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 18) 3 68535893 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 18) 3 68535893 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 17) 2 48116326 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 16) 3 68535893 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 17) 3 68535893 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 17) 3 68535893 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 16) 2 48228831 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 15) 3 68535893 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 16) 3 68535893 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 16) 3 68535893 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 15) 2 48594196 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 14) 3 68535893 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 15) 3 68535893 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 15) 3 68535893 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 14) 2 49003940 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 13) 3 68535893 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 3 68535893 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 3 68535893 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 14) 2 49303459 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 14) 1 29771506 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 13) 2 49303459 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49303459 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49303459 19232434
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 12) 3 68535893 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 3 68535893 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 3 68535893 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 14) 2 49794912 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 14) 1 30262959 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 13) 2 49794912 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 49794912 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 49794912 18740981
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 13) 1 30562478 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 12) 2 49794912 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 49794912 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 49794912 18740981
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 11) 3 68535893 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 3 68535893 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 3 68535893 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 14) 2 50340248 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 14) 1 30808295 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 13) 2 50340248 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 50340248 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 50340248 18195645
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 13) 1 31107814 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 12) 2 50340248 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 50340248 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 50340248 18195645
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 12) 1 31599267 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 11) 2 50340248 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 50340248 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 50340248 18195645
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 10) 3 68535893 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 3 68535893 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 3 68535893 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 14) 2 50534654 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 14) 1 31002701 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 13) 2 50534654 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 50534654 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 50534654 18001239
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 13) 1 31302220 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 12) 2 50534654 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 50534654 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 50534654 18001239
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 12) 1 31793673 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 11) 2 50534654 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 50534654 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 50534654 18001239
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 11) 1 32339009 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 10) 2 50534654 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 50534654 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 50534654 18001239
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 9) 3 68535893 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 3 68535893 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 3 68535893 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 14) 2 51607905 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 14) 1 32075952 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 13) 2 51607905 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 51607905 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 51607905 16927988
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 13) 1 32375471 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 12) 2 51607905 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 51607905 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 51607905 16927988
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 12) 1 32866924 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 11) 2 51607905 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 51607905 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 51607905 16927988
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 11) 1 33412260 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 10) 2 51607905 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 51607905 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 51607905 16927988
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 10) 1 33606666 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 9) 2 51607905 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 51607905 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 51607905 16927988
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 8) 3 68535893 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 3 68535893 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 3 68535893 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 14) 2 51843841 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 14) 1 32311888 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 13) 2 51843841 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 51843841 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 51843841 16692052
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 13) 1 32611407 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 12) 2 51843841 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 51843841 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 51843841 16692052
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 12) 1 33102860 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 11) 2 51843841 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 51843841 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 51843841 16692052
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 11) 1 33648196 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 10) 2 51843841 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 51843841 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 51843841 16692052
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 10) 1 33842602 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 9) 2 51843841 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 51843841 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 51843841 16692052
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 9) 1 34915853 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 8) 2 51843841 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 51843841 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 51843841 16692052
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 7) 3 68535893 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 3 68535893 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 3 68535893 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 14) 2 52338218 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 14) 1 32806265 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 13) 2 52338218 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 52338218 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 52338218 16197675
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 13) 1 33105784 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 12) 2 52338218 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 52338218 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 52338218 16197675
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 12) 1 33597237 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 11) 2 52338218 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 52338218 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 52338218 16197675
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 11) 1 34142573 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 10) 2 52338218 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 52338218 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 52338218 16197675
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 10) 1 34336979 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 9) 2 52338218 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 52338218 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 52338218 16197675
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 9) 1 35410230 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 8) 2 52338218 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 52338218 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 52338218 16197675
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 8) 1 35646166 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 7) 2 52338218 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 52338218 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 52338218 16197675
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 6) 3 68535893 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 3 68535893 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 3 68535893 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 14) 2 52596971 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 14) 1 33065018 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 13) 2 52596971 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 52596971 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 52596971 15938922
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 13) 1 33364537 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 12) 2 52596971 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 52596971 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 52596971 15938922
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 12) 1 33855990 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 11) 2 52596971 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 52596971 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 52596971 15938922
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 11) 1 34401326 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 10) 2 52596971 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 52596971 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 52596971 15938922
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 10) 1 34595732 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 9) 2 52596971 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 52596971 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 52596971 15938922
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 9) 1 35668983 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 8) 2 52596971 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 52596971 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 52596971 15938922
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 8) 1 35904919 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 7) 2 52596971 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 52596971 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 52596971 15938922
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 7) 1 36399296 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 6) 2 52596971 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 52596971 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 52596971 15938922
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 5) 3 68535893 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 3 68535893 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 3 68535893 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 14) 2 54321472 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 14) 1 34789519 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 13) 2 54321472 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 54321472 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 54321472 14214421
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 13) 1 35089038 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 12) 2 54321472 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 54321472 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 54321472 14214421
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 12) 1 35580491 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 11) 2 54321472 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 54321472 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 54321472 14214421
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 11) 1 36125827 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 10) 2 54321472 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 54321472 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 54321472 14214421
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 10) 1 36320233 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 9) 2 54321472 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 54321472 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 54321472 14214421
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 9) 1 37393484 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 8) 2 54321472 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 54321472 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 54321472 14214421
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 8) 1 37629420 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 7) 2 54321472 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 54321472 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 54321472 14214421
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 7) 1 38123797 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 6) 2 54321472 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 54321472 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 54321472 14214421
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 6) 1 38382550 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 5) 2 54321472 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 54321472 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 54321472 14214421
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 4) 3 68535893 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 3 68535893 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 3 68535893 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 14) 2 56366697 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 14) 1 36834744 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 13) 2 56366697 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 56366697 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 56366697 12169196
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 13) 1 37134263 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 12) 2 56366697 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 56366697 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 56366697 12169196
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 12) 1 37625716 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 11) 2 56366697 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 56366697 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 56366697 12169196
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 11) 1 38171052 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 10) 2 56366697 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 56366697 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 56366697 12169196
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 10) 1 38365458 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 9) 2 56366697 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 56366697 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 56366697 12169196
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 9) 1 39438709 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 8) 2 56366697 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 56366697 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 56366697 12169196
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 8) 1 39674645 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 7) 2 56366697 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 56366697 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 56366697 12169196
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 7) 1 40169022 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 6) 2 56366697 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 56366697 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 56366697 12169196
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 6) 1 40427775 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 5) 2 56366697 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 56366697 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 56366697 12169196
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 5) 1 42152276 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 4) 2 56366697 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 56366697 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 56366697 12169196
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 3) 3 68535893 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 3 68535893 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 3 68535893 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 14) 2 57126132 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 14) 1 37594179 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 13) 2 57126132 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 57126132 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 57126132 11409761
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 13) 1 37893698 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 12) 2 57126132 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 57126132 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 57126132 11409761
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 12) 1 38385151 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 11) 2 57126132 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 57126132 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 57126132 11409761
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 11) 1 38930487 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 10) 2 57126132 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 57126132 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 57126132 11409761
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 10) 1 39124893 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 9) 2 57126132 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 57126132 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 57126132 11409761
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 9) 1 40198144 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 8) 2 57126132 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 57126132 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 57126132 11409761
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 8) 1 40434080 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 7) 2 57126132 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 57126132 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 57126132 11409761
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 7) 1 40928457 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 6) 2 57126132 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 57126132 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 57126132 11409761
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 6) 1 41187210 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 5) 2 57126132 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 57126132 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 57126132 11409761
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 5) 1 42911711 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 4) 2 57126132 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 57126132 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 57126132 11409761
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 4) 1 44956936 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 3) 2 57126132 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 57126132 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 57126132 11409761
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 2) 3 68535893 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 3 68535893 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 3 68535893 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 14) 2 57521218 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 14) 1 37989265 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 13) 2 57521218 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 57521218 11014675
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 13) 1 38288784 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 12) 2 57521218 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 57521218 11014675
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 12) 1 38780237 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 11) 2 57521218 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 57521218 11014675
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 11) 1 39325573 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 10) 2 57521218 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 57521218 11014675
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 10) 1 39519979 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 9) 2 57521218 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 57521218 11014675
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 9) 1 40593230 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 8) 2 57521218 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 57521218 11014675
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 8) 1 40829166 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 7) 2 57521218 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 57521218 11014675
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 7) 1 41323543 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 6) 2 57521218 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 57521218 11014675
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 6) 1 41582296 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 5) 2 57521218 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 57521218 11014675
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 5) 1 43306797 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 4) 2 57521218 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 57521218 11014675
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 4) 1 45352022 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 3) 2 57521218 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 57521218 11014675
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 3) 1 46111457 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 2) 2 57521218 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 57521218 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 57521218 11014675
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 1) 3 68535893 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 3 68535893 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 3 68535893 0
    (by decide) (by decide) down5Chunk194 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 14) 2 58343039 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 14) 1 38811086 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 13) 2 58343039 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 58343039 10192854
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 13) 1 39110605 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 12) 2 58343039 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 58343039 10192854
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 12) 1 39602058 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 11) 2 58343039 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 58343039 10192854
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 11) 1 40147394 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 10) 2 58343039 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 58343039 10192854
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 10) 1 40341800 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 9) 2 58343039 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 58343039 10192854
    (by decide) (by decide) down5Chunk229 down5Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 9) 1 41415051 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 8) 2 58343039 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 58343039 10192854
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 8) 1 41650987 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 7) 2 58343039 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 58343039 10192854
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 7) 1 42145364 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 6) 2 58343039 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 58343039 10192854
    (by decide) (by decide) down5Chunk235 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 6) 1 42404117 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 5) 2 58343039 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 58343039 10192854
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 5) 1 44128618 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 4) 2 58343039 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 58343039 10192854
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 4) 1 46173843 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 3) 2 58343039 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 58343039 10192854
    (by decide) (by decide) down5Chunk241 down5Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 3) 1 46933278 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 2) 2 58343039 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 58343039 10192854
    (by decide) (by decide) down5Chunk243 down5Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 2) 1 47328364 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 1) 2 58343039 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 58343039 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 58343039 10192854
    (by decide) (by decide) down5Chunk245 down5Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 68535893 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 3 68535893 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 3 68535893 0
    (by decide) (by decide) down5Chunk220 down5Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 245896218 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 245896218 101125265 3 5 32617290 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 3 11409761 32617290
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := SparseExchangePoints.answer
