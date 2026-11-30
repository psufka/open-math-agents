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



private def downCost : List ℕ := [8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 244996695+77342624 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 33807503 then (if q < 30713916 then (if q < 29084743 then (if q < 28278548 then (if q < 27886298 then (if q < 27734537 then (if q < 27541044 then (if q < 27504073 then (q == 27493530) else (if q < 27538434 then (q == 27504073) else (q == 27538434))) else (if q < 27657837 then (q == 27541044) else (if q < 27732534 then (q == 27657837) else (q == 27732534)))) else (if q < 27794675 then (if q < 27757507 then (q == 27734537) else (if q < 27774655 then (q == 27757507) else (q == 27774655))) else (if q < 27798857 then (q == 27794675) else (if q < 27858648 then (q == 27798857) else (q == 27858648))))) else (if q < 28096392 then (if q < 27945407 then (if q < 27895220 then (q == 27886298) else (if q < 27901679 then (q == 27895220) else (q == 27901679))) else (if q < 27954519 then (q == 27945407) else (if q < 28003922 then (q == 27954519) else (q == 28003922)))) else (if q < 28213210 then (if q < 28114903 then (q == 28096392) else (if q < 28186005 then (q == 28114903) else (q == 28186005))) else (if q < 28228875 then (q == 28213210) else (if q < 28234386 then (q == 28228875) else (q == 28234386)))))) else (if q < 28544177 then (if q < 28427359 then (if q < 28385629 then (if q < 28324853 then (q == 28278548) else (if q < 28337208 then (q == 28324853) else (q == 28337208))) else (if q < 28390191 then (q == 28385629) else (if q < 28405372 then (q == 28390191) else (q == 28405372)))) else (if q < 28496663 then (if q < 28473070 then (q == 28427359) else (if q < 28482072 then (q == 28473070) else (q == 28482072))) else (if q < 28507009 then (q == 28496663) else (if q < 28522190 then (q == 28507009) else (q == 28522190))))) else (if q < 28957795 then (if q < 28843927 then (if q < 28664404 then (q == 28544177) else (if q < 28746925 then (q == 28664404) else (q == 28746925))) else (if q < 28911625 then (q == 28843927) else (if q < 28951990 then (q == 28911625) else (q == 28951990)))) else (if q < 29018313 then (if q < 28960745 then (q == 28957795) else (if q < 28966300 then (q == 28960745) else (q == 28966300))) else (if q < 29026083 then (q == 29018313) else (if q < 29063251 then (q == 29026083) else (q == 29063251))))))) else (if q < 29853289 then (if q < 29408505 then (if q < 29288326 then (if q < 29174894 then (if q < 29118036 then (q == 29084743) else (if q < 29135131 then (q == 29118036) else (q == 29135131))) else (if q < 29220605 then (q == 29174894) else (if q < 29246774 then (q == 29220605) else (q == 29246774)))) else (if q < 29306565 then (if q < 29290936 then (q == 29288326) else (if q < 29291712 then (q == 29290936) else (q == 29291712))) else (if q < 29349596 then (q == 29306565) else (if q < 29393324 then (q == 29349596) else (q == 29393324))))) else (if q < 29676792 then (if q < 29509051 then (if q < 29411939 then (q == 29408505) else (if q < 29494460 then (q == 29411939) else (q == 29494460))) else (if q < 29590823 then (q == 29509051) else (if q < 29659160 then (q == 29590823) else (q == 29659160)))) else (if q < 29765848 then (if q < 29699525 then (q == 29676792) else (if q < 29741646 then (q == 29699525) else (q == 29741646))) else (if q < 29833546 then (q == 29765848) else (if q < 29847060 then (q == 29833546) else (q == 29847060)))))) else (if q < 30140859 then (if q < 30038471 then (if q < 29929989 then (if q < 29868670 then (q == 29853289) else (if q < 29882666 then (q == 29868670) else (q == 29882666))) else (if q < 29942457 then (q == 29929989) else (if q < 29970107 then (q == 29942457) else (q == 29970107)))) else (if q < 30081232 then (if q < 30054100 then (q == 30038471) else (if q < 30075639 then (q == 30054100) else (q == 30075639))) else (if q < 30097131 then (q == 30081232) else (if q < 30130424 then (q == 30097131) else (q == 30130424))))) else (if q < 30414217 then (if q < 30291844 then (if q < 30180201 then (q == 30140859) else (if q < 30195866 then (q == 30180201) else (q == 30195866))) else (if q < 30405712 then (q == 30291844) else (if q < 30408662 then (q == 30405712) else (q == 30408662)))) else (if q < 30474000 then (if q < 30420893 then (q == 30414217) else (if q < 30424327 then (q == 30420893) else (q == 30424327))) else (if q < 30511168 then (if q < 30489181 then (q == 30474000) else (q == 30489181)) else (if q < 30581081 then (q == 30511168) else (q == 30581081)))))))) else (if q < 32111900 then (if q < 31316587 then (if q < 30983446 then (if q < 30856422 then (if q < 30754034 then (if q < 30736243 then (q == 30713916) else (if q < 30751424 then (q == 30736243) else (q == 30751424))) else (if q < 30768981 then (q == 30754034) else (if q < 30830734 then (q == 30768981) else (q == 30830734)))) else (if q < 30927736 then (if q < 30859448 then (q == 30856422) else (if q < 30924786 then (q == 30859448) else (q == 30924786))) else (if q < 30942377 then (q == 30927736) else (if q < 30954845 then (q == 30942377) else (q == 30954845))))) else (if q < 31189979 then (if q < 31102122 then (if q < 31041604 then (q == 30983446) else (if q < 31050109 then (q == 31041604) else (q == 31050109))) else (if q < 31153247 then (q == 31102122) else (if q < 31161752 then (q == 31153247) else (q == 31161752)))) else (if q < 31258703 then (if q < 31192589 then (q == 31189979) else (if q < 31213765 then (q == 31192589) else (q == 31213765))) else (if q < 31294977 then (q == 31258703) else (if q < 31310642 then (q == 31294977) else (q == 31310642)))))) else (if q < 31603957 then (if q < 31486388 then (if q < 31461451 then (if q < 31330583 then (q == 31316587) else (if q < 31390374 then (q == 31330583) else (q == 31390374))) else (if q < 31476042 then (q == 31461451) else (if q < 31483778 then (q == 31476042) else (q == 31483778)))) else (if q < 31523556 then (if q < 31501569 then (q == 31486388) else (if q < 31520946 then (q == 31501569) else (q == 31520946))) else (if q < 31529149 then (q == 31523556) else (if q < 31578269 then (q == 31529149) else (q == 31578269))))) else (if q < 31937098 then (if q < 31781369 then (if q < 31643783 then (q == 31603957) else (if q < 31740019 then (q == 31643783) else (q == 31740019))) else (if q < 31849657 then (q == 31781369) else (if q < 31868810 then (q == 31849657) else (q == 31868810)))) else (if q < 32062497 then (if q < 31940124 then (q == 31937098) else (if q < 32042512 then (q == 31940124) else (q == 32042512))) else (if q < 32064122 then (q == 32062497) else (if q < 32097415 then (q == 32064122) else (q == 32097415))))))) else (if q < 32943257 then (if q < 32402762 then (if q < 32276684 then (if q < 32199341 then (if q < 32114510 then (q == 32111900) else (if q < 32137909 then (q == 32114510) else (q == 32137909))) else (if q < 32216898 then (q == 32199341) else (if q < 32271091 then (q == 32216898) else (q == 32271091)))) else (if q < 32375653 then (if q < 32307365 then (q == 32276684) else (if q < 32372703 then (q == 32307365) else (q == 32372703))) else (if q < 32387884 then (q == 32375653) else (if q < 32391318 then (q == 32387884) else (q == 32391318))))) else (if q < 32637896 then (if q < 32498026 then (if q < 32464584 then (q == 32402762) else (if q < 32489521 then (q == 32464584) else (q == 32489521))) else (if q < 32504702 then (q == 32498026) else (if q < 32616345 then (q == 32504702) else (q == 32616345)))) else (if q < 32862045 then (if q < 32797725 then (q == 32637896) else (if q < 32826439 then (q == 32797725) else (q == 32826439))) else (if q < 32909368 then (q == 32862045) else (if q < 32921836 then (q == 32909368) else (q == 32921836)))))) else (if q < 33237056 then (if q < 33054900 then (if q < 32964433 then (if q < 32946876 then (q == 32943257) else (if q < 32949486 then (q == 32946876) else (q == 32949486))) else (if q < 33008595 then (q == 32964433) else (if q < 33026186 then (q == 33008595) else (q == 33026186)))) else (if q < 33150297 then (if q < 33067255 then (q == 33054900) else (if q < 33120238 then (q == 33067255) else (q == 33120238))) else (if q < 33203117 then (q == 33150297) else (if q < 33229286 then (q == 33203117) else (q == 33229286))))) else (if q < 33394451 then (if q < 33297574 then (if q < 33245561 then (q == 33237056) else (if q < 33282872 then (q == 33245561) else (q == 33282872))) else (if q < 33385431 then (q == 33297574) else (if q < 33388041 then (q == 33385431) else (q == 33388041)))) else (if q < 33545260 then (if q < 33476972 then (q == 33394451) else (if q < 33510414 then (q == 33476972) else (q == 33510414))) else (if q < 33641672 then (if q < 33559817 then (q == 33545260) else (q == 33559817)) else (if q < 33748360 then (q == 33641672) else (q == 33748360))))))))) else (if q < 39312025 then (if q < 35922636 then (if q < 34700154 then (if q < 34274356 then (if q < 33976821 then (if q < 33865178 then (if q < 33810113 then (q == 33807503) else (if q < 33835801 then (q == 33810113) else (q == 33835801))) else (if q < 33912501 then (q == 33865178) else (if q < 33952619 then (q == 33912501) else (q == 33952619)))) else (if q < 34036612 then (if q < 34020983 then (q == 33976821) else (if q < 34029488 then (q == 34020983) else (q == 34029488))) else (if q < 34079643 then (q == 34036612) else (if q < 34257949 then (q == 34079643) else (q == 34257949))))) else (if q < 34456512 then (if q < 34369753 then (if q < 34307352 then (q == 34274356) else (if q < 34309962 then (q == 34307352) else (q == 34309962))) else (if q < 34391174 then (q == 34369753) else (if q < 34406839 then (q == 34391174) else (q == 34406839)))) else (if q < 34563593 then (if q < 34471693 then (q == 34456512) else (if q < 34557648 then (q == 34471693) else (q == 34557648))) else (if q < 34583336 then (q == 34563593) else (if q < 34660036 then (q == 34583336) else (q == 34660036)))))) else (if q < 35313095 then (if q < 35117288 then (if q < 34924889 then (if q < 34730789 then (q == 34700154) else (if q < 34910248 then (q == 34730789) else (q == 34910248))) else (if q < 34993177 then (q == 34924889) else (if q < 35021891 then (q == 34993177) else (q == 35021891)))) else (if q < 35196277 then (if q < 35138709 then (q == 35117288) else (if q < 35144264 then (q == 35138709) else (q == 35144264))) else (if q < 35204047 then (q == 35196277) else (if q < 35255420 then (q == 35204047) else (q == 35255420))))) else (if q < 35478324 then (if q < 35466290 then (if q < 35366681 then (q == 35313095) else (if q < 35443963 then (q == 35366681) else (q == 35443963))) else (if q < 35468900 then (q == 35466290) else (if q < 35477405 then (q == 35468900) else (q == 35477405)))) else (if q < 35672424 then (if q < 35484081 then (q == 35478324) else (if q < 35560781 then (q == 35484081) else (q == 35560781))) else (if q < 35832169 then (q == 35672424) else (if q < 35919610 then (q == 35832169) else (q == 35919610))))))) else (if q < 37280086 then (if q < 36379069 then (if q < 36120421 then (if q < 36005565 then (if q < 35943812 then (q == 35922636) else (if q < 36002955 then (q == 35943812) else (q == 36002955))) else (if q < 36046634 then (q == 36005565) else (if q < 36060630 then (q == 36046634) else (q == 36060630)))) else (if q < 36259196 then (if q < 36216435 then (q == 36120421) else (if q < 36224940 then (q == 36216435) else (q == 36224940))) else (if q < 36358165 then (q == 36259196) else (if q < 36373830 then (q == 36358165) else (q == 36373830))))) else (if q < 36931998 then (if q < 36844557 then (if q < 36667145 then (q == 36379069) else (if q < 36814598 then (q == 36667145) else (q == 36814598))) else (if q < 36891880 then (q == 36844557) else (if q < 36929388 then (q == 36891880) else (q == 36929388)))) else (if q < 37132809 then (if q < 37008698 then (q == 36931998) else (if q < 37105700 then (q == 37008698) else (q == 37105700))) else (if q < 37228073 then (q == 37132809) else (if q < 37228216 then (q == 37228073) else (q == 37228216)))))) else (if q < 38240461 then (if q < 37679533 then (if q < 37527772 then (if q < 37367943 then (q == 37280086) else (if q < 37370553 then (q == 37367943) else (q == 37370553))) else (if q < 37562133 then (q == 37527772) else (if q < 37639415 then (q == 37562133) else (q == 37639415)))) else (if q < 37826986 then (if q < 37756233 then (q == 37679533) else (if q < 37779472 then (q == 37756233) else (q == 37779472))) else (if q < 38027621 then (q == 37826986) else (if q < 38118088 then (q == 38027621) else (q == 38118088))))) else (if q < 38574521 then (if q < 38346060 then (if q < 38289864 then (q == 38240461) else (if q < 38292474 then (q == 38289864) else (q == 38292474))) else (if q < 38400845 then (q == 38346060) else (if q < 38540160 then (q == 38400845) else (q == 38540160)))) else (if q < 38975689 then (if q < 38676133 then (q == 38574521) else (if q < 38691314 then (q == 38676133) else (q == 38691314))) else (if q < 39099800 then (if q < 39040009 then (q == 38975689) else (q == 39040009)) else (if q < 39129869 then (q == 39099800) else (q == 39129869)))))))) else (if q < 44193057 then (if q < 41787511 then (if q < 40577786 then (if q < 39988077 then (if q < 39723224 then (if q < 39423668 then (q == 39312025) else (if q < 39460836 then (q == 39423668) else (q == 39460836))) else (if q < 39793977 then (q == 39723224) else (if q < 39985467 then (q == 39793977) else (q == 39985467)))) else (if q < 40207452 then (if q < 40051790 then (q == 39988077) else (if q < 40139231 then (q == 40051790) else (q == 40139231))) else (if q < 40324413 then (q == 40207452) else (if q < 40541512 then (q == 40324413) else (q == 40541512))))) else (if q < 41325321 then (if q < 40775123 then (if q < 40735612 then (q == 40577786) else (if q < 40759942 then (q == 40735612) else (q == 40759942))) else (if q < 40886766 then (q == 40775123) else (if q < 41213678 then (q == 40886766) else (q == 41213678)))) else (if q < 41544645 then (if q < 41499707 then (q == 41325321) else (if q < 41507477 then (q == 41499707) else (q == 41507477))) else (if q < 41747393 then (q == 41544645) else (if q < 41772330 then (q == 41747393) else (q == 41772330)))))) else (if q < 43147987 then (if q < 42350064 then (if q < 42226066 then (if q < 42135599 then (q == 41787511) else (if q < 42223040 then (q == 42135599) else (q == 42223040))) else (if q < 42247242 then (q == 42226066) else (if q < 42291404 then (q == 42247242) else (q == 42291404)))) else (if q < 42661595 then (if q < 42519865 then (q == 42350064) else (if q < 42557033 then (q == 42519865) else (q == 42557033))) else (if q < 42677260 then (q == 42661595) else (if q < 42970575 then (q == 42677260) else (q == 42970575))))) else (if q < 43673983 then (if q < 43406180 then (if q < 43195310 then (q == 43147987) else (if q < 43235428 then (q == 43195310) else (q == 43235428))) else (if q < 43409130 then (q == 43406180) else (if q < 43583516 then (q == 43409130) else (q == 43583516)))) else (if q < 43831202 then (if q < 43739321 then (q == 43673983) else (if q < 43754502 then (q == 43739321) else (q == 43754502))) else (if q < 43942845 then (q == 43831202) else (if q < 43982963 then (q == 43942845) else (q == 43982963))))))) else (if q < 46810581 then (if q < 45343439 then (if q < 44843590 then (if q < 44486856 then (if q < 44331051 then (q == 44193057) else (if q < 44421518 then (q == 44331051) else (q == 44421518))) else (if q < 44524024 then (q == 44486856) else (if q < 44595904 then (q == 44524024) else (q == 44595904)))) else (if q < 45202419 then (if q < 44869278 then (q == 44843590) else (if q < 45114978 then (q == 44869278) else (q == 45114978))) else (if q < 45279119 then (q == 45202419) else (if q < 45307833 then (q == 45279119) else (q == 45307833))))) else (if q < 46229754 then (if q < 45640974 then (if q < 45403230 then (q == 45343439) else (if q < 45489989 then (q == 45403230) else (q == 45489989))) else (if q < 45949954 then (q == 45640974) else (if q < 46026654 then (q == 45949954) else (q == 46026654)))) else (if q < 46502377 then (if q < 46291507 then (q == 46229754) else (if q < 46388509 then (q == 46291507) else (q == 46388509))) else (if q < 46510882 then (q == 46502377) else (if q < 46562895 then (q == 46510882) else (q == 46562895)))))) else (if q < 49325951 then (if q < 47965475 then (if q < 47310430 then (if q < 46953087 then (q == 46810581) else (if q < 47039042 then (q == 46953087) else (q == 47039042))) else (if q < 47391642 then (q == 47310430) else (if q < 47925357 then (q == 47391642) else (q == 47925357)))) else (if q < 48404030 then (if q < 48258498 then (q == 47965475) else (if q < 48313563 then (q == 48258498) else (q == 48313563))) else (if q < 48469368 then (q == 48404030) else (if q < 49006033 then (q == 48469368) else (q == 49006033))))) else (if q < 51292942 then (if q < 50371021 then (if q < 49932466 then (q == 49325951) else (if q < 50009166 then (q == 49932466) else (q == 50009166))) else (if q < 50827454 then (q == 50371021) else (if q < 51021554 then (q == 50827454) else (q == 51021554)))) else (if q < 56235896 then (if q < 52988545 then (q == 51292942) else (if q < 54772798 then (q == 52988545) else (q == 54772798))) else (if q < 57596372 then (if q < 56674451 then (q == 56235896) else (q == 56674451)) else (if q < 59291975 then (q == 57596372) else (q == 59291975))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 244996695 27488478 hit4) (upCost.drop 0) 4 49854146 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 10) 3 59291975 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 10) 2 42599923 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 9) 3 59291975 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 3 59291975 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 3 59291975 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 9) 2 43094300 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 8) 3 59291975 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 3 59291975 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 3 59291975 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 8) 2 43353053 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 7) 3 59291975 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 3 59291975 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 3 59291975 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 16) 2 45077554 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 16) 1 25545601 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 15) 2 45077554 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 45077554 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 45077554 14214421
    (by decide) (by decide) down4Chunk7 down4Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 15) 1 25845120 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 14) 2 45077554 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 45077554 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 45077554 14214421
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 14) 1 26336573 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 13) 2 45077554 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 45077554 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 45077554 14214421
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 13) 1 26881909 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 12) 2 45077554 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 45077554 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 45077554 14214421
    (by decide) (by decide) down4Chunk13 down4Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 12) 1 27076315 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 11) 2 45077554 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 45077554 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 45077554 14214421
    (by decide) (by decide) down4Chunk15 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 11) 1 28149566 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 10) 2 45077554 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 45077554 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 45077554 14214421
    (by decide) (by decide) down4Chunk17 down4Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 10) 1 28385502 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 9) 2 45077554 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 45077554 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 45077554 14214421
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 9) 1 28879879 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 8) 2 45077554 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 45077554 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 45077554 14214421
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 8) 1 29138632 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 7) 2 45077554 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 45077554 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 45077554 14214421
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 6) 3 59291975 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 3 59291975 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 3 59291975 0
    (by decide) (by decide) down4Chunk6 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 16) 2 47122779 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 16) 1 27590826 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 15) 2 47122779 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 47122779 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 47122779 12169196
    (by decide) (by decide) down4Chunk27 down4Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 15) 1 27890345 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 14) 2 47122779 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 47122779 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 47122779 12169196
    (by decide) (by decide) down4Chunk29 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 14) 1 28381798 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 13) 2 47122779 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 47122779 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 47122779 12169196
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 13) 1 28927134 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 12) 2 47122779 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 47122779 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 47122779 12169196
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 12) 1 29121540 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 11) 2 47122779 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 47122779 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 47122779 12169196
    (by decide) (by decide) down4Chunk35 down4Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 11) 1 30194791 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 10) 2 47122779 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 47122779 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 47122779 12169196
    (by decide) (by decide) down4Chunk37 down4Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 10) 1 30430727 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 9) 2 47122779 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 47122779 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 47122779 12169196
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 9) 1 30925104 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 8) 2 47122779 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 47122779 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 47122779 12169196
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 8) 1 31183857 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 7) 2 47122779 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 47122779 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 47122779 12169196
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 7) 1 32908358 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 6) 2 47122779 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 47122779 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 47122779 12169196
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 5) 3 59291975 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 3 59291975 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 3 59291975 0
    (by decide) (by decide) down4Chunk26 down4Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 16) 2 47882214 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 16) 1 28350261 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 15) 2 47882214 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 47882214 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 47882214 11409761
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 15) 1 28649780 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 14) 2 47882214 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 47882214 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 47882214 11409761
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 14) 1 29141233 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 13) 2 47882214 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 47882214 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 47882214 11409761
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 13) 1 29686569 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 12) 2 47882214 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 47882214 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 47882214 11409761
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 12) 1 29880975 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 11) 2 47882214 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 47882214 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 47882214 11409761
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 11) 1 30954226 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 10) 2 47882214 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 47882214 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 47882214 11409761
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 10) 1 31190162 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 9) 2 47882214 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 47882214 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 47882214 11409761
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 9) 1 31684539 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 8) 2 47882214 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 47882214 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 47882214 11409761
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 8) 1 31943292 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 7) 2 47882214 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 47882214 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 47882214 11409761
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 7) 1 33667793 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 6) 2 47882214 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 47882214 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 47882214 11409761
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 6) 1 35713018 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 5) 2 47882214 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 47882214 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 47882214 11409761
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 4) 3 59291975 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 3 59291975 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 3 59291975 0
    (by decide) (by decide) down4Chunk48 down4Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 16) 2 48277300 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 16) 1 28745347 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 15) 2 48277300 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 48277300 11014675
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 15) 1 29044866 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 14) 2 48277300 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 48277300 11014675
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 14) 1 29536319 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 13) 2 48277300 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 48277300 11014675
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 13) 1 30081655 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 12) 2 48277300 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 48277300 11014675
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 12) 1 30276061 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 11) 2 48277300 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 48277300 11014675
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 11) 1 31349312 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 10) 2 48277300 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 48277300 11014675
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 10) 1 31585248 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 9) 2 48277300 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 48277300 11014675
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 9) 1 32079625 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 8) 2 48277300 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 48277300 11014675
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 8) 1 32338378 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 7) 2 48277300 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 48277300 11014675
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 7) 1 34062879 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 6) 2 48277300 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 48277300 11014675
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 6) 1 36108104 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 5) 2 48277300 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 48277300 11014675
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 5) 1 36867539 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 4) 2 48277300 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 48277300 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 48277300 11014675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 3) 3 59291975 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 3 59291975 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 3 59291975 0
    (by decide) (by decide) down4Chunk72 down4Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 16) 2 49099121 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 16) 1 29567168 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 15) 2 49099121 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 49099121 10192854
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 15) 1 29866687 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 14) 2 49099121 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 49099121 10192854
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 14) 1 30358140 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 13) 2 49099121 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 49099121 10192854
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 13) 1 30903476 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 12) 2 49099121 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 49099121 10192854
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 12) 1 31097882 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 11) 2 49099121 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 49099121 10192854
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 11) 1 32171133 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 10) 2 49099121 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 49099121 10192854
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 10) 1 32407069 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 9) 2 49099121 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 49099121 10192854
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 9) 1 32901446 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 8) 2 49099121 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 49099121 10192854
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 8) 1 33160199 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 7) 2 49099121 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 49099121 10192854
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 7) 1 34884700 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 6) 2 49099121 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 49099121 10192854
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 6) 1 36929925 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 5) 2 49099121 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 49099121 10192854
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 5) 1 37689360 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 4) 2 49099121 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 49099121 10192854
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 4) 1 38084446 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 3) 2 49099121 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 49099121 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 49099121 10192854
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 2) 3 59291975 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 3 59291975 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 3 59291975 0
    (by decide) (by decide) down4Chunk98 down4Chunk125

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 16) 2 50413759 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 16) 1 30881806 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 15) 2 50413759 8878216 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 50413759 8878216
    (by decide) (by decide) down4Chunk127 down4Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 15) 1 31181325 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 14) 2 50413759 8878216 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 50413759 8878216
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 14) 1 31672778 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 13) 2 50413759 8878216 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 50413759 8878216
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 13) 1 32218114 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 12) 2 50413759 8878216 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 50413759 8878216
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 12) 1 32412520 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 11) 2 50413759 8878216 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 50413759 8878216
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 11) 1 33485771 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 10) 2 50413759 8878216 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 50413759 8878216
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 10) 1 33721707 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 9) 2 50413759 8878216 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 50413759 8878216
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 9) 1 34216084 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 8) 2 50413759 8878216 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 50413759 8878216
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 8) 1 34474837 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 7) 2 50413759 8878216 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 50413759 8878216
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 7) 1 36199338 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 6) 2 50413759 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 50413759 8878216
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 6) 1 38244563 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 5) 2 50413759 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 50413759 8878216
    (by decide) (by decide) down4Chunk147 down4Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 5) 1 39003998 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 4) 2 50413759 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 50413759 8878216
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 4) 1 39399084 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 3) 2 50413759 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 50413759 8878216
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 3) 1 40220905 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 2) 2 50413759 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 2 50413759 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 2 50413759 8878216
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 1) 3 59291975 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 2) 3 59291975 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 2) 3 59291975 0
    (by decide) (by decide) down4Chunk126 down4Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 16) 2 50874567 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 16) 1 31342614 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 15) 2 50874567 8417408 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 50874567 8417408
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 15) 1 31642133 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 14) 2 50874567 8417408 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 50874567 8417408
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 14) 1 32133586 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 13) 2 50874567 8417408 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 50874567 8417408
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 13) 1 32678922 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 12) 2 50874567 8417408 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 50874567 8417408
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 12) 1 32873328 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 11) 2 50874567 8417408 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 50874567 8417408
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 11) 1 33946579 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 10) 2 50874567 8417408 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 50874567 8417408
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 10) 1 34182515 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 9) 2 50874567 8417408 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 50874567 8417408
    (by decide) (by decide) down4Chunk169 down4Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 9) 1 34676892 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 8) 2 50874567 8417408 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 50874567 8417408
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 8) 1 34935645 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 7) 2 50874567 8417408 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 50874567 8417408
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 7) 1 36660146 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 6) 2 50874567 8417408 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 50874567 8417408
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 6) 1 38705371 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 5) 2 50874567 8417408 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 50874567 8417408
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 5) 1 39464806 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 4) 2 50874567 8417408 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 50874567 8417408
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 4) 1 39859892 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 3) 2 50874567 8417408 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 50874567 8417408
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 3) 1 40681713 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 2) 2 50874567 8417408 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 2 50874567 8417408
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 2) 1 41996351 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 1) 2 50874567 8417408 = false := by
  change scan (hit4) (8878216 :: downCost.drop 2) 2 50874567 8417408 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 2) 2 50874567 8417408
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 59291975 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 1) 3 59291975 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 1) 3 59291975 0
    (by decide) (by decide) down4Chunk156 down4Chunk187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244996695 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244996695 77342624 3 4 27488478 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8417408,8878216,10192854] : List ℕ).toFinset downCost.toFinset 3 10192854 27488478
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := SparseExchangePoints.answer
