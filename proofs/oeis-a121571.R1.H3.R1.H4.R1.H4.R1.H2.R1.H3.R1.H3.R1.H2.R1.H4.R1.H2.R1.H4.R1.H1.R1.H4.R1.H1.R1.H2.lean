import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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



private def downCost : List ℕ := [8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 251775168+95246315 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 37605098 then (if q < 33291552 then (if q < 31550973 then (if q < 30908060 then (if q < 30466821 then (if q < 30380386 then (if q < 30331266 then (q == 30312676) else (if q < 30349967 then (q == 30331266) else (q == 30349967))) else (if q < 30408555 then (q == 30380386) else (if q < 30459284 then (q == 30408555) else (q == 30459284)))) else (if q < 30643207 then (if q < 30578464 then (q == 30466821) else (if q < 30642629 then (q == 30578464) else (q == 30642629))) else (if q < 30747627 then (if q < 30645817 then (q == 30643207) else (q == 30645817)) else (if q < 30899448 then (q == 30747627) else (q == 30899448))))) else (if q < 31099505 then (if q < 31078801 then (if q < 30988800 then (q == 30908060) else (if q < 31078158 then (q == 30988800) else (q == 31078158))) else (if q < 31096603 then (q == 31078801) else (if q < 31097502 then (q == 31096603) else (q == 31097502)))) else (if q < 31427134 then (if q < 31266701 then (q == 31099505) else (if q < 31327966 then (q == 31266701) else (q == 31327966))) else (if q < 31495162 then (if q < 31479209 then (q == 31427134) else (q == 31479209)) else (if q < 31532132 then (q == 31495162) else (q == 31532132)))))) else (if q < 32279667 then (if q < 31914738 then (if q < 31828303 then (if q < 31655595 then (q == 31550973) else (if q < 31825693 then (q == 31655595) else (q == 31825693))) else (if q < 31847040 then (q == 31828303) else (if q < 31911836 then (q == 31847040) else (q == 31911836)))) else (if q < 32109066 then (if q < 32081934 then (q == 31914738) else (if q < 32090546 then (q == 32081934) else (q == 32090546))) else (if q < 32111893 then (if q < 32109283 then (q == 32109066) else (q == 32109283)) else (if q < 32279089 then (q == 32111893) else (q == 32279089))))) else (if q < 32838081 then (if q < 32609620 then (if q < 32541910 then (q == 32279667) else (if q < 32544520 then (q == 32541910) else (q == 32544520))) else (if q < 32662273 then (q == 32609620) else (if q < 32714618 then (q == 32662273) else (q == 32714618)))) else (if q < 32927126 then (if q < 32859428 then (q == 32838081) else (if q < 32875051 then (q == 32859428) else (q == 32875051))) else (if q < 33094322 then (if q < 32955791 then (q == 32927126) else (q == 32955791)) else (if q < 33180412 then (q == 33094322) else (q == 33180412))))))) else (if q < 34943237 then (if q < 34057537 then (if q < 33557200 then (if q < 33446200 then (if q < 33292055 then (q == 33291552) else (if q < 33294957 then (q == 33292055) else (q == 33294957))) else (if q < 33462153 then (q == 33446200) else (if q < 33513884 then (q == 33462153) else (q == 33513884)))) else (if q < 33724396 then (if q < 33622586 then (q == 33557200) else (if q < 33674661 then (q == 33622586) else (q == 33674661))) else (if q < 33862561 then (if q < 33727006 then (q == 33724396) else (q == 33727006)) else (if q < 33878827 then (q == 33862561) else (q == 33878827))))) else (if q < 34474541 then (if q < 34304735 then (if q < 34193092 then (q == 34057537) else (if q < 34195702 then (q == 34193092) else (q == 34195702))) else (if q < 34307345 then (q == 34304735) else (if q < 34362898 then (q == 34307345) else (q == 34362898)))) else (if q < 34628329 then (if q < 34560976 then (q == 34474541) else (if q < 34625719 then (q == 34560976) else (q == 34625719))) else (if q < 34805072 then (if q < 34696370 then (q == 34628329) else (q == 34696370)) else (if q < 34894117 then (q == 34805072) else (q == 34894117)))))) else (if q < 36387645 then (if q < 35638107 then (if q < 35205480 then (if q < 34971406 then (q == 34943237) else (if q < 35061313 then (q == 34971406) else (q == 35061313))) else (if q < 35310478 then (q == 35205480) else (if q < 35375864 then (q == 35310478) else (q == 35375864)))) else (if q < 35808205 then (if q < 35641009 then (q == 35638107) else (if q < 35641652 then (q == 35641009) else (q == 35641652))) else (if q < 35829552 then (if q < 35810815 then (q == 35808205) else (q == 35810815)) else (if q < 36058013 then (q == 35829552) else (q == 36058013))))) else (if q < 36820593 then (if q < 36558350 then (if q < 36388544 then (q == 36387645) else (if q < 36391154 then (q == 36388544) else (q == 36391154))) else (if q < 36644785 then (q == 36558350) else (if q < 36653397 then (q == 36644785) else (q == 36653397)))) else (if q < 37277469 then (if q < 36841940 then (q == 36820593) else (if q < 37172471 then (q == 36841940) else (q == 37172471))) else (if q < 37400932 then (if q < 37400033 then (q == 37277469) else (q == 37400033)) else (if q < 37570131 then (q == 37400932) else (q == 37570131)))))))) else (if q < 43748095 then (if q < 40549510 then (if q < 39018048 then (if q < 38289857 then (if q < 37854403 then (if q < 37657173 then (q == 37605098) else (if q < 37835562 then (q == 37657173) else (q == 37835562))) else (if q < 38025004 then (q == 37854403) else (if q < 38287247 then (q == 38025004) else (q == 38287247)))) else (if q < 38620388 then (if q < 38582519 then (q == 38289857) else (if q < 38583097 then (q == 38582519) else (q == 38583097))) else (if q < 38847950 then (if q < 38787584 then (q == 38620388) else (q == 38787584)) else (if q < 38925749 then (q == 38847950) else (q == 38925749))))) else (if q < 39595485 then (if q < 39367024 then (if q < 39037392 then (q == 39018048) else (if q < 39259221 then (q == 39037392) else (q == 39259221))) else (if q < 39367923 then (q == 39367024) else (if q < 39483842 then (q == 39367923) else (q == 39483842)))) else (if q < 40030436 then (if q < 39624164 then (q == 39595485) else (if q < 39765583 then (q == 39624164) else (q == 39765583))) else (if q < 40371056 then (if q < 40182257 then (q == 40030436) else (q == 40182257)) else (if q < 40373666 then (q == 40371056) else (q == 40373666)))))) else (if q < 42132982 then (if q < 41364743 then (if q < 40814941 then (if q < 40666328 then (q == 40549510) else (if q < 40777971 then (q == 40666328) else (q == 40777971))) else (if q < 40931759 then (q == 40814941) else (if q < 41121201 then (q == 40931759) else (q == 41121201)))) else (if q < 41562476 then (if q < 41383444 then (q == 41364743) else (if q < 41450833 then (q == 41383444) else (q == 41450833))) else (if q < 41997427 then (if q < 41679294 then (q == 41562476) else (q == 41679294)) else (if q < 42114245 then (q == 41997427) else (q == 42114245))))) else (if q < 42898750 then (if q < 42633319 then (if q < 42463221 then (q == 42132982) else (if q < 42565609 then (q == 42463221) else (q == 42565609))) else (if q < 42744962 then (q == 42633319) else (if q < 42861780 then (q == 42744962) else (q == 42861780)))) else (if q < 43577997 then (if q < 43145370 then (q == 42898750) else (if q < 43350435 then (q == 43145370) else (q == 43350435))) else (if q < 43645707 then (if q < 43580899 then (q == 43577997) else (q == 43580899)) else (if q < 43646285 then (q == 43645707) else (q == 43646285))))))) else (if q < 48208558 then (if q < 45340822 then (if q < 44658673 then (if q < 44081236 then (if q < 43908528 then (q == 43748095) else (if q < 43911138 then (q == 43908528) else (q == 43911138))) else (if q < 44328434 then (q == 44081236) else (if q < 44593287 then (q == 44328434) else (q == 44593287)))) else (if q < 45091014 then (if q < 44760483 then (q == 44658673) else (if q < 44828771 then (q == 44760483) else (q == 44828771))) else (if q < 45112361 then (if q < 45093624 then (q == 45091014) else (q == 45093624)) else (if q < 45229179 then (q == 45112361) else (q == 45229179))))) else (if q < 46677096 then (if q < 45841159 then (if q < 45544988 then (q == 45340822) else (if q < 45661806 then (q == 45544988) else (q == 45661806))) else (if q < 45927594 then (q == 45841159) else (if q < 46560278 then (q == 45927594) else (q == 46560278)))) else (if q < 47196170 then (if q < 46727474 then (q == 46677096) else (if q < 46844292 then (q == 46727474) else (q == 46844292))) else (if q < 47424631 then (if q < 47307813 then (q == 47196170) else (q == 47307813)) else (if q < 47628797 then (q == 47424631) else (q == 47628797)))))) else (if q < 51848418 then (if q < 49391622 then (if q < 48644087 then (if q < 48310946 then (q == 48208558) else (if q < 48641185 then (q == 48310946) else (q == 48641185))) else (if q < 48811283 then (q == 48644087) else (if q < 49323334 then (q == 48811283) else (q == 49323334)))) else (if q < 49823671 then (if q < 49653865 then (q == 49391622) else (if q < 49656475 then (q == 49653865) else (q == 49656475))) else (if q < 51290325 then (if q < 50404010 then (q == 49823671) else (q == 50404010)) else (if q < 51407143 then (q == 51290325) else (q == 51407143))))) else (if q < 56127101 then (if q < 53932227 then (if q < 53030904 then (q == 51848418) else (if q < 53374134 then (q == 53030904) else (q == 53374134))) else (if q < 54944615 then (if q < 54386522 then (q == 53932227) else (q == 54386522)) else (if q < 55114713 then (q == 54944615) else (q == 55114713)))) else (if q < 58094092 then (if q < 56911606 then (q == 56127101) else (if q < 57593755 then (q == 56911606) else (q == 57593755))) else (if q < 60689952 then (if q < 59677564 then (q == 58094092) else (q == 59677564)) else (if q < 62656943 then (q == 60689952) else (q == 62656943)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 251775168 30085745 hit5) (upCost.drop 0) 5 65160570 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 13) 3 62656943 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 13) 2 43915962 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 12) 3 62656943 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 3 62656943 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 3 62656943 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 12) 2 44461298 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 11) 3 62656943 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 3 62656943 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 3 62656943 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 11) 2 44655704 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 10) 3 62656943 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 3 62656943 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 3 62656943 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 15) 2 45728955 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 15) 1 26197002 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 14) 2 45728955 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 45728955 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 45728955 16927988
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 14) 1 26496521 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 13) 2 45728955 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 45728955 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 45728955 16927988
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 13) 1 26987974 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 12) 2 45728955 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 45728955 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 45728955 16927988
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 12) 1 27533310 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 11) 2 45728955 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 45728955 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 45728955 16927988
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 11) 1 27727716 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 10) 2 45728955 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 45728955 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 45728955 16927988
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 9) 3 62656943 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 3 62656943 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 3 62656943 0
    (by decide) (by decide) down5Chunk6 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 15) 2 45964891 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 15) 1 26432938 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 14) 2 45964891 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 45964891 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 45964891 16692052
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 14) 1 26732457 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 13) 2 45964891 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 45964891 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 45964891 16692052
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 13) 1 27223910 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 12) 2 45964891 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 45964891 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 45964891 16692052
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 12) 1 27769246 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 11) 2 45964891 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 45964891 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 45964891 16692052
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 11) 1 27963652 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 10) 2 45964891 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 45964891 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 45964891 16692052
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 10) 1 29036903 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 9) 2 45964891 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 45964891 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 45964891 16692052
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 8) 3 62656943 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 3 62656943 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 3 62656943 0
    (by decide) (by decide) down5Chunk18 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 15) 2 46459268 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 15) 1 26927315 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 14) 2 46459268 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 46459268 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 46459268 16197675
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 14) 1 27226834 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 13) 2 46459268 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 46459268 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 46459268 16197675
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 13) 1 27718287 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 12) 2 46459268 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 46459268 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 46459268 16197675
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 1 28263623 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 46459268 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 46459268 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 46459268 16197675
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 11) 1 28458029 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 10) 2 46459268 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 46459268 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 46459268 16197675
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 10) 1 29531280 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 2 46459268 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 46459268 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 46459268 16197675
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 9) 1 29767216 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 46459268 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 46459268 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 46459268 16197675
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 7) 3 62656943 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 3 62656943 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 3 62656943 0
    (by decide) (by decide) down5Chunk32 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 15) 2 46718021 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 15) 1 27186068 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 14) 2 46718021 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 46718021 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 46718021 15938922
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 14) 1 27485587 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 13) 2 46718021 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 46718021 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 46718021 15938922
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 13) 1 27977040 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 12) 2 46718021 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 46718021 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 46718021 15938922
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 12) 1 28522376 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 11) 2 46718021 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 46718021 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 46718021 15938922
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 11) 1 28716782 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 10) 2 46718021 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 46718021 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 46718021 15938922
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 10) 1 29790033 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 9) 2 46718021 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 46718021 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 46718021 15938922
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 9) 1 30025969 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 8) 2 46718021 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 46718021 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 46718021 15938922
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 8) 1 30520346 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 7) 2 46718021 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 46718021 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 46718021 15938922
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 6) 3 62656943 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 3 62656943 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 3 62656943 0
    (by decide) (by decide) down5Chunk48 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 15) 2 48442522 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 15) 1 28910569 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 14) 2 48442522 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 48442522 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 48442522 14214421
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 14) 1 29210088 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 13) 2 48442522 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 48442522 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 48442522 14214421
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 13) 1 29701541 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 12) 2 48442522 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 48442522 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 48442522 14214421
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 12) 1 30246877 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 11) 2 48442522 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 48442522 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 48442522 14214421
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 11) 1 30441283 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 10) 2 48442522 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 48442522 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 48442522 14214421
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 10) 1 31514534 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 9) 2 48442522 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 48442522 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 48442522 14214421
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 9) 1 31750470 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 8) 2 48442522 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 48442522 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 48442522 14214421
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 8) 1 32244847 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 7) 2 48442522 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 48442522 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 48442522 14214421
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 7) 1 32503600 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 6) 2 48442522 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 48442522 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 48442522 14214421
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 5) 3 62656943 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 62656943 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 62656943 0
    (by decide) (by decide) down5Chunk66 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 15) 2 50487747 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 15) 1 30955794 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 14) 2 50487747 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 50487747 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 50487747 12169196
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 14) 1 31255313 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 13) 2 50487747 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 50487747 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 50487747 12169196
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 13) 1 31746766 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 12) 2 50487747 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 50487747 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 50487747 12169196
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 12) 1 32292102 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 11) 2 50487747 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 50487747 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 50487747 12169196
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 11) 1 32486508 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 10) 2 50487747 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 50487747 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 50487747 12169196
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 10) 1 33559759 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 9) 2 50487747 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 50487747 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 50487747 12169196
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 9) 1 33795695 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 8) 2 50487747 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 50487747 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 50487747 12169196
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 8) 1 34290072 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 7) 2 50487747 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 50487747 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 50487747 12169196
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 7) 1 34548825 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 6) 2 50487747 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 50487747 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 50487747 12169196
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 6) 1 36273326 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 5) 2 50487747 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 50487747 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 50487747 12169196
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 4) 3 62656943 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 62656943 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 62656943 0
    (by decide) (by decide) down5Chunk86 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 15) 2 51247182 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 15) 1 31715229 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 14) 2 51247182 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 51247182 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 51247182 11409761
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 14) 1 32014748 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 13) 2 51247182 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 51247182 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 51247182 11409761
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 13) 1 32506201 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 12) 2 51247182 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 51247182 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 51247182 11409761
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 12) 1 33051537 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 11) 2 51247182 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 51247182 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 51247182 11409761
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 11) 1 33245943 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 10) 2 51247182 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 51247182 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 51247182 11409761
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 10) 1 34319194 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 9) 2 51247182 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 51247182 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 51247182 11409761
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 9) 1 34555130 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 8) 2 51247182 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 51247182 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 51247182 11409761
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 8) 1 35049507 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 7) 2 51247182 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 51247182 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 51247182 11409761
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 7) 1 35308260 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 6) 2 51247182 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 51247182 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 51247182 11409761
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 6) 1 37032761 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 5) 2 51247182 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 51247182 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 51247182 11409761
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 5) 1 39077986 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 4) 2 51247182 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 51247182 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 51247182 11409761
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 3) 3 62656943 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 62656943 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 62656943 0
    (by decide) (by decide) down5Chunk108 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 15) 2 51642268 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 15) 1 32110315 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 14) 2 51642268 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 51642268 11014675
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 14) 1 32409834 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 13) 2 51642268 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 51642268 11014675
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 13) 1 32901287 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 12) 2 51642268 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 51642268 11014675
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 12) 1 33446623 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 11) 2 51642268 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 51642268 11014675
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 11) 1 33641029 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 10) 2 51642268 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 51642268 11014675
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 10) 1 34714280 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 9) 2 51642268 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 51642268 11014675
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 9) 1 34950216 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 8) 2 51642268 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 51642268 11014675
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 8) 1 35444593 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 7) 2 51642268 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 51642268 11014675
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 7) 1 35703346 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 6) 2 51642268 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 51642268 11014675
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 6) 1 37427847 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 5) 2 51642268 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 51642268 11014675
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 5) 1 39473072 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 4) 2 51642268 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 51642268 11014675
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 4) 1 40232507 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 3) 2 51642268 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 51642268 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 51642268 11014675
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 2) 3 62656943 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 3 62656943 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 3 62656943 0
    (by decide) (by decide) down5Chunk132 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 15) 2 52464089 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 15) 1 32932136 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 14) 2 52464089 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 52464089 10192854
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 14) 1 33231655 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 13) 2 52464089 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 52464089 10192854
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 13) 1 33723108 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 12) 2 52464089 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 52464089 10192854
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 12) 1 34268444 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 11) 2 52464089 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 52464089 10192854
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 11) 1 34462850 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 10) 2 52464089 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 52464089 10192854
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 10) 1 35536101 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 9) 2 52464089 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 52464089 10192854
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 9) 1 35772037 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 8) 2 52464089 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 52464089 10192854
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 8) 1 36266414 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 7) 2 52464089 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 52464089 10192854
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 7) 1 36525167 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 6) 2 52464089 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 52464089 10192854
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 6) 1 38249668 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 5) 2 52464089 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 52464089 10192854
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 5) 1 40294893 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 4) 2 52464089 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 52464089 10192854
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 4) 1 41054328 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 3) 2 52464089 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 52464089 10192854
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 3) 1 41449414 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 2) 2 52464089 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 52464089 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 52464089 10192854
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 1) 3 62656943 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 3 62656943 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 3 62656943 0
    (by decide) (by decide) down5Chunk158 down5Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 15) 2 53778727 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 15) 1 34246774 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 14) 2 53778727 8878216 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 53778727 8878216
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 14) 1 34546293 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 13) 2 53778727 8878216 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 53778727 8878216
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 13) 1 35037746 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 12) 2 53778727 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 53778727 8878216
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 12) 1 35583082 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 11) 2 53778727 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 53778727 8878216
    (by decide) (by decide) down5Chunk193 down5Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 11) 1 35777488 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 10) 2 53778727 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 53778727 8878216
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 10) 1 36850739 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 9) 2 53778727 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 53778727 8878216
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 9) 1 37086675 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 8) 2 53778727 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 53778727 8878216
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 8) 1 37581052 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 7) 2 53778727 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 53778727 8878216
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 7) 1 37839805 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 6) 2 53778727 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 53778727 8878216
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 6) 1 39564306 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 5) 2 53778727 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 53778727 8878216
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 5) 1 41609531 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 4) 2 53778727 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 53778727 8878216
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 4) 1 42368966 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 3) 2 53778727 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 53778727 8878216
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 3) 1 42764052 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 2) 2 53778727 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 53778727 8878216
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 2) 1 43585873 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 1) 2 53778727 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 53778727 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 53778727 8878216
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 62656943 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 3 62656943 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 3 62656943 0
    (by decide) (by decide) down5Chunk186 down5Chunk215

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 251775168 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 251775168 95246315 3 5 30085745 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := SparseExchangePoints.answer
