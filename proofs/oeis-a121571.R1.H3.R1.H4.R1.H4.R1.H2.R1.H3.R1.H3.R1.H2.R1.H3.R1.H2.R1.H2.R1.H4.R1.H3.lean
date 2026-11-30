import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 247478876+82268805 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 32683988 then (if q < 25389809 then (if q < 21904194 then (if q < 20477668 then (if q < 19953686 then (if q < 19646548 then (if q < 19286050 then (if q < 19145416 then (if q < 19117189 then (if q < 19086379 then (q == 19072850) else (q == 19086379)) else (if q < 19132585 then (q == 19117189) else (q == 19132585))) else (if q < 19254850 then (if q < 19206151 then (q == 19145416) else (q == 19206151)) else (if q < 19283264 then (q == 19254850) else (if q < 19285660 then (q == 19283264) else (q == 19285660))))) else (if q < 19537846 then (if q < 19379646 then (if q < 19337505 then (q == 19286050) else (q == 19337505)) else (if q < 19437888 then (q == 19379646) else (q == 19437888))) else (if q < 19564092 then (if q < 19548117 then (q == 19537846) else (q == 19548117)) else (if q < 19565966 then (q == 19564092) else (if q < 19591353 then (q == 19565966) else (q == 19591353)))))) else (if q < 19800221 then (if q < 19678090 then (if q < 19649489 then (if q < 19647280 then (q == 19646548) else (q == 19647280)) else (if q < 19666920 then (q == 19649489) else (q == 19666920))) else (if q < 19758923 then (if q < 19755982 then (q == 19678090) else (q == 19755982)) else (if q < 19786792 then (q == 19758923) else (if q < 19789733 then (q == 19786792) else (q == 19789733))))) else (if q < 19820385 then (if q < 19820288 then (if q < 19802831 then (q == 19800221) else (q == 19802831)) else (if q < 19820333 then (q == 19820288) else (q == 19820333))) else (if q < 19892951 then (if q < 19880120 then (q == 19820385) else (q == 19880120)) else (if q < 19929722 then (q == 19892951) else (if q < 19940547 then (q == 19929722) else (q == 19940547))))))) else (if q < 20230763 then (if q < 20052190 then (if q < 20002385 then (if q < 19960532 then (if q < 19956296 then (q == 19953686) else (q == 19956296)) else (if q < 20000061 then (q == 19960532) else (q == 20000061))) else (if q < 20033195 then (if q < 20020718 then (q == 20002385) else (q == 20020718)) else (if q < 20033585 then (q == 20033195) else (if q < 20049249 then (q == 20033585) else (q == 20049249))))) else (if q < 20130152 then (if q < 20085040 then (if q < 20056375 then (q == 20052190) else (q == 20056375)) else (if q < 20128139 then (q == 20085040) else (q == 20128139))) else (if q < 20153526 then (if q < 20139898 then (q == 20130152) else (q == 20139898)) else (if q < 20160962 then (q == 20153526) else (if q < 20222989 then (q == 20160962) else (q == 20222989)))))) else (if q < 20410600 then (if q < 20295652 then (if q < 20280142 then (if q < 20249332 then (q == 20230763) else (q == 20249332)) else (if q < 20285381 then (q == 20280142) else (q == 20285381))) else (if q < 20324203 then (if q < 20315649 then (q == 20295652) else (q == 20315649)) else (if q < 20328480 then (q == 20324203) else (if q < 20394815 then (q == 20328480) else (q == 20394815))))) else (if q < 20432905 then (if q < 20424862 then (if q < 20423419 then (q == 20410600) else (q == 20423419)) else (if q < 20425625 then (q == 20424862) else (q == 20425625))) else (if q < 20448688 then (if q < 20437914 then (q == 20432905) else (q == 20437914)) else (if q < 20468724 then (q == 20448688) else (if q < 20469114 then (q == 20468724) else (q == 20469114)))))))) else (if q < 21170954 then (if q < 20768253 then (if q < 20658936 then (if q < 20550234 then (if q < 20542599 then (if q < 20534296 then (q == 20477668) else (q == 20534296)) else (if q < 20549723 then (q == 20542599) else (q == 20549723))) else (if q < 20567823 then (if q < 20565106 then (q == 20550234) else (q == 20565106)) else (if q < 20567868 then (q == 20567823) else (if q < 20586370 then (q == 20567868) else (q == 20586370))))) else (if q < 20688082 then (if q < 20677257 then (if q < 20659668 then (q == 20658936) else (q == 20659668)) else (if q < 20686449 then (q == 20677257) else (q == 20686449))) else (if q < 20703188 then (if q < 20690478 then (q == 20688082) else (q == 20690478)) else (if q < 20708067 then (q == 20703188) else (if q < 20731181 then (q == 20708067) else (q == 20731181)))))) else (if q < 20970524 then (if q < 20877687 then (if q < 20799180 then (if q < 20768370 then (q == 20768253) else (q == 20768370)) else (if q < 20827563 then (q == 20799180) else (q == 20827563))) else (if q < 20908497 then (if q < 20901009 then (q == 20877687) else (q == 20901009)) else (if q < 20942690 then (q == 20908497) else (if q < 20952935 then (q == 20942690) else (q == 20952935))))) else (if q < 21071738 then (if q < 21003194 then (if q < 20978298 then (q == 20970524) else (q == 20978298)) else (if q < 21061637 then (q == 21003194) else (q == 21061637))) else (if q < 21112407 then (if q < 21099576 then (q == 21071738) else (q == 21099576)) else (if q < 21114837 then (q == 21112407) else (if q < 21156659 then (q == 21114837) else (q == 21156659))))))) else (if q < 21450302 then (if q < 21317370 then (if q < 21248138 then (if q < 21225203 then (if q < 21221841 then (q == 21170954) else (q == 21221841)) else (if q < 21242537 then (q == 21225203) else (q == 21242537))) else (if q < 21253041 then (if q < 21252651 then (q == 21248138) else (q == 21252651)) else (if q < 21268302 then (q == 21253041) else (if q < 21297769 then (q == 21268302) else (q == 21297769))))) else (if q < 21396002 then (if q < 21340868 then (if q < 21328037 then (q == 21317370) else (q == 21328037)) else (if q < 21353120 then (q == 21340868) else (q == 21353120))) else (if q < 21404879 then (if q < 21401603 then (q == 21396002) else (q == 21401603)) else (if q < 21407203 then (q == 21404879) else (if q < 21438013 then (q == 21407203) else (q == 21438013)))))) else (if q < 21700470 then (if q < 21532957 then (if q < 21481502 then (if q < 21481112 then (q == 21450302) else (q == 21481112)) else (if q < 21515108 then (q == 21481502) else (q == 21515108))) else (if q < 21571045 then (if q < 21558344 then (q == 21532957) else (q == 21558344)) else (if q < 21647901 then (q == 21571045) else (if q < 21690225 then (q == 21647901) else (q == 21690225))))) else (if q < 21847111 then (if q < 21743569 then (if q < 21733298 then (q == 21700470) else (q == 21733298)) else (if q < 21750729 then (q == 21743569) else (if q < 21842732 then (q == 21750729) else (q == 21842732)))) else (if q < 21873542 then (if q < 21859942 then (q == 21847111) else (q == 21859942)) else (if q < 21896605 then (q == 21873542) else (if q < 21904142 then (q == 21896605) else (q == 21904142))))))))) else (if q < 23573865 then (if q < 22770258 then (if q < 22426215 then (if q < 22169047 then (if q < 22015582 then (if q < 22000186 then (if q < 21969376 then (q == 21904194) else (q == 21969376)) else (if q < 22000576 then (q == 22000186) else (q == 22000576))) else (if q < 22023366 then (if q < 22015785 then (q == 22015582) else (q == 22015785)) else (if q < 22100655 then (q == 22023366) else (if q < 22135999 then (q == 22100655) else (q == 22135999))))) else (if q < 22325604 then (if q < 22223707 then (if q < 22216170 then (q == 22169047) else (q == 22216170)) else (if q < 22262643 then (q == 22223707) else (q == 22262643))) else (if q < 22356414 then (if q < 22333141 then (q == 22325604) else (q == 22333141)) else (if q < 22363951 then (q == 22356414) else (if q < 22408012 then (q == 22363951) else (q == 22408012)))))) else (if q < 22644140 then (if q < 22519655 then (if q < 22516714 then (if q < 22439727 then (q == 22426215) else (q == 22439727)) else (if q < 22517225 then (q == 22516714) else (q == 22517225))) else (if q < 22618871 then (if q < 22561477 then (q == 22519655) else (q == 22561477)) else (if q < 22626408 then (q == 22618871) else (if q < 22626659 then (q == 22626408) else (q == 22626659))))) else (if q < 22670179 then (if q < 22657469 then (if q < 22651677 then (q == 22644140) else (q == 22651677)) else (if q < 22660289 then (q == 22657469) else (q == 22660289))) else (if q < 22690454 then (if q < 22673120 then (q == 22670179) else (q == 22673120)) else (if q < 22745686 then (q == 22690454) else (if q < 22763117 then (q == 22745686) else (q == 22763117))))))) else (if q < 23236095 then (if q < 23018962 then (if q < 22890884 then (if q < 22855120 then (if q < 22843919 then (q == 22770258) else (q == 22843919)) else (if q < 22885930 then (q == 22855120) else (q == 22885930))) else (if q < 22916582 then (if q < 22916530 then (q == 22890884) else (q == 22916530)) else (if q < 22919926 then (q == 22916582) else (if q < 23010064 then (q == 22919926) else (q == 23010064))))) else (if q < 23138142 then (if q < 23044349 then (if q < 23026499 then (q == 23018962) else (q == 23026499)) else (if q < 23113760 then (q == 23044349) else (q == 23113760))) else (if q < 23155547 then (if q < 23148387 then (q == 23138142) else (q == 23148387)) else (if q < 23163529 then (q == 23155547) else (if q < 23198646 then (q == 23163529) else (q == 23198646)))))) else (if q < 23376339 then (if q < 23307859 then (if q < 23284361 then (if q < 23264760 then (q == 23236095) else (q == 23264760)) else (if q < 23295028 then (q == 23284361) else (q == 23295028))) else (if q < 23345529 then (if q < 23309012 then (q == 23307859) else (q == 23309012)) else (if q < 23352111 then (q == 23345529) else (if q < 23374194 then (q == 23352111) else (q == 23374194))))) else (if q < 23448103 then (if q < 23417293 then (if q < 23405004 then (q == 23376339) else (q == 23405004)) else (if q < 23420400 then (q == 23417293) else (if q < 23437989 then (q == 23420400) else (q == 23437989)))) else (if q < 23529102 then (if q < 23448493 then (q == 23448103) else (q == 23448493)) else (if q < 23546604 then (q == 23529102) else (if q < 23548572 then (q == 23546604) else (q == 23548572)))))))) else (if q < 24627280 then (if q < 24099594 then (if q < 23774034 then (if q < 23664065 then (if q < 23638419 then (if q < 23591454 then (q == 23573865) else (q == 23591454)) else (if q < 23638796 then (q == 23638419) else (q == 23638796))) else (if q < 23682567 then (if q < 23667461 then (q == 23664065) else (q == 23667461)) else (if q < 23710560 then (q == 23682567) else (if q < 23766497 then (q == 23710560) else (q == 23766497))))) else (if q < 23866169 then (if q < 23791884 then (if q < 23782646 then (q == 23774034) else (q == 23782646)) else (if q < 23861295 then (q == 23791884) else (q == 23861295))) else (if q < 23982573 then (if q < 23975603 then (q == 23866169) else (q == 23975603)) else (if q < 24006413 then (q == 23982573) else (if q < 24038887 then (q == 24006413) else (q == 24038887)))))) else (if q < 24294139 then (if q < 24211034 then (if q < 24136038 then (if q < 24122410 then (q == 24099594) else (q == 24122410)) else (if q < 24167935 then (q == 24136038) else (q == 24167935))) else (if q < 24236117 then (if q < 24231844 then (q == 24211034) else (q == 24231844)) else (if q < 24262654 then (q == 24236117) else (if q < 24268870 then (q == 24262654) else (q == 24268870))))) else (if q < 24406718 then (if q < 24321400 then (if q < 24296749 then (q == 24294139) else (q == 24296749)) else (if q < 24364499 then (q == 24321400) else (q == 24364499))) else (if q < 24525111 then (if q < 24518578 then (q == 24406718) else (q == 24518578)) else (if q < 24532840 then (q == 24525111) else (if q < 24603464 then (q == 24532840) else (q == 24603464))))))) else (if q < 24979379 then (if q < 24822111 then (if q < 24712677 then (if q < 24668961 then (if q < 24642274 then (q == 24627280) else (q == 24642274)) else (if q < 24673084 then (q == 24668961) else (q == 24673084))) else (if q < 24750765 then (if q < 24730108 then (q == 24712677) else (q == 24730108)) else (if q < 24756929 then (q == 24750765) else (if q < 24786422 then (q == 24756929) else (q == 24786422))))) else (if q < 24883521 then (if q < 24860199 then (if q < 24852921 then (q == 24822111) else (q == 24852921)) else (if q < 24869945 then (q == 24860199) else (q == 24869945))) else (if q < 24891009 then (if q < 24883573 then (q == 24883521) else (q == 24883573)) else (if q < 24935541 then (q == 24891009) else (if q < 24960810 then (q == 24935541) else (q == 24960810)))))) else (if q < 25221951 then (if q < 25093873 then (if q < 25010189 then (if q < 24983652 then (q == 24979379) else (q == 24983652)) else (if q < 25086336 then (q == 25010189) else (q == 25086336))) else (if q < 25115378 then (if q < 25111982 then (q == 25093873) else (q == 25111982)) else (if q < 25153466 then (q == 25115378) else (if q < 25203086 then (q == 25153466) else (q == 25203086))))) else (if q < 25280375 then (if q < 25247338 then (if q < 25239801 then (q == 25221951) else (q == 25239801)) else (if q < 25266113 then (q == 25247338) else (if q < 25272646 then (q == 25266113) else (q == 25272646)))) else (if q < 25312520 then (if q < 25309212 then (q == 25280375) else (q == 25309212)) else (if q < 25343330 then (q == 25312520) else (if q < 25387391 then (q == 25343330) else (q == 25387391)))))))))) else (if q < 29038791 then (if q < 27328041 then (if q < 26346463 then (if q < 26005878 then (if q < 25631056 then (if q < 25540856 then (if q < 25419106 then (if q < 25416496 then (q == 25389809) else (q == 25416496)) else (if q < 25420619 then (q == 25419106) else (q == 25420619))) else (if q < 25615852 then (if q < 25605787 then (q == 25540856) else (q == 25605787)) else (if q < 25619447 then (q == 25615852) else (if q < 25630413 then (q == 25619447) else (q == 25630413))))) else (if q < 25742056 then (if q < 25683076 then (if q < 25640935 then (q == 25631056) else (q == 25640935)) else (if q < 25728881 then (q == 25683076) else (q == 25728881))) else (if q < 25759691 then (if q < 25749637 then (q == 25742056) else (q == 25749637)) else (if q < 25769317 then (q == 25759691) else (if q < 25949978 then (q == 25769317) else (q == 25949978)))))) else (if q < 26206219 then (if q < 26090222 then (if q < 26059412 then (if q < 26022148 then (q == 26005878) else (q == 26022148)) else (if q < 26083167 then (q == 26059412) else (q == 26083167))) else (if q < 26134926 then (if q < 26106261 then (q == 26090222) else (q == 26106261)) else (if q < 26178025 then (q == 26134926) else (if q < 26198682 then (q == 26178025) else (q == 26198682))))) else (if q < 26308116 then (if q < 26259726 then (if q < 26234339 then (q == 26206219) else (q == 26234339)) else (if q < 26288391 then (q == 26259726) else (q == 26288391))) else (if q < 26317862 then (if q < 26315653 then (q == 26308116) else (q == 26315653)) else (if q < 26331490 then (q == 26317862) else (if q < 26338926 then (q == 26331490) else (q == 26338926))))))) else (if q < 26837726 then (if q < 26601383 then (if q < 26388470 then (if q < 26377948 then (if q < 26352679 then (q == 26346463) else (q == 26352679)) else (if q < 26380558 then (q == 26377948) else (q == 26380558))) else (if q < 26427296 then (if q < 26408727 then (q == 26388470) else (q == 26408727)) else (if q < 26431569 then (q == 26427296) else (if q < 26458106 then (q == 26431569) else (q == 26458106))))) else (if q < 26720563 then (if q < 26642801 then (if q < 26608920 then (q == 26601383) else (q == 26608920)) else (if q < 26714030 then (q == 26642801) else (q == 26714030))) else (if q < 26736335 then (if q < 26728292 then (q == 26720563) else (q == 26728292)) else (if q < 26752770 then (q == 26736335) else (if q < 26753413 then (q == 26752770) else (q == 26753413)))))) else (if q < 27063188 then (if q < 26946217 then (if q < 26868536 then (if q < 26864413 then (q == 26837726) else (q == 26864413)) else (if q < 26889800 then (q == 26868536) else (q == 26889800))) else (if q < 26962366 then (if q < 26953754 then (q == 26946217) else (q == 26953754)) else (if q < 26992576 then (q == 26962366) else (if q < 27055651 then (q == 26992576) else (q == 27055651))))) else (if q < 27102610 then (if q < 27078973 then (if q < 27071800 then (q == 27063188) else (q == 27071800)) else (if q < 27086461 then (q == 27078973) else (if q < 27093998 then (q == 27086461) else (q == 27093998)))) else (if q < 27146041 then (if q < 27130993 then (q == 27102610) else (q == 27130993)) else (if q < 27156262 then (q == 27146041) else (if q < 27218607 then (q == 27156262) else (q == 27218607)))))))) else (if q < 28106386 then (if q < 27695872 then (if q < 27502915 then (if q < 27365067 then (if q < 27356455 then (if q < 27348918 then (q == 27328041) else (q == 27348918)) else (if q < 27358851 then (q == 27356455) else (q == 27358851))) else (if q < 27403006 then (if q < 27390336 then (q == 27365067) else (q == 27390336)) else (if q < 27415837 then (q == 27403006) else (if q < 27500305 then (q == 27415837) else (q == 27500305))))) else (if q < 27556471 then (if q < 27531084 then (if q < 27525271 then (q == 27502915) else (q == 27525271)) else (if q < 27556081 then (q == 27531084) else (q == 27556081))) else (if q < 27586438 then (if q < 27582843 then (q == 27556471) else (q == 27582843)) else (if q < 27620931 then (q == 27586438) else (if q < 27621308 then (q == 27620931) else (q == 27621308)))))) else (if q < 27843807 then (if q < 27765158 then (if q < 27736308 then (if q < 27726682 then (q == 27695872) else (q == 27726682)) else (if q < 27740111 then (q == 27736308) else (q == 27740111))) else (if q < 27818538 then (if q < 27774396 then (q == 27765158) else (q == 27774396)) else (if q < 27825865 then (q == 27818538) else (if q < 27836387 then (q == 27825865) else (q == 27836387))))) else (if q < 27966142 then (if q < 27893576 then (if q < 27848681 then (q == 27843807) else (q == 27848681)) else (if q < 27958115 then (q == 27893576) else (q == 27958115))) else (if q < 27989139 then (if q < 27988925 then (q == 27966142) else (q == 27988925)) else (if q < 28073252 then (q == 27989139) else (if q < 28075576 then (q == 28073252) else (q == 28075576))))))) else (if q < 28598826 then (if q < 28304006 then (if q < 28226717 then (if q < 28163372 then (if q < 28150541 then (q == 28106386) else (q == 28150541)) else (if q < 28201330 then (q == 28163372) else (q == 28201330))) else (if q < 28272806 then (if q < 28251382 then (q == 28226717) else (q == 28251382)) else (if q < 28278619 then (q == 28272806) else (if q < 28303616 then (q == 28278619) else (q == 28303616))))) else (if q < 28511105 then (if q < 28401671 then (if q < 28368843 then (q == 28304006) else (q == 28368843)) else (if q < 28489613 then (q == 28401671) else (q == 28489613))) else (if q < 28541915 then (if q < 28512693 then (q == 28511105) else (q == 28512693)) else (if q < 28566073 then (q == 28541915) else (if q < 28596216 then (q == 28566073) else (q == 28596216)))))) else (if q < 28820655 then (if q < 28708260 then (if q < 28643078 then (if q < 28609792 then (q == 28598826) else (q == 28609792)) else (if q < 28705650 then (q == 28643078) else (q == 28705650))) else (if q < 28739070 then (if q < 28736460 then (q == 28708260) else (q == 28736460)) else (if q < 28804372 then (q == 28739070) else (if q < 28820144 then (q == 28804372) else (q == 28820144))))) else (if q < 28960899 then (if q < 28929357 then (if q < 28838253 then (q == 28820655) else (q == 28838253)) else (if q < 28930089 then (q == 28929357) else (if q < 28948222 then (q == 28930089) else (q == 28948222)))) else (if q < 28973609 then (if q < 28966164 then (q == 28960899) else (q == 28966164)) else (if q < 28998917 then (q == 28973609) else (if q < 29001527 then (q == 28998917) else (q == 29001527))))))))) else (if q < 30789459 then (if q < 29823920 then (if q < 29403131 then (if q < 29248625 then (if q < 29185598 then (if q < 29069601 then (if q < 29068848 then (q == 29038791) else (q == 29068848)) else (if q < 29076385 then (q == 29069601) else (q == 29076385))) else (if q < 29222313 then (if q < 29188028 then (q == 29185598) else (q == 29188028)) else (if q < 29223356 then (q == 29222313) else (if q < 29229850 then (q == 29223356) else (q == 29229850))))) else (if q < 29325842 then (if q < 29291724 then (if q < 29262887 then (q == 29248625) else (q == 29262887)) else (if q < 29295032 then (q == 29291724) else (q == 29295032))) else (if q < 29341493 then (if q < 29332058 then (q == 29325842) else (q == 29332058)) else (if q < 29357327 then (q == 29341493) else (if q < 29372321 then (q == 29357327) else (q == 29372321)))))) else (if q < 29665588 then (if q < 29568190 then (if q < 29523493 then (if q < 29414059 then (q == 29403131) else (q == 29414059)) else (if q < 29554303 then (q == 29523493) else (q == 29554303))) else (if q < 29588299 then (if q < 29587791 then (q == 29568190) else (q == 29587791)) else (if q < 29598458 then (q == 29588299) else (if q < 29611289 then (q == 29598458) else (q == 29611289))))) else (if q < 29732149 then (if q < 29708434 then (if q < 29677624 then (q == 29665588) else (q == 29677624)) else (if q < 29720723 then (q == 29708434) else (q == 29720723))) else (if q < 29751923 then (if q < 29751533 then (q == 29732149) else (q == 29751533)) else (if q < 29816383 then (q == 29751923) else (if q < 29816760 then (q == 29816383) else (q == 29816760))))))) else (if q < 30184377 then (if q < 30013990 then (if q < 29960610 then (if q < 29932490 then (if q < 29832532 then (q == 29823920) else (q == 29832532)) else (if q < 29933133 then (q == 29932490) else (q == 29933133))) else (if q < 29970891 then (if q < 29969848 then (q == 29960610) else (q == 29969848)) else (if q < 29977385 then (q == 29970891) else (if q < 29985997 then (q == 29977385) else (q == 29985997))))) else (if q < 30044133 then (if q < 30041924 then (if q < 30039259 then (q == 30013990) else (q == 30039259)) else (if q < 30042567 then (q == 30041924) else (q == 30042567))) else (if q < 30073377 then (if q < 30072734 then (q == 30044133) else (q == 30072734)) else (if q < 30088773 then (q == 30073377) else (if q < 30153567 then (q == 30088773) else (q == 30153567)))))) else (if q < 30456604 then (if q < 30335834 then (if q < 30286003 then (if q < 30242238 then (q == 30184377) else (q == 30242238)) else (if q < 30335191 then (q == 30286003) else (q == 30335191))) else (if q < 30414081 then (if q < 30370982 then (q == 30335834) else (q == 30370982)) else (if q < 30439468 then (q == 30414081) else (if q < 30446834 then (q == 30439468) else (q == 30446834))))) else (if q < 30682635 then (if q < 30600179 then (if q < 30479684 then (q == 30456604) else (q == 30479684)) else (if q < 30610069 then (q == 30600179) else (if q < 30680025 then (q == 30610069) else (q == 30680025)))) else (if q < 30710148 then (if q < 30696542 then (q == 30682635) else (q == 30696542)) else (if q < 30710804 then (q == 30710148) else (if q < 30718847 then (q == 30710804) else (q == 30718847)))))))) else (if q < 31619847 then (if q < 31125541 then (if q < 30944878 then (if q < 30820269 then (if q < 30805244 then (if q < 30792069 then (q == 30789459) else (q == 30792069)) else (if q < 30820238 then (q == 30805244) else (q == 30820238))) else (if q < 30836308 then (if q < 30822879 then (q == 30820269) else (q == 30822879)) else (if q < 30851048 then (q == 30836308) else (if q < 30872312 then (q == 30851048) else (q == 30872312))))) else (if q < 31054312 then (if q < 31016107 then (if q < 30989773 then (q == 30944878) else (q == 30989773)) else (if q < 31033538 then (q == 31016107) else (q == 31033538))) else (if q < 31085122 then (if q < 31082726 then (q == 31054312) else (q == 31082726)) else (if q < 31085336 then (q == 31085122) else (if q < 31113505 then (q == 31085336) else (q == 31113505)))))) else (if q < 31425302 then (if q < 31187003 then (if q < 31161616 then (if q < 31156351 then (q == 31125541) else (q == 31156351)) else (if q < 31186951 then (q == 31161616) else (q == 31186951))) else (if q < 31347579 then (if q < 31271837 then (q == 31187003) else (q == 31271837)) else (if q < 31381050 then (q == 31347579) else (if q < 31418808 then (q == 31381050) else (q == 31418808))))) else (if q < 31468992 then (if q < 31458339 then (if q < 31444077 then (q == 31425302) else (q == 31444077)) else (if q < 31466382 then (q == 31458339) else (q == 31466382))) else (if q < 31521294 then (if q < 31490484 then (q == 31468992) else (q == 31490484)) else (if q < 31567773 then (q == 31521294) else (if q < 31598583 then (q == 31567773) else (q == 31598583))))))) else (if q < 32133053 then (if q < 31832657 then (if q < 31722536 then (if q < 31690821 then (if q < 31622457 then (q == 31619847) else (q == 31622457)) else (if q < 31692413 then (q == 31690821) else (q == 31692413))) else (if q < 31799523 then (if q < 31783751 then (q == 31722536) else (q == 31783751)) else (if q < 31801847 then (q == 31799523) else (if q < 31818899 then (q == 31801847) else (q == 31818899))))) else (if q < 31934486 then (if q < 31861040 then (if q < 31844286 then (q == 31832657) else (q == 31844286)) else (if q < 31927601 then (q == 31861040) else (q == 31927601))) else (if q < 32055764 then (if q < 31952988 then (q == 31934486) else (q == 31952988)) else (if q < 32095114 then (q == 32055764) else (if q < 32127942 then (q == 32095114) else (q == 32127942)))))) else (if q < 32309308 then (if q < 32255318 then (if q < 32209229 then (if q < 32145884 then (q == 32133053) else (q == 32145884)) else (if q < 32237376 then (q == 32209229) else (q == 32237376))) else (if q < 32284225 then (if q < 32268186 then (q == 32255318) else (q == 32268186)) else (if q < 32286128 then (q == 32284225) else (if q < 32286518 then (q == 32286128) else (q == 32286518))))) else (if q < 32548585 then (if q < 32438356 then (if q < 32437690 then (q == 32309308) else (q == 32437690)) else (if q < 32481455 then (q == 32438356) else (if q < 32530643 then (q == 32481455) else (q == 32530643)))) else (if q < 32567170 then (if q < 32566434 then (q == 32548585) else (q == 32566434)) else (if q < 32591821 then (q == 32567170) else (if q < 32634920 then (q == 32591821) else (q == 32634920))))))))))) else (if q < 43683103 then (if q < 38022250 then (if q < 35216755 then (if q < 33886273 then (if q < 33550702 then (if q < 33056843 then (if q < 32914299 then (if q < 32803299 then (if q < 32802656 then (q == 32683988) else (q == 32802656)) else (if q < 32911869 then (q == 32803299) else (q == 32911869))) else (if q < 32956764 then (if q < 32956121 then (q == 32914299) else (q == 32956121)) else (if q < 33021303 then (q == 32956764) else (if q < 33052113 then (q == 33021303) else (q == 33052113))))) else (if q < 33280574 then (if q < 33140330 then (if q < 33067764 then (q == 33056843) else (q == 33067764)) else (if q < 33249764 then (q == 33140330) else (q == 33249764))) else (if q < 33382403 then (if q < 33314570 then (q == 33280574) else (q == 33314570)) else (if q < 33543031 then (q == 33382403) else (if q < 33550191 then (q == 33543031) else (q == 33550191)))))) else (if q < 33703235 then (if q < 33593801 then (if q < 33570303 then (if q < 33552801 then (q == 33550702) else (q == 33552801)) else (if q < 33580970 then (q == 33570303) else (q == 33580970))) else (if q < 33660136 then (if q < 33659404 then (q == 33593801) else (q == 33659404)) else (if q < 33689527 then (q == 33660136) else (if q < 33690946 then (q == 33689527) else (q == 33690946))))) else (if q < 33734435 then (if q < 33706266 then (if q < 33703656 then (q == 33703235) else (q == 33703656)) else (if q < 33734045 then (q == 33706266) else (q == 33734045))) else (if q < 33799648 then (if q < 33768838 then (q == 33734435) else (q == 33768838)) else (if q < 33806345 then (q == 33799648) else (if q < 33815044 then (q == 33806345) else (q == 33815044))))))) else (if q < 34504760 then (if q < 34251216 then (if q < 33996502 then (if q < 33953403 then (if q < 33889868 then (q == 33886273) else (q == 33889868)) else (if q < 33968509 then (q == 33953403) else (q == 33968509))) else (if q < 34030112 then (if q < 33999302 then (q == 33996502) else (q == 33999302)) else (if q < 34039738 then (q == 34030112) else (if q < 34062105 then (q == 34039738) else (q == 34062105))))) else (if q < 34341336 then (if q < 34317838 then (if q < 34292569 then (q == 34251216) else (q == 34292569)) else (if q < 34328505 then (q == 34317838) else (q == 34328505))) else (if q < 34450770 then (if q < 34404681 then (q == 34341336) else (q == 34404681)) else (if q < 34481580 then (q == 34450770) else (if q < 34481970 then (q == 34481580) else (q == 34481970)))))) else (if q < 34998108 then (if q < 34692660 then (if q < 34582691 then (if q < 34562579 then (q == 34504760) else (q == 34562579)) else (if q < 34650979 then (q == 34582691) else (q == 34650979))) else (if q < 34744037 then (if q < 34716044 then (q == 34692660) else (q == 34716044)) else (if q < 34902256 then (q == 34744037) else (if q < 34913222 then (q == 34902256) else (q == 34913222))))) else (if q < 35107321 then (if q < 35011690 then (if q < 34998619 then (q == 34998108) else (q == 34998619)) else (if q < 35016050 then (q == 35011690) else (if q < 35042500 then (q == 35016050) else (q == 35042500)))) else (if q < 35138863 then (if q < 35108053 then (q == 35107321) else (q == 35108053)) else (if q < 35151573 then (q == 35138863) else (if q < 35169515 then (q == 35151573) else (q == 35169515)))))))) else (if q < 36639264 then (if q < 35886398 then (if q < 35629272 then (if q < 35401320 then (if q < 35304957 then (if q < 35247565 then (q == 35216755) else (q == 35247565)) else (if q < 35330226 then (q == 35304957) else (q == 35330226))) else (if q < 35489028 then (if q < 35440195 then (q == 35401320) else (q == 35440195)) else (if q < 35510022 then (q == 35489028) else (if q < 35598462 then (q == 35510022) else (q == 35598462))))) else (if q < 35746154 then (if q < 35663367 then (if q < 35660757 then (q == 35629272) else (q == 35660757)) else (if q < 35705048 then (q == 35663367) else (q == 35705048))) else (if q < 35773336 then (if q < 35765755 then (q == 35746154) else (q == 35765755)) else (if q < 35782035 then (q == 35773336) else (if q < 35855588 then (q == 35782035) else (q == 35855588)))))) else (if q < 36345997 then (if q < 36010496 then (if q < 35916998 then (if q < 35891729 then (q == 35886398) else (q == 35891729)) else (if q < 35935500 then (q == 35916998) else (q == 35935500))) else (if q < 36148855 then (if q < 36035579 then (q == 36010496) else (q == 36035579)) else (if q < 36163961 then (q == 36148855) else (if q < 36236563 then (q == 36163961) else (q == 36236563))))) else (if q < 36463967 then (if q < 36420868 then (if q < 36376807 then (q == 36345997) else (q == 36376807)) else (if q < 36452583 then (q == 36420868) else (q == 36452583))) else (if q < 36549682 then (if q < 36529570 then (q == 36463967) else (q == 36529570)) else (if q < 36574333 then (q == 36549682) else (if q < 36617432 then (q == 36574333) else (q == 36617432))))))) else (if q < 37271948 then (if q < 36913499 then (if q < 36778143 then (if q < 36683035 then (if q < 36666500 then (q == 36639264) else (q == 36666500)) else (if q < 36760034 then (q == 36683035) else (q == 36760034))) else (if q < 36785724 then (if q < 36783114 then (q == 36778143) else (q == 36783114)) else (if q < 36869247 then (q == 36785724) else (if q < 36888112 then (q == 36869247) else (q == 36888112))))) else (if q < 37039355 then (if q < 36986065 then (if q < 36978681 then (q == 36913499) else (q == 36978681)) else (if q < 37009491 then (q == 36986065) else (q == 37009491))) else (if q < 37108674 then (if q < 37095499 then (q == 37039355) else (q == 37095499)) else (if q < 37126309 then (q == 37108674) else (if q < 37211502 then (q == 37126309) else (q == 37211502)))))) else (if q < 37788857 then (if q < 37388766 then (if q < 37364915 then (if q < 37297217 then (q == 37271948) else (q == 37297217)) else (if q < 37364967 then (q == 37364915) else (q == 37364967))) else (if q < 37672039 then (if q < 37414035 then (q == 37388766) else (q == 37414035)) else (if q < 37684480 then (q == 37672039) else (if q < 37772422 then (q == 37684480) else (q == 37772422))))) else (if q < 37900500 then (if q < 37824724 then (if q < 37793914 then (q == 37788857) else (q == 37793914)) else (if q < 37868785 then (q == 37824724) else (if q < 37872380 then (q == 37868785) else (q == 37872380)))) else (if q < 37977487 then (if q < 37925887 then (q == 37900500) else (q == 37925887)) else (if q < 37981814 then (q == 37977487) else (if q < 38012624 then (q == 37981814) else (q == 38012624))))))))) else (if q < 40851759 then (if q < 39632303 then (if q < 38861952 then (if q < 38512659 then (if q < 38231031 then (if q < 38112450 then (if q < 38087181 then (q == 38022250) else (q == 38087181)) else (if q < 38130952 then (q == 38112450) else (q == 38130952))) else (if q < 38359194 then (if q < 38275081 then (q == 38231031) else (q == 38275081)) else (if q < 38419574 then (q == 38359194) else (if q < 38487272 then (q == 38419574) else (q == 38487272))))) else (if q < 38633491 then (if q < 38616320 then (if q < 38536392 then (q == 38512659) else (q == 38536392)) else (if q < 38619915 then (q == 38616320) else (q == 38619915))) else (if q < 38745134 then (if q < 38729349 then (q == 38633491) else (q == 38729349)) else (if q < 38760159 then (q == 38745134) else (if q < 38769785 then (q == 38760159) else (q == 38769785)))))) else (if q < 39215299 then (if q < 39022616 then (if q < 38953056 then (if q < 38884768 then (q == 38861952) else (q == 38884768)) else (if q < 38994202 then (q == 38953056) else (q == 38994202))) else (if q < 39062490 then (if q < 39025012 then (q == 39022616) else (q == 39025012)) else (if q < 39093300 then (q == 39062490) else (if q < 39106729 then (q == 39093300) else (q == 39106729))))) else (if q < 39324733 then (if q < 39260194 then (if q < 39234807 then (q == 39215299) else (q == 39234807)) else (if q < 39287469 then (q == 39260194) else (q == 39287469))) else (if q < 39355757 then (if q < 39355543 then (q == 39324733) else (q == 39355543)) else (if q < 39381026 then (q == 39355757) else (if q < 39618000 then (q == 39381026) else (q == 39618000))))))) else (if q < 40103078 then (if q < 39892878 then (if q < 39741737 then (if q < 39645879 then (if q < 39643269 then (q == 39632303) else (q == 39643269)) else (if q < 39739413 then (q == 39645879) else (q == 39739413))) else (if q < 39772547 then (if q < 39755848 then (q == 39741737) else (q == 39755848)) else (if q < 39856231 then (q == 39772547) else (if q < 39867491 then (q == 39856231) else (q == 39867491))))) else (if q < 40009696 then (if q < 39965444 then (if q < 39962834 then (q == 39892878) else (q == 39962834)) else (if q < 39984309 then (q == 39965444) else (q == 39984309))) else (if q < 40067832 then (if q < 40035004 then (q == 40009696) else (q == 40035004)) else (if q < 40072268 then (q == 40067832) else (if q < 40074878 then (q == 40072268) else (q == 40074878)))))) else (if q < 40393414 then (if q < 40219075 then (if q < 40177266 then (if q < 40105688 then (q == 40103078) else (q == 40105688)) else (if q < 40208076 then (q == 40177266) else (q == 40208076))) else (if q < 40359319 then (if q < 40328509 then (q == 40219075) else (q == 40328509)) else (if q < 40365535 then (q == 40359319) else (if q < 40368145 then (q == 40365535) else (q == 40368145))))) else (if q < 40708111 then (if q < 40503383 then (if q < 40470533 then (q == 40393414) else (q == 40470533)) else (if q < 40554646 then (q == 40503383) else (if q < 40621776 then (q == 40554646) else (q == 40621776)))) else (if q < 40765626 then (if q < 40742546 then (q == 40708111) else (q == 40742546)) else (if q < 40768236 then (q == 40765626) else (if q < 40828943 then (q == 40768236) else (q == 40828943)))))))) else (if q < 41976687 then (if q < 41550995 then (if q < 41189654 then (if q < 40992003 then (if q < 40961193 then (if q < 40896011 then (q == 40851759) else (q == 40896011)) else (if q < 40968577 then (q == 40961193) else (q == 40968577))) else (if q < 41080220 then (if q < 41078011 then (q == 40992003) else (q == 41078011)) else (if q < 41091186 then (q == 41080220) else (if q < 41108821 then (q == 41091186) else (q == 41108821))))) else (if q < 41410751 then (if q < 41254460 then (if q < 41220464 then (q == 41189654) else (q == 41220464)) else (if q < 41371278 then (q == 41254460) else (q == 41371278))) else (if q < 41490081 then (if q < 41482921 then (q == 41410751) else (q == 41482921)) else (if q < 41515771 then (q == 41490081) else (if q < 41520185 then (q == 41515771) else (q == 41520185)))))) else (if q < 41807236 then (if q < 41708728 then (if q < 41643546 then (if q < 41599294 then (q == 41550995) else (q == 41599294)) else (if q < 41666992 then (q == 41643546) else (q == 41666992))) else (if q < 41739538 then (if q < 41716112 then (q == 41708728) else (q == 41716112)) else (if q < 41754934 then (q == 41739538) else (if q < 41776426 then (q == 41754934) else (q == 41776426))))) else (if q < 41838721 then (if q < 41823222 then (if q < 41813452 then (q == 41807236) else (q == 41813452)) else (if q < 41825546 then (q == 41823222) else (q == 41825546))) else (if q < 41856356 then (if q < 41841331 then (q == 41838721) else (q == 41841331)) else (if q < 41908399 then (q == 41856356) else (if q < 41951300 then (q == 41908399) else (q == 41951300))))))) else (if q < 42961078 then (if q < 42523961 then (if q < 42118813 then (if q < 42069693 then (if q < 42001995 then (q == 41976687) else (q == 42001995)) else (if q < 42085465 then (q == 42069693) else (q == 42085465))) else (if q < 42238930 then (if q < 42213543 then (q == 42118813) else (q == 42213543)) else (if q < 42414527 then (q == 42238930) else (if q < 42502469 then (q == 42414527) else (q == 42502469))))) else (if q < 42833000 then (if q < 42655934 then (if q < 42554771 then (q == 42523961) else (q == 42554771)) else (if q < 42817228 then (q == 42655934) else (q == 42817228))) else (if q < 42853112 then (if q < 42835610 then (q == 42833000) else (q == 42835610)) else (if q < 42935568 then (q == 42853112) else (if q < 42937998 then (q == 42935568) else (q == 42937998)))))) else (if q < 43156645 then (if q < 43045002 then (if q < 42986465 then (if q < 42963688 then (q == 42961078) else (q == 42963688)) else (if q < 42989075 then (q == 42986465) else (q == 42989075))) else (if q < 43075812 then (if q < 43047211 then (q == 43045002) else (q == 43047211)) else (if q < 43089241 then (q == 43075812) else (if q < 43091463 then (q == 43089241) else (q == 43091463))))) else (if q < 43304273 then (if q < 43187455 then (if q < 43164029 then (q == 43156645) else (q == 43164029)) else (if q < 43242706 then (q == 43187455) else (if q < 43273463 then (q == 43242706) else (q == 43273463)))) else (if q < 43449912 then (if q < 43338269 then (q == 43304273) else (q == 43338269)) else (if q < 43566730 then (q == 43449912) else (if q < 43600647 then (q == 43566730) else (q == 43600647)))))))))) else (if q < 52220807 then (if q < 47264623 then (if q < 45271264 then (if q < 44348047 then (if q < 43975469 then (if q < 43838743 then (if q < 43792537 then (if q < 43721925 then (q == 43683103) else (q == 43721925)) else (if q < 43823347 then (q == 43792537) else (q == 43823347))) else (if q < 43945346 then (if q < 43875390 then (q == 43838743) else (q == 43875390)) else (if q < 43947956 then (q == 43945346) else (if q < 43950386 then (q == 43947956) else (q == 43950386))))) else (if q < 44085590 then (if q < 44054780 then (if q < 43992208 then (q == 43975469) else (q == 43992208)) else (if q < 44057390 then (q == 44054780) else (q == 44057390))) else (if q < 44088200 then (if q < 44085804 then (q == 44085590) else (q == 44085804)) else (if q < 44103851 then (q == 44088200) else (if q < 44280917 then (q == 44103851) else (q == 44280917)))))) else (if q < 44723004 then (if q < 44537158 then (if q < 44434382 then (if q < 44350657 then (q == 44348047) else (q == 44350657)) else (if q < 44469460 then (q == 44434382) else (q == 44469460))) else (if q < 44622925 then (if q < 44586278 then (q == 44537158) else (q == 44586278)) else (if q < 44690623 then (q == 44622925) else (if q < 44695491 then (q == 44690623) else (q == 44695491))))) else (if q < 44936921 then (if q < 44804925 then (if q < 44739743 then (q == 44723004) else (q == 44739743)) else (if q < 44835735 then (q == 44804925) else (q == 44835735))) else (if q < 45098192 then (if q < 45048564 then (q == 44936921) else (q == 45048564)) else (if q < 45131020 then (q == 45098192) else (if q < 45240454 then (q == 45131020) else (q == 45240454))))))) else (if q < 46170921 then (if q < 45805734 then (if q < 45502697 then (if q < 45393263 then (if q < 45284693 then (q == 45271264) else (q == 45284693)) else (if q < 45438158 then (q == 45393263) else (q == 45438158))) else (if q < 45533721 then (if q < 45533507 then (q == 45502697) else (q == 45533507)) else (if q < 45684456 then (q == 45533721) else (if q < 45795964 then (q == 45684456) else (q == 45795964))))) else (if q < 46034195 then (if q < 45949309 then (if q < 45917377 then (q == 45805734) else (q == 45917377)) else (if q < 45959199 then (q == 45949309) else (q == 45959199))) else (if q < 46070842 then (if q < 46059278 then (q == 46034195) else (q == 46059278)) else (if q < 46140798 then (q == 46070842) else (if q < 46143408 then (q == 46140798) else (q == 46143408)))))) else (if q < 46696844 then (if q < 46281042 then (if q < 46250232 then (if q < 46187660 then (q == 46170921) else (q == 46187660)) else (if q < 46252842 then (q == 46250232) else (q == 46252842))) else (if q < 46543499 then (if q < 46283652 then (q == 46281042) else (q == 46283652)) else (if q < 46546109 then (q == 46543499) else (if q < 46553269 then (q == 46546109) else (q == 46553269))))) else (if q < 46968977 then (if q < 46806813 then (if q < 46706734 then (q == 46696844) else (q == 46706734)) else (if q < 46815512 then (q == 46806813) else (if q < 46818122 then (q == 46815512) else (q == 46818122)))) else (if q < 47071666 then (if q < 46971587 then (q == 46968977) else (q == 46971587)) else (if q < 47132373 then (q == 47071666) else (if q < 47155189 then (q == 47132373) else (q == 47155189)))))))) else (if q < 49778611 then (if q < 48663835 then (if q < 48001186 then (if q < 47583159 then (if q < 47557890 then (if q < 47295433 then (q == 47264623) else (q == 47295433)) else (if q < 47565657 then (q == 47557890) else (q == 47565657))) else (if q < 47819201 then (if q < 47719122 then (q == 47583159) else (q == 47719122)) else (if q < 47902724 then (q == 47819201) else (if q < 47916300 then (q == 47902724) else (q == 47916300))))) else (if q < 48154651 then (if q < 48042968 then (if q < 48012158 then (q == 48001186) else (q == 48012158)) else (if q < 48144761 then (q == 48042968) else (q == 48144761))) else (if q < 48263429 then (if q < 48254730 then (q == 48154651) else (q == 48254730)) else (if q < 48305425 then (q == 48263429) else (if q < 48416894 then (q == 48305425) else (q == 48416894)))))) else (if q < 49267118 then (if q < 49031076 then (if q < 49010964 then (if q < 48705516 then (q == 48663835) else (q == 48705516)) else (if q < 49013574 then (q == 49010964) else (q == 49013574))) else (if q < 49164429 then (if q < 49038657 then (q == 49031076) else (q == 49038657)) else (if q < 49167039 then (q == 49164429) else (if q < 49238998 then (q == 49167039) else (q == 49238998))))) else (if q < 49460075 then (if q < 49350641 then (if q < 49348432 then (q == 49267118) else (q == 49348432)) else (if q < 49379242 then (q == 49350641) else (q == 49379242))) else (if q < 49641699 then (if q < 49490885 then (q == 49460075) else (q == 49490885)) else (if q < 49666968 then (q == 49641699) else (if q < 49753342 then (q == 49666968) else (q == 49753342))))))) else (if q < 50926355 then (if q < 50251386 then (if q < 50095967 then (if q < 49986533 then (if q < 49786192 then (q == 49778611) else (q == 49786192)) else (if q < 50025355 then (q == 49986533) else (q == 50025355))) else (if q < 50126777 then (if q < 50111752 then (q == 50095967) else (q == 50111752)) else (if q < 50153433 then (q == 50126777) else (if q < 50178820 then (q == 50153433) else (q == 50178820))))) else (if q < 50654087 then (if q < 50389234 then (if q < 50360820 then (q == 50251386) else (q == 50360820)) else (if q < 50391630 then (q == 50389234) else (q == 50391630))) else (if q < 50772890 then (if q < 50679356 then (q == 50654087) else (q == 50679356)) else (if q < 50789325 then (q == 50772890) else (if q < 50900968 then (q == 50789325) else (q == 50900968)))))) else (if q < 51574694 then (if q < 51139165 then (if q < 51108355 then (if q < 50998921 then (q == 50926355) else (q == 50998921)) else (if q < 51114885 then (q == 51108355) else (q == 51114885))) else (if q < 51401622 then (if q < 51234109 then (q == 51139165) else (q == 51234109)) else (if q < 51434450 then (q == 51401622) else (if q < 51543884 then (q == 51434450) else (q == 51543884))))) else (if q < 51994670 then (if q < 51837151 then (if q < 51801713 then (q == 51574694) else (q == 51801713)) else (if q < 51862420 then (q == 51837151) else (if q < 51885236 then (q == 51862420) else (q == 51885236)))) else (if q < 52109164 then (if q < 52025480 then (q == 51994670) else (q == 52025480)) else (if q < 52127273 then (q == 52109164) else (if q < 52218377 then (q == 52127273) else (q == 52218377))))))))) else (if q < 56567198 then (if q < 54109289 then (if q < 53075346 then (if q < 52587082 then (if q < 52327811 then (if q < 52262629 then (if q < 52237242 then (q == 52220807) else (q == 52237242)) else (if q < 52287937 then (q == 52262629) else (q == 52287937))) else (if q < 52374272 then (if q < 52358621 then (q == 52327811) else (q == 52358621)) else (if q < 52446838 then (q == 52374272) else (if q < 52556272 then (q == 52446838) else (q == 52556272))))) else (if q < 52856699 then (if q < 52646347 then (if q < 52621078 then (q == 52587082) else (q == 52621078)) else (if q < 52849539 then (q == 52646347) else (q == 52849539))) else (if q < 52965912 then (if q < 52874808 then (q == 52856699) else (q == 52874808)) else (if q < 52984777 then (q == 52965912) else (if q < 53010164 then (q == 52984777) else (q == 53010164)))))) else (if q < 53735854 then (if q < 53275017 then (if q < 53121552 then (if q < 53106156 then (q == 53075346) else (q == 53106156)) else (if q < 53249630 then (q == 53121552) else (q == 53249630))) else (if q < 53368613 then (if q < 53333153 then (q == 53275017) else (q == 53333153)) else (if q < 53442587 then (q == 53368613) else (if q < 53473397 then (q == 53442587) else (q == 53473397))))) else (if q < 53997165 then (if q < 53869087 then (if q < 53768704 then (q == 53735854) else (q == 53768704)) else (if q < 53969045 then (q == 53869087) else (q == 53969045))) else (if q < 54078479 then (if q < 54022552 then (q == 53997165) else (q == 54022552)) else (if q < 54080688 then (q == 54078479) else (if q < 54094264 then (q == 54080688) else (q == 54094264))))))) else (if q < 55216621 then (if q < 54554073 then (if q < 54371746 then (if q < 54220932 then (if q < 54190122 then (q == 54109289) else (q == 54190122)) else (if q < 54304616 then (q == 54220932) else (q == 54304616))) else (if q < 54458081 then (if q < 54413829 then (q == 54371746) else (q == 54413829)) else (if q < 54483389 then (q == 54458081) else (if q < 54523263 then (q == 54483389) else (q == 54523263))))) else (if q < 54908867 then (if q < 54816530 then (if q < 54755402 then (q == 54554073) else (q == 54755402)) else (if q < 54841799 then (q == 54816530) else (q == 54841799))) else (if q < 55088543 then (if q < 54981433 then (q == 54908867) else (q == 54981433)) else (if q < 55090867 then (q == 55088543) else (if q < 55121677 then (q == 55090867) else (q == 55121677)))))) else (if q < 55836078 then (if q < 55416962 then (if q < 55317004 then (if q < 55242008 then (q == 55216621) else (q == 55242008)) else (if q < 55384134 then (q == 55317004) else (q == 55384134))) else (if q < 55526396 then (if q < 55470469 then (q == 55416962) else (q == 55470469)) else (if q < 55557206 then (q == 55526396) else (if q < 55819663 then (q == 55557206) else (q == 55819663))))) else (if q < 56273931 then (if q < 55989543 then (if q < 55964156 then (q == 55836078) else (q == 55964156)) else (if q < 56164497 then (q == 55989543) else (if q < 56203319 then (q == 56164497) else (q == 56203319)))) else (if q < 56356784 then (if q < 56304741 then (q == 56273931) else (q == 56304741)) else (if q < 56429350 then (q == 56356784) else (if q < 56538784 then (q == 56429350) else (q == 56538784)))))))) else (if q < 60047051 then (if q < 58005064 then (if q < 57104319 then (if q < 56948424 then (if q < 56832051 then (if q < 56569594 then (q == 56567198) else (q == 56569594)) else (if q < 56839211 then (q == 56832051) else (q == 56839211))) else (if q < 56992676 then (if q < 56950854 then (q == 56948424) else (q == 56950854)) else (if q < 57057858 then (q == 56992676) else (if q < 57088668 then (q == 57057858) else (q == 57088668))))) else (if q < 57317129 then (if q < 57283995 then (if q < 57176885 then (q == 57104319) else (q == 57176885)) else (if q < 57286319 then (q == 57283995) else (q == 57286319))) else (if q < 57437460 then (if q < 57351125 then (q == 57317129) else (q == 57351125)) else (if q < 57579586 then (q == 57437460) else (if q < 57851599 then (q == 57579586) else (q == 57851599)))))) else (if q < 59143876 then (if q < 58505775 then (if q < 58396341 then (if q < 58287128 then (q == 58005064) else (q == 58287128)) else (if q < 58440593 then (q == 58396341) else (q == 58440593))) else (if q < 58799042 then (if q < 58536585 then (q == 58505775) else (q == 58536585)) else (if q < 58949777 then (q == 58799042) else (if q < 59034663 then (q == 58949777) else (q == 59034663))))) else (if q < 59299516 then (if q < 59253310 then (if q < 59188128 then (q == 59143876) else (q == 59188128)) else (if q < 59284120 then (q == 59253310) else (q == 59284120))) else (if q < 59546577 then (if q < 59452981 then (q == 59299516) else (q == 59452981)) else (if q < 59818590 then (q == 59546577) else (if q < 59972055 then (q == 59818590) else (q == 59972055))))))) else (if q < 65102472 then (if q < 62167507 then (if q < 61145229 then (if q < 60200516 then (if q < 60072134 then (q == 60047051) else (q == 60072134)) else (if q < 60397694 then (q == 60200516) else (q == 60397694))) else (if q < 61419972 then (if q < 61266507 then (q == 61145229) else (q == 61266507)) else (if q < 61520051 then (q == 61419972) else (if q < 62014042 then (q == 61520051) else (q == 62014042))))) else (if q < 63392098 then (if q < 63251854 then (if q < 62267586 then (q == 62167507) else (q == 62267586)) else (if q < 63361288 then (q == 63251854) else (q == 63361288))) else (if q < 64699771 then (if q < 63654555 then (q == 63392098) else (q == 63654555)) else (if q < 64809205 then (q == 64699771) else (if q < 64840015 then (q == 64809205) else (q == 64840015)))))) else (if q < 67569937 then (if q < 65587550 then (if q < 65447306 then (if q < 65127741 then (q == 65102472) else (q == 65127741)) else (if q < 65556740 then (q == 65447306) else (q == 65556740))) else (if q < 66122020 then (if q < 65850007 then (q == 65587550) else (q == 65850007)) else (if q < 66250098 then (q == 66122020) else (if q < 66275485 then (q == 66250098) else (q == 66275485))))) else (if q < 69539252 then (if q < 68317472 then (if q < 67723402 then (q == 67569937) else (q == 67723402)) else (if q < 68470937 then (q == 68317472) else (if q < 69429818 then (q == 68470937) else (q == 69429818)))) else (if q < 69832519 then (if q < 69570062 then (q == 69539252) else (q == 69570062)) else (if q < 72299984 then (q == 69832519) else (if q < 72453449 then (q == 72299984) else (q == 72453449))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 247478876 19071070 hit3) (upCost.drop 0) 3 63197735 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 15) 2 72453449 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 15) 1 52921496 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 14) 2 72453449 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 72453449 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 72453449 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 14) 1 53221015 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 13) 2 72453449 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 72453449 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 72453449 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 13) 1 53712468 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 12) 2 72453449 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 72453449 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 72453449 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 12) 1 54257804 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 11) 2 72453449 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 72453449 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 72453449 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 11) 1 54452210 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 10) 2 72453449 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 72453449 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 72453449 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 10) 1 55525461 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 9) 2 72453449 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 72453449 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 72453449 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 9) 1 55761397 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 8) 2 72453449 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 72453449 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 72453449 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 8) 1 56255774 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 7) 2 72453449 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 72453449 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 72453449 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 7) 1 56514527 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 6) 2 72453449 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 72453449 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 72453449 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 6) 1 58239028 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 5) 2 72453449 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 72453449 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 72453449 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 5) 1 60284253 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 4) 2 72453449 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 72453449 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 72453449 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 4) 1 61043688 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 3) 2 72453449 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 72453449 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 72453449 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 3) 1 61438774 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 2) 2 72453449 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 2 72453449 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 2 72453449 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 2) 1 62260595 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 1) 2 72453449 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 2) 2 72453449 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 2) 2 72453449 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 1) 1 63575233 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 2 72453449 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 1) 2 72453449 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 1) 2 72453449 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247478876 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247478876 82268805 2 3 19071070 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([8878216,10192854] : List ℕ).toFinset downCost.toFinset 2 10192854 19071070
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := SparseExchangePoints.answer
