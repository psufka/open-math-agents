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
private def hit5 (q : ℕ) : Bool := (if q < 35437972 then (if q < 31044189 then (if q < 29018835 then (if q < 28216053 then (if q < 27834346 then (if q < 27725644 then (if q < 27506717 then (if q < 27504107 then (q == 27503312) else (q == 27504107)) else (if q < 27657960 then (q == 27506717) else (q == 27657960))) else (if q < 27750259 then (if q < 27728546 then (q == 27725644) else (q == 27728546)) else (if q < 27768960 then (q == 27750259) else (if q < 27799379 then (q == 27768960) else (q == 27799379))))) else (if q < 28004444 then (if q < 27837248 then (if q < 27836349 then (q == 27834346) else (q == 27836349)) else (if q < 27855190 then (q == 27837248) else (if q < 27895742 then (q == 27855190) else (q == 27895742)))) else (if q < 28083651 then (if q < 28064810 then (q == 28004444) else (q == 28064810)) else (if q < 28093489 then (q == 28083651) else (if q < 28170778 then (q == 28093489) else (q == 28170778)))))) else (if q < 28583884 then (if q < 28386151 then (if q < 28287817 then (if q < 28269297 then (q == 28216053) else (q == 28269297)) else (if q < 28288034 then (q == 28287817) else (if q < 28378614 then (q == 28288034) else (q == 28378614)))) else (if q < 28476081 then (if q < 28404852 then (q == 28386151) else (q == 28404852)) else (if q < 28497794 then (q == 28476081) else (if q < 28516495 then (q == 28497794) else (q == 28516495))))) else (if q < 28848737 then (if q < 28740934 then (if q < 28651582 then (q == 28583884) else (q == 28651582)) else (if q < 28841024 then (q == 28740934) else (if q < 28846127 then (q == 28841024) else (q == 28846127)))) else (if q < 28908130 then (if q < 28849636 then (q == 28848737) else (q == 28849636)) else (if q < 28969966 then (q == 28908130) else (if q < 29016832 then (q == 28969966) else (q == 29016832))))))) else (if q < 30031223 then (if q < 29488469 then (if q < 29260008 then (if q < 29105877 then (if q < 29103267 then (q == 29018835) else (q == 29103267)) else (if q < 29183166 then (q == 29105877) else (if q < 29247296 then (q == 29183166) else (q == 29247296)))) else (if q < 29398539 then (if q < 29303107 then (q == 29260008) else (q == 29303107)) else (if q < 29399117 then (q == 29398539) else (if q < 29470303 then (q == 29399117) else (q == 29470303))))) else (if q < 29766370 then (if q < 29663970 then (if q < 29596272 then (q == 29488469) else (q == 29596272)) else (if q < 29692635 then (q == 29663970) else (if q < 29735951 then (q == 29692635) else (q == 29735951)))) else (if q < 29852769 then (if q < 29834068 then (q == 29766370) else (q == 29834068)) else (if q < 29853412 then (q == 29852769) else (if q < 30028613 then (q == 29853412) else (q == 30028613)))))) else (if q < 30599405 then (if q < 30371843 then (if q < 30050642 then (if q < 30031801 then (q == 30031223) else (q == 30031801)) else (if q < 30183044 then (q == 30050642) else (if q < 30294044 then (q == 30183044) else (q == 30294044)))) else (if q < 30411505 then (if q < 30374784 then (q == 30371843) else (q == 30374784)) else (if q < 30483486 then (q == 30411505) else (if q < 30581603 then (q == 30483486) else (q == 30581603))))) else (if q < 30865193 then (if q < 30707925 then (if q < 30600304 then (q == 30599405) else (q == 30600304)) else (if q < 30778758 then (q == 30707925) else (if q < 30846456 then (q == 30778758) else (q == 30846456)))) else (if q < 30929936 then (if q < 30875121 then (q == 30865193) else (q == 30875121)) else (if q < 30932546 then (q == 30929936) else (if q < 31041579 then (q == 30932546) else (q == 31041579)))))))) else (if q < 33125388 then (if q < 32115032 then (if q < 31614695 then (if q < 31365530 then (if q < 31150157 then (if q < 31053775 then (q == 31044189) else (q == 31053775)) else (if q < 31214287 then (q == 31150157) else (if q < 31297820 then (q == 31214287) else (q == 31297820)))) else (if q < 31455460 then (if q < 31384231 then (q == 31365530) else (q == 31384231)) else (if q < 31476530 then (q == 31455460) else (if q < 31593991 then (q == 31476530) else (q == 31593991))))) else (if q < 31819760 then (if q < 31680081 then (if q < 31630961 then (q == 31614695) else (q == 31630961)) else (if q < 31708250 then (q == 31680081) else (if q < 31781891 then (q == 31708250) else (q == 31781891)))) else (if q < 32047322 then (if q < 31942324 then (q == 31819760) else (q == 31942324)) else (if q < 32066163 then (q == 32047322) else (if q < 32112422 then (q == 32066163) else (q == 32112422)))))) else (if q < 32567295 then (if q < 32377853 then (if q < 32226675 then (if q < 32224065 then (q == 32115032) else (q == 32224065)) else (if q < 32313110 then (q == 32226675) else (if q < 32362230 then (q == 32313110) else (q == 32362230)))) else (if q < 32458593 then (if q < 32378496 then (q == 32377853) else (q == 32378496)) else (if q < 32480306 then (q == 32458593) else (if q < 32566396 then (q == 32480306) else (q == 32566396))))) else (if q < 32890736 then (if q < 32813447 then (if q < 32794857 then (q == 32567295) else (q == 32794857)) else (if q < 32832148 then (q == 32813447) else (if q < 32862567 then (q == 32832148) else (q == 32862567)))) else (if q < 32949002 then (if q < 32941465 then (q == 32890736) else (q == 32941465)) else (if q < 33060645 then (q == 32949002) else (if q < 33124810 then (q == 33060645) else (q == 33124810))))))) else (if q < 34310484 then (if q < 33581686 then (if q < 33470981 then (if q < 33229808 then (if q < 33127998 then (q == 33125388) else (q == 33127998)) else (if q < 33381629 then (q == 33229808) else (if q < 33390241 then (q == 33381629) else (q == 33390241)))) else (if q < 33560982 then (if q < 33560339 then (q == 33470981) else (q == 33560339)) else (if q < 33578784 then (q == 33560982) else (if q < 33579683 then (q == 33578784) else (q == 33579683))))) else (if q < 33977343 then (if q < 33810147 then (if q < 33748882 then (q == 33581686) else (q == 33748882)) else (if q < 33909315 then (q == 33810147) else (if q < 33961390 then (q == 33909315) else (q == 33961390)))) else (if q < 34033154 then (if q < 34014313 then (q == 33977343) else (q == 34014313)) else (if q < 34137776 then (q == 34033154) else (if q < 34307874 then (q == 34137776) else (q == 34307874)))))) else (if q < 34761848 then (if q < 34572727 then (if q < 34394017 then (if q < 34329221 then (q == 34310484) else (q == 34329221)) else (if q < 34396919 then (q == 34394017) else (if q < 34564115 then (q == 34396919) else (q == 34564115)))) else (if q < 34591464 then (if q < 34591247 then (q == 34572727) else (q == 34591247)) else (if q < 34594074 then (q == 34591464) else (if q < 34761270 then (q == 34594074) else (q == 34761270))))) else (if q < 35196799 then (if q < 35026701 then (if q < 35024091 then (q == 34761848) else (q == 35024091)) else (if q < 35091801 then (q == 35026701) else (if q < 35144454 then (q == 35091801) else (q == 35144454)))) else (if q < 35341609 then (if q < 35320262 then (q == 35196799) else (q == 35320262)) else (if q < 35357232 then (q == 35341609) else (if q < 35409307 then (q == 35357232) else (q == 35409307))))))))) else (if q < 42855847 then (if q < 38311733 then (if q < 36789526 then (if q < 36104767 then (if q < 35777138 then (if q < 35662593 then (if q < 35576503 then (q == 35437972) else (q == 35576503)) else (if q < 35773733 then (q == 35662593) else (if q < 35774236 then (q == 35773733) else (q == 35774236)))) else (if q < 35944334 then (if q < 35928381 then (q == 35777138) else (q == 35928381)) else (if q < 35996065 then (q == 35944334) else (if q < 36039381 then (q == 35996065) else (q == 36039381))))) else (if q < 36361008 then (if q < 36206577 then (if q < 36156842 then (q == 36104767) else (q == 36156842)) else (if q < 36209187 then (q == 36206577) else (if q < 36344742 then (q == 36209187) else (q == 36344742)))) else (if q < 36675273 then (if q < 36539718 then (q == 36361008) else (q == 36539718)) else (if q < 36677883 then (q == 36675273) else (if q < 36786916 then (q == 36677883) else (q == 36786916)))))) else (if q < 37453587 then (if q < 37110510 then (if q < 36956722 then (if q < 36845079 then (q == 36789526) else (q == 36845079)) else (if q < 37043157 then (q == 36956722) else (if q < 37107900 then (q == 37043157) else (q == 37107900)))) else (if q < 37287253 then (if q < 37178551 then (q == 37110510) else (q == 37178551)) else (if q < 37376298 then (q == 37287253) else (if q < 37425418 then (q == 37376298) else (q == 37425418))))) else (if q < 38120288 then (if q < 37687661 then (if q < 37543494 then (q == 37453587) else (q == 37543494)) else (if q < 37792659 then (q == 37687661) else (if q < 37858045 then (q == 37792659) else (q == 37858045)))) else (if q < 38123833 then (if q < 38123190 then (q == 38120288) else (q == 38123190)) else (if q < 38290386 then (q == 38123833) else (if q < 38292996 then (q == 38290386) else (q == 38292996))))))) else (if q < 40769428 then (if q < 39654652 then (if q < 39040531 then (if q < 38869826 then (if q < 38540194 then (q == 38311733) else (q == 38540194)) else (if q < 38870725 then (q == 38869826) else (if q < 38873335 then (q == 38870725) else (q == 38873335)))) else (if q < 39135578 then (if q < 39126966 then (q == 39040531) else (q == 39126966)) else (if q < 39302774 then (q == 39135578) else (if q < 39324121 then (q == 39302774) else (q == 39324121))))) else (if q < 40087279 then (if q < 39882214 then (if q < 39759650 then (q == 39654652) else (q == 39759650)) else (if q < 39883113 then (q == 39882214) else (if q < 40052312 then (q == 39883113) else (q == 40052312)))) else (if q < 40317743 then (if q < 40139354 then (q == 40087279) else (q == 40139354)) else (if q < 40336584 then (q == 40317743) else (if q < 40507185 then (q == 40336584) else (q == 40507185)))))) else (if q < 41741402 then (if q < 41269765 then (if q < 41064700 then (if q < 40772038 then (q == 40769428) else (q == 40772038)) else (if q < 41065278 then (q == 41064700) else (if q < 41102569 then (q == 41065278) else (q == 41102569)))) else (if q < 41407930 then (if q < 41330131 then (q == 41269765) else (q == 41330131)) else (if q < 41500229 then (q == 41407930) else (if q < 41519573 then (q == 41500229) else (q == 41519573))))) else (if q < 42106345 then (if q < 41850104 then (if q < 41849205 then (q == 41741402) else (q == 41849205)) else (if q < 41966023 then (q == 41850104) else (if q < 42077666 then (q == 41966023) else (q == 42077666)))) else (if q < 42512617 then (if q < 42247764 then (q == 42106345) else (q == 42247764)) else (if q < 42664438 then (q == 42512617) else (if q < 42853237 then (q == 42664438) else (q == 42853237)))))))) else (if q < 47823003 then (if q < 45380931 then (if q < 44044657 then (if q < 43413940 then (if q < 43148509 then (if q < 43031691 then (q == 42855847) else (q == 43031691)) else (if q < 43260152 then (q == 43148509) else (if q < 43297122 then (q == 43260152) else (q == 43297122)))) else (if q < 43846924 then (if q < 43603382 then (q == 43413940) else (q == 43603382)) else (if q < 43865625 then (q == 43846924) else (if q < 43933014 then (q == 43865625) else (q == 43933014))))) else (if q < 44945402 then (if q < 44479608 then (if q < 44161475 then (q == 44044657) else (q == 44161475)) else (if q < 44596426 then (q == 44479608) else (if q < 44615163 then (q == 44596426) else (q == 44615163)))) else (if q < 45115500 then (if q < 45047790 then (q == 44945402) else (q == 45047790)) else (if q < 45227143 then (q == 45115500) else (if q < 45343961 then (q == 45227143) else (q == 45343961)))))) else (if q < 46563417 then (if q < 46127888 then (if q < 45832616 then (if q < 45627551 then (q == 45380931) else (q == 45627551)) else (if q < 46060178 then (q == 45832616) else (if q < 46063080 then (q == 46060178) else (q == 46063080)))) else (if q < 46230276 then (if q < 46128466 then (q == 46127888) else (q == 46128466)) else (if q < 46390709 then (q == 46230276) else (if q < 46393319 then (q == 46390709) else (q == 46393319))))) else (if q < 47310952 then (if q < 47075468 then (if q < 46810615 then (q == 46563417) else (q == 46810615)) else (if q < 47140854 then (q == 47075468) else (if q < 47242664 then (q == 47140854) else (q == 47242664)))) else (if q < 47575805 then (if q < 47573195 then (q == 47310952) else (q == 47573195)) else (if q < 47594542 then (q == 47575805) else (if q < 47711360 then (q == 47594542) else (q == 47711360))))))) else (if q < 52136046 then (if q < 49789994 then (if q < 49042459 then (if q < 48143987 then (if q < 48027169 then (q == 47823003) else (q == 48027169)) else (if q < 48323340 then (q == 48143987) else (if q < 48409775 then (q == 48323340) else (q == 48409775)))) else (if q < 49209655 then (if q < 49159277 then (q == 49042459) else (q == 49159277)) else (if q < 49326473 then (q == 49209655) else (if q < 49678351 then (q == 49326473) else (q == 49678351))))) else (if q < 51123366 then (if q < 50110978 then (if q < 49906812 then (q == 49789994) else (q == 49906812)) else (if q < 50690739 then (q == 50110978) else (if q < 50793127 then (q == 50690739) else (q == 50793127)))) else (if q < 51293464 then (if q < 51126268 then (q == 51123366) else (q == 51126268)) else (if q < 51805515 then (q == 51293464) else (if q < 51873803 then (q == 51805515) else (q == 51873803)))))) else (if q < 56868703 then (if q < 53889324 then (if q < 52305852 then (if q < 52138656 then (q == 52136046) else (q == 52138656)) else (if q < 52886191 then (q == 52305852) else (if q < 53772506 then (q == 52886191) else (q == 53772506)))) else (if q < 55513085 then (if q < 54330599 then (q == 53889324) else (q == 54330599)) else (if q < 55856315 then (q == 55513085) else (if q < 56414408 then (q == 55856315) else (q == 56414408))))) else (if q < 60075936 then (if q < 57596894 then (if q < 57426796 then (q == 56868703) else (q == 57426796)) else (if q < 58609282 then (q == 57596894) else (if q < 59393787 then (q == 58609282) else (q == 59393787)))) else (if q < 62159745 then (if q < 60576273 then (q == 60075936) else (q == 60576273)) else (if q < 63172133 then (q == 62159745) else (if q < 65139124 then (q == 63172133) else (q == 65139124))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 249292987 27488478 hit5) (upCost.drop 0) 5 70240018 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 18) 3 65139124 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 18) 2 44832062 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 17) 3 65139124 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 18) 3 65139124 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 18) 3 65139124 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 17) 2 45197427 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 16) 3 65139124 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 17) 3 65139124 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 17) 3 65139124 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 16) 2 45607171 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 15) 3 65139124 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 3 65139124 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 3 65139124 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 16) 2 45906690 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 16) 1 26374737 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 15) 2 45906690 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 45906690 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 45906690 19232434
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 14) 3 65139124 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 3 65139124 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 3 65139124 0
    (by decide) (by decide) down5Chunk6 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 16) 2 46398143 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 16) 1 26866190 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 15) 2 46398143 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 46398143 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 46398143 18740981
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 15) 1 27165709 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 14) 2 46398143 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 46398143 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 46398143 18740981
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 13) 3 65139124 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 3 65139124 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 3 65139124 0
    (by decide) (by decide) down5Chunk10 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 16) 2 46943479 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 16) 1 27411526 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 15) 2 46943479 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 46943479 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 46943479 18195645
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 15) 1 27711045 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 14) 2 46943479 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 46943479 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 46943479 18195645
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 14) 1 28202498 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 13) 2 46943479 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 46943479 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 46943479 18195645
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 12) 3 65139124 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 3 65139124 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 3 65139124 0
    (by decide) (by decide) down5Chunk16 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 16) 2 47137885 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 16) 1 27605932 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 15) 2 47137885 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 47137885 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 47137885 18001239
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 15) 1 27905451 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 14) 2 47137885 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 47137885 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 47137885 18001239
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 14) 1 28396904 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 13) 2 47137885 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 47137885 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 47137885 18001239
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 13) 1 28942240 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 12) 2 47137885 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 47137885 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 47137885 18001239
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 11) 3 65139124 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 3 65139124 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 3 65139124 0
    (by decide) (by decide) down5Chunk24 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 16) 2 48211136 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 16) 1 28679183 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 15) 2 48211136 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 48211136 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 48211136 16927988
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 15) 1 28978702 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 14) 2 48211136 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 48211136 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 48211136 16927988
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 14) 1 29470155 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 13) 2 48211136 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 48211136 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 48211136 16927988
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 13) 1 30015491 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 12) 2 48211136 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 48211136 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 48211136 16927988
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 12) 1 30209897 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 11) 2 48211136 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 48211136 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 48211136 16927988
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 10) 3 65139124 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 3 65139124 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 3 65139124 0
    (by decide) (by decide) down5Chunk34 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 16) 2 48447072 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 16) 1 28915119 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 15) 2 48447072 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 48447072 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 48447072 16692052
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 15) 1 29214638 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 14) 2 48447072 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 48447072 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 48447072 16692052
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 14) 1 29706091 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 13) 2 48447072 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 48447072 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 48447072 16692052
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 13) 1 30251427 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 12) 2 48447072 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 48447072 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 48447072 16692052
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 12) 1 30445833 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 11) 2 48447072 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 48447072 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 48447072 16692052
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 11) 1 31519084 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 10) 2 48447072 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 48447072 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 48447072 16692052
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 9) 3 65139124 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 3 65139124 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 3 65139124 0
    (by decide) (by decide) down5Chunk46 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 16) 2 48941449 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 16) 1 29409496 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 15) 2 48941449 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 48941449 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 48941449 16197675
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 15) 1 29709015 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 14) 2 48941449 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 48941449 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 48941449 16197675
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 14) 1 30200468 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 13) 2 48941449 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 48941449 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 48941449 16197675
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 13) 1 30745804 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 12) 2 48941449 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 48941449 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 48941449 16197675
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 12) 1 30940210 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 11) 2 48941449 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 48941449 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 48941449 16197675
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 11) 1 32013461 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 2 48941449 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 48941449 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 48941449 16197675
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 10) 1 32249397 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 2 48941449 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 48941449 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 48941449 16197675
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 8) 3 65139124 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 3 65139124 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 3 65139124 0
    (by decide) (by decide) down5Chunk60 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 16) 2 49200202 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 16) 1 29668249 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 15) 2 49200202 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 49200202 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 49200202 15938922
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 15) 1 29967768 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 14) 2 49200202 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 49200202 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 49200202 15938922
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 14) 1 30459221 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 13) 2 49200202 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 49200202 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 49200202 15938922
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 13) 1 31004557 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 12) 2 49200202 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 49200202 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 49200202 15938922
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 12) 1 31198963 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 11) 2 49200202 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 49200202 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 49200202 15938922
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 11) 1 32272214 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 10) 2 49200202 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 49200202 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 49200202 15938922
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 10) 1 32508150 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 9) 2 49200202 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 49200202 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 49200202 15938922
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 9) 1 33002527 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 8) 2 49200202 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 49200202 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 49200202 15938922
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 7) 3 65139124 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 3 65139124 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 3 65139124 0
    (by decide) (by decide) down5Chunk76 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 16) 2 50924703 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 16) 1 31392750 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 15) 2 50924703 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 50924703 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 50924703 14214421
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 15) 1 31692269 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 14) 2 50924703 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 50924703 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 50924703 14214421
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 14) 1 32183722 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 13) 2 50924703 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 50924703 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 50924703 14214421
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 13) 1 32729058 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 12) 2 50924703 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 50924703 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 50924703 14214421
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 12) 1 32923464 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 11) 2 50924703 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 50924703 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 50924703 14214421
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 11) 1 33996715 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 10) 2 50924703 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 50924703 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 50924703 14214421
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 10) 1 34232651 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 9) 2 50924703 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 50924703 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 50924703 14214421
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 9) 1 34727028 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 8) 2 50924703 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 50924703 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 50924703 14214421
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 8) 1 34985781 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 7) 2 50924703 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 50924703 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 50924703 14214421
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 6) 3 65139124 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 3 65139124 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 3 65139124 0
    (by decide) (by decide) down5Chunk94 down5Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 16) 2 52969928 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 16) 1 33437975 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 15) 2 52969928 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 52969928 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 52969928 12169196
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 15) 1 33737494 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 14) 2 52969928 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 52969928 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 52969928 12169196
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 14) 1 34228947 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 13) 2 52969928 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 52969928 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 52969928 12169196
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 13) 1 34774283 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 12) 2 52969928 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 52969928 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 52969928 12169196
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 12) 1 34968689 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 11) 2 52969928 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 52969928 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 52969928 12169196
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 11) 1 36041940 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 10) 2 52969928 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 52969928 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 52969928 12169196
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 10) 1 36277876 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 9) 2 52969928 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 52969928 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 52969928 12169196
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 9) 1 36772253 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 8) 2 52969928 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 52969928 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 52969928 12169196
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 8) 1 37031006 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 7) 2 52969928 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 52969928 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 52969928 12169196
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 7) 1 38755507 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 6) 2 52969928 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 52969928 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 52969928 12169196
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 5) 3 65139124 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 3 65139124 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 3 65139124 0
    (by decide) (by decide) down5Chunk114 down5Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 16) 2 53729363 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 16) 1 34197410 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 15) 2 53729363 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 53729363 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 53729363 11409761
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 15) 1 34496929 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 14) 2 53729363 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 53729363 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 53729363 11409761
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 14) 1 34988382 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 13) 2 53729363 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 53729363 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 53729363 11409761
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 13) 1 35533718 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 12) 2 53729363 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 53729363 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 53729363 11409761
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 12) 1 35728124 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 11) 2 53729363 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 53729363 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 53729363 11409761
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 11) 1 36801375 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 10) 2 53729363 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 53729363 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 53729363 11409761
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 10) 1 37037311 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 9) 2 53729363 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 53729363 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 53729363 11409761
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 9) 1 37531688 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 8) 2 53729363 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 53729363 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 53729363 11409761
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 8) 1 37790441 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 7) 2 53729363 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 53729363 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 53729363 11409761
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 7) 1 39514942 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 6) 2 53729363 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 53729363 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 53729363 11409761
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 6) 1 41560167 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 5) 2 53729363 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 53729363 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 53729363 11409761
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 4) 3 65139124 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 3 65139124 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 3 65139124 0
    (by decide) (by decide) down5Chunk136 down5Chunk159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 16) 2 54124449 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 16) 1 34592496 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 15) 2 54124449 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 54124449 11014675
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 15) 1 34892015 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 14) 2 54124449 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 54124449 11014675
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 14) 1 35383468 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 13) 2 54124449 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 54124449 11014675
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 13) 1 35928804 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 12) 2 54124449 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 54124449 11014675
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 12) 1 36123210 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 11) 2 54124449 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 54124449 11014675
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 11) 1 37196461 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 10) 2 54124449 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 54124449 11014675
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 10) 1 37432397 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 9) 2 54124449 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 54124449 11014675
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 9) 1 37926774 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 8) 2 54124449 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 54124449 11014675
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 8) 1 38185527 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 7) 2 54124449 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 54124449 11014675
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 7) 1 39910028 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 6) 2 54124449 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 54124449 11014675
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 6) 1 41955253 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 5) 2 54124449 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 54124449 11014675
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 5) 1 42714688 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 4) 2 54124449 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 54124449 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 54124449 11014675
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 3) 3 65139124 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 3 65139124 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 3 65139124 0
    (by decide) (by decide) down5Chunk160 down5Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 16) 2 54946270 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 16) 1 35414317 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 15) 2 54946270 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 54946270 10192854
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 15) 1 35713836 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 14) 2 54946270 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 54946270 10192854
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 14) 1 36205289 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 13) 2 54946270 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 54946270 10192854
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 13) 1 36750625 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 12) 2 54946270 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 54946270 10192854
    (by decide) (by decide) down5Chunk193 down5Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 12) 1 36945031 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 11) 2 54946270 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 54946270 10192854
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 11) 1 38018282 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 10) 2 54946270 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 54946270 10192854
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 10) 1 38254218 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 9) 2 54946270 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 54946270 10192854
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 9) 1 38748595 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 8) 2 54946270 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 54946270 10192854
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 8) 1 39007348 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 7) 2 54946270 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 54946270 10192854
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 7) 1 40731849 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 6) 2 54946270 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 54946270 10192854
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 6) 1 42777074 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 5) 2 54946270 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 54946270 10192854
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 5) 1 43536509 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 4) 2 54946270 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 54946270 10192854
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 4) 1 43931595 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 3) 2 54946270 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 54946270 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 54946270 10192854
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 2) 3 65139124 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 3 65139124 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 3 65139124 0
    (by decide) (by decide) down5Chunk186 down5Chunk213

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 16) 2 56260908 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 16) 1 36728955 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 15) 2 56260908 8878216 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 56260908 8878216
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 15) 1 37028474 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 14) 2 56260908 8878216 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 56260908 8878216
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 14) 1 37519927 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 13) 2 56260908 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 56260908 8878216
    (by decide) (by decide) down5Chunk219 down5Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 13) 1 38065263 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 12) 2 56260908 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 56260908 8878216
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 12) 1 38259669 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 11) 2 56260908 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 56260908 8878216
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 11) 1 39332920 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 10) 2 56260908 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 56260908 8878216
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 10) 1 39568856 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 9) 2 56260908 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 56260908 8878216
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 9) 1 40063233 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 8) 2 56260908 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 56260908 8878216
    (by decide) (by decide) down5Chunk229 down5Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 8) 1 40321986 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 7) 2 56260908 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 56260908 8878216
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 7) 1 42046487 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 6) 2 56260908 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 56260908 8878216
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 6) 1 44091712 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 5) 2 56260908 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 56260908 8878216
    (by decide) (by decide) down5Chunk235 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 5) 1 44851147 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 4) 2 56260908 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 56260908 8878216
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 4) 1 45246233 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 3) 2 56260908 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 56260908 8878216
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 3) 1 46068054 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 2) 2 56260908 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 2 56260908 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 2 56260908 8878216
    (by decide) (by decide) down5Chunk241 down5Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 1) 3 65139124 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 2) 3 65139124 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 2) 3 65139124 0
    (by decide) (by decide) down5Chunk214 down5Chunk243

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 16) 2 56721716 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 16) 1 37189763 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 15) 2 56721716 8417408 = false := by
  change scan (hit5) (19531953 :: downCost.drop 16) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 16) 2 56721716 8417408
    (by decide) (by decide) down5Chunk245 down5Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk248 : scan (hit5) (downCost.drop 15) 1 37489282 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk249 : scan (hit5) (downCost.drop 14) 2 56721716 8417408 = false := by
  change scan (hit5) (19232434 :: downCost.drop 15) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 15) 2 56721716 8417408
    (by decide) (by decide) down5Chunk247 down5Chunk248

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk250 : scan (hit5) (downCost.drop 14) 1 37980735 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk251 : scan (hit5) (downCost.drop 13) 2 56721716 8417408 = false := by
  change scan (hit5) (18740981 :: downCost.drop 14) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 14) 2 56721716 8417408
    (by decide) (by decide) down5Chunk249 down5Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk252 : scan (hit5) (downCost.drop 13) 1 38526071 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk253 : scan (hit5) (downCost.drop 12) 2 56721716 8417408 = false := by
  change scan (hit5) (18195645 :: downCost.drop 13) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 13) 2 56721716 8417408
    (by decide) (by decide) down5Chunk251 down5Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk254 : scan (hit5) (downCost.drop 12) 1 38720477 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk255 : scan (hit5) (downCost.drop 11) 2 56721716 8417408 = false := by
  change scan (hit5) (18001239 :: downCost.drop 12) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 12) 2 56721716 8417408
    (by decide) (by decide) down5Chunk253 down5Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk256 : scan (hit5) (downCost.drop 11) 1 39793728 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk257 : scan (hit5) (downCost.drop 10) 2 56721716 8417408 = false := by
  change scan (hit5) (16927988 :: downCost.drop 11) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 11) 2 56721716 8417408
    (by decide) (by decide) down5Chunk255 down5Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk258 : scan (hit5) (downCost.drop 10) 1 40029664 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk259 : scan (hit5) (downCost.drop 9) 2 56721716 8417408 = false := by
  change scan (hit5) (16692052 :: downCost.drop 10) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 10) 2 56721716 8417408
    (by decide) (by decide) down5Chunk257 down5Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk260 : scan (hit5) (downCost.drop 9) 1 40524041 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk261 : scan (hit5) (downCost.drop 8) 2 56721716 8417408 = false := by
  change scan (hit5) (16197675 :: downCost.drop 9) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 9) 2 56721716 8417408
    (by decide) (by decide) down5Chunk259 down5Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk262 : scan (hit5) (downCost.drop 8) 1 40782794 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk263 : scan (hit5) (downCost.drop 7) 2 56721716 8417408 = false := by
  change scan (hit5) (15938922 :: downCost.drop 8) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 8) 2 56721716 8417408
    (by decide) (by decide) down5Chunk261 down5Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk264 : scan (hit5) (downCost.drop 7) 1 42507295 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk265 : scan (hit5) (downCost.drop 6) 2 56721716 8417408 = false := by
  change scan (hit5) (14214421 :: downCost.drop 7) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 7) 2 56721716 8417408
    (by decide) (by decide) down5Chunk263 down5Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk266 : scan (hit5) (downCost.drop 6) 1 44552520 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk267 : scan (hit5) (downCost.drop 5) 2 56721716 8417408 = false := by
  change scan (hit5) (12169196 :: downCost.drop 6) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 6) 2 56721716 8417408
    (by decide) (by decide) down5Chunk265 down5Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk268 : scan (hit5) (downCost.drop 5) 1 45311955 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk269 : scan (hit5) (downCost.drop 4) 2 56721716 8417408 = false := by
  change scan (hit5) (11409761 :: downCost.drop 5) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 5) 2 56721716 8417408
    (by decide) (by decide) down5Chunk267 down5Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk270 : scan (hit5) (downCost.drop 4) 1 45707041 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk271 : scan (hit5) (downCost.drop 3) 2 56721716 8417408 = false := by
  change scan (hit5) (11014675 :: downCost.drop 4) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 4) 2 56721716 8417408
    (by decide) (by decide) down5Chunk269 down5Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk272 : scan (hit5) (downCost.drop 3) 1 46528862 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk273 : scan (hit5) (downCost.drop 2) 2 56721716 8417408 = false := by
  change scan (hit5) (10192854 :: downCost.drop 3) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 3) 2 56721716 8417408
    (by decide) (by decide) down5Chunk271 down5Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk274 : scan (hit5) (downCost.drop 2) 1 47843500 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk275 : scan (hit5) (downCost.drop 1) 2 56721716 8417408 = false := by
  change scan (hit5) (8878216 :: downCost.drop 2) 2 56721716 8417408 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 2) 2 56721716 8417408
    (by decide) (by decide) down5Chunk273 down5Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 65139124 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 1) 3 65139124 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 1) 3 65139124 0
    (by decide) (by decide) down5Chunk244 down5Chunk275

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249292987 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249292987 97728496 3 5 27488478 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8417408,8878216,10192854] : List ℕ).toFinset downCost.toFinset 3 10192854 27488478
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := SparseExchangePoints.answer
