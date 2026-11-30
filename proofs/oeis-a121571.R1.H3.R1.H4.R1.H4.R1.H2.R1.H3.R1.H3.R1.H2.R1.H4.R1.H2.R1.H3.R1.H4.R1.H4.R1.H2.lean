import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 249254322+97767161 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 44430800 then (if q < 38882693 then (if q < 36652572 then (if q < 35589266 then (if q < 35137902 then (if q < 34890851 then (if q < 34694068 then (if q < 34663289 then (q == 34597686) else (if q < 34666230 then (q == 34663289) else (q == 34666230))) else (if q < 34837029 then (q == 34694068) else (if q < 34841731 then (q == 34837029) else (q == 34841731)))) else (if q < 34986730 then (if q < 34909441 then (q == 34890851) else (if q < 34928142 then (q == 34909441) else (q == 34928142))) else (if q < 34999371 then (q == 34986730) else (if q < 35037459 then (q == 34999371) else (q == 35037459))))) else (if q < 35325802 then (if q < 35221382 then (if q < 35156639 then (q == 35137902) else (if q < 35166567 then (q == 35156639) else (q == 35166567))) else (if q < 35223992 then (q == 35221382) else (if q < 35252161 then (q == 35223992) else (q == 35252161)))) else (if q < 35470086 then (if q < 35345221 then (q == 35325802) else (if q < 35441603 then (q == 35345221) else (q == 35441603))) else (if q < 35486235 then (if q < 35477623 then (q == 35470086) else (q == 35477623)) else (if q < 35566975 then (q == 35486235) else (q == 35566975)))))) else (if q < 36110307 then (if q < 35906141 then (if q < 35656976 then (if q < 35610074 then (q == 35589266) else (if q < 35656333 then (q == 35610074) else (q == 35656333))) else (if q < 35675677 then (q == 35656976) else (if q < 35767976 then (q == 35675677) else (q == 35767976)))) else (if q < 36002504 then (if q < 35922407 then (q == 35906141) else (if q < 35999696 then (q == 35922407) else (q == 35999696))) else (if q < 36024217 then (q == 36002504) else (if q < 36073337 then (q == 36024217) else (q == 36073337))))) else (if q < 36403868 then (if q < 36233770 then (if q < 36111206 then (q == 36110307) else (if q < 36129148 then (q == 36111206) else (q == 36129148))) else (if q < 36338768 then (q == 36233770) else (if q < 36357609 then (q == 36338768) else (q == 36357609)))) else (if q < 36485376 then (if q < 36406478 then (q == 36403868) else (if q < 36434647 then (q == 36406478) else (q == 36434647))) else (if q < 36492913 then (if q < 36490011 then (q == 36485376) else (q == 36490011)) else (if q < 36604556 then (q == 36492913) else (q == 36604556))))))) else (if q < 37673075 then (if q < 37122695 then (if q < 36771752 then (if q < 36669299 then (if q < 36660109 then (q == 36652572) else (if q < 36668721 then (q == 36660109) else (q == 36668721))) else (if q < 36687241 then (q == 36669299) else (if q < 36750039 then (q == 36687241) else (q == 36750039)))) else (if q < 37014892 then (if q < 36857842 then (q == 36771752) else (if q < 36925540 then (q == 36857842) else (q == 36925540))) else (if q < 37104893 then (q == 37014892) else (if q < 37120085 then (q == 37104893) else (q == 37120085))))) else (if q < 37416256 then (if q < 37232911 then (if q < 37123594 then (q == 37122695) else (if q < 37182182 then (q == 37123594) else (q == 37182182))) else (if q < 37240448 then (q == 37232911) else (if q < 37292793 then (q == 37240448) else (q == 37292793)))) else (if q < 37521254 then (if q < 37453226 then (q == 37416256) else (if q < 37505301 then (q == 37453226) else (q == 37505301))) else (if q < 37577065 then (if q < 37533966 then (q == 37521254) else (q == 37533966)) else (if q < 37672497 then (q == 37577065) else (q == 37672497)))))) else (if q < 38200761 then (if q < 37873132 then (if q < 37851785 then (if q < 37681687 then (q == 37673075) else (if q < 37762427 then (q == 37681687) else (q == 37762427))) else (if q < 37869727 then (q == 37851785) else (if q < 37870230 then (q == 37869727) else (q == 37870230)))) else (if q < 38092059 then (if q < 37937928 then (q == 37873132) else (if q < 38040328 then (q == 37937928) else (q == 38040328))) else (if q < 38135158 then (if q < 38108026 then (q == 38092059) else (q == 38108026)) else (if q < 38135375 then (q == 38135158) else (q == 38135375))))) else (if q < 38457002 then (if q < 38305181 then (if q < 38252836 then (q == 38200761) else (if q < 38302571 then (q == 38252836) else (q == 38302571))) else (if q < 38305759 then (q == 38305181) else (if q < 38324600 then (q == 38305759) else (q == 38324600)))) else (if q < 38685463 then (if q < 38568002 then (q == 38457002) else (if q < 38635712 then (q == 38568002) else (q == 38635712))) else (if q < 38855561 then (if q < 38688365 then (q == 38685463) else (q == 38688365)) else (if q < 38864173 then (q == 38855561) else (q == 38864173)))))))) else (if q < 41222960 then (if q < 39904919 then (if q < 39318147 then (if q < 39139151 then (if q < 38981883 then (if q < 38882910 then (q == 38882693) else (if q < 38885520 then (q == 38882910) else (q == 38885520))) else (if q < 39052716 then (q == 38981883) else (if q < 39120414 then (q == 39052716) else (q == 39120414)))) else (if q < 39274545 then (if q < 39203894 then (q == 39139151) else (if q < 39206504 then (q == 39203894) else (q == 39206504))) else (if q < 39315537 then (q == 39274545) else (if q < 39317644 then (q == 39315537) else (q == 39317644))))) else (if q < 39639488 then (if q < 39488245 then (if q < 39383247 then (q == 39318147) else (if q < 39472292 then (q == 39383247) else (q == 39472292))) else (if q < 39539976 then (q == 39488245) else (if q < 39549581 then (q == 39539976) else (q == 39549581)))) else (if q < 39729418 then (if q < 39648678 then (q == 39639488) else (if q < 39700753 then (q == 39648678) else (q == 39700753))) else (if q < 39867949 then (if q < 39750488 then (q == 39729418) else (q == 39750488)) else (if q < 39888653 then (q == 39867949) else (q == 39888653)))))) else (if q < 40587068 then (if q < 40219827 then (if q < 40065179 then (if q < 39954039 then (q == 39904919) else (if q < 39982208 then (q == 39954039) else (q == 39982208))) else (if q < 40216282 then (q == 40065179) else (if q < 40219184 then (q == 40216282) else (q == 40219184)))) else (if q < 40386380 then (if q < 40287511 then (q == 40219827) else (if q < 40330827 then (q == 40287511) else (q == 40330827))) else (if q < 40498023 then (if q < 40388990 then (q == 40386380) else (q == 40388990)) else (if q < 40500633 then (q == 40498023) else (q == 40500633))))) else (if q < 40966719 then (if q < 40652454 then (if q < 40636188 then (q == 40587068) else (if q < 40651811 then (q == 40636188) else (q == 40651811))) else (if q < 40722462 then (q == 40652454) else (if q < 40831164 then (q == 40722462) else (q == 40831164)))) else (if q < 41087405 then (if q < 40969329 then (q == 40966719) else (if q < 40997498 then (q == 40969329) else (q == 40997498))) else (if q < 41164694 then (if q < 41136525 then (q == 41087405) else (q == 41136525)) else (if q < 41215423 then (q == 41164694) else (q == 41215423))))))) else (if q < 42846685 then (if q < 41855644 then (if q < 41469997 then (if q < 41398768 then (if q < 41231572 then (q == 41222960) else (if q < 41334603 then (q == 41231572) else (q == 41334603))) else (if q < 41399346 then (q == 41398768) else (if q < 41401956 then (q == 41399346) else (q == 41401956)))) else (if q < 41745033 then (if q < 41664199 then (q == 41469997) else (if q < 41667744 then (q == 41664199) else (q == 41667744))) else (if q < 41834297 then (q == 41745033) else (if q < 41834940 then (q == 41834297) else (q == 41834940))))) else (if q < 42413737 then (if q < 42183273 then (if q < 41979107 then (q == 41855644) else (if q < 42084105 then (q == 41979107) else (q == 42084105))) else (if q < 42235348 then (q == 42183273) else (if q < 42411734 then (q == 42235348) else (q == 42411734)))) else (if q < 42581832 then (if q < 42414636 then (q == 42413737) else (if q < 42432578 then (q == 42414636) else (q == 42432578))) else (if q < 42603179 then (if q < 42584442 then (q == 42581832) else (q == 42584442)) else (if q < 42670877 then (q == 42603179) else (q == 42670877)))))) else (if q < 43631190 then (if q < 43365759 then (if q < 42868032 then (if q < 42865205 then (q == 42846685) else (if q < 42865422 then (q == 42865205) else (q == 42865422))) else (if q < 43161272 then (q == 42868032) else (if q < 43198563 then (q == 43161272) else (q == 43198563)))) else (if q < 43427024 then (if q < 43418412 then (q == 43365759) else (if q < 43426125 then (q == 43418412) else (q == 43426125))) else (if q < 43596223 then (if q < 43594220 then (q == 43427024) else (q == 43594220)) else (if q < 43615567 then (q == 43596223) else (q == 43615567))))) else (if q < 44051096 then (if q < 43880495 then (if q < 43683265 then (q == 43631190) else (if q < 43837396 then (q == 43683265) else (q == 43837396))) else (if q < 43946098 then (q == 43880495) else (if q < 44047691 then (q == 43946098) else (q == 44047691)))) else (if q < 44270023 then (if q < 44173660 then (q == 44051096) else (if q < 44202339 then (q == 44173660) else (q == 44202339))) else (if q < 44343758 then (if q < 44313339 then (q == 44270023) else (q == 44313339)) else (if q < 44378725 then (q == 44343758) else (q == 44378725))))))))) else (if q < 52318615 then (if q < 48486703 then (if q < 46140651 then (if q < 45393116 then (if q < 44949231 then (if q < 44628030 then (if q < 44608611 then (q == 44430800) else (if q < 44609189 then (q == 44608611) else (q == 44609189))) else (if q < 44760432 then (q == 44628030) else (if q < 44813676 then (q == 44760432) else (q == 44813676)))) else (if q < 45063484 then (if q < 44951841 then (q == 44949231) else (if q < 45060874 then (q == 44951841) else (q == 45060874))) else (if q < 45285313 then (q == 45063484) else (if q < 45356146 then (q == 45285313) else (q == 45356146))))) else (if q < 45650256 then (if q < 45509934 then (if q < 45394015 then (q == 45393116) else (if q < 45452509 then (q == 45394015) else (q == 45452509))) else (if q < 45561211 then (q == 45509934) else (if q < 45621577 then (q == 45561211) else (q == 45621577)))) else (if q < 45791675 then (if q < 45699376 then (q == 45650256) else (if q < 45727545 then (q == 45699376) else (q == 45727545))) else (if q < 45961619 then (if q < 45942918 then (q == 45791675) else (q == 45942918)) else (if q < 46032848 then (q == 45961619) else (q == 46032848)))))) else (if q < 47390835 then (if q < 46692420 then (if q < 46397148 then (if q < 46208349 then (q == 46140651) else (if q < 46257469 then (q == 46208349) else (q == 46257469))) else (if q < 46397791 then (q == 46397148) else (if q < 46575602 then (q == 46397791) else (q == 46575602)))) else (if q < 47143784 then (if q < 46804063 then (q == 46692420) else (if q < 46955884 then (q == 46804063) else (q == 46955884))) else (if q < 47147293 then (if q < 47144683 then (q == 47143784) else (q == 47144683)) else (if q < 47323137 then (q == 47147293) else (q == 47323137))))) else (if q < 47928610 then (if q < 47476925 then (if q < 47409536 then (q == 47390835) else (if q < 47439955 then (q == 47409536) else (q == 47439955))) else (if q < 47588568 then (q == 47476925) else (if q < 47705386 then (q == 47588568) else (q == 47705386)))) else (if q < 48157071 then (if q < 48138370 then (q == 47928610) else (if q < 48156172 then (q == 48138370) else (q == 48156172))) else (if q < 48224460 then (if q < 48159074 then (q == 48157071) else (q == 48159074)) else (if q < 48326270 then (q == 48224460) else (q == 48326270))))))) else (if q < 50351624 then (if q < 49376527 then (if q < 48887872 then (if q < 48610542 then (if q < 48489313 then (q == 48486703) else (if q < 48591701 then (q == 48489313) else (q == 48591701))) else (if q < 48659411 then (q == 48610542) else (if q < 48771054 then (q == 48659411) else (q == 48771054)))) else (if q < 49236848 then (if q < 48906609 then (q == 48887872) else (if q < 49171462 then (q == 48906609) else (q == 49171462))) else (if q < 49338658 then (q == 49236848) else (if q < 49339236 then (q == 49338658) else (q == 49339236))))) else (if q < 49774187 then (if q < 49669189 then (if q < 49406946 then (q == 49376527) else (if q < 49604089 then (q == 49406946) else (q == 49604089))) else (if q < 49671799 then (q == 49669189) else (if q < 49672377 then (q == 49671799) else (q == 49672377)))) else (if q < 50015360 then (if q < 49918997 then (q == 49774187) else (if q < 49934620 then (q == 49918997) else (q == 49934620))) else (if q < 50124062 then (if q < 50123163 then (q == 50015360) else (q == 50123163)) else (if q < 50239981 then (q == 50124062) else (q == 50239981)))))) else (if q < 51305649 then (if q < 50684765 then (if q < 50505769 then (if q < 50354526 then (q == 50351624) else (if q < 50419334 then (q == 50354526) else (q == 50419334))) else (if q < 50521722 then (q == 50505769) else (if q < 50682155 then (q == 50521722) else (q == 50682155)))) else (if q < 50938396 then (if q < 50786575 then (q == 50684765) else (if q < 50854863 then (q == 50786575) else (q == 50854863))) else (if q < 51138453 then (if q < 51117106 then (q == 50938396) else (q == 51117106)) else (if q < 51255271 then (q == 51138453) else (q == 51255271))))) else (if q < 51864641 then (if q < 51534110 then (if q < 51366914 then (q == 51305649) else (if q < 51422467 then (q == 51366914) else (q == 51422467))) else (if q < 51571080 then (q == 51534110) else (if q < 51687898 then (q == 51571080) else (q == 51687898)))) else (if q < 51953686 then (if q < 51867251 then (q == 51864641) else (if q < 51885988 then (q == 51867251) else (q == 51885988))) else (if q < 52120882 then (if q < 52002806 then (q == 51953686) else (q == 52002806)) else (if q < 52206972 then (q == 52120882) else (q == 52206972)))))))) else (if q < 59056996 then (if q < 55084573 then (if q < 53617919 then (if q < 53219360 then (if q < 52753566 then (if q < 52435433 then (q == 52318615) else (if q < 52701221 then (q == 52435433) else (q == 52701221))) else (if q < 52870384 then (q == 52753566) else (if q < 52889121 then (q == 52870384) else (q == 52889121)))) else (if q < 53389458 then (if q < 53222262 then (q == 53219360) else (if q < 53333905 then (q == 53222262) else (q == 53333905))) else (if q < 53450723 then (q == 53389458) else (if q < 53501101 then (q == 53450723) else (q == 53501101))))) else (if q < 54337038 then (if q < 53969797 then (if q < 53654889 then (q == 53617919) else (if q < 53901509 then (q == 53654889) else (q == 53901509))) else (if q < 54232040 then (q == 53969797) else (if q < 54234650 then (q == 54232040) else (q == 54234650)))) else (if q < 54664667 then (if q < 54401846 then (q == 54337038) else (if q < 54402424 then (q == 54401846) else (q == 54402424))) else (if q < 54837375 then (if q < 54667277 then (q == 54664667) else (q == 54667277)) else (if q < 54982185 then (q == 54837375) else (q == 54982185)))))) else (if q < 56430102 then (if q < 55847153 then (if q < 55417714 then (if q < 55349426 then (q == 55084573) else (if q < 55414812 then (q == 55349426) else (q == 55414812))) else (if q < 55584910 then (q == 55417714) else (if q < 55679957 then (q == 55584910) else (q == 55679957)))) else (if q < 55985318 then (if q < 55849763 then (q == 55847153) else (if q < 55868500 then (q == 55849763) else (q == 55868500))) else (if q < 56426593 then (if q < 56096961 then (q == 55985318) else (q == 56096961)) else (if q < 56427492 then (q == 56426593) else (q == 56427492))))) else (if q < 57874510 then (if q < 57316417 then (if q < 56597298 then (q == 56430102) else (if q < 56683733 then (q == 56597298) else (q == 56683733))) else (if q < 57433235 then (q == 57316417) else (if q < 57609079 then (q == 57433235) else (q == 57609079)))) else (if q < 58180770 then (if q < 57952309 then (q == 57874510) else (if q < 58063952 then (q == 57952309) else (q == 58063952))) else (if q < 58622045 then (if q < 58510402 then (q == 58180770) else (q == 58510402)) else (if q < 58964697 then (q == 58622045) else (q == 58964697))))))) else (if q < 63787043 then (if q < 61140805 then (if q < 60147761 then (if q < 59692888 then (if q < 59400226 then (q == 59056996) else (if q < 59522790 then (q == 59400226) else (q == 59522790))) else (if q < 59804531 then (q == 59692888) else (if q < 59958319 then (q == 59804531) else (q == 59958319)))) else (if q < 60705276 then (if q < 60410004 then (q == 60147761) else (if q < 60412614 then (q == 60410004) else (q == 60412614))) else (if q < 60705854 then (q == 60705276) else (if q < 60970707 then (q == 60705854) else (q == 60970707))))) else (if q < 62171930 then (if q < 61718242 then (if q < 61160149 then (q == 61140805) else (if q < 61489781 then (q == 61160149) else (q == 61489781))) else (if q < 61888340 then (q == 61718242) else (if q < 62153193 then (q == 61888340) else (q == 62153193)))) else (if q < 62900728 then (if q < 62604557 then (q == 62171930) else (if q < 62672267 then (q == 62604557) else (q == 62672267))) else (if q < 63619847 then (if q < 62937698 then (q == 62900728) else (q == 62937698)) else (if q < 63685233 then (q == 63619847) else (q == 63685233)))))) else (if q < 67235118 then (if q < 65268127 then (if q < 64367382 then (if q < 64120184 then (q == 63787043) else (if q < 64255739 then (q == 64120184) else (q == 64255739))) else (if q < 64688366 then (q == 64367382) else (if q < 64867719 then (q == 64688366) else (q == 64867719)))) else (if q < 65870852 then (if q < 65700754 then (q == 65268127) else (if q < 65703656 then (q == 65700754) else (q == 65703656))) else (if q < 66716044 then (if q < 66451191 then (q == 65870852) else (q == 66451191)) else (if q < 66883240 then (q == 66716044) else (q == 66883240))))) else (if q < 69430570 then (if q < 68349894 then (if q < 67463579 then (q == 67235118) else (if q < 67667745 then (q == 67463579) else (q == 67667745))) else (if q < 68683035 then (q == 68349894) else (if q < 68850231 then (q == 68683035) else (q == 68850231)))) else (if q < 73413082 then (if q < 70433703 then (q == 69430570) else (if q < 71446091 then (q == 70433703) else (q == 71446091))) else (if q < 75153661 then (if q < 73971175 then (q == 73413082) else (q == 73971175)) else (if q < 79716512 then (q == 75153661) else (q == 79716512))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 249254322 34593632 hit4) (upCost.drop 0) 4 63173529 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 32) 3 79716512 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 32) 2 57327223 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 31) 3 79716512 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 32) 3 79716512 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 32) 3 79716512 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 31) 2 57349142 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 30) 3 79716512 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 31) 3 79716512 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 31) 3 79716512 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 30) 2 57361586 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 29) 3 79716512 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 30) 3 79716512 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 30) 3 79716512 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 29) 2 57405552 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 28) 3 79716512 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 29) 3 79716512 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 29) 3 79716512 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 28) 2 57441003 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 27) 3 79716512 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 28) 3 79716512 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 28) 3 79716512 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 27) 2 57504686 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 26) 3 79716512 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 27) 3 79716512 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 27) 3 79716512 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 26) 2 57612132 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 25) 3 79716512 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 26) 3 79716512 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 26) 3 79716512 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 25) 2 57676845 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 24) 3 79716512 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 25) 3 79716512 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 25) 3 79716512 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 24) 2 57712222 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 23) 3 79716512 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 24) 3 79716512 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 24) 3 79716512 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 23) 2 57789425 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 22) 3 79716512 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 23) 3 79716512 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 23) 3 79716512 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 22) 2 57831419 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 21) 3 79716512 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 22) 3 79716512 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 22) 3 79716512 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 21) 2 57922624 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 20) 3 79716512 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 21) 3 79716512 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 21) 3 79716512 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 20) 2 58327196 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 19) 3 79716512 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 20) 3 79716512 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 20) 3 79716512 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 19) 2 58470343 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 18) 3 79716512 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 19) 3 79716512 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 19) 3 79716512 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 18) 2 58711074 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 17) 3 79716512 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 18) 3 79716512 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 18) 3 79716512 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 17) 2 58798681 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 16) 3 79716512 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 17) 3 79716512 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 17) 3 79716512 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 16) 2 59296945 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 15) 3 79716512 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 16) 3 79716512 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 16) 3 79716512 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 15) 2 59409450 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 14) 3 79716512 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 15) 3 79716512 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 15) 3 79716512 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 14) 2 59774815 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 13) 3 79716512 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 14) 3 79716512 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 14) 3 79716512 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 13) 2 60184559 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 12) 3 79716512 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 3 79716512 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 3 79716512 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 13) 2 60484078 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 13) 1 40952125 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 12) 2 60484078 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 60484078 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 60484078 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 11) 3 79716512 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 3 79716512 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 3 79716512 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 13) 2 60975531 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 13) 1 41443578 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 12) 2 60975531 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 60975531 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 60975531 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 12) 1 41743097 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 11) 2 60975531 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 60975531 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 60975531 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 10) 3 79716512 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 3 79716512 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 3 79716512 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 13) 2 61520867 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 13) 1 41988914 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 12) 2 61520867 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 61520867 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 61520867 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 12) 1 42288433 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 11) 2 61520867 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 61520867 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 61520867 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 11) 1 42779886 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 10) 2 61520867 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 61520867 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 61520867 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 9) 3 79716512 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 3 79716512 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 3 79716512 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 13) 2 61715273 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 13) 1 42183320 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 12) 2 61715273 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 61715273 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 61715273 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 12) 1 42482839 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 11) 2 61715273 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 61715273 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 61715273 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 11) 1 42974292 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 10) 2 61715273 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 61715273 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 61715273 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 10) 1 43519628 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 9) 2 61715273 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 61715273 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 61715273 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 8) 3 79716512 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 3 79716512 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 3 79716512 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 13) 2 62788524 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 13) 1 43256571 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 12) 2 62788524 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 62788524 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 62788524 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 12) 1 43556090 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 11) 2 62788524 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 62788524 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 62788524 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 11) 1 44047543 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 10) 2 62788524 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 62788524 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 62788524 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 10) 1 44592879 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 9) 2 62788524 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 62788524 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 62788524 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 9) 1 44787285 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 8) 2 62788524 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 62788524 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 62788524 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 7) 3 79716512 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 3 79716512 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 3 79716512 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 13) 2 63024460 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 13) 1 43492507 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 12) 2 63024460 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 63024460 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 63024460 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 12) 1 43792026 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 11) 2 63024460 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 63024460 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 63024460 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 11) 1 44283479 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 10) 2 63024460 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 63024460 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 63024460 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 10) 1 44828815 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 9) 2 63024460 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 63024460 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 63024460 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 9) 1 45023221 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 8) 2 63024460 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 63024460 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 63024460 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 8) 1 46096472 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 7) 2 63024460 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 63024460 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 63024460 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 6) 3 79716512 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 3 79716512 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 3 79716512 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 13) 2 63518837 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 13) 1 43986884 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 12) 2 63518837 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 63518837 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 63518837 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 12) 1 44286403 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 11) 2 63518837 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 63518837 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 63518837 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 11) 1 44777856 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 10) 2 63518837 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 63518837 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 63518837 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 10) 1 45323192 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 9) 2 63518837 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 63518837 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 63518837 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 9) 1 45517598 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 8) 2 63518837 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 63518837 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 63518837 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 8) 1 46590849 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 7) 2 63518837 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 63518837 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 63518837 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 7) 1 46826785 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 6) 2 63518837 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 63518837 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 63518837 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 5) 3 79716512 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 3 79716512 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 3 79716512 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 13) 2 63777590 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 13) 1 44245637 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 12) 2 63777590 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 63777590 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 63777590 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 12) 1 44545156 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 11) 2 63777590 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 63777590 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 63777590 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 11) 1 45036609 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 10) 2 63777590 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 63777590 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 63777590 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 10) 1 45581945 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 9) 2 63777590 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 63777590 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 63777590 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 9) 1 45776351 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 8) 2 63777590 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 63777590 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 63777590 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 8) 1 46849602 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 7) 2 63777590 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 63777590 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 63777590 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 7) 1 47085538 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 6) 2 63777590 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 63777590 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 63777590 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 6) 1 47579915 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 5) 2 63777590 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 63777590 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 63777590 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 4) 3 79716512 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 3 79716512 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 3 79716512 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 13) 2 65502091 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 13) 1 45970138 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 12) 2 65502091 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 65502091 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 65502091 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 12) 1 46269657 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 11) 2 65502091 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 65502091 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 65502091 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 11) 1 46761110 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 10) 2 65502091 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 65502091 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 65502091 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 10) 1 47306446 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 9) 2 65502091 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 65502091 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 65502091 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 9) 1 47500852 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 8) 2 65502091 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 65502091 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 65502091 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 8) 1 48574103 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 7) 2 65502091 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 65502091 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 65502091 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 7) 1 48810039 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 6) 2 65502091 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 65502091 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 65502091 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 6) 1 49304416 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 5) 2 65502091 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 65502091 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 65502091 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 5) 1 49563169 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 4) 2 65502091 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 65502091 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 65502091 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 3) 3 79716512 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 3 79716512 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 3 79716512 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 13) 2 67547316 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 13) 1 48015363 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 12) 2 67547316 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 67547316 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 67547316 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 12) 1 48314882 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 11) 2 67547316 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 67547316 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 67547316 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 11) 1 48806335 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 10) 2 67547316 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 67547316 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 67547316 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 10) 1 49351671 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 9) 2 67547316 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 67547316 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 67547316 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 9) 1 49546077 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 8) 2 67547316 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 67547316 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 67547316 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 8) 1 50619328 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 7) 2 67547316 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 67547316 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 67547316 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 7) 1 50855264 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 6) 2 67547316 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 67547316 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 67547316 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 6) 1 51349641 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 5) 2 67547316 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 67547316 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 67547316 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 5) 1 51608394 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 4) 2 67547316 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 67547316 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 67547316 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 4) 1 53332895 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 3) 2 67547316 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 67547316 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 67547316 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 2) 3 79716512 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 3 79716512 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 3 79716512 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 13) 2 68306751 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 13) 1 48774798 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 12) 2 68306751 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 68306751 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 68306751 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 12) 1 49074317 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 11) 2 68306751 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 68306751 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 68306751 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 11) 1 49565770 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 10) 2 68306751 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 68306751 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 68306751 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 10) 1 50111106 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 9) 2 68306751 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 68306751 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 68306751 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 9) 1 50305512 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 8) 2 68306751 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 68306751 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 68306751 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 8) 1 51378763 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 7) 2 68306751 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 68306751 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 68306751 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 7) 1 51614699 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 6) 2 68306751 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 68306751 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 68306751 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 6) 1 52109076 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 5) 2 68306751 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 68306751 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 68306751 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 5) 1 52367829 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 4) 2 68306751 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 68306751 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 68306751 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 4) 1 54092330 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 3) 2 68306751 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 68306751 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 68306751 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 3) 1 56137555 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 2) 2 68306751 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 68306751 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 68306751 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 1) 3 79716512 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 3 79716512 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 3 79716512 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 13) 2 68701837 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 13) 1 49169884 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 12) 2 68701837 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 68701837 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 12) 1 49469403 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 11) 2 68701837 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 68701837 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 11) 1 49960856 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 10) 2 68701837 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 68701837 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 10) 1 50506192 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 9) 2 68701837 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 68701837 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 9) 1 50700598 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 8) 2 68701837 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 68701837 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 8) 1 51773849 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 7) 2 68701837 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 68701837 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 7) 1 52009785 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 6) 2 68701837 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 68701837 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 6) 1 52504162 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 5) 2 68701837 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 68701837 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 5) 1 52762915 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 4) 2 68701837 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 68701837 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 4) 1 54487416 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 3) 2 68701837 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 68701837 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 3) 1 56532641 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 2) 2 68701837 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 68701837 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 2) 1 57292076 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 1) 2 68701837 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 2 68701837 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 2 68701837 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 79716512 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 1) 3 79716512 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 1) 3 79716512 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249254322 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249254322 97767161 3 4 34593632 18050649 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := SparseExchangePoints.answer
