import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def queries : List ℕ := [300826816,301448189,305397408,305724604,308450574,309558226,313874798,317820142,319283240,319721795,320643716,322339319]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+83277851 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 40482077 then (if q < 34452924 then (if q < 31948363 then (if q < 30978894 then (if q < 30458378 then (if q < 30235808 then (if q < 30193525 then (if q < 30137977 then (if q < 30109376 then (q == 30106766) else (if q < 30136352 then (q == 30109376) else (q == 30136352))) else (if q < 30162196 then (q == 30137977) else (if q < 30185755 then (q == 30162196) else (q == 30185755)))) else (if q < 30211764 then (if q < 30196135 then (q == 30193525) else (if q < 30204640 then (q == 30196135) else (q == 30204640))) else (if q < 30224304 then (q == 30211764) else (if q < 30231359 then (q == 30224304) else (q == 30231359))))) else (if q < 30344510 then (if q < 30254795 then (if q < 30238896 then (q == 30235808) else (if q < 30239485 then (q == 30238896) else (q == 30239485))) else (if q < 30296736 then (q == 30254795) else (if q < 30303216 then (q == 30296736) else (q == 30303216)))) else (if q < 30363007 then (if q < 30350539 then (q == 30344510) else (if q < 30353530 then (q == 30350539) else (q == 30353530))) else (if q < 30390657 then (q == 30363007) else (if q < 30422898 then (q == 30390657) else (q == 30422898)))))) else (if q < 30678040 then (if q < 30544788 then (if q < 30470412 then (if q < 30465173 then (q == 30458378) else (if q < 30466883 then (q == 30465173) else (q == 30466883))) else (if q < 30500446 then (q == 30470412) else (if q < 30529607 then (q == 30500446) else (q == 30529607)))) else (if q < 30587887 then (if q < 30566775 then (q == 30544788) else (if q < 30581991 then (q == 30566775) else (q == 30581991))) else (if q < 30600751 then (q == 30587887) else (if q < 30675477 then (q == 30600751) else (q == 30675477))))) else (if q < 30894550 then (if q < 30773869 then (if q < 30738745 then (q == 30678040) else (if q < 30760969 then (q == 30738745) else (q == 30760969))) else (if q < 30829212 then (q == 30773869) else (if q < 30883887 then (q == 30829212) else (q == 30883887)))) else (if q < 30933290 then (if q < 30909088 then (q == 30894550) else (if q < 30909731 then (q == 30909088) else (q == 30909731))) else (if q < 30935900 then (q == 30933290) else (if q < 30971839 then (q == 30935900) else (q == 30971839))))))) else (if q < 31363308 then (if q < 31112509 then (if q < 31026442 then (if q < 30995043 then (if q < 30983343 then (q == 30978894) else (if q < 30986431 then (q == 30983343) else (q == 30986431))) else (if q < 30995691 then (q == 30995043) else (if q < 31020731 then (q == 30995691) else (q == 31020731)))) else (if q < 31044271 then (if q < 31036112 then (q == 31026442) else (if q < 31038722 then (q == 31036112) else (q == 31038722))) else (if q < 31057184 then (q == 31044271) else (if q < 31101065 then (q == 31057184) else (q == 31101065))))) else (if q < 31251284 then (if q < 31214418 then (if q < 31157729 then (q == 31112509) else (if q < 31205913 then (q == 31157729) else (q == 31205913))) else (if q < 31217028 then (q == 31214418) else (if q < 31224152 then (q == 31217028) else (q == 31224152)))) else (if q < 31319416 then (if q < 31266431 then (q == 31251284) else (if q < 31314310 then (q == 31266431) else (q == 31314310))) else (if q < 31347643 then (q == 31319416) else (if q < 31348286 then (q == 31347643) else (q == 31348286)))))) else (if q < 31659384 then (if q < 31554683 then (if q < 31459286 then (if q < 31365918 then (q == 31363308) else (if q < 31448514 then (q == 31365918) else (q == 31448514))) else (if q < 31470659 then (q == 31459286) else (if q < 31522672 then (q == 31470659) else (q == 31522672)))) else (if q < 31641442 then (if q < 31599961 then (q == 31554683) else (if q < 31619115 then (q == 31599961) else (q == 31619115))) else (if q < 31656623 then (q == 31641442) else (if q < 31659233 then (q == 31656623) else (q == 31659233))))) else (if q < 31804719 then (if q < 31751133 then (if q < 31687402 then (q == 31659384) else (if q < 31743226 then (q == 31687402) else (q == 31743226))) else (if q < 31759172 then (q == 31751133) else (if q < 31786257 then (q == 31759172) else (q == 31786257)))) else (if q < 31870815 then (if q < 31810924 then (q == 31804719) else (if q < 31860044 then (q == 31810924) else (q == 31860044))) else (if q < 31905264 then (if q < 31881358 then (q == 31870815) else (q == 31881358)) else (if q < 31921476 then (q == 31905264) else (q == 31921476)))))))) else (if q < 33104540 then (if q < 32492188 then (if q < 32270207 then (if q < 32113453 then (if q < 32095178 then (if q < 31992705 then (q == 31948363) else (if q < 31998819 then (q == 31992705) else (q == 31998819))) else (if q < 32097788 then (q == 32095178) else (if q < 32103343 then (q == 32097788) else (q == 32103343)))) else (if q < 32220161 then (if q < 32125957 then (q == 32113453) else (if q < 32196049 then (q == 32125957) else (q == 32196049))) else (if q < 32221786 then (q == 32220161) else (if q < 32269564 then (q == 32221786) else (q == 32269564))))) else (if q < 32425369 then (if q < 32360031 then (if q < 32331804 then (q == 32270207) else (if q < 32357648 then (q == 32331804) else (q == 32357648))) else (if q < 32380545 then (q == 32360031) else (if q < 32381207 then (q == 32380545) else (q == 32381207)))) else (if q < 32434937 then (if q < 32431260 then (q == 32425369) else (if q < 32434348 then (q == 32431260) else (q == 32434348))) else (if q < 32437403 then (q == 32434937) else (if q < 32484029 then (q == 32437403) else (q == 32484029)))))) else (if q < 32811225 then (if q < 32631503 then (if q < 32554221 then (if q < 32506707 then (q == 32492188) else (if q < 32548982 then (q == 32506707) else (q == 32548982))) else (if q < 32558459 then (q == 32554221) else (if q < 32628893 then (q == 32558459) else (q == 32628893)))) else (if q < 32669011 then (if q < 32653830 then (q == 32631503) else (if q < 32662335 then (q == 32653830) else (q == 32662335))) else (if q < 32771560 then (q == 32669011) else (if q < 32796203 then (q == 32771560) else (q == 32796203))))) else (if q < 32967696 then (if q < 32873492 then (if q < 32850878 then (q == 32811225) else (if q < 32853332 then (q == 32850878) else (q == 32853332))) else (if q < 32918576 then (q == 32873492) else (if q < 32962034 then (q == 32918576) else (q == 32962034)))) else (if q < 33047878 then (if q < 33017099 then (q == 32967696) else (if q < 33019709 then (q == 33017099) else (q == 33019709))) else (if q < 33064202 then (q == 33047878) else (if q < 33079500 then (q == 33064202) else (q == 33079500))))))) else (if q < 33600867 then (if q < 33295564 then (if q < 33191143 then (if q < 33122482 then (if q < 33107301 then (q == 33104540) else (if q < 33107566 then (q == 33107301) else (q == 33107566))) else (if q < 33128080 then (q == 33122482) else (if q < 33172904 then (q == 33128080) else (q == 33172904)))) else (if q < 33234174 then (if q < 33218275 then (q == 33191143) else (if q < 33231564 then (q == 33218275) else (q == 33231564))) else (if q < 33252636 then (q == 33234174) else (if q < 33281952 then (q == 33252636) else (q == 33281952))))) else (if q < 33446736 then (if q < 33392933 then (if q < 33307961 then (q == 33295564) else (if q < 33353181 then (q == 33307961) else (q == 33353181))) else (if q < 33403368 then (q == 33392933) else (if q < 33440536 then (q == 33403368) else (q == 33440536)))) else (if q < 33558760 then (if q < 33519095 then (q == 33446736) else (if q < 33543095 then (q == 33519095) else (q == 33543095))) else (if q < 33561037 then (q == 33558760) else (if q < 33561370 then (q == 33561037) else (q == 33561370)))))) else (if q < 34076810 then (if q < 33854836 then (if q < 33718124 then (if q < 33643966 then (q == 33600867) else (if q < 33666111 then (q == 33643966) else (q == 33666111))) else (if q < 33795413 then (q == 33718124) else (if q < 33827035 then (q == 33795413) else (q == 33827035)))) else (if q < 33965167 then (if q < 33888467 then (q == 33854836) else (if q < 33954624 then (q == 33888467) else (q == 33954624))) else (if q < 33965810 then (q == 33965167) else (if q < 34029487 then (q == 33965810) else (q == 34029487))))) else (if q < 34188071 then (if q < 34116928 then (if q < 34089278 then (q == 34076810) else (if q < 34091888 then (q == 34089278) else (q == 34091888))) else (if q < 34140468 then (q == 34116928) else (if q < 34187152 then (q == 34140468) else (q == 34187152)))) else (if q < 34327022 then (if q < 34245955 then (q == 34188071) else (if q < 34298795 then (q == 34245955) else (q == 34298795))) else (if q < 34415613 then (if q < 34405410 then (q == 34327022) else (q == 34405410)) else (if q < 34415756 then (q == 34415613) else (q == 34415756))))))))) else (if q < 37222235 then (if q < 35725090 then (if q < 35002528 then (if q < 34712702 then (if q < 34555483 then (if q < 34512119 then (if q < 34465016 then (q == 34452924) else (if q < 34482958 then (q == 34465016) else (q == 34482958))) else (if q < 34521212 then (q == 34512119) else (if q < 34527300 then (q == 34521212) else (q == 34527300)))) else (if q < 34575997 then (if q < 34570399 then (q == 34555483) else (if q < 34573151 then (q == 34570399) else (q == 34573151))) else (if q < 34620821 then (q == 34575997) else (if q < 34636002 then (q == 34620821) else (q == 34636002))))) else (if q < 34866466 then (if q < 34743481 then (if q < 34715312 then (q == 34712702) else (if q < 34738551 then (q == 34715312) else (q == 34738551))) else (if q < 34783455 then (q == 34743481) else (if q < 34839423 then (q == 34783455) else (q == 34839423)))) else (if q < 34967012 then (if q < 34934687 then (q == 34866466) else (if q < 34965855 then (q == 34934687) else (q == 34965855))) else (if q < 34977555 then (q == 34967012) else (if q < 34993490 then (q == 34977555) else (q == 34993490)))))) else (if q < 35317934 then (if q < 35199540 then (if q < 35048784 then (if q < 35008954 then (q == 35002528) else (if q < 35026783 then (q == 35008954) else (q == 35026783))) else (if q < 35074557 then (q == 35048784) else (if q < 35196930 then (q == 35074557) else (q == 35196930)))) else (if q < 35259654 then (if q < 35200459 then (q == 35199540) else (if q < 35248943 then (q == 35200459) else (q == 35248943))) else (if q < 35274952 then (q == 35259654) else (if q < 35305021 then (q == 35274952) else (q == 35305021))))) else (if q < 35491016 then (if q < 35413727 then (if q < 35320686 then (q == 35317934) else (if q < 35359924 then (q == 35320686) else (q == 35359924))) else (if q < 35477404 then (q == 35413727) else (if q < 35486086 then (q == 35477404) else (q == 35486086)))) else (if q < 35537195 then (if q < 35530990 then (q == 35491016) else (if q < 35533600 then (q == 35530990) else (q == 35533600))) else (if q < 35588385 then (q == 35537195) else (if q < 35635988 then (q == 35588385) else (q == 35635988))))))) else (if q < 36441407 then (if q < 36107459 then (if q < 35887776 then (if q < 35787231 then (if q < 35750063 then (q == 35725090) else (if q < 35756489 then (q == 35750063) else (q == 35756489))) else (if q < 35853327 then (q == 35787231) else (if q < 35878854 then (q == 35853327) else (q == 35878854)))) else (if q < 35975217 then (if q < 35930875 then (q == 35887776) else (if q < 35947075 then (q == 35930875) else (q == 35947075))) else (if q < 35996478 then (q == 35975217) else (if q < 36083919 then (q == 35996478) else (q == 36083919))))) else (if q < 36317409 then (if q < 36226942 then (if q < 36160619 then (q == 36107459) else (if q < 36178561 then (q == 36160619) else (q == 36178561))) else (if q < 36284730 then (q == 36226942) else (if q < 36287340 then (q == 36284730) else (q == 36287340)))) else (if q < 36382747 then (if q < 36329764 then (q == 36317409) else (if q < 36382604 then (q == 36329764) else (q == 36382604))) else (if q < 36413772 then (q == 36382747) else (if q < 36419915 then (q == 36413772) else (q == 36419915)))))) else (if q < 36722752 then (if q < 36536733 then (if q < 36489219 then (if q < 36465626 then (q == 36441407) else (if q < 36474700 then (q == 36465626) else (q == 36474700))) else (if q < 36499565 then (q == 36489219) else (if q < 36522474 then (q == 36499565) else (q == 36522474)))) else (if q < 36648376 then (if q < 36600862 then (q == 36536733) else (if q < 36644847 then (q == 36600862) else (q == 36644847))) else (if q < 36656960 then (q == 36648376) else (if q < 36678410 then (q == 36656960) else (q == 36678410))))) else (if q < 37077299 then (if q < 36934003 then (if q < 36768603 then (q == 36722752) else (if q < 36904181 then (q == 36768603) else (q == 36904181))) else (if q < 36944546 then (q == 36934003) else (if q < 36978907 then (q == 36944546) else (q == 36978907)))) else (if q < 37167450 then (if q < 37110592 then (q == 37077299) else (if q < 37161307 then (q == 37110592) else (q == 37161307))) else (if q < 37197980 then (if q < 37173007 then (q == 37167450) else (q == 37173007)) else (if q < 37213161 then (q == 37197980) else (q == 37213161)))))))) else (if q < 38949524 then (if q < 37982683 then (if q < 37501607 then (if q < 37342152 then (if q < 37284268 then (if q < 37235148 then (q == 37222235) else (if q < 37239330 then (q == 37235148) else (q == 37239330))) else (if q < 37299121 then (q == 37284268) else (if q < 37335693 then (q == 37299121) else (q == 37335693)))) else (if q < 37394992 then (if q < 37385880 then (q == 37342152) else (if q < 37392382 then (q == 37385880) else (q == 37392382))) else (if q < 37404495 then (q == 37394992) else (if q < 37444395 then (q == 37404495) else (q == 37444395))))) else (if q < 37692081 then (if q < 37626478 then (if q < 37555376 then (q == 37501607) else (if q < 37583379 then (q == 37555376) else (q == 37583379))) else (if q < 37651716 then (q == 37626478) else (if q < 37669348 then (q == 37651716) else (q == 37669348)))) else (if q < 37922545 then (if q < 37826102 then (q == 37692081) else (if q < 37845845 then (q == 37826102) else (q == 37845845))) else (if q < 37937136 then (q == 37922545) else (if q < 37962663 then (q == 37937136) else (q == 37962663)))))) else (if q < 38466556 then (if q < 38284400 then (if q < 38089687 then (if q < 38046656 then (q == 37982683) else (if q < 38083228 then (q == 38046656) else (q == 38083228))) else (if q < 38122980 then (q == 38089687) else (if q < 38133415 then (q == 38122980) else (q == 38133415)))) else (if q < 38401218 then (if q < 38374013 then (q == 38284400) else (if q < 38398268 then (q == 38374013) else (q == 38398268))) else (if q < 38406773 then (q == 38401218) else (if q < 38416883 then (q == 38406773) else (q == 38416883))))) else (if q < 38661078 then (if q < 38558509 then (if q < 38503724 then (q == 38466556) else (if q < 38525216 then (q == 38503724) else (q == 38525216))) else (if q < 38573637 then (q == 38558509) else (if q < 38615367 then (q == 38573637) else (q == 38615367)))) else (if q < 38732185 then (if q < 38684671 then (q == 38661078) else (if q < 38728799 then (q == 38684671) else (q == 38728799))) else (if q < 38852412 then (if q < 38848978 then (q == 38732185) else (q == 38848978)) else (if q < 38934933 then (q == 38852412) else (q == 38934933))))))) else (if q < 39581332 then (if q < 39309143 then (if q < 39154308 then (if q < 39099633 then (if q < 38976002 then (q == 38949524) else (if q < 39031296 then (q == 38976002) else (q == 39031296))) else (if q < 39139998 then (q == 39099633) else (if q < 39145803 then (q == 39139998) else (q == 39145803)))) else (if q < 39287533 then (if q < 39206321 then (q == 39154308) else (if q < 39251259 then (q == 39206321) else (q == 39251259))) else (if q < 39303198 then (q == 39287533) else (if q < 39306044 then (q == 39303198) else (q == 39306044))))) else (if q < 39494573 then (if q < 39468598 then (if q < 39323139 then (q == 39309143) else (if q < 39382930 then (q == 39323139) else (q == 39382930))) else (if q < 39476334 then (q == 39468598) else (if q < 39478944 then (q == 39476334) else (q == 39478944)))) else (if q < 39521705 then (if q < 39513502 then (q == 39494573) else (if q < 39516112 then (q == 39513502) else (q == 39516112))) else (if q < 39537604 then (q == 39521705) else (if q < 39570897 then (q == 39537604) else (q == 39570897)))))) else (if q < 40089971 then (if q < 39861366 then (if q < 39697059 then (if q < 39596513 then (q == 39581332) else (if q < 39636339 then (q == 39596513) else (q == 39636339))) else (if q < 39732575 then (q == 39697059) else (if q < 39778831 then (q == 39732575) else (q == 39778831)))) else (if q < 40021554 then (if q < 39864800 then (q == 39861366) else (if q < 39929654 then (q == 39864800) else (q == 39929654))) else (if q < 40035068 then (q == 40021554) else (if q < 40056678 then (q == 40035068) else (q == 40056678))))) else (if q < 40299921 then (if q < 40209454 then (if q < 40130465 then (q == 40089971) else (if q < 40191897 then (q == 40130465) else (q == 40191897))) else (if q < 40263647 then (q == 40209454) else (if q < 40269240 then (q == 40263647) else (q == 40269240)))) else (if q < 40368209 then (if q < 40318432 then (q == 40299921) else (if q < 40365259 then (q == 40318432) else (q == 40365259))) else (if q < 40395318 then (if q < 40383874 then (q == 40368209) else (q == 40383874)) else (if q < 40423919 then (q == 40395318) else (q == 40423919)))))))))) else (if q < 47715780 then (if q < 43582459 then (if q < 41969377 then (if q < 41221842 then (if q < 40942042 then (if q < 40699176 then (if q < 40602225 then (if q < 40490582 then (q == 40482077) else (if q < 40593720 then (q == 40490582) else (q == 40593720))) else (if q < 40608901 then (q == 40602225) else (if q < 40630452 then (q == 40608901) else (q == 40630452)))) else (if q < 40916515 then (if q < 40751115 then (q == 40699176) else (if q < 40901924 then (q == 40751115) else (q == 40901924))) else (if q < 40924251 then (q == 40916515) else (if q < 40939432 then (q == 40924251) else (q == 40939432))))) else (if q < 41059811 then (if q < 41018742 then (if q < 40956989 then (q == 40942042) else (if q < 40961419 then (q == 40956989) else (q == 40961419))) else (if q < 41044430 then (q == 41018742) else (if q < 41047456 then (q == 41044430) else (q == 41047456)))) else (if q < 41171454 then (if q < 41112794 then (q == 41059811) else (if q < 41142853 then (q == 41112794) else (q == 41142853))) else (if q < 41180492 then (q == 41171454) else (if q < 41195673 then (q == 41180492) else (q == 41195673)))))) else (if q < 41552373 then (if q < 41387007 then (if q < 41290130 then (if q < 41229612 then (q == 41221842) else (if q < 41238117 then (q == 41229612) else (q == 41238117))) else (if q < 41377987 then (q == 41290130) else (if q < 41380597 then (q == 41377987) else (q == 41380597)))) else (if q < 41502970 then (if q < 41482985 then (q == 41387007) else (if q < 41498650 then (q == 41482985) else (q == 41498650))) else (if q < 41504595 then (q == 41502970) else (if q < 41537888 then (q == 41504595) else (q == 41537888))))) else (if q < 41717157 then (if q < 41664050 then (if q < 41578382 then (q == 41552373) else (if q < 41634228 then (q == 41578382) else (q == 41634228))) else (if q < 41708954 then (q == 41664050) else (if q < 41711564 then (q == 41708954) else (q == 41711564)))) else (if q < 41905057 then (if q < 41828357 then (q == 41717157) else (if q < 41831791 then (q == 41828357) else (q == 41831791))) else (if q < 41928027 then (q == 41905057) else (if q < 41945175 then (q == 41928027) else (q == 41945175))))))) else (if q < 42686034 then (if q < 42399395 then (if q < 42285423 then (if q < 42072199 then (if q < 42029168 then (q == 41969377) else (if q < 42056818 then (q == 42029168) else (q == 42056818))) else (if q < 42250505 then (q == 42072199) else (if q < 42266912 then (q == 42250505) else (q == 42266912)))) else (if q < 42362309 then (if q < 42299908 then (q == 42285423) else (if q < 42302518 then (q == 42299908) else (q == 42302518))) else (if q < 42383730 then (q == 42362309) else (if q < 42387349 then (q == 42383730) else (q == 42387349))))) else (if q < 42560711 then (if q < 42495373 then (if q < 42404906 then (q == 42399395) else (if q < 42449068 then (q == 42404906) else (q == 42449068))) else (if q < 42507728 then (q == 42495373) else (if q < 42556149 then (q == 42507728) else (q == 42556149)))) else (if q < 42643590 then (if q < 42575892 then (q == 42560711) else (if q < 42590770 then (q == 42575892) else (q == 42590770))) else (if q < 42652592 then (q == 42643590) else (if q < 42677529 then (q == 42652592) else (q == 42677529)))))) else (if q < 43188833 then (if q < 42985733 then (if q < 42825904 then (if q < 42692710 then (q == 42686034) else (if q < 42723345 then (q == 42692710) else (q == 42723345))) else (if q < 42834924 then (q == 42825904) else (if q < 42917445 then (q == 42834924) else (q == 42917445)))) else (if q < 43109844 then (if q < 43014447 then (q == 42985733) else (if q < 43082145 then (q == 43014447) else (q == 43082145))) else (if q < 43131265 then (q == 43109844) else (if q < 43136820 then (q == 43131265) else (q == 43136820))))) else (if q < 43417294 then (if q < 43255263 then (if q < 43196603 then (q == 43188833) else (if q < 43247976 then (q == 43196603) else (q == 43247976))) else (if q < 43305651 then (q == 43255263) else (if q < 43391125 then (q == 43305651) else (q == 43391125)))) else (if q < 43469961 then (if q < 43458846 then (q == 43417294) else (if q < 43461456 then (q == 43458846) else (q == 43461456))) else (if q < 43477085 then (if q < 43470880 then (q == 43469961) else (q == 43470880)) else (if q < 43520116 then (q == 43477085) else (q == 43520116)))))))) else (if q < 45487107 then (if q < 44462364 then (if q < 44039190 then (if q < 43912166 then (if q < 43747825 then (if q < 43664980 then (q == 43582459) else (if q < 43698422 then (q == 43664980) else (q == 43698422))) else (if q < 43829680 then (q == 43747825) else (if q < 43847312 then (q == 43829680) else (q == 43847312)))) else (if q < 43998121 then (if q < 43936368 then (q == 43912166) else (if q < 43995511 then (q == 43936368) else (q == 43995511))) else (if q < 44004066 then (q == 43998121) else (if q < 44023809 then (q == 44004066) else (q == 44023809))))) else (if q < 44217496 then (if q < 44112977 then (if q < 44053186 then (q == 44039190) else (if q < 44100509 then (q == 44053186) else (q == 44100509))) else (if q < 44140627 then (q == 44112977) else (if q < 44208991 then (q == 44140627) else (q == 44208991)))) else (if q < 44267651 then (if q < 44224620 then (q == 44217496) else (if q < 44251752 then (q == 44224620) else (q == 44251752))) else (if q < 44350721 then (q == 44267651) else (if q < 44366386 then (q == 44350721) else (q == 44366386)))))) else (if q < 44921944 then (if q < 44659701 then (if q < 44584737 then (if q < 44557761 then (q == 44462364) else (if q < 44579182 then (q == 44557761) else (q == 44579182))) else (if q < 44594847 then (q == 44584737) else (if q < 44644520 then (q == 44594847) else (q == 44644520)))) else (if q < 44884436 then (if q < 44751601 then (q == 44659701) else (if q < 44807154 then (q == 44751601) else (q == 44807154))) else (if q < 44906763 then (q == 44884436) else (if q < 44918797 then (q == 44906763) else (q == 44918797))))) else (if q < 45220629 then (if q < 45098256 then (if q < 44924554 then (q == 44921944) else (if q < 45001254 then (q == 44924554) else (q == 45001254))) else (if q < 45112897 then (q == 45098256) else (if q < 45125365 then (q == 45112897) else (q == 45125365)))) else (if q < 45360499 then (if q < 45272642 then (q == 45220629) else (if q < 45332272 then (q == 45272642) else (q == 45332272))) else (if q < 45384285 then (if q < 45363109 then (q == 45360499) else (q == 45363109)) else (if q < 45443428 then (q == 45384285) else (q == 45443428))))))) else (if q < 46447204 then (if q < 45814303 then (if q < 45656908 then (if q < 45560894 then (if q < 45501103 then (q == 45487107) else (if q < 45554689 then (q == 45501103) else (q == 45554689))) else (if q < 45631971 then (q == 45560894) else (if q < 45654298 then (q == 45631971) else (q == 45654298)))) else (if q < 45699669 then (if q < 45665413 then (q == 45656908) else (if q < 45672089 then (q == 45665413) else (q == 45672089))) else (if q < 45748789 then (q == 45699669) else (if q < 45772028 then (q == 45748789) else (q == 45772028))))) else (if q < 46234642 then (if q < 46107618 then (if q < 45819542 then (q == 45814303) else (if q < 46020177 then (q == 45819542) else (q == 46020177))) else (if q < 46110644 then (q == 46107618) else (if q < 46233017 then (q == 46110644) else (q == 46233017)))) else (if q < 46308429 then (if q < 46282420 then (q == 46234642) else (if q < 46285030 then (q == 46282420) else (q == 46285030))) else (if q < 46369861 then (q == 46308429) else (if q < 46393401 then (q == 46369861) else (q == 46393401)))))) else (if q < 47092356 then (if q < 46668689 then (if q < 46567077 then (if q < 46546173 then (q == 46447204) else (if q < 46561838 then (q == 46546173) else (q == 46561838))) else (if q < 46573282 then (q == 46567077) else (if q < 46668546 then (q == 46573282) else (q == 46668546)))) else (if q < 47002606 then (if q < 46808416 then (q == 46668689) else (if q < 46968245 then (q == 46808416) else (q == 46968245))) else (if q < 47032565 then (q == 47002606) else (if q < 47079888 then (q == 47032565) else (q == 47079888))))) else (if q < 47416081 then (if q < 47196706 then (if q < 47117396 then (q == 47092356) else (if q < 47120006 then (q == 47117396) else (q == 47120006))) else (if q < 47219945 then (q == 47196706) else (if q < 47320817 then (q == 47219945) else (q == 47320817)))) else (if q < 47468094 then (if q < 47416224 then (q == 47416081) else (if q < 47453392 then (q == 47416224) else (q == 47453392))) else (if q < 47558561 then (if q < 47555951 then (q == 47468094) else (q == 47555951)) else (if q < 47680934 then (q == 47558561) else (q == 47680934))))))))) else (if q < 54494933 then (if q < 51187866 then (if q < 49317877 then (if q < 48480482 then (if q < 47980633 then (if q < 47841318 then (if q < 47730337 then (q == 47715780) else (if q < 47786533 then (q == 47730337) else (q == 47786533))) else (if q < 47967480 then (q == 47841318) else (if q < 47978023 then (q == 47967480) else (q == 47978023)))) else (if q < 48200008 then (if q < 48014994 then (q == 47980633) else (if q < 48131787 then (q == 48014994) else (q == 48131787))) else (if q < 48428469 then (q == 48200008) else (if q < 48477872 then (q == 48428469) else (q == 48477872))))) else (if q < 48752498 then (if q < 48570342 then (if q < 48534068 then (q == 48480482) else (if q < 48540273 then (q == 48534068) else (q == 48540273))) else (if q < 48588853 then (q == 48570342) else (if q < 48728168 then (q == 48588853) else (q == 48728168)))) else (if q < 48901309 then (if q < 48864141 then (q == 48752498) else (if q < 48879322 then (q == 48864141) else (q == 48879322))) else (if q < 49163697 then (q == 48901309) else (if q < 49287808 then (q == 49163697) else (q == 49287808)))))) else (if q < 50239798 then (if q < 49648844 then (if q < 49500033 then (if q < 49425940 then (q == 49317877) else (if q < 49492263 then (q == 49425940) else (q == 49492263))) else (if q < 49537201 then (q == 49500033) else (if q < 49647925 then (q == 49537201) else (q == 49647925)))) else (if q < 50173475 then (if q < 49764886 then (q == 49648844) else (if q < 49981985 then (q == 49764886) else (q == 49981985))) else (if q < 50176085 then (q == 50173475) else (if q < 50215596 then (q == 50176085) else (q == 50215596))))) else (if q < 50654151 then (if q < 50395460 then (if q < 50327239 then (q == 50239798) else (if q < 50342620 then (q == 50327239) else (q == 50342620))) else (if q < 50512421 then (q == 50395460) else (if q < 50549589 then (q == 50512421) else (q == 50549589)))) else (if q < 50947950 then (if q < 50669816 then (q == 50654151) else (if q < 50765794 then (q == 50669816) else (q == 50765794))) else (if q < 50963131 then (q == 50947950) else (if q < 50985118 then (q == 50963131) else (q == 50985118))))))) else (if q < 52745041 then (if q < 51960338 then (if q < 51687715 then (if q < 51401686 then (if q < 51227984 then (q == 51187866) else (if q < 51398736 then (q == 51227984) else (q == 51398736))) else (if q < 51576072 then (q == 51401686) else (if q < 51666539 then (q == 51576072) else (q == 51666539)))) else (if q < 51790537 then (if q < 51731877 then (q == 51687715) else (if q < 51732653 then (q == 51731877) else (q == 51732653))) else (if q < 51935401 then (q == 51790537) else (if q < 51949992 then (q == 51935401) else (q == 51949992))))) else (if q < 52414074 then (if q < 52117733 then (if q < 51975519 then (q == 51960338) else (if q < 51997506 then (q == 51975519) else (q == 51997506))) else (if q < 52323607 then (q == 52117733) else (if q < 52411048 then (q == 52323607) else (q == 52411048)))) else (if q < 52538072 then (if q < 52479412 then (q == 52414074) else (if q < 52516580 then (q == 52479412) else (q == 52516580))) else (if q < 52571365 then (q == 52538072) else (if q < 52588460 then (q == 52571365) else (q == 52588460)))))) else (if q < 53482545 then (if q < 53271675 then (if q < 52861834 then (if q < 52846653 then (q == 52745041) else (if q < 52849603 then (q == 52846653) else (q == 52849603))) else (if q < 52865268 then (q == 52861834) else (if q < 53194975 then (q == 52865268) else (q == 53194975)))) else (if q < 53383318 then (if q < 53300389 then (q == 53271675) else (if q < 53335995 then (q == 53300389) else (q == 53335995))) else (if q < 53395786 then (q == 53383318) else (if q < 53423436 then (q == 53395786) else (q == 53423436))))) else (if q < 53942510 then (if q < 53771524 then (if q < 53594188 then (q == 53482545) else (if q < 53633530 then (q == 53594188) else (q == 53633530))) else (if q < 53861991 then (q == 53771524) else (if q < 53927329 then (q == 53861991) else (q == 53927329)))) else (if q < 54222310 then (if q < 53964497 then (q == 53942510) else (if q < 54019210 then (q == 53964497) else (q == 54019210))) else (if q < 54309751 then (if q < 54284063 then (q == 54222310) else (q == 54284063)) else (if q < 54381065 then (q == 54309751) else (q == 54381065)))))))) else (if q < 58153483 then (if q < 56251054 then (if q < 55384198 then (if q < 54843703 then (if q < 54712032 then (if q < 54503438 then (q == 54494933) else (if q < 54555451 then (q == 54503438) else (q == 54555451))) else (if q < 54748306 then (q == 54712032) else (if q < 54783912 then (q == 54748306) else (q == 54783912)))) else (if q < 55031598 then (if q < 54930462 then (q == 54843703) else (if q < 54945643 then (q == 54930462) else (q == 54945643))) else (if q < 55057286 then (q == 55031598) else (if q < 55302986 then (q == 55057286) else (q == 55302986))))) else (if q < 55677997 then (if q < 55495841 then (if q < 55390427 then (q == 55384198) else (if q < 55467127 then (q == 55390427) else (q == 55467127))) else (if q < 55591238 then (q == 55495841) else (if q < 55670227 then (q == 55591238) else (q == 55670227)))) else (if q < 55942850 then (if q < 55828982 then (q == 55677997) else (if q < 55917913 then (q == 55828982) else (q == 55917913))) else (if q < 55951355 then (q == 55942850) else (if q < 55958031 then (q == 55951355) else (q == 55958031)))))) else (if q < 56847780 then (if q < 56479515 then (if q < 56396586 then (if q < 56306119 then (q == 56251054) else (if q < 56393560 then (q == 56306119) else (q == 56393560))) else (if q < 56417762 then (q == 56396586) else (if q < 56461924 then (q == 56417762) else (q == 56461924)))) else (if q < 56698890 then (if q < 56520584 then (q == 56479515) else (if q < 56690385 then (q == 56520584) else (q == 56690385))) else (if q < 56750903 then (q == 56698890) else (if q < 56832115 then (q == 56750903) else (q == 56832115))))) else (if q < 57579650 then (if q < 57318507 then (if q < 56998589 then (q == 56847780) else (if q < 57141095 then (q == 56998589) else (q == 57141095))) else (if q < 57365830 then (q == 57318507) else (if q < 57405948 then (q == 57365830) else (q == 57405948)))) else (if q < 57909841 then (if q < 57754036 then (q == 57579650) else (if q < 57844503 then (q == 57754036) else (q == 57844503))) else (if q < 58001722 then (if q < 57925022 then (q == 57909841) else (q == 57925022)) else (if q < 58113365 then (q == 58001722) else (q == 58113365))))))) else (if q < 61209562 then (if q < 59513959 then (if q < 58766424 then (if q < 58501571 then (if q < 58363577 then (q == 58153483) else (if q < 58446506 then (q == 58363577) else (q == 58446506))) else (if q < 58592038 then (q == 58501571) else (if q < 58657376 then (q == 58592038) else (q == 58657376)))) else (if q < 59285498 then (if q < 58820010 then (q == 58766424) else (if q < 59014110 then (q == 58820010) else (q == 59014110))) else (if q < 59372939 then (q == 59285498) else (if q < 59449639 then (q == 59372939) else (q == 59449639))))) else (if q < 60462027 then (if q < 60120474 then (if q < 59573750 then (q == 59513959) else (if q < 59811494 then (q == 59573750) else (q == 59811494))) else (if q < 60197174 then (q == 60120474) else (if q < 60267927 then (q == 60197174) else (q == 60267927)))) else (if q < 60733415 then (if q < 60559029 then (q == 60462027) else (if q < 60681402 then (q == 60559029) else (q == 60681402))) else (if q < 60981101 then (q == 60733415) else (if q < 61015462 then (q == 60981101) else (q == 61015462)))))) else (if q < 66114924 then (if q < 64228452 then (if q < 62765354 then (if q < 61480950 then (q == 61209562) else (if q < 62429018 then (q == 61480950) else (q == 62429018))) else (if q < 63176553 then (q == 62765354) else (if q < 64213271 then (q == 63176553) else (q == 64213271)))) else (if q < 64997974 then (if q < 64667007 then (q == 64228452) else (if q < 64960806 then (q == 64667007) else (q == 64960806))) else (if q < 65588928 then (q == 64997974) else (if q < 65676369 then (q == 65588928) else (q == 65676369))))) else (if q < 68732448 then (if q < 67036845 then (if q < 66423904 then (q == 66114924) else (if q < 66862459 then (q == 66423904) else (q == 66862459))) else (if q < 67284531 then (q == 67036845) else (if q < 67784380 then (q == 67284531) else (q == 67784380)))) else (if q < 70406416 then (if q < 68943318 then (q == 68732448) else (if q < 69479983 then (q == 68943318) else (q == 69479983))) else (if q < 71766892 then (if q < 70844971 then (q == 70406416) else (q == 70844971)) else (if q < 73462495 then (q == 71766892) else (q == 73462495)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 239061468 30085745 hit3) (upCost.drop 0) 3 53192106 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 34) 3 73462495 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 34) 2 51073206 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 33) 3 73462495 0 = false := by
  change scan (hit3) (22389289 :: downCost.drop 34) 3 73462495 0 = false
  exact scan_reassemble (hit3) 22389289 (downCost.drop 34) 3 73462495 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 33) 2 51095125 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 32) 3 73462495 0 = false := by
  change scan (hit3) (22367370 :: downCost.drop 33) 3 73462495 0 = false
  exact scan_reassemble (hit3) 22367370 (downCost.drop 33) 3 73462495 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 32) 2 51107569 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 31) 3 73462495 0 = false := by
  change scan (hit3) (22354926 :: downCost.drop 32) 3 73462495 0 = false
  exact scan_reassemble (hit3) 22354926 (downCost.drop 32) 3 73462495 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 31) 2 51151535 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 30) 3 73462495 0 = false := by
  change scan (hit3) (22310960 :: downCost.drop 31) 3 73462495 0 = false
  exact scan_reassemble (hit3) 22310960 (downCost.drop 31) 3 73462495 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 30) 2 51186986 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 29) 3 73462495 0 = false := by
  change scan (hit3) (22275509 :: downCost.drop 30) 3 73462495 0 = false
  exact scan_reassemble (hit3) 22275509 (downCost.drop 30) 3 73462495 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 29) 2 51250669 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 28) 3 73462495 0 = false := by
  change scan (hit3) (22211826 :: downCost.drop 29) 3 73462495 0 = false
  exact scan_reassemble (hit3) 22211826 (downCost.drop 29) 3 73462495 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 28) 2 51358115 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 27) 3 73462495 0 = false := by
  change scan (hit3) (22104380 :: downCost.drop 28) 3 73462495 0 = false
  exact scan_reassemble (hit3) 22104380 (downCost.drop 28) 3 73462495 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 27) 2 51422828 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 26) 3 73462495 0 = false := by
  change scan (hit3) (22039667 :: downCost.drop 27) 3 73462495 0 = false
  exact scan_reassemble (hit3) 22039667 (downCost.drop 27) 3 73462495 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 26) 2 51458205 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 25) 3 73462495 0 = false := by
  change scan (hit3) (22004290 :: downCost.drop 26) 3 73462495 0 = false
  exact scan_reassemble (hit3) 22004290 (downCost.drop 26) 3 73462495 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 25) 2 51535408 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 24) 3 73462495 0 = false := by
  change scan (hit3) (21927087 :: downCost.drop 25) 3 73462495 0 = false
  exact scan_reassemble (hit3) 21927087 (downCost.drop 25) 3 73462495 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 24) 2 51577402 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 23) 3 73462495 0 = false := by
  change scan (hit3) (21885093 :: downCost.drop 24) 3 73462495 0 = false
  exact scan_reassemble (hit3) 21885093 (downCost.drop 24) 3 73462495 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 23) 2 51668607 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 22) 3 73462495 0 = false := by
  change scan (hit3) (21793888 :: downCost.drop 23) 3 73462495 0 = false
  exact scan_reassemble (hit3) 21793888 (downCost.drop 23) 3 73462495 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 22) 2 52073179 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 21) 3 73462495 0 = false := by
  change scan (hit3) (21389316 :: downCost.drop 22) 3 73462495 0 = false
  exact scan_reassemble (hit3) 21389316 (downCost.drop 22) 3 73462495 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 21) 2 52216326 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 20) 3 73462495 0 = false := by
  change scan (hit3) (21246169 :: downCost.drop 21) 3 73462495 0 = false
  exact scan_reassemble (hit3) 21246169 (downCost.drop 21) 3 73462495 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 20) 2 52457057 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 19) 3 73462495 0 = false := by
  change scan (hit3) (21005438 :: downCost.drop 20) 3 73462495 0 = false
  exact scan_reassemble (hit3) 21005438 (downCost.drop 20) 3 73462495 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 19) 2 52544664 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk32 : scan (hit3) (downCost.drop 18) 3 73462495 0 = false := by
  change scan (hit3) (20917831 :: downCost.drop 19) 3 73462495 0 = false
  exact scan_reassemble (hit3) 20917831 (downCost.drop 19) 3 73462495 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk33 : scan (hit3) (downCost.drop 18) 2 53042928 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk34 : scan (hit3) (downCost.drop 17) 3 73462495 0 = false := by
  change scan (hit3) (20419567 :: downCost.drop 18) 3 73462495 0 = false
  exact scan_reassemble (hit3) 20419567 (downCost.drop 18) 3 73462495 0
    (by decide) (by decide) down3Chunk32 down3Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk35 : scan (hit3) (downCost.drop 17) 2 53155433 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk36 : scan (hit3) (downCost.drop 16) 3 73462495 0 = false := by
  change scan (hit3) (20307062 :: downCost.drop 17) 3 73462495 0 = false
  exact scan_reassemble (hit3) 20307062 (downCost.drop 17) 3 73462495 0
    (by decide) (by decide) down3Chunk34 down3Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk37 : scan (hit3) (downCost.drop 16) 2 53520798 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk38 : scan (hit3) (downCost.drop 15) 3 73462495 0 = false := by
  change scan (hit3) (19941697 :: downCost.drop 16) 3 73462495 0 = false
  exact scan_reassemble (hit3) 19941697 (downCost.drop 16) 3 73462495 0
    (by decide) (by decide) down3Chunk36 down3Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk39 : scan (hit3) (downCost.drop 15) 2 53930542 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk40 : scan (hit3) (downCost.drop 14) 3 73462495 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 3 73462495 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 3 73462495 0
    (by decide) (by decide) down3Chunk38 down3Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk41 : scan (hit3) (downCost.drop 15) 2 54230061 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk42 : scan (hit3) (downCost.drop 15) 1 34698108 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk43 : scan (hit3) (downCost.drop 14) 2 54230061 19232434 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 54230061 19232434 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 54230061 19232434
    (by decide) (by decide) down3Chunk41 down3Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk44 : scan (hit3) (downCost.drop 13) 3 73462495 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 3 73462495 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 3 73462495 0
    (by decide) (by decide) down3Chunk40 down3Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk45 : scan (hit3) (downCost.drop 15) 2 54721514 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk46 : scan (hit3) (downCost.drop 15) 1 35189561 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk47 : scan (hit3) (downCost.drop 14) 2 54721514 18740981 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 54721514 18740981 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 54721514 18740981
    (by decide) (by decide) down3Chunk45 down3Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk48 : scan (hit3) (downCost.drop 14) 1 35489080 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk49 : scan (hit3) (downCost.drop 13) 2 54721514 18740981 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 54721514 18740981 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 54721514 18740981
    (by decide) (by decide) down3Chunk47 down3Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk50 : scan (hit3) (downCost.drop 12) 3 73462495 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 3 73462495 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 3 73462495 0
    (by decide) (by decide) down3Chunk44 down3Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk51 : scan (hit3) (downCost.drop 15) 2 55266850 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk52 : scan (hit3) (downCost.drop 15) 1 35734897 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk53 : scan (hit3) (downCost.drop 14) 2 55266850 18195645 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 55266850 18195645 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 55266850 18195645
    (by decide) (by decide) down3Chunk51 down3Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk54 : scan (hit3) (downCost.drop 14) 1 36034416 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk55 : scan (hit3) (downCost.drop 13) 2 55266850 18195645 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 55266850 18195645 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 55266850 18195645
    (by decide) (by decide) down3Chunk53 down3Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk56 : scan (hit3) (downCost.drop 13) 1 36525869 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk57 : scan (hit3) (downCost.drop 12) 2 55266850 18195645 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 55266850 18195645 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 55266850 18195645
    (by decide) (by decide) down3Chunk55 down3Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk58 : scan (hit3) (downCost.drop 11) 3 73462495 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 3 73462495 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 3 73462495 0
    (by decide) (by decide) down3Chunk50 down3Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk59 : scan (hit3) (downCost.drop 15) 2 55461256 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk60 : scan (hit3) (downCost.drop 15) 1 35929303 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk61 : scan (hit3) (downCost.drop 14) 2 55461256 18001239 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 55461256 18001239 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 55461256 18001239
    (by decide) (by decide) down3Chunk59 down3Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk62 : scan (hit3) (downCost.drop 14) 1 36228822 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk63 : scan (hit3) (downCost.drop 13) 2 55461256 18001239 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 55461256 18001239 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 55461256 18001239
    (by decide) (by decide) down3Chunk61 down3Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk64 : scan (hit3) (downCost.drop 13) 1 36720275 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk65 : scan (hit3) (downCost.drop 12) 2 55461256 18001239 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 55461256 18001239 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 55461256 18001239
    (by decide) (by decide) down3Chunk63 down3Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk66 : scan (hit3) (downCost.drop 12) 1 37265611 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk67 : scan (hit3) (downCost.drop 11) 2 55461256 18001239 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 55461256 18001239 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 55461256 18001239
    (by decide) (by decide) down3Chunk65 down3Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk68 : scan (hit3) (downCost.drop 10) 3 73462495 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 3 73462495 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 3 73462495 0
    (by decide) (by decide) down3Chunk58 down3Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk69 : scan (hit3) (downCost.drop 15) 2 56534507 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk70 : scan (hit3) (downCost.drop 15) 1 37002554 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk71 : scan (hit3) (downCost.drop 14) 2 56534507 16927988 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 56534507 16927988 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 56534507 16927988
    (by decide) (by decide) down3Chunk69 down3Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk72 : scan (hit3) (downCost.drop 14) 1 37302073 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk73 : scan (hit3) (downCost.drop 13) 2 56534507 16927988 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 56534507 16927988 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 56534507 16927988
    (by decide) (by decide) down3Chunk71 down3Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk74 : scan (hit3) (downCost.drop 13) 1 37793526 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk75 : scan (hit3) (downCost.drop 12) 2 56534507 16927988 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 56534507 16927988 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 56534507 16927988
    (by decide) (by decide) down3Chunk73 down3Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk76 : scan (hit3) (downCost.drop 12) 1 38338862 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk77 : scan (hit3) (downCost.drop 11) 2 56534507 16927988 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 56534507 16927988 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 56534507 16927988
    (by decide) (by decide) down3Chunk75 down3Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk78 : scan (hit3) (downCost.drop 11) 1 38533268 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk79 : scan (hit3) (downCost.drop 10) 2 56534507 16927988 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 56534507 16927988 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 56534507 16927988
    (by decide) (by decide) down3Chunk77 down3Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk80 : scan (hit3) (downCost.drop 9) 3 73462495 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 3 73462495 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 3 73462495 0
    (by decide) (by decide) down3Chunk68 down3Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk81 : scan (hit3) (downCost.drop 15) 2 56770443 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk82 : scan (hit3) (downCost.drop 15) 1 37238490 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk83 : scan (hit3) (downCost.drop 14) 2 56770443 16692052 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 56770443 16692052 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 56770443 16692052
    (by decide) (by decide) down3Chunk81 down3Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk84 : scan (hit3) (downCost.drop 14) 1 37538009 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk85 : scan (hit3) (downCost.drop 13) 2 56770443 16692052 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 56770443 16692052 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 56770443 16692052
    (by decide) (by decide) down3Chunk83 down3Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk86 : scan (hit3) (downCost.drop 13) 1 38029462 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk87 : scan (hit3) (downCost.drop 12) 2 56770443 16692052 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 56770443 16692052 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 56770443 16692052
    (by decide) (by decide) down3Chunk85 down3Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk88 : scan (hit3) (downCost.drop 12) 1 38574798 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk89 : scan (hit3) (downCost.drop 11) 2 56770443 16692052 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 56770443 16692052 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 56770443 16692052
    (by decide) (by decide) down3Chunk87 down3Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk90 : scan (hit3) (downCost.drop 11) 1 38769204 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk91 : scan (hit3) (downCost.drop 10) 2 56770443 16692052 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 56770443 16692052 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 56770443 16692052
    (by decide) (by decide) down3Chunk89 down3Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk92 : scan (hit3) (downCost.drop 10) 1 39842455 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk93 : scan (hit3) (downCost.drop 9) 2 56770443 16692052 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 56770443 16692052 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 56770443 16692052
    (by decide) (by decide) down3Chunk91 down3Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk94 : scan (hit3) (downCost.drop 8) 3 73462495 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 3 73462495 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 3 73462495 0
    (by decide) (by decide) down3Chunk80 down3Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk95 : scan (hit3) (downCost.drop 15) 2 57264820 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk96 : scan (hit3) (downCost.drop 15) 1 37732867 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk97 : scan (hit3) (downCost.drop 14) 2 57264820 16197675 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 57264820 16197675 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 57264820 16197675
    (by decide) (by decide) down3Chunk95 down3Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk98 : scan (hit3) (downCost.drop 14) 1 38032386 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk99 : scan (hit3) (downCost.drop 13) 2 57264820 16197675 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 57264820 16197675 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 57264820 16197675
    (by decide) (by decide) down3Chunk97 down3Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk100 : scan (hit3) (downCost.drop 13) 1 38523839 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk101 : scan (hit3) (downCost.drop 12) 2 57264820 16197675 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 57264820 16197675 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 57264820 16197675
    (by decide) (by decide) down3Chunk99 down3Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk102 : scan (hit3) (downCost.drop 12) 1 39069175 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk103 : scan (hit3) (downCost.drop 11) 2 57264820 16197675 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 57264820 16197675 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 57264820 16197675
    (by decide) (by decide) down3Chunk101 down3Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk104 : scan (hit3) (downCost.drop 11) 1 39263581 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk105 : scan (hit3) (downCost.drop 10) 2 57264820 16197675 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 57264820 16197675 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 57264820 16197675
    (by decide) (by decide) down3Chunk103 down3Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk106 : scan (hit3) (downCost.drop 10) 1 40336832 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk107 : scan (hit3) (downCost.drop 9) 2 57264820 16197675 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 57264820 16197675 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 57264820 16197675
    (by decide) (by decide) down3Chunk105 down3Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk108 : scan (hit3) (downCost.drop 9) 1 40572768 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk109 : scan (hit3) (downCost.drop 8) 2 57264820 16197675 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 57264820 16197675 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 57264820 16197675
    (by decide) (by decide) down3Chunk107 down3Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk110 : scan (hit3) (downCost.drop 7) 3 73462495 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 3 73462495 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 3 73462495 0
    (by decide) (by decide) down3Chunk94 down3Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk111 : scan (hit3) (downCost.drop 15) 2 57523573 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk112 : scan (hit3) (downCost.drop 15) 1 37991620 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk113 : scan (hit3) (downCost.drop 14) 2 57523573 15938922 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 57523573 15938922 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 57523573 15938922
    (by decide) (by decide) down3Chunk111 down3Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk114 : scan (hit3) (downCost.drop 14) 1 38291139 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk115 : scan (hit3) (downCost.drop 13) 2 57523573 15938922 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 57523573 15938922 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 57523573 15938922
    (by decide) (by decide) down3Chunk113 down3Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk116 : scan (hit3) (downCost.drop 13) 1 38782592 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk117 : scan (hit3) (downCost.drop 12) 2 57523573 15938922 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 57523573 15938922 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 57523573 15938922
    (by decide) (by decide) down3Chunk115 down3Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk118 : scan (hit3) (downCost.drop 12) 1 39327928 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk119 : scan (hit3) (downCost.drop 11) 2 57523573 15938922 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 57523573 15938922 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 57523573 15938922
    (by decide) (by decide) down3Chunk117 down3Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk120 : scan (hit3) (downCost.drop 11) 1 39522334 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk121 : scan (hit3) (downCost.drop 10) 2 57523573 15938922 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 57523573 15938922 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 57523573 15938922
    (by decide) (by decide) down3Chunk119 down3Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk122 : scan (hit3) (downCost.drop 10) 1 40595585 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk123 : scan (hit3) (downCost.drop 9) 2 57523573 15938922 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 57523573 15938922 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 57523573 15938922
    (by decide) (by decide) down3Chunk121 down3Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk124 : scan (hit3) (downCost.drop 9) 1 40831521 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk125 : scan (hit3) (downCost.drop 8) 2 57523573 15938922 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 57523573 15938922 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 57523573 15938922
    (by decide) (by decide) down3Chunk123 down3Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk126 : scan (hit3) (downCost.drop 8) 1 41325898 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk127 : scan (hit3) (downCost.drop 7) 2 57523573 15938922 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 57523573 15938922 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 57523573 15938922
    (by decide) (by decide) down3Chunk125 down3Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk128 : scan (hit3) (downCost.drop 6) 3 73462495 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 3 73462495 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 3 73462495 0
    (by decide) (by decide) down3Chunk110 down3Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk129 : scan (hit3) (downCost.drop 15) 2 59248074 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk130 : scan (hit3) (downCost.drop 15) 1 39716121 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk131 : scan (hit3) (downCost.drop 14) 2 59248074 14214421 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 59248074 14214421 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 59248074 14214421
    (by decide) (by decide) down3Chunk129 down3Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk132 : scan (hit3) (downCost.drop 14) 1 40015640 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk133 : scan (hit3) (downCost.drop 13) 2 59248074 14214421 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 59248074 14214421 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 59248074 14214421
    (by decide) (by decide) down3Chunk131 down3Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk134 : scan (hit3) (downCost.drop 13) 1 40507093 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk135 : scan (hit3) (downCost.drop 12) 2 59248074 14214421 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 59248074 14214421 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 59248074 14214421
    (by decide) (by decide) down3Chunk133 down3Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk136 : scan (hit3) (downCost.drop 12) 1 41052429 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk137 : scan (hit3) (downCost.drop 11) 2 59248074 14214421 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 59248074 14214421 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 59248074 14214421
    (by decide) (by decide) down3Chunk135 down3Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk138 : scan (hit3) (downCost.drop 11) 1 41246835 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk139 : scan (hit3) (downCost.drop 10) 2 59248074 14214421 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 59248074 14214421 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 59248074 14214421
    (by decide) (by decide) down3Chunk137 down3Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk140 : scan (hit3) (downCost.drop 10) 1 42320086 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk141 : scan (hit3) (downCost.drop 9) 2 59248074 14214421 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 59248074 14214421 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 59248074 14214421
    (by decide) (by decide) down3Chunk139 down3Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk142 : scan (hit3) (downCost.drop 9) 1 42556022 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk143 : scan (hit3) (downCost.drop 8) 2 59248074 14214421 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 59248074 14214421 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 59248074 14214421
    (by decide) (by decide) down3Chunk141 down3Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk144 : scan (hit3) (downCost.drop 8) 1 43050399 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk145 : scan (hit3) (downCost.drop 7) 2 59248074 14214421 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 59248074 14214421 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 59248074 14214421
    (by decide) (by decide) down3Chunk143 down3Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk146 : scan (hit3) (downCost.drop 7) 1 43309152 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk147 : scan (hit3) (downCost.drop 6) 2 59248074 14214421 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 59248074 14214421 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 59248074 14214421
    (by decide) (by decide) down3Chunk145 down3Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk148 : scan (hit3) (downCost.drop 5) 3 73462495 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 3 73462495 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 3 73462495 0
    (by decide) (by decide) down3Chunk128 down3Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk149 : scan (hit3) (downCost.drop 15) 2 61293299 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk150 : scan (hit3) (downCost.drop 15) 1 41761346 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk151 : scan (hit3) (downCost.drop 14) 2 61293299 12169196 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 61293299 12169196 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 61293299 12169196
    (by decide) (by decide) down3Chunk149 down3Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk152 : scan (hit3) (downCost.drop 14) 1 42060865 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk153 : scan (hit3) (downCost.drop 13) 2 61293299 12169196 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 61293299 12169196 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 61293299 12169196
    (by decide) (by decide) down3Chunk151 down3Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk154 : scan (hit3) (downCost.drop 13) 1 42552318 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk155 : scan (hit3) (downCost.drop 12) 2 61293299 12169196 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 61293299 12169196 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 61293299 12169196
    (by decide) (by decide) down3Chunk153 down3Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk156 : scan (hit3) (downCost.drop 12) 1 43097654 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk157 : scan (hit3) (downCost.drop 11) 2 61293299 12169196 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 61293299 12169196 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 61293299 12169196
    (by decide) (by decide) down3Chunk155 down3Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk158 : scan (hit3) (downCost.drop 11) 1 43292060 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk159 : scan (hit3) (downCost.drop 10) 2 61293299 12169196 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 61293299 12169196 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 61293299 12169196
    (by decide) (by decide) down3Chunk157 down3Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk160 : scan (hit3) (downCost.drop 10) 1 44365311 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk161 : scan (hit3) (downCost.drop 9) 2 61293299 12169196 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 61293299 12169196 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 61293299 12169196
    (by decide) (by decide) down3Chunk159 down3Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk162 : scan (hit3) (downCost.drop 9) 1 44601247 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk163 : scan (hit3) (downCost.drop 8) 2 61293299 12169196 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 61293299 12169196 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 61293299 12169196
    (by decide) (by decide) down3Chunk161 down3Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk164 : scan (hit3) (downCost.drop 8) 1 45095624 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk165 : scan (hit3) (downCost.drop 7) 2 61293299 12169196 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 61293299 12169196 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 61293299 12169196
    (by decide) (by decide) down3Chunk163 down3Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk166 : scan (hit3) (downCost.drop 7) 1 45354377 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk167 : scan (hit3) (downCost.drop 6) 2 61293299 12169196 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 61293299 12169196 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 61293299 12169196
    (by decide) (by decide) down3Chunk165 down3Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk168 : scan (hit3) (downCost.drop 6) 1 47078878 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk169 : scan (hit3) (downCost.drop 5) 2 61293299 12169196 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 61293299 12169196 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 61293299 12169196
    (by decide) (by decide) down3Chunk167 down3Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk170 : scan (hit3) (downCost.drop 4) 3 73462495 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 3 73462495 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 3 73462495 0
    (by decide) (by decide) down3Chunk148 down3Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk171 : scan (hit3) (downCost.drop 15) 2 62052734 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk172 : scan (hit3) (downCost.drop 15) 1 42520781 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk173 : scan (hit3) (downCost.drop 14) 2 62052734 11409761 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 62052734 11409761 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 62052734 11409761
    (by decide) (by decide) down3Chunk171 down3Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk174 : scan (hit3) (downCost.drop 14) 1 42820300 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk175 : scan (hit3) (downCost.drop 13) 2 62052734 11409761 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 62052734 11409761 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 62052734 11409761
    (by decide) (by decide) down3Chunk173 down3Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk176 : scan (hit3) (downCost.drop 13) 1 43311753 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk177 : scan (hit3) (downCost.drop 12) 2 62052734 11409761 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 62052734 11409761 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 62052734 11409761
    (by decide) (by decide) down3Chunk175 down3Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk178 : scan (hit3) (downCost.drop 12) 1 43857089 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk179 : scan (hit3) (downCost.drop 11) 2 62052734 11409761 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 62052734 11409761 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 62052734 11409761
    (by decide) (by decide) down3Chunk177 down3Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk180 : scan (hit3) (downCost.drop 11) 1 44051495 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk181 : scan (hit3) (downCost.drop 10) 2 62052734 11409761 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 62052734 11409761 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 62052734 11409761
    (by decide) (by decide) down3Chunk179 down3Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk182 : scan (hit3) (downCost.drop 10) 1 45124746 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk183 : scan (hit3) (downCost.drop 9) 2 62052734 11409761 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 62052734 11409761 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 62052734 11409761
    (by decide) (by decide) down3Chunk181 down3Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk184 : scan (hit3) (downCost.drop 9) 1 45360682 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk185 : scan (hit3) (downCost.drop 8) 2 62052734 11409761 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 62052734 11409761 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 62052734 11409761
    (by decide) (by decide) down3Chunk183 down3Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk186 : scan (hit3) (downCost.drop 8) 1 45855059 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk187 : scan (hit3) (downCost.drop 7) 2 62052734 11409761 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 62052734 11409761 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 62052734 11409761
    (by decide) (by decide) down3Chunk185 down3Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk188 : scan (hit3) (downCost.drop 7) 1 46113812 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk189 : scan (hit3) (downCost.drop 6) 2 62052734 11409761 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 62052734 11409761 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 62052734 11409761
    (by decide) (by decide) down3Chunk187 down3Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk190 : scan (hit3) (downCost.drop 6) 1 47838313 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk191 : scan (hit3) (downCost.drop 5) 2 62052734 11409761 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 62052734 11409761 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 62052734 11409761
    (by decide) (by decide) down3Chunk189 down3Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk192 : scan (hit3) (downCost.drop 5) 1 49883538 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk193 : scan (hit3) (downCost.drop 4) 2 62052734 11409761 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 62052734 11409761 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 62052734 11409761
    (by decide) (by decide) down3Chunk191 down3Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk194 : scan (hit3) (downCost.drop 3) 3 73462495 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 3 73462495 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 3 73462495 0
    (by decide) (by decide) down3Chunk170 down3Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk195 : scan (hit3) (downCost.drop 15) 2 62447820 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk196 : scan (hit3) (downCost.drop 15) 1 42915867 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk197 : scan (hit3) (downCost.drop 14) 2 62447820 11014675 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 62447820 11014675
    (by decide) (by decide) down3Chunk195 down3Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk198 : scan (hit3) (downCost.drop 14) 1 43215386 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk199 : scan (hit3) (downCost.drop 13) 2 62447820 11014675 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 62447820 11014675
    (by decide) (by decide) down3Chunk197 down3Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk200 : scan (hit3) (downCost.drop 13) 1 43706839 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk201 : scan (hit3) (downCost.drop 12) 2 62447820 11014675 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 62447820 11014675
    (by decide) (by decide) down3Chunk199 down3Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk202 : scan (hit3) (downCost.drop 12) 1 44252175 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk203 : scan (hit3) (downCost.drop 11) 2 62447820 11014675 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 62447820 11014675
    (by decide) (by decide) down3Chunk201 down3Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk204 : scan (hit3) (downCost.drop 11) 1 44446581 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk205 : scan (hit3) (downCost.drop 10) 2 62447820 11014675 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 62447820 11014675
    (by decide) (by decide) down3Chunk203 down3Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk206 : scan (hit3) (downCost.drop 10) 1 45519832 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk207 : scan (hit3) (downCost.drop 9) 2 62447820 11014675 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 62447820 11014675
    (by decide) (by decide) down3Chunk205 down3Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk208 : scan (hit3) (downCost.drop 9) 1 45755768 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk209 : scan (hit3) (downCost.drop 8) 2 62447820 11014675 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 62447820 11014675
    (by decide) (by decide) down3Chunk207 down3Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk210 : scan (hit3) (downCost.drop 8) 1 46250145 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk211 : scan (hit3) (downCost.drop 7) 2 62447820 11014675 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 62447820 11014675
    (by decide) (by decide) down3Chunk209 down3Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk212 : scan (hit3) (downCost.drop 7) 1 46508898 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk213 : scan (hit3) (downCost.drop 6) 2 62447820 11014675 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 62447820 11014675
    (by decide) (by decide) down3Chunk211 down3Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk214 : scan (hit3) (downCost.drop 6) 1 48233399 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk215 : scan (hit3) (downCost.drop 5) 2 62447820 11014675 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 62447820 11014675
    (by decide) (by decide) down3Chunk213 down3Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk216 : scan (hit3) (downCost.drop 5) 1 50278624 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk217 : scan (hit3) (downCost.drop 4) 2 62447820 11014675 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 62447820 11014675
    (by decide) (by decide) down3Chunk215 down3Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk218 : scan (hit3) (downCost.drop 4) 1 51038059 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk219 : scan (hit3) (downCost.drop 3) 2 62447820 11014675 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 62447820 11014675 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 62447820 11014675
    (by decide) (by decide) down3Chunk217 down3Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk220 : scan (hit3) (downCost.drop 2) 3 73462495 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 3 73462495 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 3 73462495 0
    (by decide) (by decide) down3Chunk194 down3Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk221 : scan (hit3) (downCost.drop 15) 2 63269641 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk222 : scan (hit3) (downCost.drop 15) 1 43737688 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk223 : scan (hit3) (downCost.drop 14) 2 63269641 10192854 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 63269641 10192854
    (by decide) (by decide) down3Chunk221 down3Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk224 : scan (hit3) (downCost.drop 14) 1 44037207 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk225 : scan (hit3) (downCost.drop 13) 2 63269641 10192854 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 63269641 10192854
    (by decide) (by decide) down3Chunk223 down3Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk226 : scan (hit3) (downCost.drop 13) 1 44528660 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk227 : scan (hit3) (downCost.drop 12) 2 63269641 10192854 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 63269641 10192854
    (by decide) (by decide) down3Chunk225 down3Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk228 : scan (hit3) (downCost.drop 12) 1 45073996 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk229 : scan (hit3) (downCost.drop 11) 2 63269641 10192854 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 63269641 10192854
    (by decide) (by decide) down3Chunk227 down3Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk230 : scan (hit3) (downCost.drop 11) 1 45268402 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk231 : scan (hit3) (downCost.drop 10) 2 63269641 10192854 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 63269641 10192854
    (by decide) (by decide) down3Chunk229 down3Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk232 : scan (hit3) (downCost.drop 10) 1 46341653 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk233 : scan (hit3) (downCost.drop 9) 2 63269641 10192854 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 63269641 10192854
    (by decide) (by decide) down3Chunk231 down3Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk234 : scan (hit3) (downCost.drop 9) 1 46577589 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk235 : scan (hit3) (downCost.drop 8) 2 63269641 10192854 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 63269641 10192854
    (by decide) (by decide) down3Chunk233 down3Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk236 : scan (hit3) (downCost.drop 8) 1 47071966 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk237 : scan (hit3) (downCost.drop 7) 2 63269641 10192854 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 63269641 10192854
    (by decide) (by decide) down3Chunk235 down3Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk238 : scan (hit3) (downCost.drop 7) 1 47330719 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk239 : scan (hit3) (downCost.drop 6) 2 63269641 10192854 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 63269641 10192854
    (by decide) (by decide) down3Chunk237 down3Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk240 : scan (hit3) (downCost.drop 6) 1 49055220 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk241 : scan (hit3) (downCost.drop 5) 2 63269641 10192854 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 63269641 10192854
    (by decide) (by decide) down3Chunk239 down3Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk242 : scan (hit3) (downCost.drop 5) 1 51100445 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk243 : scan (hit3) (downCost.drop 4) 2 63269641 10192854 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 63269641 10192854
    (by decide) (by decide) down3Chunk241 down3Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk244 : scan (hit3) (downCost.drop 4) 1 51859880 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk245 : scan (hit3) (downCost.drop 3) 2 63269641 10192854 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 63269641 10192854
    (by decide) (by decide) down3Chunk243 down3Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk246 : scan (hit3) (downCost.drop 3) 1 52254966 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk247 : scan (hit3) (downCost.drop 2) 2 63269641 10192854 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 2 63269641 10192854 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 2 63269641 10192854
    (by decide) (by decide) down3Chunk245 down3Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk248 : scan (hit3) (downCost.drop 1) 3 73462495 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 2) 3 73462495 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 2) 3 73462495 0
    (by decide) (by decide) down3Chunk220 down3Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk249 : scan (hit3) (downCost.drop 15) 2 64584279 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk250 : scan (hit3) (downCost.drop 15) 1 45052326 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk251 : scan (hit3) (downCost.drop 14) 2 64584279 8878216 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 64584279 8878216
    (by decide) (by decide) down3Chunk249 down3Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk252 : scan (hit3) (downCost.drop 14) 1 45351845 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk253 : scan (hit3) (downCost.drop 13) 2 64584279 8878216 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 64584279 8878216
    (by decide) (by decide) down3Chunk251 down3Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk254 : scan (hit3) (downCost.drop 13) 1 45843298 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk255 : scan (hit3) (downCost.drop 12) 2 64584279 8878216 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 64584279 8878216
    (by decide) (by decide) down3Chunk253 down3Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk256 : scan (hit3) (downCost.drop 12) 1 46388634 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk257 : scan (hit3) (downCost.drop 11) 2 64584279 8878216 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 64584279 8878216
    (by decide) (by decide) down3Chunk255 down3Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk258 : scan (hit3) (downCost.drop 11) 1 46583040 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk259 : scan (hit3) (downCost.drop 10) 2 64584279 8878216 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 64584279 8878216
    (by decide) (by decide) down3Chunk257 down3Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk260 : scan (hit3) (downCost.drop 10) 1 47656291 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk261 : scan (hit3) (downCost.drop 9) 2 64584279 8878216 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 64584279 8878216
    (by decide) (by decide) down3Chunk259 down3Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk262 : scan (hit3) (downCost.drop 9) 1 47892227 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk263 : scan (hit3) (downCost.drop 8) 2 64584279 8878216 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 64584279 8878216
    (by decide) (by decide) down3Chunk261 down3Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk264 : scan (hit3) (downCost.drop 8) 1 48386604 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk265 : scan (hit3) (downCost.drop 7) 2 64584279 8878216 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 64584279 8878216
    (by decide) (by decide) down3Chunk263 down3Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk266 : scan (hit3) (downCost.drop 7) 1 48645357 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk267 : scan (hit3) (downCost.drop 6) 2 64584279 8878216 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 64584279 8878216
    (by decide) (by decide) down3Chunk265 down3Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk268 : scan (hit3) (downCost.drop 6) 1 50369858 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk269 : scan (hit3) (downCost.drop 5) 2 64584279 8878216 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 64584279 8878216
    (by decide) (by decide) down3Chunk267 down3Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk270 : scan (hit3) (downCost.drop 5) 1 52415083 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk271 : scan (hit3) (downCost.drop 4) 2 64584279 8878216 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 64584279 8878216
    (by decide) (by decide) down3Chunk269 down3Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk272 : scan (hit3) (downCost.drop 4) 1 53174518 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk273 : scan (hit3) (downCost.drop 3) 2 64584279 8878216 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 64584279 8878216
    (by decide) (by decide) down3Chunk271 down3Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk274 : scan (hit3) (downCost.drop 3) 1 53569604 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk275 : scan (hit3) (downCost.drop 2) 2 64584279 8878216 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 2 64584279 8878216
    (by decide) (by decide) down3Chunk273 down3Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk276 : scan (hit3) (downCost.drop 2) 1 54391425 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk277 : scan (hit3) (downCost.drop 1) 2 64584279 8878216 = false := by
  change scan (hit3) (10192854 :: downCost.drop 2) 2 64584279 8878216 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 2) 2 64584279 8878216
    (by decide) (by decide) down3Chunk275 down3Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 3 73462495 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 1) 3 73462495 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 1) 3 73462495 0
    (by decide) (by decide) down3Chunk248 down3Chunk277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 83277851 3 3 30085745 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := SparseExchangePoints.answer
