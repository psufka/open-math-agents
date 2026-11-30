import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 248134985+98886498 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 37944918 then (if q < 33638308 then (if q < 31936760 then (if q < 30924372 then (if q < 30461109 then (if q < 30263879 then (if q < 30176837 then (if q < 30174834 then (q == 30127968) else (q == 30174834)) else (if q < 30261269 then (q == 30176837) else (q == 30261269))) else (if q < 30405298 then (if q < 30341168 then (q == 30263879) else (q == 30341168)) else (if q < 30418010 then (q == 30405298) else (q == 30418010)))) else (if q < 30646471 then (if q < 30557119 then (if q < 30556541 then (q == 30461109) else (q == 30556541)) else (if q < 30628305 then (q == 30557119) else (q == 30628305))) else (if q < 30821972 then (if q < 30754274 then (q == 30646471) else (q == 30754274)) else (if q < 30850637 then (q == 30821972) else (if q < 30893953 then (q == 30850637) else (q == 30893953)))))) else (if q < 31452046 then (if q < 31186615 then (if q < 31010771 then (if q < 30992070 then (q == 30924372) else (q == 30992070)) else (if q < 31011414 then (q == 31010771) else (q == 31011414))) else (if q < 31189803 then (if q < 31189225 then (q == 31186615) else (q == 31189225)) else (if q < 31208644 then (q == 31189803) else (if q < 31341046 then (q == 31208644) else (q == 31341046))))) else (if q < 31641488 then (if q < 31532786 then (if q < 31529845 then (q == 31452046) else (q == 31529845)) else (if q < 31569507 then (q == 31532786) else (q == 31569507))) else (if q < 31757407 then (if q < 31739605 then (q == 31641488) else (q == 31739605)) else (if q < 31758306 then (q == 31757407) else (if q < 31865927 then (q == 31758306) else (q == 31865927))))))) else (if q < 32772697 then (if q < 32211777 then (if q < 32087938 then (if q < 32023195 then (if q < 32004458 then (q == 31936760) else (q == 32004458)) else (if q < 32033123 then (q == 32023195) else (q == 32033123))) else (if q < 32199581 then (if q < 32090548 then (q == 32087938) else (q == 32090548)) else (if q < 32202191 then (q == 32199581) else (q == 32202191)))) else (if q < 32523532 then (if q < 32372289 then (if q < 32308159 then (q == 32211777) else (q == 32308159)) else (if q < 32455822 then (q == 32372289) else (q == 32455822))) else (if q < 32613462 then (if q < 32542233 then (q == 32523532) else (q == 32542233)) else (if q < 32634532 then (q == 32613462) else (if q < 32751993 then (q == 32634532) else (q == 32751993)))))) else (if q < 33270424 then (if q < 32939893 then (if q < 32838083 then (if q < 32788963 then (q == 32772697) else (q == 32788963)) else (if q < 32866252 then (q == 32838083) else (q == 32866252))) else (if q < 33100326 then (if q < 32977762 then (q == 32939893) else (q == 32977762)) else (if q < 33205324 then (q == 33100326) else (if q < 33224165 then (q == 33205324) else (q == 33224165))))) else (if q < 33471112 then (if q < 33382067 then (if q < 33273034 then (q == 33270424) else (q == 33273034)) else (if q < 33384677 then (q == 33382067) else (q == 33384677))) else (if q < 33535855 then (if q < 33520232 then (q == 33471112) else (q == 33520232)) else (if q < 33536498 then (q == 33535855) else (if q < 33616595 then (q == 33536498) else (q == 33616595)))))))) else (if q < 35554921 then (if q < 34628983 then (if q < 34099467 then (if q < 33971449 then (if q < 33725297 then (if q < 33724398 then (q == 33638308) else (q == 33724398)) else (if q < 33952859 then (q == 33725297) else (q == 33952859))) else (if q < 34020569 then (if q < 33990150 then (q == 33971449) else (q == 33990150)) else (if q < 34048738 then (q == 34020569) else (q == 34048738)))) else (if q < 34283390 then (if q < 34218647 then (if q < 34107004 then (q == 34099467) else (q == 34107004)) else (if q < 34282812 then (q == 34218647) else (q == 34282812))) else (if q < 34387810 then (if q < 34286000 then (q == 34283390) else (q == 34286000)) else (if q < 34539631 then (q == 34387810) else (if q < 34548243 then (q == 34539631) else (q == 34548243)))))) else (if q < 35119392 then (if q < 34737685 then (if q < 34718984 then (if q < 34718341 then (q == 34628983) else (q == 34718341)) else (if q < 34736786 then (q == 34718984) else (q == 34736786))) else (if q < 34906884 then (if q < 34739688 then (q == 34737685) else (q == 34739688)) else (if q < 34968149 then (q == 34906884) else (if q < 35067317 then (q == 34968149) else (q == 35067317))))) else (if q < 35295778 then (if q < 35172315 then (if q < 35135345 then (q == 35119392) else (q == 35135345)) else (if q < 35191156 then (q == 35172315) else (q == 35191156))) else (if q < 35468486 then (if q < 35465876 then (q == 35295778) else (q == 35465876)) else (if q < 35487223 then (q == 35468486) else (if q < 35552019 then (q == 35487223) else (q == 35552019))))))) else (if q < 36734505 then (if q < 36184703 then (if q < 35749466 then (if q < 35730729 then (if q < 35722117 then (q == 35554921) else (q == 35722117)) else (if q < 35749249 then (q == 35730729) else (q == 35749249))) else (if q < 35919272 then (if q < 35752076 then (q == 35749466) else (q == 35752076)) else (if q < 35919850 then (q == 35919272) else (if q < 36182093 then (q == 35919850) else (q == 36182093))))) else (if q < 36478264 then (if q < 36302456 then (if q < 36249803 then (q == 36184703) else (q == 36249803)) else (if q < 36354801 then (q == 36302456) else (q == 36354801))) else (if q < 36515234 then (if q < 36499611 then (q == 36478264) else (q == 36499611)) else (if q < 36567309 then (q == 36515234) else (if q < 36595974 then (q == 36567309) else (q == 36595974)))))) else (if q < 37262769 then (if q < 36935140 then (if q < 36931735 then (if q < 36820595 then (q == 36734505) else (q == 36820595)) else (if q < 36932238 then (q == 36931735) else (q == 36932238))) else (if q < 37102336 then (if q < 37086383 then (q == 36935140) else (q == 37086383)) else (if q < 37154067 then (q == 37102336) else (if q < 37197383 then (q == 37154067) else (q == 37197383))))) else (if q < 37502744 then (if q < 37364579 then (if q < 37314844 then (q == 37262769) else (q == 37314844)) else (if q < 37367189 then (q == 37364579) else (q == 37367189))) else (if q < 37697720 then (if q < 37519010 then (q == 37502744) else (q == 37519010)) else (if q < 37833275 then (q == 37697720) else (if q < 37835885 then (q == 37833275) else (q == 37835885))))))))) else (if q < 45091016 then (if q < 41210314 then (if q < 39281192 then (if q < 38445255 then (if q < 38201159 then (if q < 38003081 then (if q < 37947528 then (q == 37944918) else (q == 37947528)) else (if q < 38114724 then (q == 38003081) else (q == 38114724))) else (if q < 38268512 then (if q < 38265902 then (q == 38201159) else (q == 38265902)) else (if q < 38336553 then (q == 38268512) else (q == 38336553)))) else (if q < 38701496 then (if q < 38583420 then (if q < 38534300 then (q == 38445255) else (q == 38534300)) else (if q < 38611589 then (q == 38583420) else (q == 38611589))) else (if q < 38950661 then (if q < 38845663 then (q == 38701496) else (q == 38845663)) else (if q < 39016047 then (q == 38950661) else (if q < 39278290 then (q == 39016047) else (q == 39278290)))))) else (if q < 40198533 then (if q < 39469735 then (if q < 39448388 then (if q < 39281835 then (q == 39281192) else (q == 39281835)) else (if q < 39450998 then (q == 39448388) else (q == 39450998))) else (if q < 40027828 then (if q < 39698196 then (q == 39469735) else (q == 39698196)) else (if q < 40028727 then (q == 40027828) else (if q < 40031337 then (q == 40028727) else (q == 40031337))))) else (if q < 40482123 then (if q < 40293580 then (if q < 40284968 then (q == 40198533) else (q == 40284968)) else (if q < 40460776 then (q == 40293580) else (q == 40460776))) else (if q < 40917652 then (if q < 40812654 then (q == 40482123) else (q == 40812654)) else (if q < 41040216 then (q == 40917652) else (if q < 41041115 then (q == 41040216) else (q == 41041115))))))) else (if q < 43007207 then (if q < 42222702 then (if q < 41494586 then (if q < 41297356 then (if q < 41245281 then (q == 41210314) else (q == 41245281)) else (if q < 41475745 then (q == 41297356) else (q == 41475745))) else (if q < 41927430 then (if q < 41665187 then (q == 41494586) else (q == 41665187)) else (if q < 41930040 then (q == 41927430) else (q == 41930040)))) else (if q < 42488133 then (if q < 42260571 then (if q < 42223280 then (q == 42222702) else (q == 42223280)) else (if q < 42427767 then (q == 42260571) else (q == 42427767))) else (if q < 42658231 then (if q < 42565932 then (q == 42488133) else (q == 42565932)) else (if q < 42677575 then (q == 42658231) else (if q < 42899404 then (q == 42677575) else (q == 42899404)))))) else (if q < 44013849 then (if q < 43264347 then (if q < 43124025 then (if q < 43008106 then (q == 43007207) else (q == 43008106)) else (if q < 43235668 then (q == 43124025) else (q == 43235668))) else (if q < 43670619 then (if q < 43405766 then (q == 43264347) else (q == 43405766)) else (if q < 43822440 then (q == 43670619) else (if q < 44011239 then (q == 43822440) else (q == 44011239))))) else (if q < 44455124 then (if q < 44306511 then (if q < 44189693 then (q == 44013849) else (q == 44189693)) else (if q < 44418154 then (q == 44306511) else (q == 44418154))) else (if q < 44761384 then (if q < 44571942 then (q == 44455124) else (q == 44571942)) else (if q < 45004926 then (q == 44761384) else (if q < 45023627 then (q == 45004926) else (q == 45023627)))))))) else (if q < 49567777 then (if q < 47286468 then (if q < 46273502 then (if q < 45754428 then (if q < 45319477 then (if q < 45202659 then (q == 45091016) else (q == 45202659)) else (if q < 45637610 then (q == 45319477) else (q == 45637610))) else (if q < 46103404 then (if q < 45773165 then (q == 45754428) else (q == 45773165)) else (if q < 46205792 then (q == 46103404) else (q == 46205792)))) else (if q < 46785553 then (if q < 46501963 then (if q < 46385145 then (q == 46273502) else (q == 46385145)) else (if q < 46538933 then (q == 46501963) else (q == 46538933))) else (if q < 47218180 then (if q < 46990618 then (q == 46785553) else (q == 46990618)) else (if q < 47221082 then (q == 47218180) else (if q < 47285890 then (q == 47221082) else (q == 47285890)))))) else (if q < 48468954 then (if q < 47721419 then (if q < 47548711 then (if q < 47388278 then (q == 47286468) else (q == 47388278)) else (if q < 47551321 then (q == 47548711) else (q == 47551321))) else (if q < 48233470 then (if q < 47968617 then (q == 47721419) else (q == 47968617)) else (if q < 48298856 then (q == 48233470) else (if q < 48400666 then (q == 48298856) else (q == 48400666))))) else (if q < 48869362 then (if q < 48733807 then (if q < 48731197 then (q == 48468954) else (q == 48731197)) else (if q < 48752544 then (q == 48733807) else (q == 48752544))) else (if q < 49185171 then (if q < 48981005 then (q == 48869362) else (q == 48981005)) else (if q < 49301989 then (q == 49185171) else (if q < 49481342 then (q == 49301989) else (q == 49481342))))))) else (if q < 53463854 then (if q < 51848741 then (if q < 50484475 then (if q < 50317279 then (if q < 50200461 then (q == 49567777) else (q == 50200461)) else (if q < 50367657 then (q == 50317279) else (q == 50367657))) else (if q < 50947996 then (if q < 50836353 then (q == 50484475) else (q == 50836353)) else (if q < 51064814 then (q == 50947996) else (if q < 51268980 then (q == 51064814) else (q == 51268980))))) else (if q < 52451466 then (if q < 52281368 then (if q < 51951129 then (q == 51848741) else (q == 51951129)) else (if q < 52284270 then (q == 52281368) else (q == 52284270))) else (if q < 53031805 then (if q < 52963517 then (q == 52451466) else (q == 52963517)) else (if q < 53294048 then (q == 53031805) else (if q < 53296658 then (q == 53294048) else (q == 53296658)))))) else (if q < 58584798 then (if q < 55488601 then (if q < 54930508 then (if q < 54044193 then (q == 53463854) else (q == 54044193)) else (if q < 55047326 then (q == 54930508) else (q == 55047326))) else (if q < 57014317 then (if q < 56671087 then (q == 55488601) else (q == 56671087)) else (if q < 57572410 then (q == 57014317) else (if q < 58026705 then (q == 57572410) else (q == 58026705))))) else (if q < 61233938 then (if q < 59767284 then (if q < 58754896 then (q == 58584798) else (q == 58754896)) else (if q < 60551789 then (q == 59767284) else (q == 60551789))) else (if q < 63317747 then (if q < 61734275 then (q == 61233938) else (q == 61734275)) else (if q < 64330135 then (q == 63317747) else (if q < 66297126 then (q == 64330135) else (q == 66297126))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 248134985 30085745 hit5) (upCost.drop 0) 5 68800753 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 21) 3 66297126 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 21) 2 45050957 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 20) 3 66297126 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 21) 3 66297126 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 21) 3 66297126 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 20) 2 45291688 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 19) 3 66297126 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 20) 3 66297126 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 20) 3 66297126 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 19) 2 45379295 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 18) 3 66297126 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 19) 3 66297126 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 19) 3 66297126 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 18) 2 45877559 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 17) 3 66297126 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 18) 3 66297126 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 18) 3 66297126 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 17) 2 45990064 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 16) 3 66297126 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 17) 3 66297126 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 17) 3 66297126 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 16) 2 46355429 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 15) 3 66297126 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 16) 3 66297126 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 16) 3 66297126 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 15) 2 46765173 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 14) 3 66297126 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 3 66297126 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 3 66297126 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 15) 2 47064692 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 15) 1 27532739 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 14) 2 47064692 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 47064692 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 47064692 19232434
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 13) 3 66297126 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 3 66297126 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 3 66297126 0
    (by decide) (by decide) down5Chunk14 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 15) 2 47556145 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 15) 1 28024192 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 14) 2 47556145 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 47556145 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 47556145 18740981
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 14) 1 28323711 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 13) 2 47556145 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 47556145 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 47556145 18740981
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 12) 3 66297126 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 3 66297126 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 3 66297126 0
    (by decide) (by decide) down5Chunk18 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 15) 2 48101481 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 15) 1 28569528 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 14) 2 48101481 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 48101481 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 48101481 18195645
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 14) 1 28869047 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 13) 2 48101481 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 48101481 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 48101481 18195645
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 13) 1 29360500 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 12) 2 48101481 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 48101481 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 48101481 18195645
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 11) 3 66297126 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 3 66297126 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 3 66297126 0
    (by decide) (by decide) down5Chunk24 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 15) 2 48295887 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 15) 1 28763934 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 14) 2 48295887 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 48295887 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 48295887 18001239
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 14) 1 29063453 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 13) 2 48295887 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 48295887 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 48295887 18001239
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 13) 1 29554906 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 12) 2 48295887 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 48295887 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 48295887 18001239
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 12) 1 30100242 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 11) 2 48295887 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 48295887 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 48295887 18001239
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 10) 3 66297126 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 3 66297126 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 3 66297126 0
    (by decide) (by decide) down5Chunk32 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 15) 2 49369138 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 15) 1 29837185 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 14) 2 49369138 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 49369138 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 49369138 16927988
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 14) 1 30136704 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 13) 2 49369138 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 49369138 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 49369138 16927988
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 13) 1 30628157 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 12) 2 49369138 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 49369138 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 49369138 16927988
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 12) 1 31173493 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 11) 2 49369138 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 49369138 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 49369138 16927988
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 11) 1 31367899 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 10) 2 49369138 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 49369138 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 49369138 16927988
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 9) 3 66297126 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 3 66297126 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 3 66297126 0
    (by decide) (by decide) down5Chunk42 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 15) 2 49605074 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 15) 1 30073121 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 14) 2 49605074 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 49605074 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 49605074 16692052
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 14) 1 30372640 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 13) 2 49605074 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 49605074 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 49605074 16692052
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 13) 1 30864093 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 12) 2 49605074 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 49605074 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 49605074 16692052
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 12) 1 31409429 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 11) 2 49605074 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 49605074 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 49605074 16692052
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 11) 1 31603835 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 10) 2 49605074 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 49605074 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 49605074 16692052
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 10) 1 32677086 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 9) 2 49605074 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 49605074 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 49605074 16692052
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 8) 3 66297126 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 3 66297126 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 3 66297126 0
    (by decide) (by decide) down5Chunk54 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 15) 2 50099451 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 15) 1 30567498 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 14) 2 50099451 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 50099451 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 50099451 16197675
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 14) 1 30867017 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 13) 2 50099451 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 50099451 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 50099451 16197675
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 13) 1 31358470 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 12) 2 50099451 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 50099451 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 50099451 16197675
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 12) 1 31903806 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 11) 2 50099451 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 50099451 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 50099451 16197675
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 11) 1 32098212 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 10) 2 50099451 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 50099451 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 50099451 16197675
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 10) 1 33171463 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 9) 2 50099451 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 50099451 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 50099451 16197675
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 9) 1 33407399 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 50099451 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 50099451 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 50099451 16197675
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 7) 3 66297126 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 3 66297126 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 3 66297126 0
    (by decide) (by decide) down5Chunk68 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 15) 2 50358204 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 15) 1 30826251 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 14) 2 50358204 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 50358204 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 50358204 15938922
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 14) 1 31125770 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 13) 2 50358204 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 50358204 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 50358204 15938922
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 13) 1 31617223 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 12) 2 50358204 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 50358204 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 50358204 15938922
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 12) 1 32162559 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 11) 2 50358204 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 50358204 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 50358204 15938922
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 11) 1 32356965 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 10) 2 50358204 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 50358204 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 50358204 15938922
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 10) 1 33430216 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 9) 2 50358204 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 50358204 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 50358204 15938922
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 9) 1 33666152 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 8) 2 50358204 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 50358204 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 50358204 15938922
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 8) 1 34160529 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 7) 2 50358204 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 50358204 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 50358204 15938922
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 6) 3 66297126 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 3 66297126 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 3 66297126 0
    (by decide) (by decide) down5Chunk84 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 15) 2 52082705 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 15) 1 32550752 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 14) 2 52082705 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 52082705 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 52082705 14214421
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 14) 1 32850271 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 13) 2 52082705 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 52082705 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 52082705 14214421
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 13) 1 33341724 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 12) 2 52082705 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 52082705 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 52082705 14214421
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 12) 1 33887060 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 11) 2 52082705 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 52082705 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 52082705 14214421
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 11) 1 34081466 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 10) 2 52082705 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 52082705 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 52082705 14214421
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 10) 1 35154717 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 9) 2 52082705 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 52082705 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 52082705 14214421
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 9) 1 35390653 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 8) 2 52082705 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 52082705 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 52082705 14214421
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 8) 1 35885030 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 7) 2 52082705 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 52082705 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 52082705 14214421
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 7) 1 36143783 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 6) 2 52082705 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 52082705 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 52082705 14214421
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 5) 3 66297126 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 66297126 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 66297126 0
    (by decide) (by decide) down5Chunk102 down5Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 15) 2 54127930 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 15) 1 34595977 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 14) 2 54127930 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 54127930 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 54127930 12169196
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 14) 1 34895496 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 13) 2 54127930 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 54127930 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 54127930 12169196
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 13) 1 35386949 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 12) 2 54127930 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 54127930 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 54127930 12169196
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 12) 1 35932285 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 11) 2 54127930 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 54127930 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 54127930 12169196
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 11) 1 36126691 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 10) 2 54127930 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 54127930 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 54127930 12169196
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 10) 1 37199942 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 9) 2 54127930 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 54127930 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 54127930 12169196
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 9) 1 37435878 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 8) 2 54127930 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 54127930 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 54127930 12169196
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 8) 1 37930255 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 7) 2 54127930 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 54127930 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 54127930 12169196
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 7) 1 38189008 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 6) 2 54127930 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 54127930 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 54127930 12169196
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 6) 1 39913509 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 5) 2 54127930 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 54127930 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 54127930 12169196
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 4) 3 66297126 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 66297126 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 66297126 0
    (by decide) (by decide) down5Chunk122 down5Chunk143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 15) 2 54887365 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 15) 1 35355412 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 14) 2 54887365 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 54887365 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 54887365 11409761
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 14) 1 35654931 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 13) 2 54887365 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 54887365 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 54887365 11409761
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 13) 1 36146384 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 12) 2 54887365 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 54887365 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 54887365 11409761
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 12) 1 36691720 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 11) 2 54887365 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 54887365 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 54887365 11409761
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 11) 1 36886126 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 10) 2 54887365 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 54887365 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 54887365 11409761
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 10) 1 37959377 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 9) 2 54887365 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 54887365 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 54887365 11409761
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 9) 1 38195313 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 8) 2 54887365 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 54887365 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 54887365 11409761
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 8) 1 38689690 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 7) 2 54887365 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 54887365 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 54887365 11409761
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 7) 1 38948443 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 6) 2 54887365 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 54887365 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 54887365 11409761
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 6) 1 40672944 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 5) 2 54887365 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 54887365 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 54887365 11409761
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 5) 1 42718169 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 4) 2 54887365 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 54887365 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 54887365 11409761
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 3) 3 66297126 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 66297126 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 66297126 0
    (by decide) (by decide) down5Chunk144 down5Chunk167

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 15) 2 55282451 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 15) 1 35750498 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 14) 2 55282451 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 55282451 11014675
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 14) 1 36050017 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 13) 2 55282451 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 55282451 11014675
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 13) 1 36541470 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 12) 2 55282451 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 55282451 11014675
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 12) 1 37086806 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 11) 2 55282451 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 55282451 11014675
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 11) 1 37281212 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 10) 2 55282451 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 55282451 11014675
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 10) 1 38354463 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 9) 2 55282451 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 55282451 11014675
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 9) 1 38590399 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 8) 2 55282451 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 55282451 11014675
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 8) 1 39084776 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 7) 2 55282451 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 55282451 11014675
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 7) 1 39343529 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 6) 2 55282451 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 55282451 11014675
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 6) 1 41068030 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 5) 2 55282451 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 55282451 11014675
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 5) 1 43113255 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 4) 2 55282451 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 55282451 11014675
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 4) 1 43872690 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 3) 2 55282451 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 55282451 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 55282451 11014675
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 2) 3 66297126 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 3 66297126 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 3 66297126 0
    (by decide) (by decide) down5Chunk168 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 15) 2 56104272 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 15) 1 36572319 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 14) 2 56104272 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 56104272 10192854
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 14) 1 36871838 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 13) 2 56104272 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 56104272 10192854
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 13) 1 37363291 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 12) 2 56104272 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 56104272 10192854
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 12) 1 37908627 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 11) 2 56104272 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 56104272 10192854
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 11) 1 38103033 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 10) 2 56104272 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 56104272 10192854
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 10) 1 39176284 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 9) 2 56104272 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 56104272 10192854
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 9) 1 39412220 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 8) 2 56104272 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 56104272 10192854
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 8) 1 39906597 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 7) 2 56104272 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 56104272 10192854
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 7) 1 40165350 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 6) 2 56104272 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 56104272 10192854
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 6) 1 41889851 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 5) 2 56104272 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 56104272 10192854
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 5) 1 43935076 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 4) 2 56104272 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 56104272 10192854
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 4) 1 44694511 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 3) 2 56104272 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 56104272 10192854
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 3) 1 45089597 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 2) 2 56104272 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 56104272 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 56104272 10192854
    (by decide) (by decide) down5Chunk219 down5Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 1) 3 66297126 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 3 66297126 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 3 66297126 0
    (by decide) (by decide) down5Chunk194 down5Chunk221

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 15) 2 57418910 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 15) 1 37886957 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 14) 2 57418910 8878216 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 57418910 8878216
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 14) 1 38186476 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 13) 2 57418910 8878216 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 57418910 8878216
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 13) 1 38677929 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 12) 2 57418910 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 57418910 8878216
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 12) 1 39223265 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 11) 2 57418910 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 57418910 8878216
    (by decide) (by decide) down5Chunk229 down5Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 11) 1 39417671 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 10) 2 57418910 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 57418910 8878216
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 10) 1 40490922 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 9) 2 57418910 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 57418910 8878216
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 9) 1 40726858 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 8) 2 57418910 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 57418910 8878216
    (by decide) (by decide) down5Chunk235 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 8) 1 41221235 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 7) 2 57418910 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 57418910 8878216
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 7) 1 41479988 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 6) 2 57418910 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 57418910 8878216
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 6) 1 43204489 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 5) 2 57418910 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 57418910 8878216
    (by decide) (by decide) down5Chunk241 down5Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 5) 1 45249714 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 4) 2 57418910 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 57418910 8878216
    (by decide) (by decide) down5Chunk243 down5Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 4) 1 46009149 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 3) 2 57418910 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 57418910 8878216
    (by decide) (by decide) down5Chunk245 down5Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk248 : scan (hit5) (downCost.drop 3) 1 46404235 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk249 : scan (hit5) (downCost.drop 2) 2 57418910 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 57418910 8878216
    (by decide) (by decide) down5Chunk247 down5Chunk248

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk250 : scan (hit5) (downCost.drop 2) 1 47226056 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk251 : scan (hit5) (downCost.drop 1) 2 57418910 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 57418910 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 57418910 8878216
    (by decide) (by decide) down5Chunk249 down5Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 66297126 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 3 66297126 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 3 66297126 0
    (by decide) (by decide) down5Chunk222 down5Chunk251

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 248134985 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 248134985 98886498 3 5 30085745 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := SparseExchangePoints.answer
