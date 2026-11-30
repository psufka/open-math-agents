import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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



private def downCost : List ℕ := [656109,2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private def hit3 (q : ℕ) : Bool := (if q < 28714636 then (if q < 15020042 then (if q < 8942677 then (if q < 6000799 then (if q < 4530904 then (if q < 3977699 then (if q < 3685277 then (if q < 3526014 then (if q < 3293107 then (if q < 3230164 then (q == 3197340) else (if q < 3236420 then (q == 3230164) else (q == 3236420))) else (if q < 3302565 then (q == 3293107) else (if q < 3370396 then (q == 3302565) else (q == 3370396)))) else (if q < 3607868 then (if q < 3545091 then (q == 3526014) else (if q < 3576425 then (q == 3545091) else (q == 3576425))) else (if q < 3634548 then (q == 3607868) else (if q < 3656326 then (q == 3634548) else (q == 3656326))))) else (if q < 3818163 then (if q < 3793054 then (if q < 3712287 then (q == 3685277) else (if q < 3775064 then (q == 3712287) else (q == 3775064))) else (if q < 3804886 then (q == 3793054) else (if q < 3805347 then (q == 3804886) else (q == 3805347)))) else (if q < 3904423 then (if q < 3823623 then (q == 3818163) else (if q < 3856076 then (q == 3823623) else (q == 3856076))) else (if q < 3972811 then (if q < 3944875 then (q == 3904423) else (q == 3944875)) else (if q < 3975256 then (q == 3972811) else (q == 3975256)))))) else (if q < 4156663 then (if q < 4050100 then (if q < 3986565 then (if q < 3980309 then (q == 3977699) else (if q < 3983955 then (q == 3980309) else (q == 3983955))) else (if q < 4039999 then (q == 3986565) else (if q < 4040495 then (q == 4039999) else (q == 4040495)))) else (if q < 4123585 then (if q < 4063542 then (q == 4050100) else (if q < 4110650 then (q == 4063542) else (q == 4110650))) else (if q < 4132884 then (q == 4123585) else (if q < 4143441 then (q == 4132884) else (q == 4143441))))) else (if q < 4379826 then (if q < 4313539 then (if q < 4156764 then (q == 4156663) else (if q < 4185614 then (q == 4156764) else (q == 4185614))) else (if q < 4323960 then (q == 4313539) else (if q < 4364268 then (q == 4323960) else (q == 4364268)))) else (if q < 4460650 then (if q < 4385686 then (q == 4379826) else (if q < 4418906 then (q == 4385686) else (q == 4418906))) else (if q < 4469756 then (if q < 4462516 then (q == 4460650) else (q == 4462516)) else (if q < 4475593 then (q == 4469756) else (q == 4475593))))))) else (if q < 5246028 then (if q < 4719703 then (if q < 4603611 then (if q < 4552882 then (if q < 4535871 then (q == 4530904) else (if q < 4538402 then (q == 4535871) else (q == 4538402))) else (if q < 4577559 then (q == 4552882) else (if q < 4589391 then (q == 4577559) else (q == 4589391)))) else (if q < 4668714 then (if q < 4608313 then (q == 4603611) else (if q < 4651958 then (q == 4608313) else (q == 4651958))) else (if q < 4694377 then (q == 4668714) else (if q < 4708500 then (q == 4694377) else (q == 4708500))))) else (if q < 5127361 then (if q < 4999245 then (if q < 4818313 then (q == 4719703) else (if q < 4960165 then (q == 4818313) else (q == 4960165))) else (if q < 5018743 then (q == 4999245) else (if q < 5052387 then (q == 5018743) else (q == 5052387)))) else (if q < 5169051 then (if q < 5159897 then (q == 5127361) else (if q < 5166441 then (q == 5159897) else (q == 5166441))) else (if q < 5222485 then (if q < 5210051 then (q == 5169051) else (q == 5210051)) else (if q < 5222981 then (q == 5222485) else (q == 5222981)))))) else (if q < 5505858 then (if q < 5392792 then (if q < 5325927 then (if q < 5255486 then (q == 5246028) else (if q < 5271540 then (q == 5255486) else (q == 5271540))) else (if q < 5335059 then (q == 5325927) else (if q < 5376656 then (q == 5335059) else (q == 5376656)))) else (if q < 5431872 then (if q < 5424717 then (q == 5392792) else (if q < 5425616 then (q == 5424717) else (q == 5425616))) else (if q < 5468360 then (q == 5431872) else (if q < 5498017 then (q == 5468360) else (q == 5498017))))) else (if q < 5732091 then (if q < 5713390 then (if q < 5548259 then (q == 5505858) else (if q < 5645002 then (q == 5548259) else (q == 5645002))) else (if q < 5718357 then (q == 5713390) else (if q < 5720888 then (q == 5718357) else (q == 5720888)))) else (if q < 5771877 then (if q < 5760045 then (q == 5732091) else (if q < 5769086 then (q == 5760045) else (q == 5769086))) else (if q < 5876863 then (if q < 5790799 then (q == 5771877) else (q == 5790799)) else (if q < 5907432 then (q == 5876863) else (q == 5907432)))))))) else (if q < 7527603 then (if q < 6730745 then (if q < 6253393 then (if q < 6110432 then (if q < 6059065 then (if q < 6003021 then (q == 6000799) else (if q < 6051528 then (q == 6003021) else (q == 6051528))) else (if q < 6079686 then (q == 6059065) else (if q < 6099875 then (q == 6079686) else (q == 6099875)))) else (if q < 6185562 then (if q < 6172252 then (q == 6110432) else (if q < 6172285 then (q == 6172252) else (q == 6172285))) else (if q < 6201229 then (q == 6185562) else (if q < 6234873 then (q == 6201229) else (q == 6234873))))) else (if q < 6614358 then (if q < 6517545 then (if q < 6392537 then (q == 6253393) else (if q < 6505393 then (q == 6392537) else (q == 6505393))) else (if q < 6575278 then (q == 6517545) else (if q < 6607203 then (q == 6575278) else (q == 6607203)))) else (if q < 6657968 then (if q < 6635705 then (q == 6614358) else (if q < 6650846 then (q == 6635705) else (q == 6650846))) else (if q < 6688344 then (if q < 6661368 then (q == 6657968) else (q == 6661368)) else (if q < 6692122 then (q == 6688344) else (q == 6692122)))))) else (if q < 7187542 then (if q < 6919820 then (if q < 6792581 then (if q < 6752523 then (q == 6730745) else (if q < 6781474 then (q == 6752523) else (q == 6781474))) else (if q < 6910676 then (q == 6792581) else (if q < 6914256 then (q == 6910676) else (q == 6914256)))) else (if q < 6933097 then (if q < 6923611 then (q == 6919820) else (if q < 6925882 then (q == 6923611) else (q == 6925882))) else (if q < 7019378 then (q == 6933097) else (if q < 7071453 then (q == 7019378) else (q == 7071453))))) else (if q < 7354738 then (if q < 7292918 then (if q < 7193798 then (q == 7187542) else (if q < 7268683 then (q == 7193798) else (q == 7268683))) else (if q < 7343517 then (q == 7292918) else (if q < 7343647 then (q == 7343517) else (q == 7343647)))) else (if q < 7435879 then (if q < 7355349 then (q == 7354738) else (if q < 7418868 then (q == 7355349) else (q == 7418868))) else (if q < 7508526 then (if q < 7450938 then (q == 7435879) else (q == 7450938)) else (if q < 7515250 then (q == 7508526) else (q == 7515250))))))) else (if q < 8334584 then (if q < 7843854 then (if q < 7687879 then (if q < 7658211 then (if q < 7590380 then (q == 7527603) else (if q < 7620169 then (q == 7590380) else (q == 7620169))) else (if q < 7671146 then (q == 7658211) else (if q < 7673756 then (q == 7671146) else (q == 7673756)))) else (if q < 7701527 then (if q < 7699082 then (q == 7687879) else (if q < 7701310 then (q == 7699082) else (q == 7701310))) else (if q < 7704510 then (q == 7701527) else (if q < 7840454 then (q == 7704510) else (q == 7840454))))) else (if q < 8106097 then (if q < 7926644 then (if q < 7874608 then (q == 7843854) else (if q < 7901740 then (q == 7874608) else (q == 7901740))) else (if q < 8093162 then (q == 7926644) else (if q < 8096742 then (q == 8093162) else (q == 8096742)))) else (if q < 8201864 then (if q < 8139276 then (q == 8106097) else (if q < 8197399 then (q == 8139276) else (q == 8197399))) else (if q < 8257175 then (if q < 8256061 then (q == 8201864) else (q == 8256061)) else (if q < 8275138 then (q == 8257175) else (q == 8275138)))))) else (if q < 8691012 then (if q < 8381014 then (if q < 8367737 then (if q < 8337915 then (q == 8334584) else (if q < 8355905 then (q == 8337915) else (q == 8355905))) else (if q < 8368198 then (q == 8367737) else (if q < 8376284 then (q == 8368198) else (q == 8376284)))) else (if q < 8520914 then (if q < 8431256 then (q == 8381014) else (if q < 8513416 then (q == 8431256) else (q == 8513416))) else (if q < 8673501 then (if q < 8601354 then (q == 8520914) else (q == 8601354)) else (if q < 8686436 then (q == 8673501) else (q == 8686436))))) else (if q < 8840697 then (if q < 8719514 then (if q < 8697369 then (q == 8691012) else (if q < 8697736 then (q == 8697369) else (q == 8697736))) else (if q < 8748465 then (q == 8719514) else (if q < 8802655 then (q == 8748465) else (q == 8802655)))) else (if q < 8876390 then (if q < 8853632 then (q == 8840697) else (if q < 8856242 then (q == 8853632) else (q == 8856242))) else (if q < 8886811 then (if q < 8883796 then (q == 8876390) else (q == 8883796)) else (if q < 8886996 then (q == 8886811) else (q == 8886996))))))))) else (if q < 12003432 then (if q < 10398247 then (if q < 9703400 then (if q < 9268449 then (if q < 9109130 then (if q < 9038444 then (if q < 8981757 then (q == 8942677) else (if q < 9001255 then (q == 8981757) else (q == 9001255))) else (if q < 9084226 then (q == 9038444) else (if q < 9106128 then (q == 9084226) else (q == 9106128)))) else (if q < 9120435 then (if q < 9115733 then (q == 9109130) else (if q < 9119063 then (q == 9115733) else (q == 9119063))) else (if q < 9192563 then (q == 9120435) else (if q < 9260951 then (q == 9192563) else (q == 9260951))))) else (if q < 9444904 then (if q < 9306558 then (if q < 9271351 then (q == 9268449) else (if q < 9277607 then (q == 9271351) else (q == 9277607))) else (if q < 9438547 then (q == 9306558) else (if q < 9439661 then (q == 9438547) else (q == 9439661)))) else (if q < 9613742 then (if q < 9517070 then (q == 9444904) else (if q < 9596537 then (q == 9517070) else (q == 9596537))) else (if q < 9690212 then (if q < 9671501 then (q == 9613742) else (q == 9671501)) else (if q < 9695902 then (q == 9690212) else (q == 9695902)))))) else (if q < 10183741 then (if q < 9785832 then (if q < 9731902 then (if q < 9703978 then (q == 9703400) else (if q < 9729292 then (q == 9703978) else (q == 9729292))) else (if q < 9748790 then (q == 9731902) else (if q < 9785336 then (q == 9748790) else (q == 9785336)))) else (if q < 9888778 then (if q < 9808879 then (q == 9785832) else (if q < 9879855 then (q == 9808879) else (q == 9879855))) else (if q < 9893635 then (q == 9888778) else (if q < 10010453 then (q == 9893635) else (q == 10010453))))) else (if q < 10289995 then (if q < 10281208 then (if q < 10207853 then (q == 10183741) else (if q < 10276241 then (q == 10207853) else (q == 10276241))) else (if q < 10283739 then (q == 10281208) else (if q < 10288614 then (q == 10283739) else (q == 10288614)))) else (if q < 10322896 then (if q < 10301549 then (q == 10289995) else (if q < 10302921 then (q == 10301549) else (q == 10302921))) else (if q < 10353650 then (if q < 10334728 then (q == 10322896) else (q == 10334728)) else (if q < 10375049 then (q == 10353650) else (q == 10375049))))))) else (if q < 11170054 then (if q < 10716366 then (if q < 10487905 then (if q < 10443437 then (if q < 10418393 then (q == 10398247) else (if q < 10439714 then (q == 10418393) else (q == 10439714))) else (if q < 10450935 then (q == 10443437) else (if q < 10460093 then (q == 10450935) else (q == 10460093)))) else (if q < 10627390 then (if q < 10489044 then (q == 10487905) else (if q < 10563650 then (q == 10489044) else (q == 10563650))) else (if q < 10640480 then (q == 10627390) else (if q < 10708868 then (q == 10640480) else (q == 10708868))))) else (if q < 10886464 then (if q < 10797724 then (if q < 10764080 then (q == 10716366) else (if q < 10779023 then (q == 10764080) else (q == 10779023))) else (if q < 10853987 then (q == 10797724) else (if q < 10880989 then (q == 10853987) else (q == 10880989)))) else (if q < 10955388 then (if q < 10892821 then (q == 10886464) else (if q < 10931276 then (q == 10892821) else (q == 10931276))) else (if q < 11080396 then (if q < 11076121 then (q == 10955388) else (q == 11076121)) else (if q < 11138129 then (q == 11080396) else (q == 11138129)))))) else (if q < 11580733 then (if q < 11213697 then (if q < 11192939 then (if q < 11176310 then (q == 11170054) else (if q < 11177209 then (q == 11176310) else (q == 11177209))) else (if q < 11196707 then (q == 11192939) else (if q < 11204244 then (q == 11196707) else (q == 11204244)))) else (if q < 11293596 then (if q < 11235440 then (q == 11213697) else (if q < 11251195 then (q == 11235440) else (q == 11251195))) else (if q < 11430781 then (if q < 11388015 then (q == 11293596) else (q == 11388015)) else (if q < 11472481 then (q == 11430781) else (q == 11472481))))) else (if q < 11891354 then (if q < 11822966 then (if q < 11600879 then (q == 11580733) else (if q < 11670391 then (q == 11600879) else (q == 11670391))) else (if q < 11855769 then (q == 11822966) else (if q < 11884252 then (q == 11855769) else (q == 11884252)))) else (if q < 11923845 then (if q < 11898852 then (q == 11891354) else (if q < 11917589 then (q == 11898852) else (q == 11917589))) else (if q < 11979889 then (if q < 11977444 then (q == 11923845) else (q == 11977444)) else (if q < 11998730 then (q == 11979889) else (q == 11998730)))))))) else (if q < 13439472 then (if q < 12964798 then (if q < 12413862 then (if q < 12256986 then (if q < 12216632 then (if q < 12063475 then (q == 12003432) else (if q < 12075307 then (q == 12063475) else (q == 12075307))) else (if q < 12239687 then (q == 12216632) else (if q < 12250730 then (q == 12239687) else (q == 12250730)))) else (if q < 12386730 then (if q < 12358796 then (q == 12256986) else (if q < 12379193 then (q == 12358796) else (q == 12379193))) else (if q < 12403305 then (q == 12386730) else (if q < 12406705 then (q == 12403305) else (q == 12406705))))) else (if q < 12656013 then (if q < 12570501 then (if q < 12417926 then (q == 12413862) else (if q < 12437459 then (q == 12417926) else (q == 12437459))) else (if q < 12613267 then (q == 12570501) else (if q < 12631787 then (q == 12613267) else (q == 12631787)))) else (if q < 12683357 then (if q < 12659593 then (q == 12656013) else (if q < 12668948 then (q == 12659593) else (q == 12668948))) else (if q < 12846706 then (if q < 12764715 then (q == 12683357) else (q == 12764715)) else (if q < 12939135 then (q == 12846706) else (q == 12939135)))))) else (if q < 13260587 then (if q < 13159930 then (if q < 12992277 then (if q < 12987222 then (q == 12964798) else (if q < 12989832 then (q == 12987222) else (q == 12989832))) else (if q < 13066738 then (q == 12992277) else (if q < 13106331 then (q == 13066738) else (q == 13106331)))) else (if q < 13185918 then (if q < 13162375 then (q == 13159930) else (if q < 13164205 then (q == 13162375) else (q == 13164205))) else (if q < 13253863 then (q == 13185918) else (if q < 13260119 then (q == 13253863) else (q == 13260119))))) else (if q < 13399118 then (if q < 13365506 then (if q < 13289070 then (q == 13260587) else (if q < 13322808 then (q == 13289070) else (q == 13322808))) else (if q < 13371762 then (q == 13365506) else (if q < 13397772 then (q == 13371762) else (q == 13397772)))) else (if q < 13416483 then (if q < 13403548 then (q == 13399118) else (if q < 13408250 then (q == 13403548) else (q == 13408250))) else (if q < 13422173 then (if q < 13419093 then (q == 13416483) else (q == 13419093)) else (if q < 13427416 then (q == 13422173) else (q == 13427416))))))) else (if q < 14258753 then (if q < 14002512 then (if q < 13671981 then (if q < 13579049 then (if q < 13446647 then (q == 13439472) else (if q < 13449847 then (q == 13446647) else (q == 13449847))) else (if q < 13596348 then (q == 13579049) else (if q < 13647077 then (q == 13596348) else (q == 13647077)))) else (if q < 13865843 then (if q < 13814273 then (q == 13671981) else (if q < 13818680 then (q == 13814273) else (q == 13818680))) else (if q < 13977186 then (q == 13865843) else (if q < 14001398 then (q == 13977186) else (q == 14001398))))) else (if q < 14087241 then (if q < 14036605 then (if q < 14007654 then (q == 14002512) else (if q < 14029192 then (q == 14007654) else (q == 14029192))) else (if q < 14079704 then (q == 14036605) else (if q < 14079921 then (q == 14079704) else (q == 14079921)))) else (if q < 14172318 then (if q < 14147284 then (q == 14087241) else (if q < 14169708 then (q == 14147284) else (q == 14169708))) else (if q < 14176593 then (if q < 14174763 then (q == 14172318) else (q == 14174763)) else (if q < 14183623 then (q == 14176593) else (q == 14183623)))))) else (if q < 14746592 then (if q < 14442706 then (if q < 14326584 then (if q < 14266251 then (q == 14258753) else (if q < 14272507 then (q == 14266251) else (q == 14272507))) else (if q < 14435139 then (q == 14326584) else (if q < 14442605 then (q == 14435139) else (q == 14442605)))) else (if q < 14554248 then (if q < 14471556 then (q == 14442706) else (if q < 14505294 then (q == 14471556) else (q == 14505294))) else (if q < 14590736 then (if q < 14580258 then (q == 14554248) else (q == 14580258)) else (if q < 14609902 then (q == 14590736) else (q == 14609902))))) else (if q < 14875333 then (if q < 14863501 then (if q < 14761535 then (q == 14746592) else (if q < 14851465 then (q == 14761535) else (q == 14851465))) else (if q < 14864400 then (q == 14863501) else (if q < 14865772 then (q == 14864400) else (q == 14865772)))) else (if q < 14959268 then (if q < 14930515 then (q == 14875333) else (if q < 14937900 then (q == 14930515) else (q == 14937900))) else (if q < 15006288 then (if q < 15001166 then (q == 14959268) else (q == 15001166)) else (if q < 15013786 then (q == 15006288) else (q == 15013786)))))))))) else (if q < 21337662 then (if q < 18055465 then (if q < 16626326 then (if q < 15729703 then (if q < 15366109 then (if q < 15190140 then (if q < 15076086 then (if q < 15022944 then (q == 15020042) else (if q < 15051895 then (q == 15022944) else (q == 15051895))) else (if q < 15099629 then (q == 15076086) else (if q < 15159672 then (q == 15099629) else (q == 15159672)))) else (if q < 15262190 then (if q < 15190241 then (q == 15190140) else (if q < 15219091 then (q == 15190241) else (q == 15219091))) else (if q < 15269727 then (q == 15262190) else (if q < 15341874 then (q == 15269727) else (q == 15341874))))) else (if q < 15492059 then (if q < 15454993 then (if q < 15416838 then (q == 15366109) else (if q < 15449315 then (q == 15416838) else (q == 15449315))) else (if q < 15455571 then (q == 15454993) else (if q < 15484522 then (q == 15455571) else (q == 15484522)))) else (if q < 15611036 then (if q < 15494127 then (q == 15492059) else (if q < 15509070 then (q == 15494127) else (q == 15509070))) else (if q < 15622868 then (if q < 15617625 then (q == 15611036) else (q == 15617625)) else (if q < 15638972 then (q == 15622868) else (q == 15638972)))))) else (if q < 16163730 then (if q < 16035332 then (if q < 15942903 then (if q < 15755790 then (q == 15729703) else (if q < 15774501 then (q == 15755790) else (q == 15774501))) else (if q < 15944177 then (q == 15942903) else (if q < 15974931 then (q == 15944177) else (q == 15974931)))) else (if q < 16113001 then (if q < 16045987 then (q == 16035332) else (if q < 16057819 then (q == 16045987) else (q == 16057819))) else (if q < 16141754 then (q == 16113001) else (if q < 16143584 then (q == 16141754) else (q == 16143584))))) else (if q < 16282115 then (if q < 16233242 then (if q < 16197065 then (q == 16163730) else (if q < 16202528 then (q == 16197065) else (q == 16202528))) else (if q < 16239498 then (q == 16233242) else (if q < 16258572 then (q == 16239498) else (q == 16258572)))) else (if q < 16454205 then (if q < 16385817 then (q == 16282115) else (if q < 16396374 then (q == 16385817) else (q == 16396374))) else (if q < 16467959 then (if q < 16461703 then (q == 16454205) else (q == 16461703)) else (if q < 16504447 then (q == 16467959) else (q == 16504447))))))) else (if q < 17157417 then (if q < 16947310 then (if q < 16791335 then (if q < 16667008 then (if q < 16638057 then (q == 16626326) else (if q < 16638158 then (q == 16638057) else (q == 16638158))) else (if q < 16674545 then (q == 16667008) else (if q < 16701677 then (q == 16674545) else (q == 16701677)))) else (if q < 16912189 then (if q < 16793522 then (q == 16791335) else (if q < 16805354 then (q == 16793522) else (q == 16805354))) else (if q < 16921647 then (q == 16912189) else (if q < 16942044 then (q == 16921647) else (q == 16942044))))) else (if q < 17058953 then (if q < 16980777 then (if q < 16949581 then (q == 16947310) else (if q < 16956987 then (q == 16949581) else (q == 16956987))) else (if q < 16987033 then (q == 16980777) else (if q < 17043077 then (q == 16987033) else (q == 17043077)))) else (if q < 17126663 then (if q < 17066620 then (q == 17058953) else (if q < 17125389 then (q == 17066620) else (q == 17125389))) else (if q < 17134521 then (if q < 17133352 then (q == 17126663) else (q == 17133352)) else (if q < 17143909 then (q == 17134521) else (q == 17143909)))))) else (if q < 17722781 then (if q < 17578860 then (if q < 17379551 then (if q < 17176118 then (q == 17157417) else (if q < 17305320 then (q == 17176118) else (q == 17305320))) else (if q < 17421984 then (q == 17379551) else (if q < 17538870 then (q == 17421984) else (q == 17538870)))) else (if q < 17669182 then (if q < 17629589 then (q == 17578860) else (if q < 17650445 then (q == 17629589) else (q == 17650445))) else (if q < 17686933 then (q == 17669182) else (if q < 17694845 then (q == 17686933) else (q == 17694845))))) else (if q < 17909894 then (if q < 17801192 then (if q < 17725226 then (q == 17722781) else (if q < 17748769 then (q == 17725226) else (q == 17748769))) else (if q < 17813512 then (q == 17801192) else (if q < 17884163 then (q == 17813512) else (q == 17884163)))) else (if q < 17973821 then (if q < 17959698 then (q == 17909894) else (if q < 17961969 then (q == 17959698) else (q == 17961969))) else (if q < 18002323 then (if q < 17985024 then (q == 17973821) else (q == 17985024)) else (if q < 18052855 then (q == 18002323) else (q == 18052855)))))))) else (if q < 19617436 then (if q < 18825900 then (if q < 18428694 then (if q < 18249106 then (if q < 18169519 then (if q < 18129796 then (q == 18055465) else (if q < 18159199 then (q == 18129796) else (q == 18159199))) else (if q < 18225563 then (q == 18169519) else (if q < 18241439 then (q == 18225563) else (q == 18241439)))) else (if q < 18326395 then (if q < 18280874 then (q == 18249106) else (if q < 18317007 then (q == 18280874) else (q == 18317007))) else (if q < 18358283 then (q == 18326395) else (if q < 18377124 then (q == 18358283) else (q == 18377124))))) else (if q < 18592043 then (if q < 18487806 then (if q < 18434950 then (q == 18428694) else (if q < 18471438 then (q == 18434950) else (q == 18471438))) else (if q < 18548727 then (q == 18487806) else (if q < 18591826 then (q == 18548727) else (q == 18591826)))) else (if q < 18721356 then (if q < 18707233 then (q == 18592043) else (if q < 18710135 then (q == 18707233) else (q == 18710135))) else (if q < 18735169 then (if q < 18732559 then (q == 18721356) else (q == 18732559)) else (if q < 18737614 then (q == 18735169) else (q == 18737614)))))) else (if q < 19143109 then (if q < 19034407 then (if q < 18986787 then (if q < 18877331 then (q == 18825900) else (if q < 18983678 then (q == 18877331) else (q == 18983678))) else (if q < 18995998 then (q == 18986787) else (if q < 19005456 then (q == 18995998) else (q == 19005456)))) else (if q < 19117099 then (if q < 19068145 then (q == 19034407) else (if q < 19092380 then (q == 19068145) else (q == 19092380))) else (if q < 19142184 then (q == 19117099) else (if q < 19142762 then (q == 19142184) else (q == 19142762))))) else (if q < 19293262 then (if q < 19218330 then (if q < 19153587 then (q == 19143109) else (if q < 19172753 then (q == 19153587) else (q == 19172753))) else (if q < 19235341 then (q == 19218330) else (if q < 19237951 then (q == 19235341) else (q == 19237951)))) else (if q < 19463360 then (if q < 19324386 then (q == 19293262) else (if q < 19370671 then (q == 19324386) else (q == 19370671))) else (if q < 19540769 then (if q < 19500772 then (q == 19463360) else (q == 19500772)) else (if q < 19564017 then (q == 19540769) else (q == 19564017))))))) else (if q < 20475748 then (if q < 19928960 then (if q < 19774312 then (if q < 19722523 then (if q < 19653924 then (q == 19617436) else (if q < 19701202 then (q == 19653924) else (q == 19701202))) else (if q < 19731213 then (q == 19722523) else (if q < 19752991 then (q == 19731213) else (q == 19752991)))) else (if q < 19832578 then (if q < 19781942 then (q == 19774312) else (if q < 19825041 then (q == 19781942) else (q == 19825041))) else (if q < 19889719 then (q == 19832578) else (if q < 19926689 then (q == 19889719) else (q == 19926689))))) else (if q < 20155150 then (if q < 20008386 then (if q < 19957443 then (q == 19928960) else (if q < 19996644 then (q == 19957443) else (q == 19996644))) else (if q < 20017844 then (q == 20008386) else (if q < 20071921 then (q == 20017844) else (q == 20071921)))) else (if q < 20180476 then (if q < 20169273 then (q == 20155150) else (if q < 20179577 then (q == 20169273) else (q == 20179577))) else (if q < 20325248 then (if q < 20230718 then (q == 20180476) else (q == 20230718)) else (if q < 20400816 then (q == 20325248) else (q == 20400816)))))) else (if q < 20821423 then (if q < 20675852 then (if q < 20608838 then (if q < 20487053 then (q == 20475748) else (if q < 20553157 then (q == 20487053) else (q == 20553157))) else (if q < 20620670 then (q == 20608838) else (if q < 20674224 then (q == 20620670) else (q == 20674224)))) else (if q < 20704605 then (if q < 20683258 then (q == 20675852) else (if q < 20684189 then (q == 20683258) else (q == 20684189))) else (if q < 20765379 then (if q < 20704978 then (q == 20704605) else (q == 20704978)) else (if q < 20792891 then (q == 20765379) else (q == 20792891))))) else (if q < 21179130 then (if q < 20927112 then (if q < 20844966 then (q == 20821423) else (if q < 20883688 then (q == 20844966) else (q == 20883688))) else (if q < 21109175 then (q == 20927112) else (if q < 21139929 then (q == 21109175) else (q == 21139929)))) else (if q < 21237396 then (if q < 21200908 then (q == 21179130) else (if q < 21229859 then (q == 21200908) else (q == 21229859))) else (if q < 21262698 then (if q < 21260253 then (q == 21237396) else (q == 21260253)) else (if q < 21337636 then (q == 21262698) else (q == 21337636))))))))) else (if q < 24888099 then (if q < 23275774 then (if q < 22213296 then (if q < 21689514 then (if q < 21454480 then (if q < 21368205 then (if q < 21356373 then (q == 21337662) else (if q < 21362063 then (q == 21356373) else (q == 21362063))) else (if q < 21413204 then (q == 21368205) else (if q < 21431724 then (q == 21413204) else (q == 21431724)))) else (if q < 21521382 then (if q < 21475040 then (q == 21454480) else (if q < 21519838 then (q == 21475040) else (q == 21519838))) else (if q < 21669539 then (q == 21521382) else (if q < 21688240 then (q == 21669539) else (q == 21688240))))) else (if q < 21975377 then (if q < 21866675 then (if q < 21720268 then (q == 21689514) else (if q < 21856710 then (q == 21720268) else (q == 21856710))) else (if q < 21887464 then (q == 21866675) else (if q < 21942402 then (q == 21887464) else (q == 21942402)))) else (if q < 22122141 then (if q < 21984835 then (q == 21975377) else (if q < 22109598 then (q == 21984835) else (q == 22109598))) else (if q < 22152895 then (if q < 22141711 then (q == 22122141) else (q == 22141711)) else (if q < 22197709 then (q == 22152895) else (q == 22197709)))))) else (if q < 22692647 then (if q < 22447014 then (if q < 22375029 then (if q < 22249784 then (q == 22213296) else (if q < 22263386 then (q == 22249784) else (q == 22263386))) else (if q < 22442739 then (q == 22375029) else (if q < 22445184 then (q == 22442739) else (q == 22445184)))) else (if q < 22542928 then (if q < 22520148 then (q == 22447014) else (if q < 22536672 then (q == 22520148) else (q == 22536672))) else (if q < 22614210 then (q == 22542928) else (if q < 22636966 then (q == 22614210) else (q == 22636966))))) else (if q < 22870405 then (if q < 22788414 then (if q < 22703868 then (q == 22692647) else (if q < 22732370 then (q == 22703868) else (q == 22732370))) else (if q < 22804290 then (q == 22788414) else (if q < 22811957 then (q == 22804290) else (q == 22811957)))) else (if q < 22889246 then (if q < 22879641 then (q == 22870405) else (if q < 22879858 then (q == 22879641) else (q == 22879858))) else (if q < 23010921 then (if q < 22969299 then (q == 22889246) else (q == 22969299)) else (if q < 23050657 then (q == 23010921) else (q == 23050657))))))) else (if q < 24052891 then (if q < 23557515 then (if q < 23370050 then (if q < 23304627 then (if q < 23284207 then (q == 23275774) else (if q < 23290463 then (q == 23284207) else (q == 23290463))) else (if q < 23335381 then (q == 23304627) else (if q < 23346507 then (q == 23335381) else (q == 23346507)))) else (if q < 23440182 then (if q < 23380195 then (q == 23370050) else (if q < 23421471 then (q == 23380195) else (q == 23421471))) else (if q < 23445872 then (q == 23440182) else (if q < 23546529 then (q == 23445872) else (q == 23546529))))) else (if q < 23725414 then (if q < 23683714 then (if q < 23558849 then (q == 23557515) else (if q < 23655231 then (q == 23558849) else (q == 23655231))) else (if q < 23705035 then (q == 23683714) else (if q < 23716834 then (q == 23705035) else (q == 23716834)))) else (if q < 23802894 then (if q < 23798192 then (q == 23725414) else (if q < 23800802 then (q == 23798192) else (q == 23800802))) else (if q < 24023309 then (if q < 23882793 then (q == 23802894) else (q == 23882793)) else (if q < 24026211 then (q == 24023309) else (q == 24026211)))))) else (if q < 24452570 then (if q < 24213324 then (if q < 24151785 then (if q < 24062127 then (q == 24052891) else (if q < 24103620 then (q == 24062127) else (q == 24103620))) else (if q < 24180287 then (q == 24151785) else (if q < 24193407 then (q == 24180287) else (q == 24193407)))) else (if q < 24337163 then (if q < 24216775 then (q == 24213324) else (if q < 24294064 then (q == 24216775) else (q == 24294064))) else (if q < 24431249 then (if q < 24358895 then (q == 24337163) else (q == 24358895)) else (if q < 24433859 then (q == 24431249) else (q == 24433859))))) else (if q < 24552536 then (if q < 24469565 then (if q < 24458260 then (q == 24452570) else (if q < 24458838 then (q == 24458260) else (q == 24458838))) else (if q < 24472949 then (q == 24469565) else (if q < 24528993 then (q == 24472949) else (q == 24528993)))) else (if q < 24732124 then (if q < 24571237 then (q == 24552536) else (if q < 24603957 then (q == 24571237) else (q == 24603957))) else (if q < 24774868 then (if q < 24738380 then (q == 24732124) else (q == 24738380)) else (if q < 24866200 then (q == 24774868) else (q == 24866200)))))))) else (if q < 26935888 then (if q < 25879166 then (if q < 25395810 then (if q < 25116008 then (if q < 24985380 then (if q < 24899320 then (q == 24888099) else (if q < 24963667 then (q == 24899320) else (q == 24963667))) else (if q < 25038599 then (q == 24985380) else (if q < 25065279 then (q == 25038599) else (q == 25065279)))) else (if q < 25242765 then (if q < 25205795 then (q == 25116008) else (if q < 25217100 then (q == 25205795) else (q == 25217100))) else (if q < 25245210 then (q == 25242765) else (if q < 25246109 then (q == 25245210) else (q == 25246109))))) else (if q < 25641324 then (if q < 25541381 then (if q < 25446539 then (q == 25395810) else (if q < 25471226 then (q == 25446539) else (q == 25471226))) else (if q < 25613735 then (q == 25541381) else (if q < 25616345 then (q == 25613735) else (q == 25616345)))) else (if q < 25702780 then (if q < 25652051 then (q == 25641324) else (if q < 25672026 then (q == 25652051) else (q == 25672026))) else (if q < 25753402 then (if q < 25741981 then (q == 25702780) else (q == 25741981)) else (if q < 25849784 then (q == 25753402) else (q == 25849784)))))) else (if q < 26325886 then (if q < 25966602 then (if q < 25920866 then (if q < 25886703 then (q == 25879166) else (if q < 25900487 then (q == 25886703) else (q == 25900487))) else (if q < 25924914 then (q == 25920866) else (if q < 25957354 then (q == 25924914) else (q == 25957354)))) else (if q < 25992745 then (if q < 25976055 then (q == 25966602) else (if q < 25990300 then (q == 25976055) else (q == 25990300))) else (if q < 26230119 then (q == 25992745) else (if q < 26232390 then (q == 26230119) else (q == 26232390))))) else (if q < 26450315 then (if q < 26425251 then (if q < 26399586 then (q == 26325886) else (if q < 26419561 then (q == 26399586) else (q == 26419561))) else (if q < 26427696 then (q == 26425251) else (if q < 26429526 then (q == 26427696) else (q == 26429526)))) else (if q < 26665017 then (if q < 26538228 then (q == 26450315) else (if q < 26653712 then (q == 26538228) else (q == 26653712))) else (if q < 26765790 then (if q < 26672449 then (q == 26665017) else (q == 26672449)) else (if q < 26899091 then (q == 26765790) else (q == 26899091))))))) else (if q < 27867478 then (if q < 27175231 then (if q < 27069189 then (if q < 27008035 then (if q < 26977654 then (q == 26935888) else (if q < 27005590 then (q == 26977654) else (q == 27005590))) else (if q < 27032270 then (q == 27008035) else (if q < 27061652 then (q == 27032270) else (q == 27061652)))) else (if q < 27149088 then (if q < 27082999 then (q == 27069189) else (if q < 27096321 then (q == 27082999) else (q == 27096321))) else (if q < 27158220 then (q == 27149088) else (if q < 27172786 then (q == 27158220) else (q == 27172786))))) else (if q < 27352562 then (if q < 27266719 then (if q < 27177061 then (q == 27175231) else (if q < 27199817 then (q == 27177061) else (q == 27199817))) else (if q < 27272975 then (q == 27266719) else (if q < 27329019 then (q == 27272975) else (q == 27329019)))) else (if q < 27440662 then (if q < 27412605 then (q == 27352562) else (if q < 27438217 then (q == 27412605) else (q == 27438217))) else (if q < 27641092 then (if q < 27508372 then (q == 27440662) else (q == 27508372)) else (if q < 27847503 then (q == 27641092) else (q == 27847503)))))) else (if q < 28278807 then (if q < 28076554 then (if q < 27943046 then (if q < 27898232 then (q == 27867478) else (if q < 27933593 then (q == 27898232) else (q == 27933593))) else (if q < 27948276 then (q == 27943046) else (if q < 28008723 then (q == 27948276) else (q == 28008723)))) else (if q < 28120366 then (if q < 28081577 then (q == 28076554) else (if q < 28100097 then (q == 28081577) else (q == 28100097))) else (if q < 28170608 then (if q < 28160140 then (q == 28120366) else (q == 28160140)) else (if q < 28195836 then (q == 28170608) else (q == 28195836))))) else (if q < 28501139 then (if q < 28341407 then (if q < 28288265 then (q == 28278807) else (if q < 28340706 then (q == 28288265) else (q == 28340706))) else (if q < 28425571 then (q == 28341407) else (if q < 28455461 then (q == 28425571) else (q == 28455461)))) else (if q < 28615742 then (if q < 28511505 then (q == 28501139) else (if q < 28535048 then (q == 28511505) else (q == 28535048))) else (if q < 28623148 then (if q < 28620703 then (q == 28615742) else (q == 28620703)) else (if q < 28624978 then (q == 28623148) else (q == 28624978))))))))))) else (if q < 46277580 then (if q < 36922790 then (if q < 32483651 then (if q < 30308398 then (if q < 29523893 then (if q < 29088942 then (if q < 28849599 then (if q < 28756258 then (if q < 28720892 then (q == 28714636) else (if q < 28732781 then (q == 28720892) else (q == 28732781))) else (if q < 28757380 then (q == 28756258) else (if q < 28823578 then (q == 28757380) else (q == 28823578)))) else (if q < 28945981 then (if q < 28866082 then (q == 28849599) else (if q < 28943371 then (q == 28866082) else (q == 28943371))) else (if q < 29021111 then (q == 28945981) else (if q < 29035800 then (q == 29021111) else (q == 29035800))))) else (if q < 29282583 then (if q < 29116079 then (if q < 29091844 then (q == 29088942) else (if q < 29115387 then (q == 29091844) else (q == 29115387))) else (if q < 29166808 then (q == 29116079) else (if q < 29259040 then (q == 29166808) else (q == 29259040)))) else (if q < 29429051 then (if q < 29353094 then (q == 29282583) else (if q < 29378322 then (q == 29353094) else (q == 29378322))) else (if q < 29468427 then (if q < 29462171 then (q == 29429051) else (q == 29462171)) else (if q < 29504915 then (q == 29468427) else (q == 29504915)))))) else (if q < 29958661 then (if q < 29683625 then (if q < 29548231 then (if q < 29524471 then (q == 29523893) else (if q < 29548014 then (q == 29524471) else (q == 29548014))) else (if q < 29608057 then (q == 29548231) else (if q < 29628130 then (q == 29608057) else (q == 29628130)))) else (if q < 29903378 then (if q < 29724901 then (q == 29683625) else (if q < 29768646 then (q == 29724901) else (q == 29768646))) else (if q < 29915267 then (q == 29903378) else (if q < 29939866 then (q == 29915267) else (q == 29939866))))) else (if q < 30137599 then (if q < 30104232 then (if q < 30032085 then (q == 29958661) else (if q < 30048568 then (q == 30032085) else (q == 30048568))) else (if q < 30125857 then (q == 30104232) else (if q < 30128467 then (q == 30125857) else (q == 30128467)))) else (if q < 30204175 then (if q < 30176586 then (q == 30137599) else (if q < 30179196 then (q == 30176586) else (q == 30179196))) else (if q < 30254417 then (if q < 30214902 then (q == 30204175) else (q == 30214902)) else (if q < 30271428 then (q == 30254417) else (q == 30271428))))))) else (if q < 31573774 then (if q < 30952832 then (if q < 30687401 then (if q < 30520205 then (if q < 30391288 then (q == 30308398) else (if q < 30483717 then (q == 30391288) else (q == 30483717))) else (if q < 30536859 then (q == 30520205) else (if q < 30650913 then (q == 30536859) else (q == 30650913)))) else (if q < 30737289 then (if q < 30706957 then (q == 30687401) else (if q < 30730500 then (q == 30706957) else (q == 30730500))) else (if q < 30816590 then (q == 30737289) else (if q < 30907387 then (q == 30816590) else (q == 30907387))))) else (if q < 31078833 then (if q < 30988102 then (if q < 30960166 then (q == 30952832) else (if q < 30962437 then (q == 30960166) else (q == 30962437))) else (if q < 30990547 then (q == 30988102) else (if q < 31055933 then (q == 30990547) else (q == 31055933)))) else (if q < 31436903 then (if q < 31216563 then (q == 31078833) else (if q < 31320085 then (q == 31216563) else (q == 31320085))) else (if q < 31498739 then (if q < 31490884 then (q == 31436903) else (q == 31490884)) else (if q < 31546195 then (q == 31498739) else (q == 31546195)))))) else (if q < 31975456 then (if q < 31719345 then (if q < 31624503 then (if q < 31595121 then (q == 31573774) else (if q < 31623604 then (q == 31595121) else (q == 31623604))) else (if q < 31632040 then (q == 31624503) else (if q < 31711939 then (q == 31632040) else (q == 31711939)))) else (if q < 31826368 then (if q < 31735637 then (q == 31719345) else (if q < 31738082 then (q == 31735637) else (q == 31738082))) else (if q < 31828978 then (q == 31826368) else (if q < 31919775 then (q == 31828978) else (q == 31919775))))) else (if q < 32221408 then (if q < 32135318 then (if q < 31999076 then (q == 31975456) else (if q < 32071223 then (q == 31999076) else (q == 32071223))) else (if q < 32142652 then (q == 32135318) else (if q < 32153214 then (q == 32142652) else (q == 32153214)))) else (if q < 32293730 then (if q < 32238419 then (q == 32221408) else (if q < 32261319 then (q == 32238419) else (q == 32261319))) else (if q < 32408083 then (if q < 32371139 then (q == 32293730) else (q == 32371139)) else (if q < 32410354 then (q == 32408083) else (q == 32410354)))))))) else (if q < 34502717 then (if q < 33553625 then (if q < 33018312 then (if q < 32728681 then (if q < 32644428 then (if q < 32503850 then (q == 32483651) else (if q < 32511127 then (q == 32503850) else (q == 32511127))) else (if q < 32704280 then (q == 32644428) else (if q < 32722991 then (q == 32704280) else (q == 32722991)))) else (if q < 32903557 then (if q < 32806090 then (q == 32728681) else (if q < 32841658 then (q == 32806090) else (q == 32841658))) else (if q < 33008854 then (q == 32903557) else (if q < 33011464 then (q == 33008854) else (q == 33011464))))) else (if q < 33231186 then (if q < 33155618 then (if q < 33074356 then (q == 33018312) else (if q < 33097899 then (q == 33074356) else (q == 33097899))) else (if q < 33183554 then (q == 33155618) else (if q < 33185999 then (q == 33183554) else (q == 33185999)))) else (if q < 33335700 then (if q < 33233796 then (q == 33231186) else (if q < 33274285 then (q == 33233796) else (q == 33274285))) else (if q < 33403894 then (if q < 33386429 then (q == 33335700) else (q == 33386429)) else (if q < 33476216 then (q == 33403894) else (q == 33476216)))))) else (if q < 33915945 then (if q < 33741647 then (if q < 33678930 then (if q < 33590569 then (q == 33553625) else (if q < 33666137 then (q == 33590569) else (q == 33666137))) else (if q < 33686336 then (q == 33678930) else (if q < 33707413 then (q == 33686336) else (q == 33707413)))) else (if q < 33826593 then (if q < 33819056 then (q == 33741647) else (if q < 33821891 then (q == 33819056) else (q == 33821891))) else (if q < 33845434 then (q == 33826593) else (if q < 33886766 then (q == 33845434) else (q == 33886766))))) else (if q < 34338104 then (if q < 34170908 then (if q < 33941173 then (q == 33915945) else (if q < 34086744 then (q == 33941173) else (q == 34086744))) else (if q < 34237023 then (q == 34170908) else (if q < 34246476 then (q == 34237023) else (q == 34246476)))) else (if q < 34454948 then (if q < 34413672 then (q == 34338104) else (if q < 34416282 then (q == 34413672) else (q == 34416282))) else (if q < 34466229 then (if q < 34456771 then (q == 34454948) else (q == 34456771)) else (if q < 34478118 then (q == 34466229) else (q == 34478118))))))) else (if q < 35882936 then (if q < 35009079 then (if q < 34719801 then (if q < 34679103 then (if q < 34594936 then (q == 34502717) else (if q < 34611419 then (q == 34594936) else (q == 34611419))) else (if q < 34688708 then (q == 34679103) else (if q < 34691318 then (q == 34688708) else (q == 34691318)))) else (if q < 34889899 then (if q < 34834279 then (q == 34719801) else (if q < 34838981 then (q == 34834279) else (q == 34838981))) else (if q < 34924133 then (q == 34889899) else (if q < 35001542 then (q == 34924133) else (q == 35001542))))) else (if q < 35269808 then (if q < 35213764 then (if q < 35036211 then (q == 35009079) else (if q < 35169512 then (q == 35036211) else (q == 35169512))) else (if q < 35249411 then (q == 35213764) else (if q < 35250252 then (q == 35249411) else (q == 35250252)))) else (if q < 35467336 then (if q < 35293351 then (q == 35269808) else (if q < 35419509 then (q == 35293351) else (q == 35419509))) else (if q < 35637434 then (if q < 35470238 then (q == 35467336) else (q == 35470238)) else (if q < 35861589 then (q == 35637434) else (q == 35861589)))))) else (if q < 36441029 then (if q < 36135726 then (if q < 35999754 then (if q < 35902287 then (q == 35882936) else (if q < 35902865 then (q == 35902287) else (q == 35902865))) else (if q < 36021467 then (q == 35999754) else (if q < 36053735 then (q == 36021467) else (q == 36053735)))) else (if q < 36276242 then (if q < 36136625 then (q == 36135726) else (if q < 36218697 then (q == 36136625) else (q == 36218697))) else (if q < 36351998 then (if q < 36282196 then (q == 36276242) else (q == 36282196)) else (if q < 36431897 then (q == 36351998) else (q == 36431897))))) else (if q < 36698169 then (if q < 36611828 then (if q < 36482626 then (q == 36441029) else (if q < 36561927 then (q == 36482626) else (q == 36561927))) else (if q < 36649822 then (q == 36611828) else (if q < 36686792 then (q == 36649822) else (q == 36686792)))) else (if q < 36805972 then (if q < 36705503 then (q == 36698169) else (if q < 36801270 then (q == 36705503) else (q == 36801270))) else (if q < 36883261 then (if q < 36824170 then (q == 36805972) else (q == 36824170)) else (if q < 36915253 then (q == 36883261) else (q == 36915253))))))))) else (if q < 41504217 then (if q < 39152024 then (if q < 38132408 then (if q < 37574315 then (if q < 37359363 then (if q < 37216402 then (if q < 37085351 then (q == 36922790) else (if q < 37120020 then (q == 37085351) else (q == 37120020))) else (if q < 37291532 then (q == 37216402) else (if q < 37318212 then (q == 37291532) else (q == 37318212)))) else (if q < 37458728 then (if q < 37368941 then (q == 37359363) else (if q < 37434327 then (q == 37368941) else (q == 37434327))) else (if q < 37552864 then (q == 37458728) else (if q < 37571705 then (q == 37552864) else (q == 37571705))))) else (if q < 37966745 then (if q < 37794314 then (if q < 37623515 then (q == 37574315) else (if q < 37724159 then (q == 37623515) else (q == 37724159))) else (if q < 37869278 then (q == 37794314) else (if q < 37898551 then (q == 37869278) else (q == 37898551)))) else (if q < 38065747 then (if q < 37988458 then (q == 37966745) else (if q < 38039067 then (q == 37988458) else (q == 38039067))) else (if q < 38105276 then (if q < 38097739 then (q == 38065747) else (q == 38097739)) else (if q < 38116476 then (q == 38105276) else (q == 38116476)))))) else (if q < 38565252 then (if q < 38331178 then (if q < 38228988 then (if q < 38153420 then (q == 38132408) else (if q < 38219535 then (q == 38153420) else (q == 38219535))) else (if q < 38249187 then (q == 38228988) else (if q < 38302506 then (q == 38249187) else (q == 38302506)))) else (if q < 38471694 then (if q < 38398888 then (q == 38331178) else (if q < 38449617 then (q == 38398888) else (q == 38449617))) else (if q < 38524838 then (q == 38471694) else (if q < 38541849 then (q == 38524838) else (q == 38541849))))) else (if q < 38900955 then (if q < 38807280 then (if q < 38616813 then (q == 38565252) else (if q < 38735350 then (q == 38616813) else (q == 38735350))) else (if q < 38882244 then (q == 38807280) else (if q < 38889781 then (q == 38882244) else (q == 38889781)))) else (if q < 38976523 then (if q < 38906645 then (q == 38900955) else (if q < 38967070 then (q == 38906645) else (q == 38967070))) else (if q < 39018723 then (if q < 38979133 then (q == 38976523) else (q == 38979133)) else (if q < 39019622 then (q == 39018723) else (q == 39019622))))))) else (if q < 40334510 then (if q < 39747738 then (if q < 39513664 then (if q < 39402021 then (if q < 39231923 then (q == 39152024) else (if q < 39314894 then (q == 39231923) else (q == 39314894))) else (if q < 39452750 then (q == 39402021) else (if q < 39486984 then (q == 39452750) else (q == 39486984)))) else (if q < 39571930 then (if q < 39537226 then (q == 39513664) else (if q < 39564393 then (q == 39537226) else (q == 39564393))) else (if q < 39654180 then (q == 39571930) else (if q < 39707324 then (q == 39654180) else (q == 39707324))))) else (if q < 39989766 then (if q < 39902169 then (if q < 39766258 then (q == 39747738) else (if q < 39899559 then (q == 39766258) else (q == 39899559))) else (if q < 39979458 then (q == 39902169) else (if q < 39982360 then (q == 39979458) else (q == 39982360)))) else (if q < 40099399 then (if q < 40064730 then (q == 39989766) else (if q < 40072267 then (q == 40064730) else (q == 40072267))) else (if q < 40200285 then (if q < 40149556 then (q == 40099399) else (q == 40149556)) else (if q < 40201209 then (q == 40200285) else (q == 40201209)))))) else (if q < 40994748 then (if q < 40532243 then (if q < 40423541 then (if q < 40414409 then (q == 40334510) else (if q < 40414987 then (q == 40414409) else (q == 40414987))) else (if q < 40424440 then (q == 40423541) else (if q < 40465138 then (q == 40424440) else (q == 40465138)))) else (if q < 40719712 then (if q < 40584318 then (q == 40532243) else (if q < 40649061 then (q == 40584318) else (q == 40649061))) else (if q < 40914849 then (if q < 40781548 then (q == 40719712) else (q == 40781548)) else (if q < 40948744 then (q == 40914849) else (q == 40948744))))) else (if q < 41198914 then (if q < 41102532 then (if q < 41082045 then (q == 40994748) else (if q < 41084655 then (q == 41082045) else (q == 41084655))) else (if q < 41161944 then (q == 41102532) else (if q < 41171076 then (q == 41161944) else (q == 41171076)))) else (if q < 41281885 then (if q < 41212673 then (q == 41198914) else (if q < 41214175 then (q == 41212673) else (q == 41214175))) else (if q < 41347476 then (if q < 41341875 then (q == 41281885) else (q == 41341875)) else (if q < 41427375 then (q == 41347476) else (q == 41427375)))))))) else (if q < 43798538 then (if q < 42628598 then (if q < 42285018 then (if q < 41850067 then (if q < 41648202 then (if q < 41597473 then (q == 41504217) else (if q < 41606027 then (q == 41597473) else (q == 41606027))) else (if q < 41714729 then (q == 41648202) else (if q < 41831547 then (q == 41714729) else (q == 41831547)))) else (if q < 42021579 then (if q < 41881063 then (q == 41850067) else (if q < 41946449 then (q == 41881063) else (q == 41946449))) else (if q < 42114920 then (q == 42021579) else (if q < 42186366 then (q == 42114920) else (q == 42186366))))) else (if q < 42507350 then (if q < 42381400 then (if q < 42353562 then (q == 42285018) else (if q < 42357165 then (q == 42353562) else (q == 42357165))) else (if q < 42396661 then (q == 42381400) else (if q < 42432129 then (q == 42396661) else (q == 42432129)))) else (if q < 42551309 then (if q < 42524361 then (q == 42507350) else (if q < 42529962 then (q == 42524361) else (q == 42529962))) else (if q < 42616052 then (if q < 42609861 then (q == 42551309) else (q == 42609861)) else (if q < 42618993 then (q == 42616052) else (q == 42618993)))))) else (if q < 43128935 then (if q < 42865357 then (if q < 42686703 then (if q < 42660590 then (q == 42628598) else (if q < 42668127 then (q == 42660590) else (q == 42668127))) else (if q < 42789792 then (q == 42686703) else (if q < 42862455 then (q == 42789792) else (q == 42862455)))) else (if q < 43032553 then (if q < 42961739 then (q == 42865357) else (if q < 42990222 then (q == 42961739) else (q == 42990222))) else (if q < 43104700 then (q == 43032553) else (if q < 43109402 then (q == 43104700) else (q == 43109402))))) else (if q < 43394366 then (if q < 43297406 then (if q < 43179664 then (q == 43128935) else (if q < 43254885 then (q == 43179664) else (q == 43254885))) else (if q < 43297984 then (q == 43297406) else (if q < 43298201 then (q == 43297984) else (q == 43298201)))) else (if q < 43537327 then (if q < 43469496 then (q == 43394366) else (if q < 43519738 then (q == 43469496) else (q == 43519738))) else (if q < 43689836 then (if q < 43628440 then (q == 43537327) else (q == 43628440)) else (if q < 43737757 then (q == 43689836) else (q == 43737757))))))) else (if q < 44764060 then (if q < 44291888 then (if q < 44076515 then (if q < 43964872 then (if q < 43801479 then (q == 43798538) else (if q < 43877745 then (q == 43801479) else (q == 43877745))) else (if q < 43972278 then (q == 43964872) else (if q < 44044941 then (q == 43972278) else (q == 44044941)))) else (if q < 44217031 then (if q < 44081911 then (q == 44076515) else (if q < 44172708 then (q == 44081911) else (q == 44172708))) else (if q < 44267273 then (q == 44217031) else (if q < 44270175 then (q == 44267273) else (q == 44270175))))) else (if q < 44576852 then (if q < 44437371 then (if q < 44310372 then (q == 44291888) else (if q < 44310589 then (q == 44310372) else (q == 44310589))) else (if q < 44480470 then (q == 44437371) else (if q < 44552617 then (q == 44480470) else (q == 44552617)))) else (if q < 44702224 then (if q < 44627581 then (q == 44576852) else (if q < 44635118 then (q == 44627581) else (q == 44635118))) else (if q < 44712407 then (if q < 44702802 then (q == 44702224) else (q == 44702802)) else (if q < 44719813 then (q == 44712407) else (q == 44719813)))))) else (if q < 45511595 then (if q < 45185674 then (if q < 44897361 then (if q < 44810926 then (q == 44764060) else (if q < 44829446 then (q == 44810926) else (q == 44829446))) else (if q < 44920243 then (q == 44897361) else (if q < 44977260 then (q == 44920243) else (q == 44977260)))) else (if q < 45282563 then (if q < 45193211 then (q == 45185674) else (if q < 45264397 then (q == 45193211) else (q == 45264397))) else (if q < 45486729 then (if q < 45449759 then (q == 45282563) else (q == 45449759)) else (if q < 45492858 then (q == 45486729) else (q == 45492858))))) else (if q < 45885288 then (if q < 45715190 then (if q < 45644896 then (q == 45511595) else (if q < 45647506 then (q == 45644896) else (q == 45647506))) else (if q < 45724795 then (q == 45715190) else (if q < 45844736 then (q == 45724795) else (q == 45844736)))) else (if q < 46168878 then (if q < 46011932 then (q == 45885288) else (if q < 46160324 then (q == 46011932) else (q == 46160324))) else (if q < 46234264 then (if q < 46205599 then (q == 46168878) else (q == 46205599)) else (if q < 46277363 then (q == 46234264) else (q == 46277363)))))))))) else (if q < 59659719 then (if q < 52537694 then (if q < 49287366 then (if q < 47860257 then (if q < 47091914 then (if q < 46847869 then (if q < 46394398 then (if q < 46368160 then (q == 46277580) else (if q < 46375697 then (q == 46368160) else (q == 46375697))) else (if q < 46669215 then (q == 46394398) else (if q < 46835673 then (q == 46669215) else (q == 46835673)))) else (if q < 46944251 then (if q < 46897676 then (q == 46847869) else (if q < 46916413 then (q == 46897676) else (q == 46916413))) else (if q < 46959512 then (q == 46944251) else (if q < 47087212 then (q == 46959512) else (q == 47087212))))) else (if q < 47459849 then (if q < 47249554 then (if q < 47092813 then (q == 47091914) else (if q < 47172712 then (q == 47092813) else (q == 47172712))) else (if q < 47388085 then (q == 47249554) else (if q < 47416750 then (q == 47388085) else (q == 47416750)))) else (if q < 47682181 then (if q < 47502344 then (q == 47459849) else (if q < 47595404 then (q == 47502344) else (q == 47595404))) else (if q < 47720269 then (if q < 47691786 then (q == 47682181) else (q == 47691786)) else (if q < 47839449 then (q == 47720269) else (q == 47839449)))))) else (if q < 48735559 then (if q < 48361389 then (if q < 48249879 then (if q < 48018159 then (q == 47860257) else (if q < 48172590 then (q == 48018159) else (q == 48172590))) else (if q < 48252687 then (q == 48249879) else (if q < 48274400 then (q == 48252687) else (q == 48274400)))) else (if q < 48588951 then (if q < 48364330 then (q == 48361389) else (if q < 48535129 then (q == 48364330) else (q == 48535129))) else (if q < 48607792 then (q == 48588951) else (if q < 48684830 then (q == 48607792) else (q == 48684830))))) else (if q < 49021935 then (if q < 48902755 then (if q < 48854739 then (q == 48735559) else (if q < 48864667 then (q == 48854739) else (q == 48864667))) else (if q < 48919482 then (q == 48902755) else (if q < 49000222 then (q == 48919482) else (q == 49000222)))) else (if q < 49168186 then (if q < 49043321 then (q == 49021935) else (if q < 49139703 then (q == 49043321) else (q == 49139703))) else (if q < 49265075 then (if q < 49175723 then (q == 49168186) else (q == 49175723)) else (if q < 49282664 then (q == 49265075) else (q == 49282664))))))) else (if q < 50935646 then (if q < 50055709 then (if q < 49771437 then (if q < 49432365 then (if q < 49355076 then (q == 49287366) else (if q < 49373777 then (q == 49355076) else (q == 49373777))) else (if q < 49483094 then (q == 49432365) else (if q < 49697796 then (q == 49483094) else (q == 49697796)))) else (if q < 49923258 then (if q < 49827248 then (q == 49771437) else (if q < 49915721 then (q == 49827248) else (q == 49915721))) else (if q < 49931870 then (q == 49923258) else (if q < 50012610 then (q == 49931870) else (q == 50012610))))) else (if q < 50448139 then (if q < 50350672 then (if q < 50101968 then (q == 50055709) else (if q < 50188111 then (q == 50101968) else (q == 50188111))) else (if q < 50358209 then (q == 50350672) else (if q < 50385341 then (q == 50358209) else (q == 50385341)))) else (if q < 50574783 then (if q < 50469852 then (q == 50448139) else (if q < 50555942 then (q == 50469852) else (q == 50555942))) else (if q < 50880282 then (if q < 50818185 then (q == 50574783) else (q == 50818185)) else (if q < 50931011 then (q == 50880282) else (q == 50931011)))))) else (if q < 51568330 then (if q < 51232066 then (if q < 51105744 then (if q < 50938548 then (q == 50935646) else (if q < 51098207 then (q == 50938548) else (q == 51098207))) else (if q < 51114356 then (q == 51105744) else (if q < 51132876 then (q == 51114356) else (q == 51132876)))) else (if q < 51460527 then (if q < 51370597 then (q == 51232066) else (if q < 51371175 then (q == 51370597) else (q == 51371175))) else (if q < 51565720 then (q == 51460527) else (if q < 51567827 then (q == 51565720) else (q == 51567827))))) else (if q < 52000671 then (if q < 51898861 then (if q < 51738428 then (q == 51568330) else (if q < 51790159 then (q == 51738428) else (q == 51790159))) else (if q < 51950936 then (q == 51898861) else (if q < 51979601 then (q == 51950936) else (q == 51979601)))) else (if q < 52155102 then (if q < 52022700 then (q == 52000671) else (if q < 52118132 then (q == 52022700) else (q == 52118132))) else (if q < 52315362 then (if q < 52232391 then (q == 52155102) else (q == 52232391)) else (if q < 52383563 then (q == 52315362) else (q == 52383563)))))))) else (if q < 55668595 then (if q < 53917927 then (if q < 53247681 then (if q < 52837251 then (if q < 52581010 then (if q < 52553661 then (q == 52537694) else (if q < 52580793 then (q == 52553661) else (q == 52580793))) else (if q < 52748206 then (q == 52581010) else (if q < 52750816 then (q == 52748206) else (q == 52750816)))) else (if q < 52972645 then (if q < 52901994 then (q == 52837251) else (if q < 52902637 then (q == 52901994) else (q == 52902637))) else (if q < 53013637 then (q == 52972645) else (if q < 53081347 then (q == 53013637) else (q == 53081347))))) else (if q < 53584786 then (if q < 53427518 then (if q < 53337588 then (q == 53247681) else (if q < 53414877 then (q == 53337588) else (q == 53414877))) else (if q < 53465606 then (q == 53427518) else (if q < 53566049 then (q == 53465606) else (q == 53566049)))) else (if q < 53680308 then (if q < 53649529 then (q == 53584786) else (if q < 53652139 then (q == 53649529) else (q == 53652139))) else (if q < 53763279 then (if q < 53720180 then (q == 53680308) else (q == 53720180)) else (if q < 53914382 then (q == 53763279) else (q == 53914382)))))) else (if q < 54834625 then (if q < 54334288 then (if q < 54084480 then (if q < 53985611 then (q == 53917927) else (if q < 53995216 then (q == 53985611) else (q == 53995216))) else (if q < 54085123 then (q == 54084480) else (if q < 54196123 then (q == 54085123) else (q == 54196123)))) else (if q < 54661917 then (if q < 54350554 then (q == 54334288) else (if q < 54427843 then (q == 54350554) else (q == 54427843))) else (if q < 54664819 then (q == 54661917) else (if q < 54832015 then (q == 54664819) else (q == 54832015))))) else (if q < 55097446 then (if q < 54921060 then (if q < 54862794 then (q == 54834625) else (if q < 54913523 then (q == 54862794) else (q == 54913523))) else (if q < 55032703 then (q == 54921060) else (if q < 55096868 then (q == 55032703) else (q == 55096868)))) else (if q < 55443133 then (if q < 55115388 then (q == 55097446) else (if q < 55168097 then (q == 55115388) else (q == 55168097))) else (if q < 55610329 then (if q < 55533040 then (q == 55443133) else (q == 55533040)) else (if q < 55661058 then (q == 55610329) else (q == 55661058))))))) else (if q < 57702692 then (if q < 56563522 then (if q < 56130678 then (if q < 55881373 then (if q < 55677207 then (q == 55668595) else (if q < 55844403 then (q == 55677207) else (q == 55844403))) else (if q < 55933448 then (q == 55881373) else (if q < 56109834 then (q == 55933448) else (q == 56109834)))) else (if q < 56301279 then (if q < 56279932 then (q == 56130678) else (if q < 56297874 then (q == 56279932) else (q == 56297874))) else (if q < 56520206 then (q == 56301279) else (if q < 56563305 then (q == 56520206) else (q == 56563305))))) else (if q < 57116512 then (if q < 56859372 then (if q < 56628908 then (q == 56563522) else (if q < 56680983 then (q == 56628908) else (q == 56680983))) else (if q < 56878213 then (q == 56859372) else (if q < 57063859 then (q == 56878213) else (q == 57063859)))) else (if q < 57311057 then (if q < 57292320 then (q == 57116512) else (if q < 57310840 then (q == 57292320) else (q == 57310840))) else (if q < 57535496 then (if q < 57313667 then (q == 57311057) else (q == 57313667)) else (if q < 57644198 then (q == 57535496) else (q == 57644198)))))) else (if q < 58493326 then (if q < 57977728 then (if q < 57871760 then (if q < 57745791 then (q == 57702692) else (if q < 57811394 then (q == 57745791) else (q == 57811394))) else (if q < 57900439 then (q == 57871760) else (if q < 57968123 then (q == 57900439) else (q == 57968123)))) else (if q < 58128900 then (if q < 58041858 then (q == 57977728) else (if q < 58076825 then (q == 58041858) else (q == 58076825))) else (if q < 58326130 then (if q < 58283031 then (q == 58128900) else (q == 58283031)) else (if q < 58458532 then (q == 58326130) else (q == 58458532))))) else (if q < 59150609 then (if q < 58715658 then (if q < 58647331 then (q == 58493326) else (if q < 58647974 then (q == 58647331) else (q == 58647974))) else (if q < 58758974 then (q == 58715658) else (if q < 59054246 then (q == 58758974) else (q == 59054246)))) else (if q < 59394866 then (if q < 59206067 then (q == 59150609) else (if q < 59259311 then (q == 59206067) else (q == 59259311))) else (if q < 59425645 then (if q < 59397476 then (q == 59394866) else (q == 59397476)) else (if q < 59641018 then (q == 59425645) else (q == 59641018))))))))) else (if q < 70125592 then (if q < 64460995 then (if q < 62374245 then (if q < 60860725 then (if q < 60173180 then (if q < 59898144 then (if q < 59730948 then (q == 59659719) else (if q < 59838751 then (q == 59730948) else (q == 59838751))) else (if q < 59955569 then (q == 59898144) else (if q < 60095891 then (q == 59955569) else (q == 60095891)))) else (if q < 60653984 then (if q < 60388553 then (q == 60173180) else (if q < 60407254 then (q == 60388553) else (q == 60407254))) else (if q < 60841884 then (q == 60653984) else (if q < 60842783 then (q == 60841884) else (q == 60842783))))) else (if q < 61854272 then (if q < 61589419 then (if q < 61021237 then (q == 60860725) else (if q < 61138055 then (q == 61021237) else (q == 61138055))) else (if q < 61626710 then (q == 61589419) else (if q < 61836470 then (q == 61626710) else (q == 61836470)))) else (if q < 62024370 then (if q < 61855171 then (q == 61854272) else (if q < 61922560 then (q == 61855171) else (q == 61922560))) else (if q < 62265543 then (if q < 62184803 then (q == 62024370) else (q == 62184803)) else (if q < 62308642 then (q == 62265543) else (q == 62308642)))))) else (if q < 63617097 then (if q < 63036758 then (if q < 62771905 then (if q < 62601807 then (q == 62374245) else (if q < 62604709 then (q == 62601807) else (q == 62604709))) else (if q < 62932338 then (q == 62771905) else (if q < 62934948 then (q == 62932338) else (q == 62934948)))) else (if q < 63105046 then (if q < 63037336 then (q == 63036758) else (if q < 63056177 then (q == 63037336) else (q == 63056177))) else (if q < 63188579 then (q == 63105046) else (if q < 63367289 then (q == 63188579) else (q == 63367289))))) else (if q < 64049724 then (if q < 63821263 then (if q < 63713460 then (q == 63617097) else (if q < 63784293 then (q == 63713460) else (q == 63784293))) else (if q < 63822162 then (q == 63821263) else (if q < 63938081 then (q == 63822162) else (q == 63938081)))) else (if q < 64203869 then (if q < 64114824 then (q == 64049724) else (if q < 64117434 then (q == 64114824) else (q == 64117434))) else (if q < 64371065 then (if q < 64219822 then (q == 64203869) else (q == 64219822)) else (if q < 64380255 then (q == 64371065) else (q == 64380255))))))) else (if q < 67199201 then (if q < 65751284 then (if q < 65120567 then (if q < 64685616 then (if q < 64568798 then (q == 64460995) else (if q < 64636496 then (q == 64568798) else (q == 64636496))) else (if q < 64951404 then (q == 64685616) else (if q < 65003749 then (q == 64951404) else (q == 65003749)))) else (if q < 65562741 then (if q < 65232210 then (q == 65120567) else (if q < 65384031 then (q == 65232210) else (q == 65384031))) else (if q < 65584088 then (q == 65562741) else (if q < 65700906 then (q == 65584088) else (q == 65700906))))) else (if q < 66399321 then (if q < 65905072 then (if q < 65818982 then (q == 65751284) else (if q < 65868102 then (q == 65818982) else (q == 65868102))) else (if q < 66016715 then (q == 65905072) else (if q < 66133533 then (q == 66016715) else (q == 66133533)))) else (if q < 66652607 then (if q < 66566517 then (q == 66399321) else (if q < 66587221 then (q == 66566517) else (q == 66587221))) else (if q < 66917460 then (if q < 66914850 then (q == 66652607) else (q == 66914850)) else (if q < 67087558 then (q == 66917460) else (q == 67087558)))))) else (if q < 68677675 then (if q < 67835093 then (if q < 67599609 then (if q < 67316019 then (q == 67199201) else (if q < 67334756 then (q == 67316019) else (q == 67334756))) else (if q < 67664995 then (q == 67599609) else (if q < 67667897 then (q == 67664995) else (q == 67667897)))) else (if q < 68099946 then (if q < 67930140 then (q == 67835093) else (if q < 68097336 then (q == 67930140) else (q == 68097336))) else (if q < 68347144 then (if q < 68100524 then (q == 68099946) else (q == 68100524)) else (if q < 68362767 then (q == 68347144) else (q == 68362767))))) else (if q < 69112912 then (if q < 68847481 then (if q < 68680285 then (q == 68677675) else (if q < 68782673 then (q == 68680285) else (q == 68782673))) else (if q < 68933916 then (q == 68847481) else (if q < 69110302 then (q == 68933916) else (q == 69110302)))) else (if q < 69566600 then (if q < 69283010 then (q == 69112912) else (if q < 69545253 then (q == 69283010) else (q == 69545253))) else (if q < 69795061 then (if q < 69683418 then (q == 69566600) else (q == 69683418)) else (if q < 70124693 then (q == 69795061) else (q == 70124693)))))))) else (if q < 78065482 then (if q < 74108104 then (if q < 72054714 then (if q < 70872228 then (if q < 70314135 then (if q < 70292788 then (q == 70125592) else (if q < 70295398 then (q == 70292788) else (q == 70295398))) else (if q < 70381833 then (q == 70314135) else (if q < 70430953 then (q == 70381833) else (q == 70430953)))) else (if q < 71650409 then (if q < 71129368 then (q == 70872228) else (if q < 71307179 then (q == 71129368) else (q == 71307179))) else (if q < 71762052 then (q == 71650409) else (if q < 71878870 then (q == 71762052) else (q == 71878870))))) else (if q < 72956037 then (if q < 72397944 then (if q < 72208502 then (q == 72054714) else (if q < 72320145 then (q == 72208502) else (q == 72320145))) else (if q < 72660187 then (q == 72397944) else (if q < 72662797 then (q == 72660187) else (q == 72662797)))) else (if q < 73410332 then (if q < 73220890 then (q == 72956037) else (if q < 73390988 then (q == 73220890) else (q == 73390988))) else (if q < 73845861 then (if q < 73502631 then (q == 73410332) else (q == 73502631)) else (if q < 73968425 then (q == 73845861) else (q == 73968425)))))) else (if q < 75935416 then (if q < 74858249 then (if q < 74403954 then (if q < 74138523 then (q == 74108104) else (if q < 74403376 then (q == 74138523) else (q == 74403376))) else (if q < 74854740 then (q == 74403954) else (if q < 74855639 then (q == 74854740) else (q == 74855639)))) else (if q < 75416342 then (if q < 75150911 then (q == 74858249) else (if q < 75187881 then (q == 75150911) else (q == 75187881))) else (if q < 75586440 then (q == 75416342) else (if q < 75870030 then (q == 75586440) else (q == 75870030))))) else (if q < 76938549 then (if q < 76370367 then (if q < 76037226 then (q == 75935416) else (if q < 76302657 then (q == 76037226) else (q == 76302657))) else (if q < 76598828 then (q == 76370367) else (if q < 76617565 then (q == 76598828) else (q == 76617565)))) else (if q < 77383333 then (if q < 77050192 then (q == 76938549) else (if q < 77117902 then (q == 77050192) else (q == 77117902))) else (if q < 77950937 then (if q < 77485143 then (q == 77383333) else (q == 77485143)) else (if q < 77953839 then (q == 77950937) else (q == 77953839))))))) else (if q < 82113380 then (if q < 79917928 then (if q < 78966227 then (if q < 78386466 then (if q < 78121035 then (q == 78065482) else (if q < 78232678 then (q == 78121035) else (q == 78232678))) else (if q < 78565819 then (q == 78386466) else (if q < 78701374 then (q == 78565819) else (q == 78701374)))) else (if q < 79398854 then (if q < 79133423 then (q == 78966227) else (if q < 79134001 then (q == 79133423) else (q == 79134001))) else (if q < 79568952 then (q == 79398854) else (if q < 79713762 then (q == 79568952) else (q == 79713762))))) else (if q < 80933218 then (if q < 80316487 then (if q < 80146389 then (q == 79917928) else (if q < 80149291 then (q == 80146389) else (q == 80149291))) else (if q < 80581340 then (q == 80316487) else (if q < 80600077 then (q == 80581340) else (q == 80600077)))) else (if q < 81328875 then (if q < 81100414 then (q == 80933218) else (if q < 81161679 then (q == 81100414) else (q == 81161679))) else (if q < 81680753 then (if q < 81365845 then (q == 81328875) else (q == 81365845)) else (if q < 82047994 then (q == 81680753) else (q == 82047994)))))) else (if q < 87111182 then (if q < 83696274 then (if q < 82795529 then (if q < 82548331 then (q == 82113380) else (if q < 82683886 then (q == 82548331) else (q == 82683886))) else (if q < 83128670 then (q == 82795529) else (if q < 83295866 then (q == 83128670) else (q == 83295866)))) else (if q < 85144191 then (if q < 84131803 then (q == 83696274) else (if q < 84879338 then (q == 84131803) else (q == 84879338))) else (if q < 85891726 then (if q < 85663265 then (q == 85144191) else (q == 85663265)) else (if q < 86221358 then (q == 85891726) else (q == 86221358))))) else (if q < 89599296 then (if q < 87858717 then (if q < 87403844 then (q == 87111182) else (if q < 87669275 then (q == 87403844) else (q == 87669275))) else (if q < 88416810 then (q == 87858717) else (if q < 88851761 then (q == 88416810) else (q == 88851761)))) else (if q < 93414612 then (if q < 91966695 then (q == 89599296) else (if q < 92399322 then (q == 91966695) else (q == 92399322))) else (if q < 94162147 then (if q < 93581808 then (q == 93414612) else (q == 93581808)) else (if q < 98144659 then (q == 94162147) else (q == 98144659))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3Chunk0 : scan (rejectedDemand queries 239061468 3194567 hit3) (upCost.drop 1) 3 104765448 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3Chunk1 : scan (rejectedDemand queries 239061468 3194567 hit3) (upCost.drop 1) 2 102708119 2057329 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 239061468 3194567 hit3) (upCost.drop 0) 3 104765448 0 = false := by
  change scan (rejectedDemand queries 239061468 3194567 hit3) (2057329 :: upCost.drop 1) 3 104765448 0 = false
  exact scan_reassemble (rejectedDemand queries 239061468 3194567 hit3) 2057329 (upCost.drop 1) 3 104765448 0
    (by decide) (by decide) up3Chunk0 up3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 20) 2 98144659 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 20) 1 78612706 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 19) 2 98144659 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 20) 2 98144659 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 20) 2 98144659 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 19) 1 78912225 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 18) 2 98144659 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 19) 2 98144659 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 19) 2 98144659 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 18) 1 79403678 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 17) 2 98144659 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 18) 2 98144659 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 18) 2 98144659 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 17) 1 79949014 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 16) 2 98144659 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 17) 2 98144659 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 17) 2 98144659 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 16) 1 80143420 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 15) 2 98144659 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 16) 2 98144659 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 16) 2 98144659 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 15) 1 81216671 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 14) 2 98144659 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 15) 2 98144659 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 15) 2 98144659 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 14) 1 81452607 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 13) 2 98144659 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 14) 2 98144659 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 14) 2 98144659 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 13) 1 81946984 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 12) 2 98144659 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 13) 2 98144659 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 13) 2 98144659 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 12) 1 82205737 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 11) 2 98144659 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 12) 2 98144659 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 12) 2 98144659 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 11) 1 83930238 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 10) 2 98144659 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 11) 2 98144659 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 11) 2 98144659 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 10) 1 85975463 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 9) 2 98144659 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 10) 2 98144659 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 10) 2 98144659 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 9) 1 86734898 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 8) 2 98144659 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 9) 2 98144659 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 9) 2 98144659 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 8) 1 87129984 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 7) 2 98144659 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 8) 2 98144659 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 8) 2 98144659 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 7) 1 87951805 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 6) 2 98144659 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 7) 2 98144659 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 7) 2 98144659 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 6) 1 89266443 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 5) 2 98144659 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 6) 2 98144659 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 6) 2 98144659 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 5) 1 89727251 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk32 : scan (hit3) (downCost.drop 4) 2 98144659 0 = false := by
  change scan (hit3) (8417408 :: downCost.drop 5) 2 98144659 0 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 5) 2 98144659 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk33 : scan (hit3) (downCost.drop 4) 1 92209432 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk34 : scan (hit3) (downCost.drop 3) 2 98144659 0 = false := by
  change scan (hit3) (5935227 :: downCost.drop 4) 2 98144659 0 = false
  exact scan_reassemble (hit3) 5935227 (downCost.drop 4) 2 98144659 0
    (by decide) (by decide) down3Chunk32 down3Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk35 : scan (hit3) (downCost.drop 3) 1 93848367 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk36 : scan (hit3) (downCost.drop 2) 2 98144659 0 = false := by
  change scan (hit3) (4296292 :: downCost.drop 3) 2 98144659 0 = false
  exact scan_reassemble (hit3) 4296292 (downCost.drop 3) 2 98144659 0
    (by decide) (by decide) down3Chunk34 down3Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk37 : scan (hit3) (downCost.drop 2) 1 95606201 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk38 : scan (hit3) (downCost.drop 1) 2 98144659 0 = false := by
  change scan (hit3) (2538458 :: downCost.drop 2) 2 98144659 0 = false
  exact scan_reassemble (hit3) 2538458 (downCost.drop 2) 2 98144659 0
    (by decide) (by decide) down3Chunk36 down3Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk39 : scan (hit3) (downCost.drop 1) 1 97488550 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 2 98144659 0 = false := by
  change scan (hit3) (656109 :: downCost.drop 1) 2 98144659 0 = false
  exact scan_reassemble (hit3) 656109 (downCost.drop 1) 2 98144659 0
    (by decide) (by decide) down3Chunk38 down3Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 107960015 2 3 3194567 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([656109,2538458] : List ℕ).toFinset downCost.toFinset 2 2538458 3194567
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := SparseExchangePoints.answer
