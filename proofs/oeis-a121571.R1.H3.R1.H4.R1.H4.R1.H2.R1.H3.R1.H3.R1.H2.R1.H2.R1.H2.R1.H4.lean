import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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



private def downCost : List ℕ := [0,656109,2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private def hit5 (q : ℕ) : Bool := (if q < 21033470 then (if q < 16844484 then (if q < 15003909 then (if q < 14290289 then (if q < 13826846 then (if q < 13642844 then (if q < 13547051 then (if q < 13532135 then (if q < 13488771 then (q == 13429576) else (if q < 13510714 then (q == 13488771) else (q == 13510714))) else (if q < 13537690 then (q == 13532135) else (if q < 13540300 then (q == 13537690) else (q == 13540300)))) else (if q < 13597473 then (if q < 13549803 then (q == 13547051) else (if q < 13589703 then (q == 13549803) else (q == 13589703))) else (if q < 13633006 then (q == 13597473) else (if q < 13639756 then (q == 13633006) else (q == 13639756))))) else (if q < 13720133 then (if q < 13706521 then (if q < 13643433 then (q == 13642844) else (if q < 13700684 then (q == 13643433) else (q == 13700684))) else (if q < 13707164 then (q == 13706521) else (if q < 13715203 then (q == 13707164) else (q == 13715203)))) else (if q < 13766955 then (if q < 13760107 then (q == 13720133) else (if q < 13762717 then (q == 13760107) else (q == 13762717))) else (if q < 13797024 then (q == 13766955) else (if q < 13817502 then (q == 13797024) else (q == 13817502)))))) else (if q < 13979180 then (if q < 13877507 then (if q < 13870831 then (if q < 13837389 then (q == 13826846) else (if q < 13862326 then (q == 13837389) else (q == 13862326))) else (if q < 13871750 then (q == 13870831) else (if q < 13874360 then (q == 13871750) else (q == 13874360)))) else (if q < 13948736 then (if q < 13904394 then (q == 13877507) else (if q < 13943664 then (q == 13904394) else (q == 13943664))) else (if q < 13954207 then (q == 13948736) else (if q < 13971643 then (q == 13954207) else (q == 13971643))))) else (if q < 14107971 then (if q < 14065850 then (if q < 13985606 then (q == 13979180) else (if q < 14025436 then (q == 13985606) else (q == 14025436))) else (if q < 14081988 then (q == 14065850) else (if q < 14090823 then (q == 14081988) else (q == 14090823)))) else (if q < 14225595 then (if q < 14127991 then (q == 14107971) else (if q < 14176192 then (q == 14127991) else (q == 14176192))) else (if q < 14234995 then (if q < 14228536 then (q == 14225595) else (q == 14228536)) else (if q < 14287835 then (q == 14234995) else (q == 14287835))))))) else (if q < 14609861 then (if q < 14501159 then (if q < 14390379 then (if q < 14336576 then (if q < 14313036 then (q == 14290289) else (if q < 14316062 then (q == 14313036) else (q == 14316062))) else (if q < 14337238 then (q == 14336576) else (if q < 14387291 then (q == 14337238) else (q == 14387291)))) else (if q < 14448219 then (if q < 14398991 then (q == 14390379) else (if q < 14440060 then (q == 14398991) else (q == 14440060))) else (if q < 14454056 then (q == 14448219) else (if q < 14461132 then (q == 14454056) else (q == 14461132))))) else (if q < 14538421 then (if q < 14513847 then (if q < 14509664 then (q == 14501159) else (if q < 14510252 then (q == 14509664) else (q == 14510252))) else (if q < 14516457 then (q == 14513847) else (if q < 14519321 then (q == 14516457) else (q == 14519321)))) else (if q < 14561677 then (if q < 14546526 then (q == 14538421) else (if q < 14559439 then (q == 14546526) else (q == 14559439))) else (if q < 14562191 then (q == 14561677) else (if q < 14565037 then (q == 14562191) else (q == 14565037)))))) else (if q < 14806386 then (if q < 14718945 then (if q < 14652622 then (if q < 14611864 then (q == 14609861) else (if q < 14618366 then (q == 14611864) else (q == 14618366))) else (if q < 14655232 then (q == 14652622) else (if q < 14670524 then (q == 14655232) else (q == 14670524)))) else (if q < 14751591 then (if q < 14727591 then (q == 14718945) else (if q < 14732521 then (q == 14727591) else (q == 14732521))) else (if q < 14767256 then (q == 14751591) else (if q < 14772495 then (q == 14767256) else (q == 14772495))))) else (if q < 14874607 then (if q < 14840325 then (if q < 14809363 then (q == 14806386) else (if q < 14829979 then (q == 14809363) else (q == 14829979))) else (if q < 14852462 then (q == 14840325) else (if q < 14855506 then (q == 14852462) else (q == 14855506)))) else (if q < 14951869 then (if q < 14877493 then (q == 14874607) else (if q < 14907527 then (q == 14877493) else (q == 14907527))) else (if q < 14997720 then (if q < 14991568 then (q == 14951869) else (q == 14991568)) else (if q < 14997994 then (q == 14997720) else (q == 14997994)))))))) else (if q < 15964257 then (if q < 15451352 then (if q < 15309212 then (if q < 15208667 then (if q < 15063332 then (if q < 15037824 then (q == 15003909) else (if q < 15060571 then (q == 15037824) else (q == 15060571))) else (if q < 15163120 then (q == 15063332) else (if q < 15208024 then (q == 15163120) else (q == 15208024)))) else (if q < 15263992 then (if q < 15237983 then (q == 15208667) else (if q < 15244941 then (q == 15237983) else (q == 15244941))) else (if q < 15285306 then (q == 15263992) else (if q < 15294061 then (q == 15285306) else (q == 15294061))))) else (if q < 15402124 then (if q < 15359399 then (if q < 15325424 then (q == 15309212) else (if q < 15348964 then (q == 15325424) else (q == 15348964))) else (if q < 15390424 then (q == 15359399) else (if q < 15396567 then (q == 15390424) else (q == 15396567)))) else (if q < 15427097 then (if q < 15402767 then (q == 15402124) else (if q < 15418059 then (q == 15402767) else (q == 15418059))) else (if q < 15434741 then (q == 15427097) else (if q < 15442278 then (q == 15434741) else (q == 15442278)))))) else (if q < 15682912 then (if q < 15621499 then (if q < 15526235 then (if q < 15468447 then (q == 15451352) else (if q < 15499126 then (q == 15468447) else (q == 15499126))) else (if q < 15553921 then (q == 15526235) else (if q < 15599997 then (q == 15553921) else (q == 15599997)))) else (if q < 15624252 then (if q < 15621642 then (q == 15621499) else (if q < 15624109 then (q == 15621642) else (q == 15624109))) else (if q < 15625028 then (q == 15624252) else (if q < 15673512 then (q == 15625028) else (q == 15673512))))) else (if q < 15880833 then (if q < 15784493 then (if q < 15745255 then (q == 15682912) else (if q < 15763979 then (q == 15745255) else (q == 15763979))) else (if q < 15842367 then (q == 15784493) else (if q < 15873296 then (q == 15842367) else (q == 15873296)))) else (if q < 15921198 then (if q < 15910655 then (q == 15880833) else (if q < 15919915 then (q == 15910655) else (q == 15919915))) else (if q < 15955559 then (if q < 15924139 then (q == 15921198) else (q == 15924139)) else (if q < 15958169 then (q == 15955559) else (q == 15958169))))))) else (if q < 16421047 then (if q < 16211800 then (if q < 16149659 then (if q < 16032841 then (if q < 15992476 then (q == 15964257) else (if q < 16010108 then (q == 15992476) else (q == 16010108))) else (if q < 16072959 then (q == 16032841) else (if q < 16074962 then (q == 16072959) else (q == 16074962)))) else (if q < 16174632 then (if q < 16166862 then (q == 16149659) else (if q < 16172898 then (q == 16166862) else (q == 16172898))) else (if q < 16175508 then (q == 16174632) else (if q < 16201986 then (q == 16175508) else (q == 16201986))))) else (if q < 16312345 then (if q < 16257280 then (if q < 16215982 then (q == 16211800) else (if q < 16220412 then (q == 16215982) else (q == 16220412))) else (if q < 16275773 then (q == 16257280) else (if q < 16303423 then (q == 16275773) else (q == 16303423)))) else (if q < 16371787 then (if q < 16318804 then (q == 16312345) else (if q < 16371644 then (q == 16318804) else (q == 16371644))) else (if q < 16408955 then (if q < 16402812 then (q == 16371787) else (q == 16402812)) else (if q < 16414548 then (q == 16408955) else (q == 16414548)))))) else (if q < 16633887 then (if q < 16511514 then (if q < 16454666 then (if q < 16430447 then (q == 16421047) else (if q < 16439485 then (q == 16430447) else (q == 16439485))) else (if q < 16463740 then (q == 16454666) else (if q < 16468150 then (q == 16463740) else (q == 16468150)))) else (if q < 16529182 then (if q < 16513517 then (q == 16511514) else (if q < 16526430 then (q == 16513517) else (q == 16526430))) else (if q < 16532028 then (q == 16529182) else (if q < 16603130 then (q == 16532028) else (q == 16603130))))) else (if q < 16757643 then (if q < 16699512 then (if q < 16646000 then (q == 16633887) else (if q < 16685900 then (q == 16646000) else (q == 16685900))) else (if q < 16739486 then (q == 16699512) else (if q < 16741978 then (q == 16739486) else (q == 16741978)))) else (if q < 16796881 then (if q < 16794271 then (q == 16757643) else (if q < 16795217 then (q == 16794271) else (q == 16795217))) else (if q < 16807316 then (if q < 16802754 then (q == 16796881) else (q == 16802754)) else (if q < 16822497 then (q == 16807316) else (q == 16822497))))))))) else (if q < 18860212 then (if q < 17886906 then (if q < 17383425 then (if q < 17084740 then (if q < 16958559 then (if q < 16914397 then (if q < 16890195 then (q == 16844484) else (if q < 16893221 then (q == 16890195) else (q == 16893221))) else (if q < 16923043 then (q == 16914397) else (if q < 16933586 then (q == 16923043) else (q == 16933586)))) else (if q < 17004815 then (if q < 16964985 then (q == 16958559) else (if q < 16967947 then (q == 16964985) else (q == 16967947))) else (if q < 17017219 then (q == 17004815) else (if q < 17069559 then (q == 17017219) else (q == 17069559))))) else (if q < 17288161 then (if q < 17187020 then (if q < 17087350 then (q == 17084740) else (if q < 17164050 then (q == 17087350) else (q == 17164050))) else (if q < 17224188 then (q == 17187020) else (if q < 17261052 then (q == 17224188) else (q == 17261052)))) else (if q < 17344415 then (if q < 17324733 then (q == 17288161) else (if q < 17328750 then (q == 17324733) else (q == 17328750))) else (if q < 17369115 then (q == 17344415) else (if q < 17374920 then (q == 17369115) else (q == 17374920)))))) else (if q < 17663899 then (if q < 17525905 then (if q < 17435438 then (if q < 17421418 then (q == 17383425) else (if q < 17433435 then (q == 17421418) else (q == 17433435))) else (if q < 17493226 then (q == 17435438) else (if q < 17523295 then (q == 17493226) else (q == 17523295)))) else (if q < 17615518 then (if q < 17544416 then (q == 17525905) else (if q < 17592019 then (q == 17544416) else (q == 17592019))) else (if q < 17637730 then (q == 17615518) else (if q < 17649903 then (q == 17637730) else (q == 17649903))))) else (if q < 17815142 then (if q < 17723690 then (if q < 17705451 then (q == 17663899) else (if q < 17708061 then (q == 17705451) else (q == 17708061))) else (if q < 17766721 then (q == 17723690) else (if q < 17809358 then (q == 17766721) else (q == 17809358)))) else (if q < 17834885 then (if q < 17817094 then (q == 17815142) else (if q < 17819704 then (q == 17817094) else (q == 17819704))) else (if q < 17856872 then (if q < 17854262 then (q == 17834885) else (q == 17854262)) else (if q < 17862465 then (q == 17856872) else (q == 17862465))))))) else (if q < 18445216 then (if q < 18187403 then (if q < 18007948 then (if q < 17926176 then (if q < 17902583 then (q == 17886906) else (if q < 17911585 then (q == 17902583) else (q == 17911585))) else (if q < 17931248 then (q == 17926176) else (if q < 17977099 then (q == 17931248) else (q == 17977099)))) else (if q < 18093917 then (if q < 18073335 then (q == 18007948) else (if q < 18076285 then (q == 18073335) else (q == 18076285))) else (if q < 18116650 then (q == 18093917) else (if q < 18182973 then (q == 18116650) else (q == 18182973))))) else (if q < 18369803 then (if q < 18273440 then (if q < 18250671 then (q == 18187403) else (if q < 18270414 then (q == 18250671) else (q == 18270414))) else (if q < 18285795 then (q == 18273440) else (if q < 18341138 then (q == 18285795) else (q == 18341138)))) else (if q < 18397438 then (if q < 18381503 then (q == 18369803) else (if q < 18395813 then (q == 18381503) else (q == 18395813))) else (if q < 18421657 then (if q < 18406476 then (q == 18397438) else (q == 18406476)) else (if q < 18430731 then (q == 18421657) else (q == 18430731)))))) else (if q < 18604407 then (if q < 18492764 then (if q < 18471225 then (if q < 18447826 then (q == 18445216) else (if q < 18455596 then (q == 18447826) else (q == 18455596))) else (if q < 18483765 then (q == 18471225) else (if q < 18490820 then (q == 18483765) else (q == 18490820)))) else (if q < 18532657 then (if q < 18498357 then (q == 18492764) else (if q < 18514256 then (q == 18498357) else (q == 18514256))) else (if q < 18547549 then (q == 18532657) else (if q < 18600878 then (q == 18547549) else (q == 18600878))))) else (if q < 18724634 then (if q < 18650118 then (if q < 18610000 then (q == 18604407) else (if q < 18612991 then (q == 18610000) else (q == 18612991))) else (if q < 18708969 then (q == 18650118) else (if q < 18717839 then (q == 18708969) else (q == 18717839)))) else (if q < 18826236 then (if q < 18736078 then (q == 18724634) else (if q < 18822837 then (q == 18736078) else (q == 18822837))) else (if q < 18838018 then (if q < 18831342 then (q == 18826236) else (q == 18831342)) else (if q < 18841452 then (q == 18838018) else (q == 18841452)))))))) else (if q < 19940681 then (if q < 19400571 then (if q < 19191179 then (if q < 19129038 then (if q < 18998206 then (if q < 18934938 then (q == 18860212) else (if q < 18971212 then (q == 18934938) else (q == 18971212))) else (if q < 19020336 then (q == 18998206) else (if q < 19088673 then (q == 19020336) else (q == 19088673)))) else (if q < 19154011 then (if q < 19131041 then (q == 19129038) else (if q < 19153368 then (q == 19131041) else (q == 19153368))) else (if q < 19168549 then (q == 19154011) else (if q < 19171159 then (q == 19168549) else (q == 19171159))))) else (if q < 19282802 then (if q < 19263059 then (if q < 19195361 then (q == 19191179) else (if q < 19255152 then (q == 19195361) else (q == 19255152))) else (if q < 19276573 then (q == 19263059) else (if q < 19280192 then (q == 19276573) else (q == 19280192)))) else (if q < 19341911 then (if q < 19291724 then (q == 19282802) else (if q < 19298183 then (q == 19291724) else (q == 19298183))) else (if q < 19359502 then (q == 19341911) else (if q < 19371970 then (q == 19359502) else (q == 19371970)))))) else (if q < 19721357 then (if q < 19582509 then (if q < 19536433 then (if q < 19483613 then (q == 19400571) else (if q < 19510745 then (q == 19483613) else (q == 19510745))) else (if q < 19570372 then (q == 19536433) else (if q < 19578877 then (q == 19570372) else (q == 19578877)))) else (if q < 19625379 then (if q < 19607104 then (q == 19582509) else (if q < 19609714 then (q == 19607104) else (q == 19609714))) else (if q < 19630890 then (q == 19625379) else (if q < 19718747 then (q == 19630890) else (q == 19718747))))) else (if q < 19878576 then (if q < 19782133 then (if q < 19727767 then (q == 19721357) else (if q < 19733712 then (q == 19727767) else (q == 19733712))) else (if q < 19843730 then (q == 19782133) else (if q < 19869574 then (q == 19843730) else (q == 19869574)))) else (if q < 19900903 then (if q < 19893133 then (q == 19878576) else (if q < 19893167 then (q == 19893133) else (q == 19893167))) else (if q < 19918694 then (if q < 19903513 then (q == 19900903) else (q == 19903513)) else (if q < 19938071 then (q == 19918694) else (q == 19938071))))))) else (if q < 20591265 then (if q < 20198494 then (if q < 20070385 then (if q < 19974988 then (if q < 19946274 then (q == 19940681) else (if q < 19946863 then (q == 19946274) else (q == 19946863))) else (if q < 20010594 then (q == 19974988) else (if q < 20060908 then (q == 20010594) else (q == 20060908)))) else (if q < 20157144 then (if q < 20140819 then (q == 20070385) else (if q < 20143429 then (q == 20140819) else (q == 20143429))) else (if q < 20165756 then (q == 20157144) else (if q < 20180937 then (q == 20165756) else (q == 20180937))))) else (if q < 20385418 then (if q < 20354299 then (if q < 20285935 then (q == 20198494) else (if q < 20308129 then (q == 20285935) else (q == 20308129))) else (if q < 20357249 then (q == 20354299) else (if q < 20362804 then (q == 20357249) else (q == 20362804)))) else (if q < 20481247 then (if q < 20412959 then (q == 20385418) else (if q < 20479622 then (q == 20412959) else (q == 20479622))) else (if q < 20529025 then (if q < 20514540 then (q == 20481247) else (q == 20514540)) else (if q < 20531635 then (q == 20529025) else (q == 20531635)))))) else (if q < 20743490 then (if q < 20684830 then (if q < 20619492 then (if q < 20616466 then (q == 20591265) else (if q < 20617109 then (q == 20616466) else (q == 20617109))) else (if q < 20640668 then (q == 20619492) else (if q < 20643278 then (q == 20640668) else (q == 20643278)))) else (if q < 20703069 then (if q < 20688216 then (q == 20684830) else (if q < 20693809 then (q == 20688216) else (q == 20693809))) else (if q < 20724490 then (q == 20703069) else (if q < 20740155 then (q == 20724490) else (q == 20740155))))) else (if q < 20890964 then (if q < 20805009 then (if q < 20746100 then (q == 20743490) else (if q < 20789828 then (q == 20746100) else (q == 20789828))) else (if q < 20808443 then (q == 20805009) else (if q < 20819887 then (q == 20808443) else (q == 20819887)))) else (if q < 20913291 then (if q < 20896909 then (q == 20890964) else (if q < 20905555 then (q == 20896909) else (q == 20905555))) else (if q < 20958662 then (if q < 20950459 then (q == 20913291) else (q == 20950459)) else (if q < 20987327 then (q == 20958662) else (q == 20987327)))))))))) else (if q < 27290757 then (if q < 23595845 then (if q < 22255952 then (if q < 21588736 then (if q < 21338961 then (if q < 21178037 then (if q < 21070686 then (if q < 21055021 then (q == 21033470) else (if q < 21055664 then (q == 21055021) else (q == 21055664))) else (if q < 21073296 then (q == 21070686) else (if q < 21169532 then (q == 21073296) else (q == 21169532)))) else (if q < 21279170 then (if q < 21230050 then (q == 21178037) else (if q < 21243564 then (q == 21230050) else (q == 21243564))) else (if q < 21307339 then (q == 21279170) else (if q < 21326493 then (q == 21307339) else (q == 21326493))))) else (if q < 21477736 then (if q < 21366762 then (if q < 21364001 then (q == 21338961) else (if q < 21366611 then (q == 21364001) else (q == 21366611))) else (if q < 21450604 then (q == 21366762) else (if q < 21472025 then (q == 21450604) else (q == 21472025)))) else (if q < 21537363 then (if q < 21493635 then (q == 21477736) else (if q < 21526928 then (q == 21493635) else (q == 21526928))) else (if q < 21541413 then (q == 21537363) else (if q < 21567422 then (q == 21541413) else (q == 21567422)))))) else (if q < 21820831 then (if q < 21799606 then (if q < 21646411 then (if q < 21620242 then (q == 21588736) else (if q < 21628854 then (q == 21620242) else (q == 21628854))) else (if q < 21699997 then (q == 21646411) else (if q < 21706197 then (q == 21699997) else (q == 21706197)))) else (if q < 21805166 then (if q < 21802216 then (q == 21799606) else (if q < 21802556 then (q == 21802216) else (q == 21802556))) else (if q < 21810721 then (q == 21805166) else (if q < 21817397 then (q == 21810721) else (q == 21817397))))) else (if q < 22067409 then (if q < 21976942 then (if q < 21894097 then (q == 21820831) else (if q < 21927539 then (q == 21894097) else (q == 21927539))) else (if q < 21977585 then (q == 21976942) else (if q < 22058797 then (q == 21977585) else (q == 22058797)))) else (if q < 22165485 then (if q < 22132747 then (q == 22067409) else (if q < 22147928 then (q == 22132747) else (q == 22147928))) else (if q < 22227238 then (if q < 22224628 then (q == 22165485) else (q == 22224628)) else (if q < 22252926 then (q == 22227238) else (q == 22252926))))))) else (if q < 22823964 then (if q < 22558256 then (if q < 22393946 then (if q < 22351349 then (if q < 22336271 then (q == 22255952) else (if q < 22338881 then (q == 22336271) else (q == 22338881))) else (if q < 22376389 then (q == 22351349) else (if q < 22379950 then (q == 22376389) else (q == 22379950)))) else (if q < 22453737 then (if q < 22438108 then (q == 22393946) else (if q < 22446613 then (q == 22438108) else (q == 22446613))) else (if q < 22496768 then (q == 22453737) else (if q < 22549751 then (q == 22496768) else (q == 22549751))))) else (if q < 22707146 then (if q < 22632630 then (if q < 22586483 then (q == 22558256) else (if q < 22592512 then (q == 22586483) else (q == 22592512))) else (if q < 22675074 then (q == 22632630) else (if q < 22691481 then (q == 22675074) else (q == 22691481)))) else (if q < 22727087 then (if q < 22712385 then (q == 22707146) else (if q < 22724477 then (q == 22712385) else (q == 22724477))) else (if q < 22786878 then (if q < 22771580 then (q == 22727087) else (q == 22771580)) else (if q < 22814944 then (q == 22786878) else (q == 22814944)))))) else (if q < 23147914 then (if q < 22980718 then (if q < 22917450 then (if q < 22829860 then (q == 22823964) else (if q < 22880282 then (q == 22829860) else (q == 22880282))) else (if q < 22925653 then (q == 22917450) else (if q < 22974773 then (q == 22925653) else (q == 22974773)))) else (if q < 23002942 then (if q < 22989330 then (q == 22980718) else (if q < 23000461 then (q == 22989330) else (q == 23000461))) else (if q < 23071185 then (q == 23002942) else (if q < 23136523 then (q == 23071185) else (q == 23136523))))) else (if q < 23342014 then (if q < 23262704 then (if q < 23177873 then (q == 23147914) else (if q < 23237016 then (q == 23177873) else (q == 23237016))) else (if q < 23265314 then (q == 23262704) else (if q < 23268415 then (q == 23265314) else (q == 23268415)))) else (if q < 23466125 then (if q < 23439016 then (q == 23342014) else (if q < 23459001 then (q == 23439016) else (q == 23459001))) else (if q < 23534413 then (if q < 23508404 then (q == 23466125) else (q == 23508404)) else (if q < 23561389 then (q == 23534413) else (q == 23561389)))))))) else (if q < 24907837 then (if q < 24343380 then (if q < 23894530 then (if q < 23736865 then (if q < 23673188 then (if q < 23613402 then (q == 23595845) else (if q < 23672545 then (q == 23613402) else (q == 23672545))) else (if q < 23701259 then (q == 23673188) else (if q < 23703869 then (q == 23701259) else (q == 23703869)))) else (if q < 23861088 then (if q < 23796656 then (q == 23736865) else (if q < 23799266 then (q == 23796656) else (q == 23799266))) else (if q < 23883415 then (q == 23861088) else (if q < 23886025 then (q == 23883415) else (q == 23886025))))) else (if q < 24089549 then (if q < 23993106 then (if q < 23895449 then (q == 23894530) else (if q < 23901206 then (q == 23895449) else (q == 23901206))) else (if q < 24012849 then (q == 23993106) else (if q < 24034400 then (q == 24012849) else (q == 24034400)))) else (if q < 24190336 then (if q < 24112788 then (q == 24089549) else (if q < 24160302 then (q == 24112788) else (q == 24160302))) else (if q < 24234678 then (q == 24190336) else (if q < 24339761 then (q == 24234678) else (q == 24339761)))))) else (if q < 24642065 then (if q < 24546801 then (if q < 24422690 then (if q < 24360937 then (q == 24343380) else (if q < 24420080 then (q == 24360937) else (q == 24420080))) else (if q < 24451404 then (q == 24422690) else (if q < 24463759 then (q == 24451404) else (q == 24463759)))) else (if q < 24623180 then (if q < 24573777 then (q == 24546801) else (if q < 24599621 then (q == 24573777) else (q == 24599621))) else (if q < 24625790 then (q == 24623180) else (if q < 24633560 then (q == 24625790) else (q == 24633560))))) else (if q < 24781935 then (if q < 24679376 then (if q < 24673233 then (q == 24642065) else (if q < 24676321 then (q == 24673233) else (q == 24676321))) else (if q < 24684933 then (q == 24679376) else (if q < 24734161 then (q == 24684933) else (q == 24734161)))) else (if q < 24873476 then (if q < 24790955 then (q == 24781935) else (if q < 24796194 then (q == 24790955) else (q == 24796194))) else (if q < 24904308 then (if q < 24895803 then (q == 24873476) else (q == 24895803)) else (if q < 24906918 then (q == 24904308) else (q == 24906918))))))) else (if q < 26096658 then (if q < 25494609 then (if q < 25346513 then (if q < 25204007 then (if q < 24956321 then (q == 24907837) else (if q < 25038176 then (q == 24956321) else (q == 25038176))) else (if q < 25261682 then (q == 25204007) else (if q < 25309005 then (q == 25261682) else (q == 25309005)))) else (if q < 25432468 then (if q < 25349123 then (q == 25346513) else (if q < 25373325 then (q == 25349123) else (q == 25373325))) else (if q < 25433116 then (q == 25432468) else (if q < 25476147 then (q == 25433116) else (q == 25476147))))) else (if q < 25703856 then (if q < 25645341 then (if q < 25549934 then (q == 25494609) else (if q < 25595154 then (q == 25549934) else (q == 25595154))) else (if q < 25654453 then (q == 25645341) else (if q < 25688709 then (q == 25654453) else (q == 25688709)))) else (if q < 25803343 then (if q < 25785068 then (q == 25703856) else (if q < 25787678 then (q == 25785068) else (q == 25787678))) else (if q < 25960097 then (if q < 25885939 then (q == 25803343) else (q == 25885939)) else (if q < 26056540 then (q == 25960097) else (q == 26056540)))))) else (if q < 26706989 then (if q < 26358901 then (if q < 26244111 then (if q < 26127293 then (q == 26096658) else (if q < 26196597 then (q == 26127293) else (q == 26196597))) else (if q < 26318783 then (q == 26244111) else (if q < 26321393 then (q == 26318783) else (q == 26321393)))) else (if q < 26651924 then (if q < 26535213 then (q == 26358901) else (if q < 26540768 then (q == 26535213) else (q == 26540768))) else (if q < 26657586 then (q == 26651924) else (if q < 26657729 then (q == 26657586) else (q == 26657729))))) else (if q < 26874828 then (if q < 26797456 then (if q < 26709599 then (q == 26706989) else (if q < 26763185 then (q == 26709599) else (q == 26763185))) else (if q < 26817970 then (q == 26797456) else (if q < 26862794 then (q == 26817970) else (q == 26862794)))) else (if q < 27068928 then (if q < 26957285 then (q == 26874828) else (if q < 26991646 then (q == 26957285) else (q == 26991646))) else (if q < 27108439 then (if q < 27093258 then (q == 27068928) else (q == 27093258)) else (if q < 27208985 then (q == 27108439) else (q == 27208985))))))))) else (if q < 33166224 then (if q < 30164518 then (if q < 28741538 then (if q < 28120827 then (if q < 27719377 then (if q < 27516925 then (if q < 27399459 then (q == 27290757) else (if q < 27457134 then (q == 27399459) else (q == 27457134))) else (if q < 27546994 then (q == 27516925) else (if q < 27655700 then (q == 27546994) else (q == 27655700)))) else (if q < 27840793 then (if q < 27775573 then (q == 27719377) else (if q < 27830358 then (q == 27775573) else (q == 27830358))) else (if q < 27877961 then (q == 27840793) else (if q < 28105646 then (q == 27877961) else (q == 28105646))))) else (if q < 28529313 then (if q < 28402592 then (if q < 28211102 then (q == 28120827) else (if q < 28325892 then (q == 28211102) else (q == 28325892))) else (if q < 28405202 then (q == 28402592) else (if q < 28468915 then (q == 28405202) else (q == 28468915)))) else (if q < 28624577 then (if q < 28556356 then (q == 28529313) else (if q < 28559382 then (q == 28556356) else (q == 28559382))) else (if q < 28624720 then (q == 28624577) else (if q < 28683380 then (q == 28624720) else (q == 28683380)))))) else (if q < 29414980 then (if q < 29010576 then (if q < 28890349 then (if q < 28764447 then (q == 28741538) else (if q < 28853181 then (q == 28764447) else (q == 28853181))) else (if q < 28958637 then (q == 28890349) else (if q < 28994911 then (q == 28958637) else (q == 28994911)))) else (if q < 29220880 then (if q < 29152737 then (q == 29010576) else (if q < 29175976 then (q == 29152737) else (q == 29175976))) else (if q < 29223490 then (q == 29220880) else (if q < 29303891 then (q == 29223490) else (q == 29303891))))) else (if q < 29742446 then (if q < 29568744 then (if q < 29439953 then (q == 29414980) else (if q < 29481303 then (q == 29439953) else (q == 29481303))) else (if q < 29636965 then (q == 29568744) else (if q < 29686368 then (q == 29636965) else (q == 29686368)))) else (if q < 29971025 then (if q < 29797349 then (q == 29742446) else (if q < 29916832 then (q == 29797349) else (q == 29916832))) else (if q < 30072637 then (if q < 30007299 then (q == 29971025) else (q == 30007299)) else (if q < 30087818 then (q == 30072637) else (q == 30087818))))))) else (if q < 31676755 then (if q < 30903051 then (if q < 30664367 then (if q < 30316279 then (if q < 30189455 then (q == 30164518) else (if q < 30204636 then (q == 30189455) else (q == 30204636))) else (if q < 30526373 then (q == 30316279) else (if q < 30643191 then (q == 30526373) else (q == 30643191)))) else (if q < 30767189 then (if q < 30708529 then (q == 30664367) else (if q < 30754834 then (q == 30708529) else (q == 30754834))) else (if q < 30820172 then (q == 30767189) else (if q < 30857340 then (q == 30820172) else (q == 30857340))))) else (if q < 31341606 then (if q < 30974158 then (if q < 30929220 then (q == 30903051) else (if q < 30936990 then (q == 30929220) else (q == 30936990))) else (if q < 31094385 then (q == 30974158) else (if q < 31176906 then (q == 31094385) else (q == 31176906)))) else (if q < 31535735 then (if q < 31381971 then (q == 31341606) else (if q < 31448294 then (q == 31381971) else (q == 31448294))) else (if q < 31612435 then (if q < 31565112 then (q == 31535735) else (q == 31565112)) else (if q < 31652553 then (q == 31612435) else (q == 31652553)))))) else (if q < 32359970 then (if q < 32091108 then (if q < 31779577 then (if q < 31720917 then (q == 31676755) else (if q < 31736546 then (q == 31720917) else (q == 31736546))) else (if q < 31823305 then (q == 31779577) else (if q < 31974290 then (q == 31823305) else (q == 31974290)))) else (if q < 32171627 then (if q < 32106773 then (q == 32091108) else (if q < 32156446 then (q == 32106773) else (q == 32156446))) else (if q < 32263527 then (q == 32171627) else (if q < 32283270 then (q == 32263527) else (q == 32283270))))) else (if q < 32838643 then (if q < 32624823 then (if q < 32400088 then (q == 32359970) else (if q < 32610182 then (q == 32400088) else (q == 32610182))) else (if q < 32721825 then (q == 32624823) else (if q < 32835693 then (q == 32721825) else (q == 32835693)))) else (if q < 32903981 then (if q < 32844198 then (q == 32838643) else (if q < 32896211 then (q == 32844198) else (q == 32896211))) else (if q < 33013029 then (if q < 32941149 then (q == 32903981) else (q == 32941149)) else (if q < 33143897 then (q == 33013029) else (q == 33143897)))))))) else (if q < 36382600 then (if q < 34631932 then (if q < 33760564 then (if q < 33532103 then (if q < 33260715 then (if q < 33168834 then (q == 33166224) else (if q < 33184015 then (q == 33168834) else (q == 33184015))) else (if q < 33286403 then (q == 33260715) else (if q < 33372358 then (q == 33286403) else (q == 33372358)))) else (if q < 33643746 then (if q < 33619544 then (q == 33532103) else (if q < 33622570 then (q == 33619544) else (q == 33622570))) else (if q < 33724958 then (q == 33643746) else (if q < 33746568 then (q == 33724958) else (q == 33746568))))) else (if q < 34073764 then (if q < 33953537 then (if q < 33820355 then (q == 33760564) else (if q < 33916369 then (q == 33820355) else (q == 33916369))) else (if q < 33959130 then (q == 33953537) else (if q < 34058099 then (q == 33959130) else (q == 34058099)))) else (if q < 34544491 then (if q < 34298791 then (q == 34073764) else (if q < 34367079 then (q == 34298791) else (q == 34367079))) else (if q < 34591814 then (q == 34544491) else (if q < 34629322 then (q == 34591814) else (q == 34629322)))))) else (if q < 35227706 then (if q < 34832743 then (if q < 34737346 then (if q < 34646879 then (q == 34631932) else (if q < 34708632 then (q == 34646879) else (q == 34708632))) else (if q < 34802684 then (q == 34737346) else (if q < 34805634 then (q == 34802684) else (q == 34805634)))) else (if q < 34980020 then (if q < 34919502 then (q == 34832743) else (if q < 34928007 then (q == 34919502) else (q == 34928007))) else (if q < 35067877 then (q == 34980020) else (if q < 35070487 then (q == 35067877) else (q == 35070487))))) else (if q < 35818022 then (if q < 35456167 then (if q < 35339349 then (q == 35227706) else (if q < 35379467 then (q == 35339349) else (q == 35379467))) else (if q < 35659267 then (q == 35456167) else (if q < 35727555 then (q == 35659267) else (q == 35727555)))) else (if q < 35992408 then (if q < 35940395 then (q == 35818022) else (if q < 35989798 then (q == 35940395) else (q == 35989798))) else (if q < 36265782 then (if q < 36240094 then (q == 35992408) else (q == 36240094)) else (if q < 36342482 then (q == 36265782) else (q == 36342482))))))) else (if q < 40256967 then (if q < 37688011 then (if q < 36886493 then (if q < 36739943 then (if q < 36675623 then (q == 36382600) else (if q < 36704337 then (q == 36675623) else (q == 36704337))) else (if q < 36799734 then (q == 36739943) else (if q < 36821155 then (q == 36799734) else (q == 36821155)))) else (if q < 37423158 then (if q < 37160770 then (q == 36886493) else (if q < 37354870 then (q == 37160770) else (q == 37354870))) else (if q < 37626258 then (q == 37423158) else (if q < 37685401 then (q == 37626258) else (q == 37685401))))) else (if q < 38788146 then (if q < 37907386 then (if q < 37743076 then (q == 37688011) else (if q < 37898881 then (q == 37743076) else (q == 37898881))) else (if q < 38349591 then (q == 37907386) else (if q < 38435546 then (q == 38349591) else (q == 38435546)))) else (if q < 39361979 then (if q < 39244579 then (q == 38788146) else (if q < 39321861 then (q == 39244579) else (q == 39321861))) else (if q < 39710067 then (if q < 39438679 then (q == 39361979) else (q == 39438679)) else (if q < 39800534 then (q == 39710067) else (q == 39800534)))))) else (if q < 45091576 then (if q < 42569212 then (if q < 41405670 then (if q < 40722455 then (q == 40256967) else (if q < 41106114 then (q == 40722455) else (q == 41106114))) else (if q < 42223958 then (q == 41405670) else (if q < 42418058 then (q == 42223958) else (q == 42418058)))) else (if q < 43929688 then (if q < 43007767 then (q == 42569212) else (if q < 43189923 then (q == 43007767) else (q == 43189923))) else (if q < 44202311 then (q == 43929688) else (if q < 44653021 then (q == 44202311) else (q == 44653021))))) else (if q < 47025885 then (if q < 46013497 then (if q < 45625291 then (q == 45091576) else (if q < 45665409 then (q == 45625291) else (q == 45665409))) else (if q < 46103964 then (q == 46013497) else (if q < 46169302 then (q == 46103964) else (q == 46169302)))) else (if q < 48070955 then (if q < 47632400 then (q == 47025885) else (if q < 47709100 then (q == 47632400) else (q == 47709100))) else (if q < 48992876 then (if q < 48721488 then (q == 48070955) else (q == 48721488)) else (if q < 50688479 then (q == 48992876) else (q == 50688479)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 239061468 13426086 hit5) (upCost.drop 0) 5 69851765 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 3) 5 50688479 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 4) 4 48150021 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 6) 3 43853729 6834750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 6) 2 35436321 15252158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 5) 3 43853729 6834750 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 3 43853729 6834750 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 3 43853729 6834750
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 5) 2 37918502 12769977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 4) 3 43853729 6834750 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 3 43853729 6834750 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 3 43853729 6834750
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 3) 4 48150021 2538458 = false := by
  change scan (hit5) (4296292 :: downCost.drop 4) 4 48150021 2538458 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 4) 4 48150021 2538458
    (by decide) (by decide) down5Chunk1 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 2) 5 50688479 0 = false := by
  change scan (hit5) (2538458 :: downCost.drop 3) 5 50688479 0 = false
  exact scan_reassemble (hit5) 2538458 (downCost.drop 3) 5 50688479 0
    (by decide) (by decide) down5Chunk0 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 5) 4 50032370 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 6) 3 44097143 6591336 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 6) 2 35679735 15008744 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 5) 3 44097143 6591336 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 3 44097143 6591336 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 3 44097143 6591336
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 4) 4 50032370 656109 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 4 50032370 656109 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 4 50032370 656109
    (by decide) (by decide) down5Chunk9 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 7) 3 45736078 4952401 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 7) 2 36857862 13830617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 3 45736078 4952401 = false := by
  change scan (hit5) (8878216 :: downCost.drop 7) 3 45736078 4952401 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 7) 3 45736078 4952401
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 6) 2 37318670 13369809 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 3 45736078 4952401 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 3 45736078 4952401 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 3 45736078 4952401
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 5) 2 39800851 10887628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 4) 3 45736078 4952401 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 3 45736078 4952401 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 3 45736078 4952401
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 3) 4 50032370 656109 = false := by
  change scan (hit5) (4296292 :: downCost.drop 4) 4 50032370 656109 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 4) 4 50032370 656109
    (by decide) (by decide) down5Chunk13 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 7) 3 47493912 3194567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 7) 2 38615696 12072783 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 6) 3 47493912 3194567 = false := by
  change scan (hit5) (8878216 :: downCost.drop 7) 3 47493912 3194567 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 7) 3 47493912 3194567
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 6) 2 39076504 11611975 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 5) 3 47493912 3194567 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 3 47493912 3194567 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 3 47493912 3194567
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 6) 2 41558685 9129794 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 6) 1 33141277 17547202 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 5) 2 41558685 9129794 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 2 41558685 9129794 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 2 41558685 9129794
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 4) 3 47493912 3194567 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 3 47493912 3194567 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 3 47493912 3194567
    (by decide) (by decide) down5Chunk26 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 9) 2 43197620 7490859 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 9) 1 32182945 18505534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 8) 2 43197620 7490859 = false := by
  change scan (hit5) (11014675 :: downCost.drop 9) 2 43197620 7490859 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 9) 2 43197620 7490859
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 8) 1 33004766 17683713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 7) 2 43197620 7490859 = false := by
  change scan (hit5) (10192854 :: downCost.drop 8) 2 43197620 7490859 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 8) 2 43197620 7490859
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 7) 1 34319404 16369075 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 6) 2 43197620 7490859 = false := by
  change scan (hit5) (8878216 :: downCost.drop 7) 2 43197620 7490859 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 7) 2 43197620 7490859
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 6) 1 34780212 15908267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 5) 2 43197620 7490859 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 2 43197620 7490859 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 2 43197620 7490859
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 5) 1 37262393 13426086 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 4) 2 43197620 7490859 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 2 43197620 7490859 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 2 43197620 7490859
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 3) 3 47493912 3194567 = false := by
  change scan (hit5) (4296292 :: downCost.drop 4) 3 47493912 3194567 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 4) 3 47493912 3194567
    (by decide) (by decide) down5Chunk30 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 2) 4 50032370 656109 = false := by
  change scan (hit5) (2538458 :: downCost.drop 3) 4 50032370 656109 = false
  exact scan_reassemble (hit5) 2538458 (downCost.drop 3) 4 50032370 656109
    (by decide) (by decide) down5Chunk21 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 1) 5 50688479 0 = false := by
  change scan (hit5) (656109 :: downCost.drop 2) 5 50688479 0 = false
  exact scan_reassemble (hit5) 656109 (downCost.drop 2) 5 50688479 0
    (by decide) (by decide) down5Chunk8 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 5) 4 50688479 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 6) 3 44753252 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 6) 2 36335844 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 5) 3 44753252 5935227 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 3 44753252 5935227 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 3 44753252 5935227
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 4) 4 50688479 0 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 4 50688479 0 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 4 50688479 0
    (by decide) (by decide) down5Chunk45 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 3 46392187 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 7) 2 37513971 13174508 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 6) 3 46392187 4296292 = false := by
  change scan (hit5) (8878216 :: downCost.drop 7) 3 46392187 4296292 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 7) 3 46392187 4296292
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 6) 2 37974779 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 5) 3 46392187 4296292 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 3 46392187 4296292 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 3 46392187 4296292
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 5) 2 40456960 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 4) 3 46392187 4296292 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 3 46392187 4296292 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 3 46392187 4296292
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 3) 4 50688479 0 = false := by
  change scan (hit5) (4296292 :: downCost.drop 4) 4 50688479 0 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 4) 4 50688479 0
    (by decide) (by decide) down5Chunk49 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 8) 3 48150021 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 8) 2 37957167 12731312 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 7) 3 48150021 2538458 = false := by
  change scan (hit5) (10192854 :: downCost.drop 8) 3 48150021 2538458 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 8) 3 48150021 2538458
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 7) 2 39271805 11416674 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 6) 3 48150021 2538458 = false := by
  change scan (hit5) (8878216 :: downCost.drop 7) 3 48150021 2538458 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 7) 3 48150021 2538458
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 6) 2 39732613 10955866 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 5) 3 48150021 2538458 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 3 48150021 2538458 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 3 48150021 2538458
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 7) 2 42214794 8473685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 7) 1 33336578 17351901 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 6) 2 42214794 8473685 = false := by
  change scan (hit5) (8878216 :: downCost.drop 7) 2 42214794 8473685 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 7) 2 42214794 8473685
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 6) 1 33797386 16891093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 5) 2 42214794 8473685 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 2 42214794 8473685 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 2 42214794 8473685
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 4) 3 48150021 2538458 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 3 48150021 2538458 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 3 48150021 2538458
    (by decide) (by decide) down5Chunk64 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 11) 2 43853729 6834750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 11) 1 31684533 19003946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 2 43853729 6834750 = false := by
  change scan (hit5) (12169196 :: downCost.drop 11) 2 43853729 6834750 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 11) 2 43853729 6834750
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 10) 1 32443968 18244511 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 2 43853729 6834750 = false := by
  change scan (hit5) (11409761 :: downCost.drop 10) 2 43853729 6834750 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 10) 2 43853729 6834750
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 9) 1 32839054 17849425 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 8) 2 43853729 6834750 = false := by
  change scan (hit5) (11014675 :: downCost.drop 9) 2 43853729 6834750 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 9) 2 43853729 6834750
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 8) 1 33660875 17027604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 7) 2 43853729 6834750 = false := by
  change scan (hit5) (10192854 :: downCost.drop 8) 2 43853729 6834750 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 8) 2 43853729 6834750
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 7) 1 34975513 15712966 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 6) 2 43853729 6834750 = false := by
  change scan (hit5) (8878216 :: downCost.drop 7) 2 43853729 6834750 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 7) 2 43853729 6834750
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 6) 1 35436321 15252158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 5) 2 43853729 6834750 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 2 43853729 6834750 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 2 43853729 6834750
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 5) 1 37918502 12769977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 4) 2 43853729 6834750 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 2 43853729 6834750 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 2 43853729 6834750
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 3) 3 48150021 2538458 = false := by
  change scan (hit5) (4296292 :: downCost.drop 4) 3 48150021 2538458 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 4) 3 48150021 2538458
    (by decide) (by decide) down5Chunk70 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 2) 4 50688479 0 = false := by
  change scan (hit5) (2538458 :: downCost.drop 3) 4 50688479 0 = false
  exact scan_reassemble (hit5) 2538458 (downCost.drop 3) 4 50688479 0
    (by decide) (by decide) down5Chunk57 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 9) 3 50032370 656109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 9) 2 39017695 11670784 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 8) 3 50032370 656109 = false := by
  change scan (hit5) (11014675 :: downCost.drop 9) 3 50032370 656109 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 9) 3 50032370 656109
    (by decide) (by decide) down5Chunk88 down5Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 8) 2 39839516 10848963 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 7) 3 50032370 656109 = false := by
  change scan (hit5) (10192854 :: downCost.drop 8) 3 50032370 656109 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 8) 3 50032370 656109
    (by decide) (by decide) down5Chunk90 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 7) 2 41154154 9534325 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 6) 3 50032370 656109 = false := by
  change scan (hit5) (8878216 :: downCost.drop 7) 3 50032370 656109 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 7) 3 50032370 656109
    (by decide) (by decide) down5Chunk92 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 6) 2 41614962 9073517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 5) 3 50032370 656109 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 3 50032370 656109 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 3 50032370 656109
    (by decide) (by decide) down5Chunk94 down5Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 12) 2 44097143 6591336 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 12) 1 29882722 20805757 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 11) 2 44097143 6591336 = false := by
  change scan (hit5) (14214421 :: downCost.drop 12) 2 44097143 6591336 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 12) 2 44097143 6591336
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 11) 1 31927947 18760532 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 10) 2 44097143 6591336 = false := by
  change scan (hit5) (12169196 :: downCost.drop 11) 2 44097143 6591336 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 11) 2 44097143 6591336
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 10) 1 32687382 18001097 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 9) 2 44097143 6591336 = false := by
  change scan (hit5) (11409761 :: downCost.drop 10) 2 44097143 6591336 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 10) 2 44097143 6591336
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 9) 1 33082468 17606011 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 8) 2 44097143 6591336 = false := by
  change scan (hit5) (11014675 :: downCost.drop 9) 2 44097143 6591336 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 9) 2 44097143 6591336
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 8) 1 33904289 16784190 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 7) 2 44097143 6591336 = false := by
  change scan (hit5) (10192854 :: downCost.drop 8) 2 44097143 6591336 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 8) 2 44097143 6591336
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 7) 1 35218927 15469552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 6) 2 44097143 6591336 = false := by
  change scan (hit5) (8878216 :: downCost.drop 7) 2 44097143 6591336 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 7) 2 44097143 6591336
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 6) 1 35679735 15008744 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 5) 2 44097143 6591336 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 2 44097143 6591336 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 2 44097143 6591336
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 4) 3 50032370 656109 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 3 50032370 656109 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 3 50032370 656109
    (by decide) (by decide) down5Chunk96 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 21) 2 45736078 4952401 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 21) 1 26204125 24484354 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 20) 2 45736078 4952401 = false := by
  change scan (hit5) (19531953 :: downCost.drop 21) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 21) 2 45736078 4952401
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 20) 1 26503644 24184835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 19) 2 45736078 4952401 = false := by
  change scan (hit5) (19232434 :: downCost.drop 20) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 20) 2 45736078 4952401
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 19) 1 26995097 23693382 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 18) 2 45736078 4952401 = false := by
  change scan (hit5) (18740981 :: downCost.drop 19) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 19) 2 45736078 4952401
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 18) 1 27540433 23148046 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 17) 2 45736078 4952401 = false := by
  change scan (hit5) (18195645 :: downCost.drop 18) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 18) 2 45736078 4952401
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 17) 1 27734839 22953640 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 16) 2 45736078 4952401 = false := by
  change scan (hit5) (18001239 :: downCost.drop 17) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 17) 2 45736078 4952401
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 16) 1 28808090 21880389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 15) 2 45736078 4952401 = false := by
  change scan (hit5) (16927988 :: downCost.drop 16) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 16) 2 45736078 4952401
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 15) 1 29044026 21644453 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 14) 2 45736078 4952401 = false := by
  change scan (hit5) (16692052 :: downCost.drop 15) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 15) 2 45736078 4952401
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 14) 1 29538403 21150076 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 13) 2 45736078 4952401 = false := by
  change scan (hit5) (16197675 :: downCost.drop 14) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 14) 2 45736078 4952401
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 13) 1 29797156 20891323 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 12) 2 45736078 4952401 = false := by
  change scan (hit5) (15938922 :: downCost.drop 13) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 13) 2 45736078 4952401
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 12) 1 31521657 19166822 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 11) 2 45736078 4952401 = false := by
  change scan (hit5) (14214421 :: downCost.drop 12) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 12) 2 45736078 4952401
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 11) 1 33566882 17121597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 10) 2 45736078 4952401 = false := by
  change scan (hit5) (12169196 :: downCost.drop 11) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 11) 2 45736078 4952401
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 10) 1 34326317 16362162 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 9) 2 45736078 4952401 = false := by
  change scan (hit5) (11409761 :: downCost.drop 10) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 10) 2 45736078 4952401
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 9) 1 34721403 15967076 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 8) 2 45736078 4952401 = false := by
  change scan (hit5) (11014675 :: downCost.drop 9) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 9) 2 45736078 4952401
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 8) 1 35543224 15145255 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 7) 2 45736078 4952401 = false := by
  change scan (hit5) (10192854 :: downCost.drop 8) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 8) 2 45736078 4952401
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 7) 1 36857862 13830617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 6) 2 45736078 4952401 = false := by
  change scan (hit5) (8878216 :: downCost.drop 7) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 7) 2 45736078 4952401
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 6) 1 37318670 13369809 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 5) 2 45736078 4952401 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 2 45736078 4952401
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 5) 1 39800851 10887628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 4) 2 45736078 4952401 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 2 45736078 4952401 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 2 45736078 4952401
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 3) 3 50032370 656109 = false := by
  change scan (hit5) (4296292 :: downCost.drop 4) 3 50032370 656109 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 4) 3 50032370 656109
    (by decide) (by decide) down5Chunk112 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 21) 2 47493912 3194567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 21) 1 27961959 22726520 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 20) 2 47493912 3194567 = false := by
  change scan (hit5) (19531953 :: downCost.drop 21) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 21) 2 47493912 3194567
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 20) 1 28261478 22427001 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 19) 2 47493912 3194567 = false := by
  change scan (hit5) (19232434 :: downCost.drop 20) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 20) 2 47493912 3194567
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 19) 1 28752931 21935548 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 18) 2 47493912 3194567 = false := by
  change scan (hit5) (18740981 :: downCost.drop 19) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 19) 2 47493912 3194567
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 18) 1 29298267 21390212 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 17) 2 47493912 3194567 = false := by
  change scan (hit5) (18195645 :: downCost.drop 18) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 18) 2 47493912 3194567
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 17) 1 29492673 21195806 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 16) 2 47493912 3194567 = false := by
  change scan (hit5) (18001239 :: downCost.drop 17) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 17) 2 47493912 3194567
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 16) 1 30565924 20122555 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 15) 2 47493912 3194567 = false := by
  change scan (hit5) (16927988 :: downCost.drop 16) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 16) 2 47493912 3194567
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 15) 1 30801860 19886619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 14) 2 47493912 3194567 = false := by
  change scan (hit5) (16692052 :: downCost.drop 15) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 15) 2 47493912 3194567
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 14) 1 31296237 19392242 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 13) 2 47493912 3194567 = false := by
  change scan (hit5) (16197675 :: downCost.drop 14) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 14) 2 47493912 3194567
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 13) 1 31554990 19133489 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 12) 2 47493912 3194567 = false := by
  change scan (hit5) (15938922 :: downCost.drop 13) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 13) 2 47493912 3194567
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 12) 1 33279491 17408988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 11) 2 47493912 3194567 = false := by
  change scan (hit5) (14214421 :: downCost.drop 12) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 12) 2 47493912 3194567
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 11) 1 35324716 15363763 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 10) 2 47493912 3194567 = false := by
  change scan (hit5) (12169196 :: downCost.drop 11) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 11) 2 47493912 3194567
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 10) 1 36084151 14604328 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 9) 2 47493912 3194567 = false := by
  change scan (hit5) (11409761 :: downCost.drop 10) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 10) 2 47493912 3194567
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 9) 1 36479237 14209242 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 8) 2 47493912 3194567 = false := by
  change scan (hit5) (11014675 :: downCost.drop 9) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 9) 2 47493912 3194567
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 8) 1 37301058 13387421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 7) 2 47493912 3194567 = false := by
  change scan (hit5) (10192854 :: downCost.drop 8) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 8) 2 47493912 3194567
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 7) 1 38615696 12072783 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 6) 2 47493912 3194567 = false := by
  change scan (hit5) (8878216 :: downCost.drop 7) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 7) 2 47493912 3194567
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 6) 1 39076504 11611975 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 5) 2 47493912 3194567 = false := by
  change scan (hit5) (8417408 :: downCost.drop 6) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 6) 2 47493912 3194567
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 5) 1 41558685 9129794 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 4) 2 47493912 3194567 = false := by
  change scan (hit5) (5935227 :: downCost.drop 5) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 5) 2 47493912 3194567
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 4) 1 43197620 7490859 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 3) 2 47493912 3194567 = false := by
  change scan (hit5) (4296292 :: downCost.drop 4) 2 47493912 3194567 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 4) 2 47493912 3194567
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 2) 3 50032370 656109 = false := by
  change scan (hit5) (2538458 :: downCost.drop 3) 3 50032370 656109 = false
  exact scan_reassemble (hit5) 2538458 (downCost.drop 3) 3 50032370 656109
    (by decide) (by decide) down5Chunk148 down5Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 1) 4 50688479 0 = false := by
  change scan (hit5) (656109 :: downCost.drop 2) 4 50688479 0 = false
  exact scan_reassemble (hit5) 656109 (downCost.drop 2) 4 50688479 0
    (by decide) (by decide) down5Chunk87 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 5 50688479 0 = false := by
  change scan (hit5) (0 :: downCost.drop 1) 5 50688479 0 = false
  exact scan_reassemble (hit5) 0 (downCost.drop 1) 5 50688479 0
    (by decide) (by decide) down5Chunk44 down5Chunk187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 83277851 5 5 13426086 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([0,656109,2538458,4296292,5935227] : List ℕ).toFinset downCost.toFinset 5 5935227 13426086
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
private def hit6 (q : ℕ) : Bool := (if q < 28030489 then (if q < 24899956 then (if q < 23146678 then (if q < 22622047 then (if q < 22282432 then (q == 21843877) else (q == 22282432)) else (if q < 22738865 then (q == 22622047) else (if q < 22816147 then (q == 22738865) else (q == 22816147)))) else (if q < 23588012 then (if q < 23204353 then (q == 23146678) else (q == 23204353)) else (if q < 24600400 then (q == 23588012) else (if q < 24705856 then (q == 24600400) else (q == 24705856))))) else (if q < 26411586 then (if q < 25489665 then (if q < 25051110 then (q == 24899956) else (q == 25051110)) else (if q < 25718244 then (q == 25489665) else (if q < 26063498 then (q == 25718244) else (q == 26063498)))) else (if q < 26567391 then (if q < 26502053 then (q == 26411586) else (q == 26502053)) else (if q < 26684209 then (q == 26567391) else (if q < 27423974 then (q == 26684209) else (q == 27423974)))))) else (if q < 30114298 then (if q < 28651200 then (if q < 28147307 then (if q < 28107189 then (q == 28030489) else (q == 28107189)) else (if q < 28469044 then (q == 28147307) else (if q < 28585862 then (q == 28469044) else (q == 28585862)))) else (if q < 29390965 then (if q < 29119577 then (q == 28651200) else (q == 29119577)) else (if q < 29507783 then (q == 29390965) else (if q < 29663588 then (q == 29507783) else (q == 29663588))))) else (if q < 31474774 then (if q < 31086568 then (if q < 30552853 then (q == 30114298) else (q == 30552853)) else (if q < 31126686 then (q == 31086568) else (if q < 31203386 then (q == 31126686) else (q == 31203386)))) else (if q < 32487162 then (if q < 31565241 then (q == 31474774) else (q == 31565241)) else (if q < 33170377 then (q == 32487162) else (if q < 34182765 then (q == 33170377) else (q == 34182765)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 239061468 21843494 hit6) (upCost.drop 0) 6 61434357 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 6 34182765 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=6) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 83277851 6 6 21843494 49095086 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([0,656109,2538458,4296292,5935227,8417408] : List ℕ).toFinset downCost.toFinset 6 8417408 21843494
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293,14538723,16505714] : List ℕ).toFinset upCost.toFinset 6 16505714 49095086
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up6
  · simpa only [List.drop_zero] using down6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
private theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro x y hx hy same lower upper q hq
  have ranks : y.card=5 ∨ y.card=6 := by omega
  rcases ranks with rank5 | rank6
  · exact row5 x y hx hy (by omega) rank5 hq
  · exact row6 x y hx hy (by omega) rank6 hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := SparseExchangePoints.answer
