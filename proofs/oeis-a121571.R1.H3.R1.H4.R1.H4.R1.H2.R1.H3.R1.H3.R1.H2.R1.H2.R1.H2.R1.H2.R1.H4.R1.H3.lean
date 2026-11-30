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
private theorem qBound : ∀ q ∈ queries, q ≤ 247478876+74860443 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 30141101 then (if q < 23802753 then (if q < 21492084 then (if q < 20327946 then (if q < 19753578 then (if q < 19496029 then (if q < 19278690 then (if q < 19203964 then (if q < 19196427 then (q == 19122752) else (if q < 19200041 then (q == 19196427) else (q == 19200041))) else (if q < 19233786 then (if q < 19219629 then (q == 19203964) else (q == 19219629)) else (if q < 19259464 then (q == 19233786) else (q == 19259464)))) else (if q < 19315607 then (if q < 19287482 then (q == 19278690) else (if q < 19296632 then (q == 19287482) else (q == 19296632))) else (if q < 19419630 then (if q < 19411004 then (q == 19315607) else (q == 19411004)) else (if q < 19481438 then (q == 19419630) else (q == 19481438))))) else (if q < 19598904 then (if q < 19512944 then (if q < 19497763 then (q == 19496029) else (if q < 19505407 then (q == 19497763) else (q == 19505407))) else (if q < 19525117 then (if q < 19521556 then (q == 19512944) else (q == 19521556)) else (if q < 19539113 then (q == 19525117) else (q == 19539113)))) else (if q < 19694918 then (if q < 19641935 then (q == 19598904) else (if q < 19692308 then (q == 19641935) else (q == 19692308))) else (if q < 19726037 then (if q < 19703423 then (q == 19694918) else (q == 19703423)) else (if q < 19737679 then (q == 19726037) else (q == 19737679)))))) else (if q < 20080774 then (if q < 19943962 then (if q < 19852313 then (if q < 19777797 then (q == 19753578) else (if q < 19820241 then (q == 19777797) else (q == 19820241))) else (if q < 19869644 then (if q < 19855159 then (q == 19852313) else (q == 19855159)) else (if q < 19916747 then (q == 19869644) else (q == 19916747)))) else (if q < 19969131 then (if q < 19951499 then (q == 19943962) else (if q < 19960111 then (q == 19951499) else (q == 19960111))) else (if q < 20025449 then (if q < 19975027 then (q == 19969131) else (q == 19975027)) else (if q < 20062617 then (q == 20025449) else (q == 20062617))))) else (if q < 20216352 then (if q < 20118348 then (if q < 20084109 then (q == 20080774) else (if q < 20117402 then (q == 20084109) else (q == 20117402))) else (if q < 20145628 then (if q < 20125885 then (q == 20118348) else (q == 20125885)) else (if q < 20148109 then (q == 20145628) else (q == 20148109)))) else (if q < 20246174 then (if q < 20237528 then (q == 20216352) else (if q < 20243564 then (q == 20237528) else (q == 20243564))) else (if q < 20281690 then (if q < 20272652 then (q == 20246174) else (q == 20272652)) else (if q < 20291078 then (q == 20281690) else (q == 20291078))))))) else (if q < 20846426 then (if q < 20599848 then (if q < 20411305 then (if q < 20358979 then (if q < 20340350 then (q == 20327946) else (if q < 20346439 then (q == 20340350) else (q == 20346439))) else (if q < 20389470 then (if q < 20366034 then (q == 20358979) else (q == 20366034)) else (if q < 20407871 then (q == 20389470) else (q == 20407871)))) else (if q < 20510151 then (if q < 20413582 then (q == 20411305) else (if q < 20485214 then (q == 20413582) else (q == 20485214))) else (if q < 20525332 then (if q < 20518656 then (q == 20510151) else (q == 20518656)) else (if q < 20584183 then (q == 20525332) else (q == 20584183))))) else (if q < 20706556 then (if q < 20664282 then (if q < 20611292 then (q == 20599848) else (if q < 20647958 then (q == 20611292) else (q == 20647958))) else (if q < 20679580 then (if q < 20667546 then (q == 20664282) else (q == 20667546)) else (if q < 20701450 then (q == 20679580) else (q == 20701450)))) else (if q < 20722562 then (if q < 20707381 then (q == 20706556) else (if q < 20716666 then (q == 20707381) else (q == 20716666))) else (if q < 20810152 then (if q < 20744549 then (q == 20722562) else (q == 20744549)) else (if q < 20818355 then (q == 20810152) else (q == 20818355)))))) else (if q < 21138273 then (if q < 20941823 then (if q < 20867547 then (if q < 20864937 then (q == 20846426) else (if q < 20865883 then (q == 20864937) else (q == 20865883))) else (if q < 20882032 then (if q < 20873420 then (q == 20867547) else (q == 20873420)) else (if q < 20895644 then (q == 20882032) else (q == 20895644)))) else (if q < 21028582 then (if q < 20960861 then (q == 20941823) else (if q < 20963887 then (q == 20960861) else (q == 20963887))) else (if q < 21040616 then (if q < 21029225 then (q == 21028582) else (q == 21029225)) else (if q < 21087885 then (q == 21040616) else (q == 21087885))))) else (if q < 21335503 then (if q < 21158016 then (if q < 21140225 then (q == 21138273) else (if q < 21155406 then (q == 21140225) else (q == 21155406))) else (if q < 21234716 then (if q < 21161117 then (q == 21158016) else (q == 21161117)) else (if q < 21257955 then (q == 21234716) else (q == 21257955)))) else (if q < 21399416 then (if q < 21358827 then (q == 21335503) else (if q < 21379845 then (q == 21358827) else (q == 21379845))) else (if q < 21454091 then (if q < 21415081 then (q == 21399416) else (q == 21415081)) else (if q < 21488547 then (q == 21454091) else (q == 21488547)))))))) else (if q < 22569023 then (if q < 21973249 then (if q < 21787232 then (if q < 21691968 then (if q < 21593961 then (if q < 21506104 then (q == 21492084) else (if q < 21565247 then (q == 21506104) else (q == 21565247))) else (if q < 21608926 then (if q < 21596571 then (q == 21593961) else (q == 21596571)) else (if q < 21689358 then (q == 21608926) else (q == 21689358)))) else (if q < 21744788 then (if q < 21718944 then (q == 21691968) else (if q < 21720569 then (q == 21718944) else (q == 21720569))) else (if q < 21776117 then (if q < 21768347 then (q == 21744788) else (q == 21768347)) else (if q < 21778727 then (q == 21776117) else (q == 21778727))))) else (if q < 21837387 then (if q < 21813951 then (if q < 21794356 then (q == 21787232) else (if q < 21806896 then (q == 21794356) else (q == 21806896))) else (if q < 21821488 then (if q < 21818400 then (q == 21813951) else (q == 21818400)) else (if q < 21822077 then (q == 21821488) else (q == 21822077)))) else (if q < 21927102 then (if q < 21879328 then (q == 21837387) else (if q < 21885808 then (q == 21879328) else (q == 21885808))) else (if q < 21936122 then (if q < 21933131 then (q == 21927102) else (q == 21933131)) else (if q < 21945599 then (q == 21936122) else (q == 21945599)))))) else (if q < 22260632 then (if q < 22112199 then (if q < 22047765 then (if q < 22005490 then (q == 21973249) else (if q < 22040970 then (q == 22005490) else (q == 22040970))) else (if q < 22053004 then (if q < 22049475 then (q == 22047765) else (q == 22049475)) else (if q < 22083038 then (q == 22053004) else (q == 22083038)))) else (if q < 22164583 then (if q < 22127380 then (q == 22112199) else (if q < 22149367 then (q == 22127380) else (q == 22149367))) else (if q < 22183343 then (if q < 22170479 then (q == 22164583) else (q == 22170479)) else (if q < 22258069 then (q == 22183343) else (q == 22258069))))) else (if q < 22491680 then (if q < 22356461 then (if q < 22321337 then (q == 22260632) else (if q < 22343561 then (q == 22321337) else (q == 22343561))) else (if q < 22466479 then (if q < 22411804 then (q == 22356461) else (q == 22411804)) else (if q < 22477142 then (q == 22466479) else (q == 22477142)))) else (if q < 22518492 then (if q < 22492323 then (q == 22491680) else (if q < 22515882 then (q == 22492323) else (q == 22515882))) else (if q < 22561486 then (if q < 22554431 then (q == 22518492) else (q == 22554431)) else (if q < 22565935 then (q == 22561486) else (q == 22565935))))))) else (if q < 23137275 then (if q < 22799620 then (if q < 22626863 then (if q < 22603323 then (if q < 22577635 then (q == 22569023) else (if q < 22578283 then (q == 22577635) else (q == 22578283))) else (if q < 22618704 then (if q < 22609034 then (q == 22603323) else (q == 22609034)) else (if q < 22621314 then (q == 22618704) else (q == 22621314)))) else (if q < 22695101 then (if q < 22639776 then (q == 22626863) else (if q < 22683657 then (q == 22639776) else (q == 22683657))) else (if q < 22788505 then (if q < 22740321 then (q == 22695101) else (q == 22740321)) else (if q < 22797010 then (q == 22788505) else (q == 22797010))))) else (if q < 22930878 then (if q < 22849023 then (if q < 22806744 then (q == 22799620) else (if q < 22833876 then (q == 22806744) else (q == 22833876))) else (if q < 22902008 then (if q < 22896902 then (q == 22849023) else (q == 22896902)) else (if q < 22930235 then (q == 22902008) else (q == 22930235)))) else (if q < 23031106 then (if q < 22945900 then (q == 22930878) else (if q < 22948510 then (q == 22945900) else (q == 22948510))) else (if q < 23053251 then (if q < 23041878 then (q == 23031106) else (q == 23041878)) else (if q < 23105264 then (q == 23053251) else (q == 23105264)))))) else (if q < 23442636 then (if q < 23269994 then (if q < 23224034 then (if q < 23182553 then (q == 23137275) else (if q < 23201707 then (q == 23182553) else (q == 23201707))) else (if q < 23241825 then (if q < 23239215 then (q == 23224034) else (q == 23239215)) else (if q < 23241976 then (q == 23241825) else (q == 23241976)))) else (if q < 23341764 then (if q < 23325818 then (q == 23269994) else (if q < 23333725 then (q == 23325818) else (q == 23333725))) else (if q < 23387311 then (if q < 23368849 then (q == 23341764) else (q == 23368849)) else (if q < 23393516 then (q == 23387311) else (q == 23393516))))) else (if q < 23581411 then (if q < 23487856 then (if q < 23453407 then (q == 23442636) else (if q < 23463950 then (q == 23453407) else (q == 23463950))) else (if q < 23530955 then (if q < 23504068 then (q == 23487856) else (q == 23504068)) else (if q < 23575297 then (q == 23530955) else (q == 23575297)))) else (if q < 23685935 then (if q < 23677770 then (q == 23581411) else (if q < 23680380 then (q == 23677770) else (q == 23680380))) else (if q < 23708549 then (if q < 23696045 then (q == 23685935) else (q == 23696045)) else (if q < 23778641 then (q == 23708549) else (q == 23778641))))))))) else (if q < 26585120 then (if q < 25023128 then (if q < 24433470 then (if q < 24066621 then (if q < 23963137 then (if q < 23852799 then (if q < 23804378 then (q == 23802753) else (if q < 23852156 then (q == 23804378) else (q == 23852156))) else (if q < 23940240 then (if q < 23914396 then (q == 23852799) else (q == 23914396)) else (if q < 23942623 then (q == 23940240) else (q == 23942623)))) else (if q < 24013852 then (if q < 23963799 then (q == 23963137) else (if q < 24007961 then (q == 23963799) else (q == 24007961))) else (if q < 24017529 then (if q < 24016940 then (q == 24013852) else (q == 24016940)) else (if q < 24019995 then (q == 24017529) else (q == 24019995))))) else (if q < 24214095 then (if q < 24131574 then (if q < 24074780 then (q == 24066621) else (if q < 24089299 then (q == 24074780) else (q == 24089299))) else (if q < 24141051 then (if q < 24136813 then (q == 24131574) else (q == 24136813)) else (if q < 24211485 then (q == 24141051) else (q == 24211485)))) else (if q < 24251603 then (if q < 24236422 then (q == 24214095) else (if q < 24244927 then (q == 24236422) else (q == 24244927))) else (if q < 24378795 then (if q < 24354152 then (q == 24251603) else (q == 24354152)) else (if q < 24393817 then (q == 24378795) else (q == 24393817)))))) else (if q < 24705074 then (if q < 24602301 then (if q < 24501168 then (if q < 24435924 then (q == 24433470) else (if q < 24456084 then (q == 24435924) else (q == 24456084))) else (if q < 24550288 then (if q < 24544626 then (q == 24501168) else (q == 24544626)) else (if q < 24599691 then (q == 24550288) else (q == 24599691)))) else (if q < 24662092 then (if q < 24630470 then (q == 24602301) else (if q < 24646794 then (q == 24630470) else (q == 24646794))) else (if q < 24689893 then (if q < 24687132 then (q == 24662092) else (q == 24687132)) else (if q < 24690158 then (q == 24689893) else (q == 24690158))))) else (if q < 24835228 then (if q < 24773735 then (if q < 24710672 then (q == 24705074) else (if q < 24755496 then (q == 24710672) else (q == 24755496))) else (if q < 24814156 then (if q < 24800867 then (q == 24773735) else (q == 24800867)) else (if q < 24816766 then (q == 24814156) else (q == 24816766)))) else (if q < 24890553 then (if q < 24864544 then (q == 24835228) else (if q < 24878156 then (q == 24864544) else (q == 24878156))) else (if q < 24975525 then (if q < 24935773 then (q == 24890553) else (q == 24935773)) else (if q < 24985960 then (q == 24975525) else (q == 24985960))))))) else (if q < 25909614 then (if q < 25471059 then (if q < 25183459 then (if q < 25125687 then (if q < 25029328 then (q == 25023128) else (if q < 25101687 then (q == 25029328) else (q == 25101687))) else (if q < 25143629 then (if q < 25141352 then (q == 25125687) else (q == 25141352)) else (if q < 25143962 then (q == 25143629) else (q == 25143962)))) else (if q < 25300716 then (if q < 25226558 then (q == 25183459) else (if q < 25248703 then (q == 25226558) else (q == 25248703))) else (if q < 25409627 then (if q < 25378005 then (q == 25300716) else (q == 25378005)) else (if q < 25437428 then (q == 25409627) else (q == 25437428))))) else (if q < 25674480 then (if q < 25548402 then (if q < 25537216 then (q == 25471059) else (if q < 25547759 then (q == 25537216) else (q == 25547759))) else (if q < 25659402 then (if q < 25612079 then (q == 25548402) else (q == 25612079)) else (if q < 25671870 then (q == 25659402) else (q == 25671870)))) else (if q < 25769744 then (if q < 25699520 then (q == 25674480) else (if q < 25723060 then (q == 25699520) else (q == 25723060))) else (if q < 25828547 then (if q < 25770663 then (q == 25769744) else (q == 25770663)) else (if q < 25881387 then (q == 25828547) else (q == 25881387)))))) else (if q < 26203413 then (if q < 26094711 then (if q < 25998348 then (if q < 25988002 then (q == 25909614) else (if q < 25998205 then (q == 25988002) else (q == 25998205))) else (if q < 26047608 then (if q < 26035516 then (q == 25998348) else (q == 26035516)) else (if q < 26065550 then (q == 26047608) else (q == 26065550)))) else (if q < 26138075 then (if q < 26103804 then (q == 26094711) else (if q < 26109892 then (q == 26103804) else (q == 26109892))) else (if q < 26155743 then (if q < 26152991 then (q == 26138075) else (q == 26152991)) else (if q < 26158589 then (q == 26155743) else (q == 26158589))))) else (if q < 26422015 then (if q < 26297904 then (if q < 26218594 then (q == 26203413) else (if q < 26295294 then (q == 26218594) else (q == 26295294))) else (if q < 26326073 then (if q < 26321143 then (q == 26297904) else (q == 26321143)) else (if q < 26366047 then (q == 26326073) else (q == 26366047)))) else (if q < 26548447 then (if q < 26449058 then (q == 26422015) else (if q < 26517279 then (q == 26449058) else (q == 26517279))) else (if q < 26560147 then (if q < 26549604 then (q == 26548447) else (q == 26549604)) else (if q < 26576082 then (q == 26560147) else (q == 26576082)))))))) else (if q < 28227439 then (if q < 27435919 then (if q < 26942516 then (if q < 26783051 then (if q < 26631376 then (if q < 26591546 then (q == 26585120) else (if q < 26609375 then (q == 26591546) else (q == 26609375))) else (if q < 26779522 then (if q < 26657149 then (q == 26631376) else (q == 26657149)) else (if q < 26782132 then (q == 26779522) else (q == 26782132)))) else (if q < 26857544 then (if q < 26831535 then (q == 26783051) else (if q < 26842246 then (q == 26831535) else (q == 26842246))) else (if q < 26900526 then (if q < 26887613 then (q == 26857544) else (q == 26887613)) else (if q < 26903278 then (q == 26900526) else (q == 26903278))))) else (if q < 27119787 then (if q < 27068678 then (if q < 26996319 then (q == 26942516) else (if q < 27059996 then (q == 26996319) else (q == 27059996))) else (if q < 27113582 then (if q < 27073608 then (q == 27068678) else (q == 27073608)) else (if q < 27116192 then (q == 27113582) else (q == 27116192)))) else (if q < 27307682 then (if q < 27170977 then (q == 27119787) else (if q < 27218580 then (q == 27170977) else (q == 27218580))) else (if q < 27339081 then (if q < 27332655 then (q == 27307682) else (q == 27332655)) else (if q < 27369823 then (q == 27339081) else (q == 27369823)))))) else (if q < 27900001 then (if q < 27666511 then (if q < 27513467 then (if q < 27461446 then (q == 27435919) else (if q < 27470368 then (q == 27461446) else (q == 27470368))) else (if q < 27557809 then (if q < 27529667 then (q == 27513467) else (q == 27529667)) else (if q < 27579070 then (q == 27557809) else (q == 27579070)))) else (if q < 27761153 then (if q < 27690051 then (q == 27666511) else (if q < 27743211 then (q == 27690051) else (q == 27743211))) else (if q < 27867322 then (if q < 27809534 then (q == 27761153) else (q == 27809534)) else (if q < 27869932 then (q == 27867322) else (q == 27869932))))) else (if q < 28048218 then (if q < 27965339 then (if q < 27912356 then (q == 27900001) else (if q < 27965196 then (q == 27912356) else (q == 27965196))) else (if q < 28002507 then (if q < 27996364 then (q == 27965339) else (q == 27996364)) else (if q < 28023999 then (q == 28002507) else (q == 28023999)))) else (if q < 28082157 then (if q < 28057292 then (q == 28048218) else (if q < 28071811 then (q == 28057292) else (q == 28071811))) else (if q < 28119325 then (if q < 28105066 then (q == 28082157) else (q == 28105066)) else (if q < 28183454 then (q == 28119325) else (q == 28183454))))))) else (if q < 29026987 then (if q < 28755599 then (if q < 28516595 then (if q < 28261002 then (if q < 28230968 then (q == 28227439) else (if q < 28239552 then (q == 28230968) else (q == 28239552))) else (if q < 28351195 then (if q < 28305344 then (q == 28261002) else (q == 28305344)) else (if q < 28486773 then (q == 28351195) else (q == 28486773)))) else (if q < 28659891 then (if q < 28527138 then (q == 28516595) else (if q < 28561499 then (q == 28527138) else (q == 28561499))) else (if q < 28743899 then (if q < 28693184 then (q == 28659891) else (q == 28693184)) else (if q < 28750042 then (q == 28743899) else (q == 28750042))))) else (if q < 28881713 then (if q < 28804827 then (if q < 28780572 then (q == 28755599) else (if q < 28795753 then (q == 28780572) else (q == 28795753))) else (if q < 28821922 then (if q < 28817740 then (q == 28804827) else (q == 28817740)) else (if q < 28866860 then (q == 28821922) else (q == 28866860)))) else (if q < 28968472 then (if q < 28918285 then (q == 28881713) else (if q < 28924744 then (q == 28918285) else (q == 28924744))) else (if q < 28977584 then (if q < 28974974 then (q == 28968472) else (q == 28974974)) else (if q < 28987087 then (q == 28977584) else (q == 28987087)))))) else (if q < 29629248 then (if q < 29274673 then (if q < 29165971 then (if q < 29084199 then (q == 29026987) else (if q < 29137968 then (q == 29084199) else (q == 29137968))) else (if q < 29234308 then (if q < 29209070 then (q == 29165971) else (q == 29209070)) else (if q < 29251940 then (q == 29234308) else (q == 29251940)))) else (if q < 29505137 then (if q < 29408694 then (q == 29274673) else (if q < 29428437 then (q == 29408694) else (q == 29428437))) else (if q < 29545255 then (if q < 29519728 then (q == 29505137) else (q == 29519728)) else (if q < 29565275 then (q == 29545255) else (q == 29565275))))) else (if q < 29980860 then (if q < 29705572 then (if q < 29665820 then (q == 29629248) else (if q < 29672279 then (q == 29665820) else (q == 29672279))) else (if q < 29866992 then (if q < 29716007 then (q == 29705572) else (q == 29716007)) else (if q < 29956605 then (q == 29866992) else (q == 29956605)))) else (if q < 29999475 then (if q < 29983810 then (q == 29980860) else (if q < 29989365 then (q == 29983810) else (q == 29989365))) else (if q < 30086316 then (if q < 30049148 then (q == 29999475) else (q == 30049148)) else (if q < 30107808 then (q == 30086316) else (q == 30107808)))))))))) else (if q < 37865012 then (if q < 33849504 then (if q < 31966466 then (if q < 31077165 then (if q < 30722590 then (if q < 30431570 then (if q < 30243670 then (if q < 30156229 then (q == 30141101) else (if q < 30197959 then (q == 30156229) else (q == 30197959))) else (if q < 30311391 then (if q < 30267263 then (q == 30243670) else (q == 30267263)) else (if q < 30314777 then (q == 30311391) else (q == 30314777)))) else (if q < 30532116 then (if q < 30435004 then (q == 30431570) else (if q < 30517525 then (q == 30435004) else (q == 30517525))) else (if q < 30613888 then (if q < 30558594 then (q == 30532116) else (q == 30558594)) else (if q < 30682225 then (q == 30613888) else (q == 30682225))))) else (if q < 30888636 then (if q < 30788913 then (if q < 30728395 then (q == 30722590) else (if q < 30736900 then (q == 30728395) else (q == 30736900))) else (if q < 30870125 then (if q < 30833851 then (q == 30788913) else (q == 30833851)) else (if q < 30885790 then (q == 30870125) else (q == 30885790)))) else (if q < 30965522 then (if q < 30891735 then (q == 30888636) else (if q < 30905731 then (q == 30891735) else (q == 30905731))) else (if q < 31058926 then (if q < 31051190 then (q == 30965522) else (q == 31051190)) else (if q < 31061536 then (q == 31058926) else (q == 31061536)))))) else (if q < 31512246 then (if q < 31179105 then (if q < 31104297 then (if q < 31096094 then (q == 31077165) else (if q < 31098704 then (q == 31096094) else (q == 31098704))) else (if q < 31153489 then (if q < 31120196 then (q == 31104297) else (q == 31120196)) else (if q < 31163924 then (q == 31153489) else (q == 31163924)))) else (if q < 31315167 then (if q < 31218931 then (q == 31179105) else (if q < 31279651 then (q == 31218931) else (q == 31279651))) else (if q < 31443958 then (if q < 31361423 then (q == 31315167) else (q == 31361423)) else (if q < 31447392 then (q == 31443958) else (q == 31447392))))) else (if q < 31792046 then (if q < 31639270 then (if q < 31604146 then (q == 31512246) else (if q < 31617660 then (q == 31604146) else (q == 31617660))) else (if q < 31713057 then (if q < 31672563 then (q == 31639270) else (q == 31672563)) else (if q < 31774489 then (q == 31713057) else (q == 31774489)))) else (if q < 31882513 then (if q < 31846239 then (q == 31792046) else (if q < 31851832 then (q == 31846239) else (q == 31851832))) else (if q < 31947851 then (if q < 31901024 then (q == 31882513) else (q == 31901024)) else (if q < 31950801 then (q == 31947851) else (q == 31950801))))))) else (if q < 32812204 then (if q < 32522024 then (if q < 32191493 then (if q < 32064669 then (if q < 31977910 then (q == 31966466) else (if q < 32006511 then (q == 31977910) else (q == 32006511))) else (if q < 32176312 then (if q < 32073174 then (q == 32064669) else (q == 32073174)) else (if q < 32184817 then (q == 32176312) else (q == 32184817)))) else (if q < 32333707 then (if q < 32213044 then (q == 32191493) else (if q < 32281768 then (q == 32213044) else (q == 32281768))) else (if q < 32499107 then (if q < 32484516 then (q == 32333707) else (q == 32484516)) else (if q < 32506843 then (q == 32499107) else (q == 32506843))))) else (if q < 32642403 then (if q < 32544011 then (if q < 32524634 then (q == 32522024) else (if q < 32539581 then (q == 32524634) else (q == 32539581))) else (if q < 32627022 then (if q < 32601334 then (q == 32544011) else (q == 32601334)) else (if q < 32630048 then (q == 32627022) else (q == 32630048)))) else (if q < 32754046 then (if q < 32695386 then (q == 32642403) else (if q < 32725445 then (q == 32695386) else (q == 32725445))) else (if q < 32778265 then (if q < 32763084 then (q == 32754046) else (q == 32763084)) else (if q < 32804434 then (q == 32778265) else (q == 32804434)))))) else (if q < 33246642 then (if q < 33081242 then (if q < 32960579 then (if q < 32820709 then (q == 32812204) else (if q < 32872722 then (q == 32820709) else (q == 32872722))) else (if q < 32969599 then (if q < 32963189 then (q == 32960579) else (q == 32963189)) else (if q < 33065577 then (q == 32969599) else (q == 33065577)))) else (if q < 33120480 then (if q < 33085562 then (q == 33081242) else (if q < 33087187 then (q == 33085562) else (q == 33087187))) else (if q < 33160974 then (if q < 33134965 then (q == 33120480) else (q == 33134965)) else (if q < 33216820 then (q == 33160974) else (q == 33216820))))) else (if q < 33510619 then (if q < 33299749 then (if q < 33291546 then (q == 33246642) else (if q < 33294156 then (q == 33291546) else (q == 33294156))) else (if q < 33414383 then (if q < 33410949 then (q == 33299749) else (q == 33410949)) else (if q < 33487649 then (q == 33414383) else (q == 33487649)))) else (if q < 33611760 then (if q < 33527767 then (q == 33510619) else (if q < 33551969 then (q == 33527767) else (q == 33551969))) else (if q < 33654791 then (if q < 33639410 then (q == 33611760) else (q == 33639410)) else (if q < 33833097 then (q == 33654791) else (q == 33833097)))))))) else (if q < 35621782 then (if q < 34692436 then (if q < 34158484 then (if q < 33981987 then (if q < 33885110 then (if q < 33868015 then (q == 33849504) else (if q < 33882500 then (q == 33868015) else (q == 33882500))) else (if q < 33966322 then (if q < 33944901 then (q == 33885110) else (q == 33944901)) else (if q < 33969941 then (q == 33966322) else (q == 33969941)))) else (if q < 34077965 then (if q < 33987498 then (q == 33981987) else (if q < 34031660 then (q == 33987498) else (q == 34031660))) else (if q < 34138741 then (if q < 34090320 then (q == 34077965) else (q == 34090320)) else (if q < 34143303 then (q == 34138741) else (q == 34143303))))) else (if q < 34305937 then (if q < 34235184 then (if q < 34173362 then (q == 34158484) else (if q < 34226182 then (q == 34173362) else (q == 34226182))) else (if q < 34268626 then (if q < 34260121 then (q == 34235184) else (q == 34260121)) else (if q < 34275302 then (q == 34268626) else (q == 34275302)))) else (if q < 34500037 then (if q < 34408496 then (q == 34305937) else (if q < 34417516 then (q == 34408496) else (q == 34417516))) else (if q < 34597039 then (if q < 34568325 then (q == 34500037) else (q == 34568325)) else (if q < 34664737 then (q == 34597039) else (q == 34664737)))))) else (if q < 35059677 then (if q < 34888243 then (if q < 34771425 then (if q < 34713857 then (q == 34692436) else (if q < 34719412 then (q == 34713857) else (q == 34719412))) else (if q < 34830568 then (if q < 34779195 then (q == 34771425) else (q == 34779195)) else (if q < 34837855 then (q == 34830568) else (q == 34837855)))) else (if q < 35041438 then (if q < 34973717 then (q == 34888243) else (if q < 34999886 then (q == 34973717) else (q == 34999886))) else (if q < 35052553 then (if q < 35044048 then (q == 35041438) else (q == 35044048)) else (if q < 35053472 then (q == 35052553) else (q == 35053472))))) else (if q < 35429904 then (if q < 35247572 then (if q < 35102708 then (q == 35059677) else (if q < 35165051 then (q == 35102708) else (q == 35165051))) else (if q < 35330417 then (if q < 35281014 then (q == 35247572) else (q == 35281014)) else (if q < 35412272 then (q == 35330417) else (q == 35412272)))) else (if q < 35578103 then (if q < 35494758 then (q == 35429904) else (if q < 35518960 then (q == 35494758) else (q == 35518960))) else (if q < 35586658 then (if q < 35580713 then (q == 35578103) else (q == 35580713)) else (if q < 35606401 then (q == 35586658) else (q == 35606401))))))) else (if q < 36695489 then (if q < 36161774 then (if q < 35807212 then (if q < 35695569 then (if q < 35635778 then (q == 35621782) else (if q < 35683101 then (q == 35635778) else (q == 35683101))) else (if q < 35791583 then (if q < 35723219 then (q == 35695569) else (q == 35723219)) else (if q < 35800088 then (q == 35791583) else (q == 35800088)))) else (if q < 35933313 then (if q < 35834344 then (q == 35807212) else (if q < 35850243 then (q == 35834344) else (q == 35850243))) else (if q < 36044956 then (if q < 35948978 then (q == 35933313) else (q == 35948978)) else (if q < 36140353 then (q == 36044956) else (q == 36140353))))) else (if q < 36467028 then (if q < 36227112 then (if q < 36167329 then (q == 36161774) else (if q < 36177439 then (q == 36167329) else (q == 36177439))) else (if q < 36334193 then (if q < 36242293 then (q == 36227112) else (q == 36242293)) else (if q < 36389746 then (q == 36334193) else (q == 36389746)))) else (if q < 36504536 then (if q < 36489355 then (q == 36467028) else (if q < 36501389 then (q == 36489355) else (q == 36501389))) else (if q < 36583846 then (if q < 36507146 then (q == 36504536) else (q == 36507146)) else (if q < 36680848 then (q == 36583846) else (q == 36680848)))))) else (if q < 37236890 then (if q < 36966877 then (if q < 36855234 then (if q < 36707957 then (q == 36695489) else (if q < 36803221 then (q == 36707957) else (q == 36803221))) else (if q < 36943091 then (if q < 36914864 then (q == 36855234) else (q == 36914864)) else (if q < 36945701 then (q == 36943091) else (q == 36945701)))) else (if q < 37083695 then (if q < 37026020 then (q == 36966877) else (if q < 37069699 then (q == 37026020) else (q == 37069699))) else (if q < 37143486 then (if q < 37137281 then (q == 37083695) else (q == 37137281)) else (if q < 37214563 then (q == 37143486) else (q == 37214563))))) else (if q < 37396895 then (if q < 37254681 then (if q < 37239500 then (q == 37236890) else (if q < 37248005 then (q == 37239500) else (q == 37248005))) else (if q < 37331381 then (if q < 37282261 then (q == 37254681) else (q == 37282261)) else (if q < 37354620 then (q == 37331381) else (q == 37354620)))) else (if q < 37690210 then (if q < 37402134 then (q == 37396895) else (if q < 37602769 then (q == 37402134) else (q == 37602769))) else (if q < 37815609 then (if q < 37693236 then (q == 37690210) else (q == 37693236)) else (if q < 37817234 then (q == 37815609) else (q == 37817234))))))))) else (if q < 44978378 then (if q < 41074855 then (if q < 39141153 then (if q < 38585198 then (if q < 38144430 then (if q < 37952453 then (if q < 37867622 then (q == 37865012) else (if q < 37891021 then (q == 37867622) else (q == 37891021))) else (if q < 38029796 then (if q < 37975993 then (q == 37952453) else (q == 37975993)) else (if q < 38128765 then (q == 38029796) else (q == 38128765)))) else (if q < 38251138 then (if q < 38149669 then (q == 38144430) else (if q < 38155874 then (q == 38149669) else (q == 38155874))) else (if q < 38391008 then (if q < 38251281 then (q == 38251138) else (q == 38251281)) else (if q < 38550837 then (q == 38391008) else (q == 38550837))))) else (if q < 38802537 then (if q < 38674948 then (if q < 38615157 then (q == 38585198) else (if q < 38662480 then (q == 38615157) else (q == 38662480))) else (if q < 38702598 then (if q < 38699988 then (q == 38674948) else (q == 38699988)) else (if q < 38779298 then (q == 38702598) else (q == 38779298)))) else (if q < 38998816 then (if q < 38903409 then (q == 38802537) else (if q < 38998673 then (q == 38903409) else (q == 38998673))) else (if q < 39050686 then (if q < 39035984 then (q == 38998816) else (q == 39035984)) else (if q < 39138543 then (q == 39050686) else (q == 39138543)))))) else (if q < 40063074 then (if q < 39560615 then (if q < 39312929 then (if q < 39263526 then (q == 39141153) else (if q < 39298372 then (q == 39263526) else (q == 39298372))) else (if q < 39423910 then (if q < 39369125 then (q == 39312929) else (q == 39369125)) else (if q < 39550072 then (q == 39423910) else (q == 39550072)))) else (if q < 39714379 then (if q < 39563225 then (q == 39560615) else (if q < 39597586 then (q == 39563225) else (q == 39597586))) else (if q < 40011061 then (if q < 39782600 then (q == 39714379) else (q == 39782600)) else (if q < 40060464 then (q == 40011061) else (q == 40060464))))) else (if q < 40446733 then (if q < 40152934 then (if q < 40116660 then (q == 40063074) else (if q < 40122865 then (q == 40116660) else (q == 40122865))) else (if q < 40310760 then (if q < 40171445 then (q == 40152934) else (q == 40171445)) else (if q < 40335090 then (q == 40310760) else (q == 40335090)))) else (if q < 40746289 then (if q < 40461914 then (q == 40446733) else (if q < 40483901 then (q == 40461914) else (q == 40483901))) else (if q < 40900469 then (if q < 40870400 then (q == 40746289) else (q == 40870400)) else (if q < 41008532 then (q == 40900469) else (q == 41008532))))))) else (if q < 43270307 then (if q < 42095013 then (if q < 41756067 then (if q < 41230517 then (if q < 41082625 then (q == 41074855) else (if q < 41119793 then (q == 41082625) else (q == 41119793))) else (if q < 41347478 then (if q < 41231436 then (q == 41230517) else (q == 41231436)) else (if q < 41564577 then (q == 41347478) else (q == 41564577)))) else (if q < 41822390 then (if q < 41758677 then (q == 41756067) else (if q < 41798188 then (q == 41758677) else (q == 41798188))) else (if q < 41925212 then (if q < 41909831 then (q == 41822390) else (q == 41909831)) else (if q < 41978052 then (q == 41925212) else (q == 41978052))))) else (if q < 42567710 then (if q < 42252408 then (if q < 42132181 then (q == 42095013) else (if q < 42236743 then (q == 42132181) else (q == 42236743))) else (if q < 42530542 then (if q < 42348386 then (q == 42252408) else (q == 42348386)) else (if q < 42545723 then (q == 42530542) else (q == 42545723)))) else (if q < 42981328 then (if q < 42770458 then (q == 42567710) else (if q < 42810576 then (q == 42770458) else (q == 42810576))) else (if q < 43158664 then (if q < 42984278 then (q == 42981328) else (q == 42984278)) else (if q < 43249131 then (q == 43158664) else (q == 43249131)))))) else (if q < 44099172 then (if q < 43558111 then (if q < 43373129 then (if q < 43314469 then (q == 43270307) else (if q < 43315245 then (q == 43314469) else (q == 43315245))) else (if q < 43532584 then (if q < 43517993 then (q == 43373129) else (q == 43517993)) else (if q < 43542930 then (q == 43532584) else (q == 43542930)))) else (if q < 43906199 then (if q < 43580098 then (q == 43558111) else (if q < 43700325 then (q == 43580098) else (q == 43700325))) else (if q < 43996666 then (if q < 43993640 then (q == 43906199) else (q == 43993640)) else (if q < 44062004 then (q == 43996666) else (q == 44062004))))) else (if q < 44444426 then (if q < 44171052 then (if q < 44120664 then (q == 44099172) else (if q < 44153957 then (q == 44120664) else (q == 44153957))) else (if q < 44429245 then (if q < 44327633 then (q == 44171052) else (q == 44327633)) else (if q < 44432195 then (q == 44429245) else (q == 44432195)))) else (if q < 44854267 then (if q < 44447860 then (q == 44444426) else (if q < 44777567 then (q == 44447860) else (q == 44777567))) else (if q < 44918587 then (if q < 44882981 then (q == 44854267) else (q == 44882981)) else (if q < 44965910 then (q == 44918587) else (q == 44965910)))))))) else (if q < 48988540 then (if q < 46973019 then (if q < 45963657 then (if q < 45509921 then (if q < 45176780 then (if q < 45006028 then (q == 44978378) else (if q < 45065137 then (q == 45006028) else (q == 45065137))) else (if q < 45354116 then (if q < 45216122 then (q == 45176780) else (q == 45216122)) else (if q < 45444583 then (q == 45354116) else (q == 45444583)))) else (if q < 45601802 then (if q < 45525102 then (q == 45509921) else (if q < 45547089 then (q == 45525102) else (q == 45547089))) else (if q < 45866655 then (if q < 45804902 then (q == 45601802) else (q == 45804902)) else (if q < 45892343 then (q == 45866655) else (q == 45892343))))) else (if q < 46426295 then (if q < 46138043 then (if q < 46077525 then (q == 45963657) else (if q < 46086030 then (q == 46077525) else (q == 46086030))) else (if q < 46330898 then (if q < 46294624 then (q == 46138043) else (q == 46294624)) else (if q < 46366504 then (q == 46330898) else (q == 46366504)))) else (if q < 46614190 then (if q < 46513054 then (q == 46426295) else (if q < 46528235 then (q == 46513054) else (q == 46528235))) else (if q < 46885578 then (if q < 46639878 then (q == 46614190) else (q == 46639878)) else (if q < 46966790 then (q == 46885578) else (q == 46966790)))))) else (if q < 47979178 then (if q < 47500505 then (if q < 47173830 then (if q < 47049719 then (q == 46973019) else (if q < 47078433 then (q == 47049719) else (q == 47078433))) else (if q < 47260589 then (if q < 47252819 then (q == 47173830) else (q == 47252819)) else (if q < 47411574 then (q == 47260589) else (q == 47411574)))) else (if q < 47540623 then (if q < 47525442 then (q == 47500505) else (if q < 47533947 then (q == 47525442) else (q == 47533947))) else (if q < 47888711 then (if q < 47833646 then (q == 47540623) else (q == 47833646)) else (if q < 47976152 then (q == 47888711) else (q == 47976152))))) else (if q < 48333495 then (if q < 48062107 then (if q < 48000354 then (q == 47979178) else (if q < 48044516 then (q == 48000354) else (q == 48044516))) else (if q < 48272977 then (if q < 48103176 then (q == 48062107) else (q == 48103176)) else (if q < 48281482 then (q == 48272977) else (q == 48281482)))) else (if q < 48581181 then (if q < 48414707 then (q == 48333495) else (if q < 48430372 then (q == 48414707) else (q == 48430372))) else (if q < 48901099 then (if q < 48723687 then (q == 48581181) else (q == 48723687)) else (if q < 48948422 then (q == 48901099) else (q == 48948422))))))) else (if q < 52263994 then (if q < 50349016 then (if q < 49695957 then (if q < 49427095 then (if q < 49162242 then (q == 48988540) else (if q < 49336628 then (q == 49162242) else (q == 49336628))) else (if q < 49507614 then (if q < 49492433 then (q == 49427095) else (q == 49492433)) else (if q < 49584314 then (q == 49507614) else (q == 49584314)))) else (if q < 50029098 then (if q < 49736075 then (q == 49695957) else (if q < 49946169 then (q == 49736075) else (q == 49946169))) else (if q < 50174630 then (if q < 50084163 then (q == 50029098) else (q == 50084163)) else (if q < 50239968 then (q == 50174630) else (q == 50239968))))) else (if q < 51156342 then (if q < 50868090 then (if q < 50402602 then (q == 50349016) else (if q < 50596702 then (q == 50402602) else (q == 50596702))) else (if q < 51032231 then (if q < 50955531 then (q == 50868090) else (q == 50955531)) else (if q < 51096551 then (q == 51032231) else (q == 51096551)))) else (if q < 51779766 then (if q < 51394086 then (q == 51156342) else (if q < 51703066 then (q == 51394086) else (q == 51703066))) else (if q < 52044619 then (if q < 51850519 then (q == 51779766) else (q == 51850519)) else (if q < 52141621 then (q == 52044619) else (q == 52141621)))))) else (if q < 57171520 then (if q < 54347946 then (if q < 52598054 then (if q < 52316007 then (q == 52263994) else (if q < 52563693 then (q == 52316007) else (q == 52563693))) else (if q < 53063542 then (if q < 52792154 then (q == 52598054) else (q == 52792154)) else (if q < 54011610 then (q == 53063542) else (q == 54011610)))) else (if q < 55811044 then (if q < 54759145 then (q == 54347946) else (if q < 55795863 then (q == 54759145) else (q == 55795863))) else (if q < 56543398 then (if q < 56249599 then (q == 55811044) else (q == 56249599)) else (if q < 56580566 then (q == 56543398) else (q == 56580566))))) else (if q < 59366972 then (if q < 58006496 then (if q < 57258961 then (q == 57171520) else (if q < 57697516 then (q == 57258961) else (q == 57697516))) else (if q < 58619437 then (if q < 58445051 then (q == 58006496) else (q == 58445051)) else (if q < 58867123 then (q == 58619437) else (q == 58867123)))) else (if q < 61989008 then (if q < 60525910 then (if q < 60315040 then (q == 59366972) else (q == 60315040)) else (if q < 61062575 then (q == 60525910) else (q == 61062575))) else (if q < 63349484 then (if q < 62427563 then (q == 61989008) else (q == 62427563)) else (if q < 65045087 then (q == 63349484) else (q == 65045087)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 247478876 19071070 hit3) (upCost.drop 0) 3 55789373 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 15) 2 65045087 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 15) 1 45513134 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 14) 2 65045087 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 15) 2 65045087 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 15) 2 65045087 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 14) 1 45812653 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 13) 2 65045087 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 14) 2 65045087 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 14) 2 65045087 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 13) 1 46304106 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 12) 2 65045087 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 13) 2 65045087 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 13) 2 65045087 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 12) 1 46849442 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 11) 2 65045087 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 12) 2 65045087 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 12) 2 65045087 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 11) 1 47043848 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 10) 2 65045087 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 11) 2 65045087 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 11) 2 65045087 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 10) 1 48117099 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 9) 2 65045087 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 10) 2 65045087 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 10) 2 65045087 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 9) 1 48353035 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 8) 2 65045087 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 9) 2 65045087 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 9) 2 65045087 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 8) 1 48847412 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 7) 2 65045087 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 8) 2 65045087 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 8) 2 65045087 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 7) 1 49106165 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 6) 2 65045087 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 7) 2 65045087 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 7) 2 65045087 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 6) 1 50830666 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 5) 2 65045087 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 6) 2 65045087 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 6) 2 65045087 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 5) 1 52875891 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 4) 2 65045087 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 5) 2 65045087 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 5) 2 65045087 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 4) 1 53635326 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 3) 2 65045087 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 4) 2 65045087 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 4) 2 65045087 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 3) 1 54030412 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 2) 2 65045087 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 3) 2 65045087 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 3) 2 65045087 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 2) 1 54852233 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 1) 2 65045087 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 2) 2 65045087 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 2) 2 65045087 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 1) 1 56166871 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 2 65045087 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 1) 2 65045087 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 1) 2 65045087 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247478876 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247478876 74860443 2 3 19071070 9815356 downCost upCost queries hit3 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := SparseExchangePoints.answer
