import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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



private def downCost : List ℕ := [5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private def hit4 (q : ℕ) : Bool := (if q < 31694294 then (if q < 26791490 then (if q < 24998881 then (if q < 24190852 then (if q < 23677571 then (if q < 23480234 then (if q < 23406149 then (if q < 23287379 then (if q < 23235366 then (q == 23233013) else (if q < 23273117 then (q == 23235366) else (q == 23273117))) else (if q < 23383822 then (if q < 23364668 then (q == 23287379) else (q == 23364668)) else (if q < 23398413 then (q == 23383822) else (q == 23398413)))) else (if q < 23424091 then (if q < 23421330 then (q == 23406149) else (if q < 23423940 then (q == 23421330) else (q == 23423940))) else (if q < 23443960 then (if q < 23443317 then (q == 23424091) else (q == 23443317)) else (if q < 23452109 then (q == 23443960) else (q == 23452109))))) else (if q < 23584257 then (if q < 23529354 then (if q < 23507933 then (q == 23480234) else (if q < 23515840 then (q == 23507933) else (q == 23515840))) else (if q < 23550964 then (if q < 23544505 then (q == 23529354) else (q == 23544505)) else (if q < 23575631 then (q == 23550964) else (q == 23575631)))) else (if q < 23646065 then (if q < 23594692 then (q == 23584257) else (if q < 23624751 then (q == 23594692) else (q == 23624751))) else (if q < 23662390 then (if q < 23653352 then (q == 23646065) else (q == 23653352)) else (if q < 23670034 then (q == 23662390) else (q == 23670034)))))) else (if q < 23980548 then (if q < 23859545 then (if q < 23763526 then (if q < 23686183 then (q == 23677571) else (if q < 23703740 then (q == 23686183) else (q == 23703740))) else (if q < 23835290 then (if q < 23789214 then (q == 23763526) else (q == 23789214)) else (if q < 23856935 then (q == 23835290) else (q == 23856935)))) else (if q < 23868050 then (if q < 23859885 then (q == 23859545) else (if q < 23862495 then (q == 23859885) else (q == 23862495))) else (if q < 23890664 then (if q < 23878160 then (q == 23868050) else (q == 23878160)) else (if q < 23918205 then (q == 23890664) else (q == 23918205))))) else (if q < 24108589 then (if q < 24019786 then (if q < 23984868 then (q == 23980548) else (if q < 23986493 then (q == 23984868) else (q == 23986493))) else (if q < 24034914 then (if q < 24034271 then (q == 24019786) else (q == 24034271)) else (if q < 24096511 then (q == 24034914) else (q == 24096511)))) else (if q < 24124738 then (if q < 24116126 then (q == 24108589) else (if q < 24122355 then (q == 24116126) else (q == 24122355))) else (if q < 24145948 then (if q < 24145914 then (q == 24124738) else (q == 24145914)) else (if q < 24190076 then (q == 24145948) else (q == 24190076))))))) else (if q < 24615585 then (if q < 24409925 then (if q < 24310255 then (if q < 24199644 then (if q < 24193462 then (q == 24190852) else (if q < 24199055 then (q == 24193462) else (q == 24199055))) else (if q < 24245401 then (if q < 24227769 then (q == 24199644) else (q == 24227769)) else (if q < 24248736 then (q == 24245401) else (q == 24248736)))) else (if q < 24393600 then (if q < 24313689 then (q == 24310255) else (if q < 24323166 then (q == 24313689) else (q == 24323166))) else (if q < 24402155 then (if q < 24396210 then (q == 24393600) else (q == 24396210)) else (if q < 24408191 then (q == 24402155) else (q == 24408191))))) else (if q < 24492573 then (if q < 24433718 then (if q < 24410801 then (q == 24409925) else (if q < 24418537 then (q == 24410801) else (q == 24418537))) else (if q < 24451275 then (if q < 24437279 then (q == 24433718) else (q == 24437279)) else (if q < 24455705 then (q == 24451275) else (q == 24455705)))) else (if q < 24554097 then (if q < 24511066 then (q == 24492573) else (if q < 24538716 then (q == 24511066) else (q == 24538716))) else (if q < 24575932 then (if q < 24560910 then (q == 24554097) else (q == 24560910)) else (if q < 24607080 then (q == 24575932) else (q == 24607080)))))) else (if q < 24828909 then (if q < 24732403 then (if q < 24665740 then (if q < 24638199 then (q == 24615585) else (if q < 24649841 then (q == 24638199) else (q == 24649841))) else (if q < 24683283 then (if q < 24674778 then (q == 24665740) else (q == 24674778)) else (if q < 24689959 then (q == 24683283) else (q == 24689959)))) else (if q < 24767321 then (if q < 24748810 then (q == 24732403) else (if q < 24764475 then (q == 24748810) else (q == 24764475))) else (if q < 24784416 then (if q < 24781806 then (q == 24767321) else (q == 24781806)) else (if q < 24812585 then (q == 24784416) else (q == 24812585))))) else (if q < 24937611 then (if q < 24872008 then (if q < 24844207 then (q == 24828909) else (if q < 24869247 then (q == 24844207) else (q == 24869247))) else (if q < 24881293 then (if q < 24872273 then (q == 24872008) else (q == 24872273)) else (if q < 24887189 then (q == 24881293) else (q == 24887189)))) else (if q < 24977271 then (if q < 24955850 then (q == 24937611) else (if q < 24974779 then (q == 24955850) else (q == 24974779))) else (if q < 24992936 then (if q < 24982982 then (q == 24977271) else (q == 24982982)) else (if q < 24996271 then (q == 24992936) else (q == 24996271)))))))) else (if q < 25943354 then (if q < 25422313 then (if q < 25193852 then (if q < 25057790 then (if q < 25032174 then (if q < 25029564 then (q == 24998881) else (if q < 25030510 then (q == 25029564) else (q == 25030510))) else (if q < 25042609 then (if q < 25038047 then (q == 25032174) else (q == 25038047)) else (if q < 25046659 then (q == 25042609) else (q == 25046659)))) else (if q < 25125488 then (if q < 25060271 then (q == 25057790) else (if q < 25072668 then (q == 25060271) else (q == 25072668))) else (if q < 25149690 then (if q < 25128514 then (q == 25125488) else (q == 25128514)) else (if q < 25158336 then (q == 25149690) else (q == 25158336))))) else (if q < 25307802 then (if q < 25211443 then (if q < 25203240 then (q == 25193852) else (if q < 25205243 then (q == 25203240) else (q == 25205243))) else (if q < 25252512 then (if q < 25240108 then (q == 25211443) else (q == 25240108)) else (if q < 25304852 then (q == 25252512) else (q == 25304852)))) else (if q < 25323467 then (if q < 25320033 then (q == 25307802) else (if q < 25322643 then (q == 25320033) else (q == 25322643))) else (if q < 25326077 then (if q < 25325744 then (q == 25323467) else (q == 25325744)) else (if q < 25399343 then (q == 25326077) else (q == 25399343)))))) else (if q < 25729874 then (if q < 25579708 then (if q < 25496345 then (if q < 25430818 then (q == 25422313) else (if q < 25482831 then (q == 25430818) else (q == 25482831))) else (if q < 25560120 then (if q < 25523454 then (q == 25496345) else (q == 25523454)) else (if q < 25564043 then (q == 25560120) else (q == 25564043)))) else (if q < 25619543 then (if q < 25591742 then (q == 25579708) else (if q < 25618718 then (q == 25591742) else (q == 25618718))) else (if q < 25656711 then (if q < 25653174 then (q == 25619543) else (q == 25653174)) else (if q < 25670731 then (q == 25656711) else (q == 25670731))))) else (if q < 25853985 then (if q < 25761198 then (if q < 25730517 then (q == 25729874) else (if q < 25758588 then (q == 25730517) else (q == 25758588))) else (if q < 25794194 then (if q < 25779709 then (q == 25761198) else (q == 25779709)) else (if q < 25841517 then (q == 25794194) else (q == 25841517)))) else (if q < 25881635 then (if q < 25856595 then (q == 25853985) else (if q < 25873023 then (q == 25856595) else (q == 25873023))) else (if q < 25899192 then (if q < 25885196 then (q == 25881635) else (q == 25885196)) else (if q < 25940744 then (q == 25899192) else (q == 25940744))))))) else (if q < 26418266 then (if q < 26170117 then (if q < 26054997 then (if q < 25958983 then (if q < 25951859 then (q == 25943354) else (if q < 25952778 then (q == 25951859) else (q == 25952778))) else (if q < 26050435 then (if q < 26002014 then (q == 25958983) else (q == 26002014)) else (if q < 26052387 then (q == 26050435) else (q == 26052387)))) else (if q < 26091729 then (if q < 26063502 then (q == 26054997) else (if q < 26070178 then (q == 26063502) else (q == 26070178))) else (if q < 26137876 then (if q < 26097758 then (q == 26091729) else (q == 26097758)) else (if q < 26146878 then (q == 26137876) else (q == 26146878))))) else (if q < 26292007 then (if q < 26217631 then (if q < 26180320 then (q == 26170117) else (if q < 26212392 then (q == 26180320) else (q == 26212392))) else (if q < 26247665 then (if q < 26229723 then (q == 26217631) else (q == 26229723)) else (if q < 26276826 then (q == 26247665) else (q == 26276826)))) else (if q < 26329210 then (if q < 26311578 then (q == 26292007) else (if q < 26320190 then (q == 26311578) else (q == 26320190))) else (if q < 26385528 then (if q < 26335106 then (q == 26329210) else (q == 26335106)) else (if q < 26400709 then (q == 26385528) else (q == 26400709)))))) else (if q < 26656950 then (if q < 26508733 then (if q < 26480019 then (if q < 26422696 then (q == 26418266) else (if q < 26477409 then (q == 26422696) else (q == 26477409))) else (if q < 26505707 then (if q < 26485964 then (q == 26480019) else (q == 26485964)) else (if q < 26508188 then (q == 26505707) else (q == 26508188)))) else (if q < 26604130 then (if q < 26521088 then (q == 26508733) else (if q < 26576431 then (q == 26521088) else (q == 26576431))) else (if q < 26632731 then (if q < 26631106 then (q == 26604130) else (q == 26631106)) else (if q < 26641769 then (q == 26632731) else (q == 26641769))))) else (if q < 26726113 then (if q < 26690889 then (if q < 26680509 then (q == 26656950) else (if q < 26683119 then (q == 26680509) else (q == 26683119))) else (if q < 26706518 then (if q < 26699394 then (q == 26690889) else (q == 26699394)) else (if q < 26719058 then (q == 26706518) else (q == 26719058)))) else (if q < 26742262 then (if q < 26730562 then (q == 26726113) else (if q < 26733650 then (q == 26730562) else (q == 26733650))) else (if q < 26767950 then (if q < 26749549 then (q == 26742262) else (q == 26749549)) else (if q < 26773661 then (q == 26767950) else (q == 26773661))))))))) else (if q < 28926014 then (if q < 27848626 then (if q < 27366334 then (if q < 27039659 then (if q < 26959927 then (if q < 26848284 then (if q < 26839264 then (q == 26791490) else (if q < 26845293 then (q == 26839264) else (q == 26845293))) else (if q < 26944262 then (if q < 26885411 then (q == 26848284) else (q == 26885411)) else (if q < 26953132 then (q == 26944262) else (q == 26953132)))) else (if q < 26965166 then (if q < 26961637 then (q == 26959927) else (if q < 26964247 then (q == 26961637) else (q == 26964247))) else (if q < 27013650 then (if q < 26971371 then (q == 26965166) else (q == 26971371)) else (if q < 27024361 then (q == 27013650) else (q == 27024361))))) else (if q < 27178434 then (if q < 27076745 then (if q < 27061529 then (q == 27039659) else (if q < 27066635 then (q == 27061529) else (q == 27066635))) else (if q < 27095505 then (if q < 27082641 then (q == 27076745) else (q == 27082641)) else (if q < 27170231 then (q == 27095505) else (q == 27170231)))) else (if q < 27242111 then (if q < 27206505 then (q == 27178434) else (if q < 27233499 then (q == 27206505) else (q == 27233499))) else (if q < 27301902 then (if q < 27255723 then (q == 27242111) else (q == 27255723)) else (if q < 27323966 then (q == 27301902) else (q == 27323966)))))) else (if q < 27551938 then (if q < 27489797 then (if q < 27400695 then (if q < 27388661 then (q == 27366334) else (if q < 27389304 then (q == 27388661) else (q == 27389304))) else (if q < 27406452 then (if q < 27403842 then (q == 27400695) else (q == 27403842)) else (if q < 27430654 then (q == 27406452) else (q == 27430654)))) else (if q < 27515485 then (if q < 27490445 then (q == 27489797) else (if q < 27498352 then (q == 27490445) else (q == 27498352))) else (if q < 27521196 then (if q < 27518095 then (q == 27515485) else (q == 27518095)) else (if q < 27533476 then (q == 27521196) else (q == 27533476))))) else (if q < 27718906 then (if q < 27618034 then (if q < 27594795 then (q == 27551938) else (if q < 27607263 then (q == 27594795) else (q == 27607263))) else (if q < 27695582 then (if q < 27652483 then (q == 27618034) else (q == 27652483)) else (if q < 27711782 then (q == 27695582) else (q == 27711782)))) else (if q < 27761185 then (if q < 27739924 then (q == 27718906) else (if q < 27746038 then (q == 27739924) else (q == 27746038))) else (if q < 27842397 then (if q < 27814170 then (q == 27761185) else (q == 27814170)) else (if q < 27845007 then (q == 27842397) else (q == 27845007))))))) else (if q < 28301440 then (if q < 28128426 then (if q < 27969005 then (if q < 27925326 then (if q < 27860672 then (q == 27848626) else (if q < 27866183 then (q == 27860672) else (q == 27866183))) else (if q < 27954040 then (if q < 27943268 then (q == 27925326) else (q == 27943268)) else (if q < 27956650 then (q == 27954040) else (q == 27956650)))) else (if q < 28052047 then (if q < 28017426 then (q == 27969005) else (if q < 28049437 then (q == 28017426) else (q == 28049437))) else (if q < 28104867 then (if q < 28079023 then (q == 28052047) else (q == 28079023)) else (if q < 28113869 then (q == 28104867) else (q == 28113869))))) else (if q < 28182156 then (if q < 28147311 then (if q < 28136196 then (q == 28128426) else (if q < 28138806 then (q == 28136196) else (q == 28138806))) else (if q < 28178479 then (if q < 28153987 then (q == 28147311) else (q == 28153987)) else (if q < 28181567 then (q == 28178479) else (q == 28181567)))) else (if q < 28245887 then (if q < 28184622 then (q == 28182156) else (if q < 28239407 then (q == 28184622) else (q == 28239407))) else (if q < 28287181 then (if q < 28253926 then (q == 28245887) else (q == 28253926)) else (if q < 28296201 then (q == 28287181) else (q == 28296201)))))) else (if q < 28620711 then (if q < 28413083 then (if q < 28376112 then (if q < 28305678 then (q == 28301440) else (if q < 28365569 then (q == 28305678) else (q == 28365569))) else (if q < 28401049 then (if q < 28378722 then (q == 28376112) else (q == 28378722)) else (if q < 28409554 then (q == 28401049) else (q == 28409554)))) else (if q < 28487459 then (if q < 28416230 then (q == 28413083) else (if q < 28443117 then (q == 28416230) else (q == 28443117))) else (if q < 28592542 then (if q < 28543422 then (q == 28487459) else (q == 28543422)) else (if q < 28598097 then (q == 28592542) else (q == 28598097))))) else (if q < 28851759 then (if q < 28716540 then (if q < 28709253 then (q == 28620711) else (if q < 28714915 then (q == 28709253) else (q == 28714915))) else (if q < 28766928 then (if q < 28764318 then (q == 28716540) else (q == 28764318)) else (if q < 28826558 then (q == 28766928) else (q == 28826558)))) else (if q < 28875299 then (if q < 28852402 then (q == 28851759) else (if q < 28854785 then (q == 28852402) else (q == 28854785))) else (if q < 28878571 then (if q < 28875961 then (q == 28875299) else (q == 28875961)) else (if q < 28920123 then (q == 28878571) else (q == 28920123)))))))) else (if q < 30162832 then (if q < 29456788 then (if q < 29148584 then (if q < 28986942 then (if q < 28937714 then (if q < 28929102 then (q == 28926014) else (if q < 28932157 then (q == 28929102) else (q == 28932157))) else (if q < 28978783 then (if q < 28938362 then (q == 28937714) else (q == 28938362)) else (if q < 28981393 then (q == 28978783) else (q == 28981393)))) else (if q < 29048975 then (if q < 28999855 then (q == 28986942) else (if q < 29043736 then (q == 28999855) else (q == 29043736))) else (if q < 29100400 then (if q < 29055180 then (q == 29048975) else (q == 29055180)) else (if q < 29126257 then (q == 29100400) else (q == 29126257))))) else (if q < 29290314 then (if q < 29159699 then (if q < 29150587 then (q == 29148584) else (if q < 29157089 then (q == 29150587) else (q == 29157089))) else (if q < 29209102 then (if q < 29193955 then (q == 29159699) else (q == 29193955)) else (if q < 29266314 then (q == 29209102) else (q == 29266314)))) else (if q < 29308589 then (if q < 29290957 then (q == 29290314) else (if q < 29305979 then (q == 29290957) else (q == 29305979))) else (if q < 29391185 then (if q < 29348086 then (q == 29308589) else (q == 29348086)) else (if q < 29413330 then (q == 29391185) else (q == 29413330)))))) else (if q < 29776706 then (if q < 29601904 then (if q < 29542632 then (if q < 29465343 then (q == 29456788) else (if q < 29514463 then (q == 29465343) else (q == 29514463))) else (if q < 29574254 then (if q < 29561786 then (q == 29542632) else (q == 29561786)) else (if q < 29599294 then (q == 29574254) else (q == 29599294)))) else (if q < 29701843 then (if q < 29602055 then (q == 29601904) else (if q < 29685897 then (q == 29602055) else (q == 29685897))) else (if q < 29728928 then (if q < 29713029 then (q == 29701843) else (q == 29713029)) else (if q < 29747390 then (q == 29728928) else (q == 29747390))))) else (if q < 29935290 then (if q < 29847935 then (if q < 29802715 then (q == 29776706) else (if q < 29824029 then (q == 29802715) else (q == 29824029))) else (if q < 29887687 then (if q < 29864147 then (q == 29847935) else (q == 29864147)) else (if q < 29898122 then (q == 29887687) else (q == 29898122)))) else (if q < 30040459 then (if q < 29941490 then (q == 29935290) else (if q < 30037849 then (q == 29941490) else (q == 30037849))) else (if q < 30056124 then (if q < 30046014 then (q == 30040459) else (q == 30046014)) else (if q < 30138720 then (q == 30056124) else (q == 30138720))))))) else (if q < 30947678 then (if q < 30571564 then (if q < 30368040 then (if q < 30212878 then (if q < 30162975 then (q == 30162832) else (if q < 30212235 then (q == 30162975) else (q == 30212235))) else (if q < 30302702 then (if q < 30268431 then (q == 30212878) else (q == 30268431)) else (if q < 30323216 then (q == 30302702) else (q == 30323216)))) else (if q < 30449378 then (if q < 30380074 then (q == 30368040) else (if q < 30383221 then (q == 30380074) else (q == 30383221))) else (if q < 30462531 then (if q < 30459921 then (q == 30449378) else (q == 30459921)) else (if q < 30496892 then (q == 30462531) else (q == 30496892))))) else (if q < 30740709 then (if q < 30611682 then (if q < 30574174 then (q == 30571564) else (if q < 30586642 then (q == 30574174) else (q == 30586642))) else (if q < 30681906 then (if q < 30613685 then (q == 30611682) else (q == 30613685)) else (if q < 30714231 then (q == 30681906) else (q == 30714231)))) else (if q < 30821776 then (if q < 30793549 then (q == 30740709) else (if q < 30796003 then (q == 30793549) else (q == 30796003))) else (if q < 30910367 then (if q < 30904705 then (q == 30821776) else (q == 30904705)) else (if q < 30910510 then (q == 30910367) else (q == 30910510)))))) else (if q < 31224623 then (if q < 31052240 then (if q < 31006873 then (if q < 30959770 then (q == 30947678) else (if q < 30962380 then (q == 30959770) else (q == 30962380))) else (if q < 31022171 then (if q < 31015966 then (q == 31006873) else (q == 31015966)) else (if q < 31050237 then (q == 31022171) else (q == 31050237)))) else (if q < 31070751 then (if q < 31065153 then (q == 31052240) else (if q < 31067905 then (q == 31065153) else (q == 31067905))) else (if q < 31160946 then (if q < 31115575 then (q == 31070751) else (q == 31115575)) else (if q < 31210066 then (q == 31160946) else (q == 31210066))))) else (if q < 31361220 then (if q < 31278209 then (if q < 31233305 then (q == 31224623) else (if q < 31238235 then (q == 31233305) else (q == 31238235))) else (if q < 31335604 then (if q < 31280819 then (q == 31278209) else (q == 31280819)) else (if q < 31346039 then (q == 31335604) else (q == 31346039)))) else (if q < 31497282 then (if q < 31461766 then (if q < 31383207 then (q == 31361220) else (q == 31383207)) else (if q < 31472309 then (q == 31461766) else (q == 31472309))) else (if q < 31543538 then (if q < 31503708 then (q == 31497282) else (q == 31503708)) else (if q < 31626073 then (q == 31543538) else (q == 31626073)))))))))) else (if q < 38573123 then (if q < 35110121 then (if q < 33191614 then (if q < 32515822 then (if q < 32083139 then (if q < 31908481 then (if q < 31799775 then (if q < 31743697 then (q == 31694294) else (if q < 31769706 then (q == 31743697) else (q == 31769706))) else (if q < 31854678 then (if q < 31831138 then (q == 31799775) else (q == 31831138)) else (if q < 31907838 then (q == 31854678) else (q == 31907838)))) else (if q < 32028354 then (if q < 31972158 then (q == 31908481) else (if q < 31974161 then (q == 31972158) else (q == 31974161))) else (if q < 32034559 then (if q < 32031949 then (q == 32028354) else (q == 32031949)) else (if q < 32064628 then (q == 32034559) else (q == 32064628))))) else (if q < 32348081 then (if q < 32130742 then (if q < 32129823 then (q == 32083139) else (if q < 32129966 then (q == 32129823) else (q == 32129966))) else (if q < 32246784 then (if q < 32188626 then (q == 32130742) else (q == 32188626)) else (if q < 32269693 then (q == 32246784) else (q == 32269693)))) else (if q < 32395595 then (if q < 32358427 then (q == 32348081) else (if q < 32373608 then (q == 32358427) else (q == 32373608))) else (if q < 32463883 then (if q < 32425629 then (q == 32395595) else (q == 32425629)) else (if q < 32469971 then (q == 32463883) else (q == 32469971)))))) else (if q < 32914669 then (if q < 32782094 then (if q < 32657983 then (if q < 32578673 then (q == 32515822) else (if q < 32655373 then (q == 32578673) else (q == 32655373))) else (if q < 32721696 then (if q < 32681222 then (q == 32657983) else (q == 32681222)) else (if q < 32726126 then (q == 32721696) else (q == 32726126)))) else (if q < 32824518 then (if q < 32809137 then (q == 32782094) else (if q < 32812163 then (q == 32809137) else (q == 32812163))) else (if q < 32877501 then (if q < 32877358 then (q == 32824518) else (q == 32877358)) else (if q < 32908526 then (q == 32877501) else (q == 32908526))))) else (if q < 32994319 then (if q < 32945199 then (if q < 32920226 then (q == 32914669) else (if q < 32936161 then (q == 32920226) else (q == 32936161))) else (if q < 32969454 then (if q < 32960380 then (q == 32945199) else (q == 32960380)) else (if q < 32986549 then (q == 32969454) else (q == 32986549)))) else (if q < 33139601 then (if q < 33017228 then (q == 32994319) else (if q < 33031487 then (q == 33017228) else (q == 33031487))) else (if q < 33143130 then (if q < 33142211 then (q == 33139601) else (q == 33142211)) else (if q < 33151714 then (q == 33143130) else (q == 33151714))))))) else (if q < 34169613 then (if q < 33729902 then (if q < 33473661 then (if q < 33302595 then (if q < 33247692 then (q == 33191614) else (if q < 33263357 then (q == 33247692) else (q == 33263357))) else (if q < 33428757 then (if q < 33398935 then (q == 33302595) else (q == 33398935)) else (if q < 33439300 then (q == 33428757) else (q == 33439300)))) else (if q < 33667761 then (if q < 33476271 then (q == 33473661) else (if q < 33593064 then (q == 33476271) else (q == 33593064))) else (if q < 33692734 then (if q < 33669764 then (q == 33667761) else (q == 33669764)) else (if q < 33709882 then (q == 33692734) else (q == 33709882))))) else (if q < 33889746 then (if q < 33821525 then (if q < 33734084 then (q == 33729902) else (if q < 33793875 then (q == 33734084) else (q == 33793875))) else (if q < 33836906 then (if q < 33830447 then (q == 33821525) else (q == 33830447)) else (if q < 33880634 then (q == 33836906) else (q == 33880634)))) else (if q < 34050130 then (if q < 33939149 then (q == 33889746) else (if q < 34031619 then (q == 33939149) else (q == 34031619))) else (if q < 34148437 then (if q < 34121232 then (q == 34050130) else (q == 34121232)) else (if q < 34164102 then (q == 34148437) else (q == 34164102)))))) else (if q < 34599631 then (if q < 34362586 then (if q < 34272435 then (if q < 34213775 then (q == 34169613) else (if q < 34260080 then (q == 34213775) else (q == 34260080))) else (if q < 34325418 then (if q < 34320856 then (q == 34272435) else (q == 34320856)) else (if q < 34340599 then (q == 34325418) else (q == 34340599)))) else (if q < 34431890 then (if q < 34408297 then (q == 34362586) else (if q < 34417299 then (q == 34408297) else (q == 34417299))) else (if q < 34457417 then (if q < 34442236 then (q == 34431890) else (q == 34442236)) else (if q < 34479404 then (q == 34457417) else (q == 34479404))))) else (if q < 34901527 then (if q < 34846852 then (if q < 34682152 then (q == 34599631) else (if q < 34779154 then (q == 34682152) else (q == 34779154))) else (if q < 34893022 then (if q < 34887217 then (q == 34846852) else (q == 34887217)) else (if q < 34895972 then (q == 34893022) else (q == 34895972)))) else (if q < 34998478 then (if q < 34953540 then (q == 34901527) else (if q < 34961310 then (q == 34953540) else (q == 34961310))) else (if q < 35053263 then (if q < 35019970 then (q == 34998478) else (q == 35019970)) else (if q < 35070358 then (q == 35053263) else (q == 35070358)))))))) else (if q < 36877604 then (if q < 35989327 then (if q < 35594387 then (if q < 35284823 then (if q < 35223553 then (if q < 35155832 then (q == 35110121) else (if q < 35182001 then (q == 35155832) else (q == 35182001))) else (if q < 35226939 then (if q < 35226163 then (q == 35223553) else (q == 35226163)) else (if q < 35241792 then (q == 35226939) else (q == 35241792)))) else (if q < 35347166 then (if q < 35328551 then (q == 35284823) else (if q < 35343732 then (q == 35328551) else (q == 35343732))) else (if q < 35444278 then (if q < 35429687 then (q == 35347166) else (q == 35429687)) else (if q < 35526050 then (q == 35444278) else (q == 35526050))))) else (if q < 35788516 then (if q < 35676873 then (if q < 35612019 then (q == 35594387) else (if q < 35634752 then (q == 35612019) else (q == 35634752))) else (if q < 35768773 then (if q < 35701075 then (q == 35676873) else (q == 35701075)) else (if q < 35782287 then (q == 35768773) else (q == 35782287)))) else (if q < 35865216 then (if q < 35803897 then (q == 35788516) else (if q < 35817893 then (q == 35803897) else (q == 35817893))) else (if q < 35905334 then (if q < 35877684 then (q == 35865216) else (q == 35877684)) else (if q < 35973698 then (q == 35905334) else (q == 35973698)))))) else (if q < 36409227 then (if q < 36131093 then (if q < 36032358 then (if q < 36010866 then (q == 35989327) else (if q < 36016459 then (q == 36010866) else (q == 36016459))) else (if q < 36076086 then (if q < 36065651 then (q == 36032358) else (q == 36065651)) else (if q < 36115428 then (q == 36076086) else (q == 36115428)))) else (if q < 36343889 then (if q < 36227071 then (q == 36131093) else (if q < 36340939 then (q == 36227071) else (q == 36340939))) else (if q < 36356120 then (if q < 36349444 then (q == 36343889) else (q == 36349444)) else (if q < 36359554 then (q == 36356120) else (q == 36359554))))) else (if q < 36689261 then (if q < 36516308 then (if q < 36424408 then (q == 36409227) else (if q < 36446395 then (q == 36424408) else (q == 36446395))) else (if q < 36671470 then (if q < 36649143 then (q == 36516308) else (q == 36649143)) else (if q < 36686651 then (q == 36671470) else (q == 36686651)))) else (if q < 36791649 then (if q < 36704208 then (q == 36689261) else (if q < 36765961 then (q == 36704208) else (q == 36765961))) else (if q < 36860013 then (if q < 36794675 then (q == 36791649) else (q == 36794675)) else (if q < 36862963 then (q == 36860013) else (q == 36862963))))))) else (if q < 37675246 then (if q < 37251814 then (if q < 37096979 then (if q < 36976831 then (if q < 36890072 then (q == 36877604) else (if q < 36918673 then (q == 36890072) else (q == 36918673))) else (if q < 37037349 then (if q < 36985336 then (q == 36976831) else (q == 36985336)) else (if q < 37088474 then (q == 37037349) else (q == 37088474)))) else (if q < 37148992 then (if q < 37125206 then (q == 37096979) else (if q < 37127816 then (q == 37125206) else (q == 37127816))) else (if q < 37230204 then (if q < 37193930 then (q == 37148992) else (q == 37193930)) else (if q < 37245869 then (q == 37230204) else (q == 37245869))))) else (if q < 37436796 then (if q < 37396678 then (if q < 37265810 then (q == 37251814) else (if q < 37325601 then (q == 37265810) else (q == 37325601))) else (if q < 37419005 then (if q < 37411269 then (q == 37396678) else (q == 37411269)) else (if q < 37421615 then (q == 37419005) else (q == 37421615)))) else (if q < 37464376 then (if q < 37456173 then (q == 37436796) else (if q < 37458783 then (q == 37456173) else (q == 37458783))) else (if q < 37539184 then (if q < 37513496 then (q == 37464376) else (q == 37513496)) else (if q < 37579010 then (q == 37539184) else (q == 37579010)))))) else (if q < 38152125 then (if q < 37997724 then (if q < 37804037 then (if q < 37716596 then (q == 37675246) else (if q < 37784884 then (q == 37716596) else (q == 37784884))) else (if q < 37875351 then (if q < 37872325 then (q == 37804037) else (q == 37872325)) else (if q < 37977739 then (q == 37875351) else (q == 37977739)))) else (if q < 38047127 then (if q < 37999349 then (q == 37997724) else (if q < 38032642 then (q == 37999349) else (q == 38032642))) else (if q < 38073136 then (if q < 38049737 then (q == 38047127) else (q == 38049737)) else (if q < 38134568 then (q == 38073136) else (q == 38134568))))) else (if q < 38326545 then (if q < 38242592 then (if q < 38206318 then (q == 38152125) else (if q < 38211911 then (q == 38206318) else (q == 38211911))) else (if q < 38310880 then (if q < 38307930 then (q == 38242592) else (q == 38307930)) else (if q < 38323111 then (q == 38310880) else (q == 38323111)))) else (if q < 38424748 then (if q < 38337989 then (q == 38326545) else (if q < 38399811 then (q == 38337989) else (q == 38399811))) else (if q < 38439929 then (if q < 38433253 then (q == 38424748) else (q == 38433253)) else (if q < 38551572 then (q == 38439929) else (q == 38551572))))))))) else (if q < 43762213 then (if q < 40666016 then (if q < 39495044 then (if q < 39055465 then (if q < 38882103 then (if q < 38797272 then (if q < 38732952 then (q == 38573123) else (if q < 38761666 then (q == 38732952) else (q == 38761666))) else (if q < 38857063 then (if q < 38844595 then (q == 38797272) else (q == 38844595)) else (if q < 38878484 then (q == 38857063) else (q == 38878484)))) else (if q < 38943822 then (if q < 38884713 then (q == 38882103) else (if q < 38899660 then (q == 38884713) else (q == 38899660))) else (if q < 38990127 then (if q < 38961413 then (q == 38943822) else (q == 38961413)) else (if q < 39002482 then (q == 38990127) else (q == 39002482))))) else (if q < 39232801 then (if q < 39164513 then (if q < 39085524 then (q == 39055465) else (if q < 39138344 then (q == 39085524) else (q == 39138344))) else (if q < 39180788 then (if q < 39172283 then (q == 39164513) else (q == 39172283)) else (if q < 39218099 then (q == 39180788) else (q == 39218099)))) else (if q < 39329678 then (if q < 39320658 then (q == 39232801) else (if q < 39323268 then (q == 39320658) else (q == 39323268))) else (if q < 39445641 then (if q < 39412199 then (q == 39329678) else (q == 39412199)) else (if q < 39480487 then (q == 39445641) else (q == 39480487)))))) else (if q < 40193176 then (if q < 39847728 then (if q < 39742730 then (if q < 39576899 then (q == 39495044) else (if q < 39683587 then (q == 39576899) else (q == 39683587))) else (if q < 39771028 then (if q < 39745340 then (q == 39742730) else (q == 39745340)) else (if q < 39800405 then (q == 39771028) else (q == 39800405)))) else (if q < 39956210 then (if q < 39887846 then (q == 39847728) else (if q < 39912048 then (q == 39887846) else (q == 39912048))) else (if q < 39971839 then (if q < 39964715 then (q == 39956210) else (q == 39964715)) else (if q < 40014870 then (q == 39971839) else (q == 40014870))))) else (if q < 40391739 then (if q < 40245189 then (if q < 40209583 then (q == 40193176) else (if q < 40242579 then (q == 40209583) else (q == 40242579))) else (if q < 40326401 then (if q < 40304980 then (q == 40245189) else (q == 40304980)) else (if q < 40342066 then (q == 40326401) else (q == 40342066)))) else (if q < 40498820 then (if q < 40406920 then (q == 40391739) else (if q < 40492875 then (q == 40406920) else (q == 40492875))) else (if q < 40595263 then (if q < 40518563 then (q == 40498820) else (q == 40518563)) else (if q < 40635381 then (q == 40595263) else (q == 40635381))))))) else (if q < 41995857 then (if q < 41401517 then (if q < 41079491 then (if q < 40928404 then (if q < 40845475 then (q == 40666016) else (if q < 40860116 then (q == 40845475) else (q == 40860116))) else (if q < 41052515 then (if q < 40957118 then (q == 40928404) else (q == 40957118)) else (if q < 41073936 then (q == 41052515) else (q == 41073936)))) else (if q < 41190647 then (if q < 41131504 then (q == 41079491) else (if q < 41139274 then (q == 41131504) else (q == 41139274))) else (if q < 41301908 then (if q < 41248322 then (q == 41190647) else (q == 41248322)) else (if q < 41379190 then (q == 41301908) else (q == 41379190))))) else (if q < 41767396 then (if q < 41413551 then (if q < 41404127 then (q == 41401517) else (if q < 41412632 then (q == 41404127) else (q == 41412632))) else (if q < 41496008 then (if q < 41419308 then (q == 41413551) else (q == 41419308)) else (if q < 41607651 then (q == 41496008) else (q == 41607651)))) else (if q < 41879039 then (if q < 41854837 then (q == 41767396) else (if q < 41857863 then (q == 41854837) else (q == 41857863))) else (if q < 41940792 then (if q < 41938182 then (q == 41879039) else (q == 41938182)) else (if q < 41981861 then (q == 41940792) else (q == 41981861)))))) else (if q < 42943925 then (if q < 42314296 then (if q < 42160167 then (if q < 42055648 then (q == 41995857) else (if q < 42151662 then (q == 42055648) else (q == 42151662))) else (if q < 42293392 then (if q < 42194423 then (q == 42160167) else (q == 42194423)) else (if q < 42309057 then (q == 42293392) else (q == 42309057)))) else (if q < 42779784 then (if q < 42602372 then (q == 42314296) else (if q < 42749825 then (q == 42602372) else (q == 42749825))) else (if q < 42864615 then (if q < 42827107 then (q == 42779784) else (q == 42827107)) else (if q < 42867225 then (q == 42864615) else (q == 42867225))))) else (if q < 43305780 then (if q < 43163300 then (if q < 43040927 then (q == 42943925) else (if q < 43068036 then (q == 43040927) else (q == 43068036))) else (if q < 43215313 then (if q < 43163443 then (q == 43163300) else (q == 43163443)) else (if q < 43303170 then (q == 43215313) else (q == 43303170)))) else (if q < 43574642 then (if q < 43462999 then (q == 43305780) else (if q < 43497360 then (q == 43462999) else (q == 43497360))) else (if q < 43691460 then (if q < 43614760 then (q == 43574642) else (q == 43614760)) else (if q < 43714699 then (q == 43691460) else (q == 43714699)))))))) else (if q < 49344357 then (if q < 46513013 then (if q < 45035027 then (if q < 44336072 then (if q < 44175688 then (if q < 43962848 then (q == 43762213) else (if q < 44053315 then (q == 43962848) else (q == 44053315))) else (if q < 44227701 then (if q < 44225091 then (q == 44175688) else (q == 44225091)) else (if q < 44281287 then (q == 44227701) else (q == 44281287)))) else (if q < 44611360 then (if q < 44475387 then (q == 44336072) else (if q < 44509748 then (q == 44475387) else (q == 44509748))) else (if q < 44910916 then (if q < 44626541 then (q == 44611360) else (q == 44626541)) else (if q < 44975236 then (q == 44910916) else (q == 44975236))))) else (if q < 45920694 then (if q < 45358895 then (if q < 45065096 then (q == 45035027) else (if q < 45247252 then (q == 45065096) else (q == 45247252))) else (if q < 45658451 then (if q < 45396063 then (q == 45358895) else (q == 45396063)) else (if q < 45729204 then (q == 45658451) else (q == 45729204)))) else (if q < 46074458 then (if q < 45923304 then (q == 45920694) else (if q < 45987017 then (q == 45923304) else (q == 45987017))) else (if q < 46259640 then (if q < 46142679 then (q == 46074458) else (q == 46142679)) else (if q < 46476739 then (q == 46259640) else (q == 46476739)))))) else (if q < 48158267 then (if q < 47434934 then (if q < 46710350 then (if q < 46670839 then (q == 46513013) else (if q < 46695169 then (q == 46670839) else (q == 46695169))) else (if q < 47148905 then (if q < 46821993 then (q == 46710350) else (q == 46821993)) else (if q < 47260548 then (q == 47148905) else (q == 47260548)))) else (if q < 47682620 then (if q < 47442704 then (q == 47434934) else (if q < 47479872 then (q == 47442704) else (q == 47479872))) else (if q < 47722738 then (if q < 47707557 then (q == 47682620) else (q == 47707557)) else (if q < 48070826 then (q == 47722738) else (q == 48070826))))) else (if q < 48596822 then (if q < 48226631 then (if q < 48161293 then (q == 48158267) else (if q < 48182469 then (q == 48161293) else (q == 48182469))) else (if q < 48455092 then (if q < 48285291 then (q == 48226631) else (q == 48285291)) else (if q < 48492260 then (q == 48455092) else (q == 48492260)))) else (if q < 49083214 then (if q < 48612487 then (q == 48596822) else (if q < 48905802 then (q == 48612487) else (q == 48905802))) else (if q < 49170655 then (if q < 49130537 then (q == 49083214) else (q == 49130537)) else (if q < 49341407 then (q == 49170655) else (q == 49341407))))))) else (if q < 52323736 then (if q < 50778817 then (if q < 49918190 then (if q < 49674548 then (if q < 49518743 then (q == 49344357) else (if q < 49609210 then (q == 49518743) else (q == 49609210))) else (if q < 49766429 then (if q < 49689729 then (q == 49674548) else (q == 49689729)) else (if q < 49878072 then (q == 49766429) else (q == 49878072)))) else (if q < 50356745 then (if q < 50128284 then (q == 49918190) else (if q < 50266278 then (q == 50128284) else (q == 50266278))) else (if q < 50459251 then (if q < 50422083 then (q == 50356745) else (q == 50422083)) else (if q < 50531131 then (q == 50459251) else (q == 50531131))))) else (if q < 51338457 then (if q < 51137646 then (if q < 50804505 then (q == 50778817) else (if q < 51050205 then (q == 50804505) else (q == 51050205))) else (if q < 51243060 then (if q < 51214346 then (q == 51137646) else (q == 51214346)) else (if q < 51278666 then (q == 51243060) else (q == 51278666)))) else (if q < 51885181 then (if q < 51425216 then (q == 51338457) else (if q < 51576201 then (q == 51425216) else (q == 51576201))) else (if q < 52164981 then (if q < 51961881 then (q == 51885181) else (q == 51961881)) else (if q < 52226734 then (q == 52164981) else (q == 52226734)))))) else (if q < 54404595 then (if q < 53245657 then (if q < 52498122 then (if q < 52437604 then (q == 52323736) else (if q < 52446109 then (q == 52437604) else (q == 52446109))) else (if q < 52888314 then (if q < 52745808 then (q == 52498122) else (q == 52745808)) else (if q < 52974269 then (q == 52888314) else (q == 52974269)))) else (if q < 53900702 then (if q < 53326869 then (q == 53245657) else (if q < 53860584 then (q == 53326869) else (q == 53860584))) else (if q < 54248790 then (if q < 54193725 then (q == 53900702) else (q == 54193725)) else (if q < 54339257 then (q == 54248790) else (q == 54339257))))) else (if q < 56956781 then (if q < 55867693 then (if q < 54941260 then (q == 54404595) else (if q < 55261178 then (q == 54941260) else (q == 55261178))) else (if q < 56306248 then (if q < 55944393 then (q == 55867693) else (q == 55944393)) else (if q < 56762681 then (q == 56306248) else (q == 56762681)))) else (if q < 62171123 then (if q < 58923772 then (if q < 57228169 then (q == 56956781) else (q == 57228169)) else (if q < 60708025 then (q == 58923772) else (q == 60708025))) else (if q < 63531599 then (if q < 62609678 then (q == 62171123) else (q == 62609678)) else (if q < 65227202 then (q == 63531599) else (q == 65227202)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 239061468 23230851 hit4) (upCost.drop 0) 4 60047000 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 20) 3 65227202 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 20) 2 44807635 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 19) 3 65227202 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 20) 3 65227202 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 20) 3 65227202 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 19) 2 44920140 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 18) 3 65227202 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 19) 3 65227202 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 19) 3 65227202 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 18) 2 45285505 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 17) 3 65227202 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 18) 3 65227202 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 18) 3 65227202 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 17) 2 45695249 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 16) 3 65227202 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 3 65227202 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 3 65227202 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 17) 2 45994768 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 17) 1 26462815 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 16) 2 45994768 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 45994768 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 45994768 19232434
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 15) 3 65227202 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 3 65227202 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 3 65227202 0
    (by decide) (by decide) down4Chunk8 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 17) 2 46486221 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 17) 1 26954268 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 16) 2 46486221 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 46486221 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 46486221 18740981
    (by decide) (by decide) down4Chunk13 down4Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 16) 1 27253787 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 15) 2 46486221 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 46486221 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 46486221 18740981
    (by decide) (by decide) down4Chunk15 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 14) 3 65227202 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 3 65227202 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 3 65227202 0
    (by decide) (by decide) down4Chunk12 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 17) 2 47031557 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 17) 1 27499604 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 16) 2 47031557 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 47031557 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 47031557 18195645
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 16) 1 27799123 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 15) 2 47031557 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 47031557 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 47031557 18195645
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 15) 1 28290576 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 14) 2 47031557 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 47031557 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 47031557 18195645
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 13) 3 65227202 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 3 65227202 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 3 65227202 0
    (by decide) (by decide) down4Chunk18 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 17) 2 47225963 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 17) 1 27694010 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 16) 2 47225963 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 47225963 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 47225963 18001239
    (by decide) (by decide) down4Chunk27 down4Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 16) 1 27993529 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 15) 2 47225963 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 47225963 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 47225963 18001239
    (by decide) (by decide) down4Chunk29 down4Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 15) 1 28484982 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 14) 2 47225963 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 47225963 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 47225963 18001239
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 14) 1 29030318 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 13) 2 47225963 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 47225963 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 47225963 18001239
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 12) 3 65227202 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 3 65227202 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 3 65227202 0
    (by decide) (by decide) down4Chunk26 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 17) 2 48299214 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 17) 1 28767261 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 16) 2 48299214 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 48299214 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 48299214 16927988
    (by decide) (by decide) down4Chunk37 down4Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 16) 1 29066780 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 15) 2 48299214 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 48299214 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 48299214 16927988
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 15) 1 29558233 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 14) 2 48299214 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 48299214 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 48299214 16927988
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 14) 1 30103569 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 13) 2 48299214 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 48299214 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 48299214 16927988
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 13) 1 30297975 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 12) 2 48299214 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 48299214 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 48299214 16927988
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 11) 3 65227202 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 3 65227202 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 3 65227202 0
    (by decide) (by decide) down4Chunk36 down4Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 17) 2 48535150 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 17) 1 29003197 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 16) 2 48535150 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 48535150 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 48535150 16692052
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 16) 1 29302716 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 15) 2 48535150 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 48535150 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 48535150 16692052
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 15) 1 29794169 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 14) 2 48535150 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 48535150 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 48535150 16692052
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 14) 1 30339505 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 13) 2 48535150 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 48535150 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 48535150 16692052
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 13) 1 30533911 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 12) 2 48535150 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 48535150 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 48535150 16692052
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 12) 1 31607162 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 11) 2 48535150 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 48535150 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 48535150 16692052
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 10) 3 65227202 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 3 65227202 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 3 65227202 0
    (by decide) (by decide) down4Chunk48 down4Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 17) 2 49029527 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 17) 1 29497574 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 16) 2 49029527 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 49029527 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 49029527 16197675
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 16) 1 29797093 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 15) 2 49029527 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 49029527 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 49029527 16197675
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 15) 1 30288546 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 14) 2 49029527 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 49029527 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 49029527 16197675
    (by decide) (by decide) down4Chunk67 down4Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 14) 1 30833882 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 13) 2 49029527 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 49029527 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 49029527 16197675
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 13) 1 31028288 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 12) 2 49029527 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 49029527 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 49029527 16197675
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 12) 1 32101539 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 11) 2 49029527 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 49029527 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 49029527 16197675
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 11) 1 32337475 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 10) 2 49029527 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 49029527 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 49029527 16197675
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 9) 3 65227202 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 3 65227202 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 3 65227202 0
    (by decide) (by decide) down4Chunk62 down4Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 17) 2 49288280 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 17) 1 29756327 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 16) 2 49288280 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 49288280 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 49288280 15938922
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 16) 1 30055846 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 15) 2 49288280 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 49288280 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 49288280 15938922
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 15) 1 30547299 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 14) 2 49288280 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 49288280 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 49288280 15938922
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 14) 1 31092635 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 13) 2 49288280 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 49288280 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 49288280 15938922
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 13) 1 31287041 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 12) 2 49288280 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 49288280 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 49288280 15938922
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 12) 1 32360292 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 11) 2 49288280 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 49288280 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 49288280 15938922
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 11) 1 32596228 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 10) 2 49288280 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 49288280 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 49288280 15938922
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 10) 1 33090605 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 9) 2 49288280 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 49288280 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 49288280 15938922
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 8) 3 65227202 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 3 65227202 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 3 65227202 0
    (by decide) (by decide) down4Chunk78 down4Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 17) 2 51012781 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 17) 1 31480828 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 16) 2 51012781 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 51012781 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 51012781 14214421
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 16) 1 31780347 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 15) 2 51012781 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 51012781 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 51012781 14214421
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 15) 1 32271800 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 14) 2 51012781 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 51012781 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 51012781 14214421
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 14) 1 32817136 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 13) 2 51012781 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 51012781 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 51012781 14214421
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 13) 1 33011542 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 12) 2 51012781 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 51012781 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 51012781 14214421
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 12) 1 34084793 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 11) 2 51012781 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 51012781 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 51012781 14214421
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 11) 1 34320729 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 10) 2 51012781 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 51012781 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 51012781 14214421
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 10) 1 34815106 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 9) 2 51012781 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 51012781 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 51012781 14214421
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 9) 1 35073859 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 8) 2 51012781 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 51012781 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 51012781 14214421
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 7) 3 65227202 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 3 65227202 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 3 65227202 0
    (by decide) (by decide) down4Chunk96 down4Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 17) 2 53058006 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 17) 1 33526053 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 16) 2 53058006 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 53058006 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 53058006 12169196
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 16) 1 33825572 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 15) 2 53058006 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 53058006 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 53058006 12169196
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 15) 1 34317025 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 14) 2 53058006 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 53058006 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 53058006 12169196
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 14) 1 34862361 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 13) 2 53058006 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 53058006 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 53058006 12169196
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 13) 1 35056767 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 12) 2 53058006 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 53058006 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 53058006 12169196
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 12) 1 36130018 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 11) 2 53058006 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 53058006 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 53058006 12169196
    (by decide) (by decide) down4Chunk127 down4Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 11) 1 36365954 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 10) 2 53058006 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 53058006 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 53058006 12169196
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 10) 1 36860331 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 9) 2 53058006 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 53058006 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 53058006 12169196
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 9) 1 37119084 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 8) 2 53058006 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 53058006 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 53058006 12169196
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 8) 1 38843585 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 7) 2 53058006 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 53058006 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 53058006 12169196
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 6) 3 65227202 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 3 65227202 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 3 65227202 0
    (by decide) (by decide) down4Chunk116 down4Chunk137

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 17) 2 53817441 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 17) 1 34285488 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 16) 2 53817441 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 53817441 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 53817441 11409761
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 16) 1 34585007 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 15) 2 53817441 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 53817441 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 53817441 11409761
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 15) 1 35076460 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 14) 2 53817441 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 53817441 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 53817441 11409761
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 14) 1 35621796 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 13) 2 53817441 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 53817441 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 53817441 11409761
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 13) 1 35816202 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 12) 2 53817441 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 53817441 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 53817441 11409761
    (by decide) (by decide) down4Chunk147 down4Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 12) 1 36889453 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 11) 2 53817441 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 53817441 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 53817441 11409761
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 11) 1 37125389 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 10) 2 53817441 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 53817441 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 53817441 11409761
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 10) 1 37619766 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 9) 2 53817441 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 53817441 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 53817441 11409761
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 9) 1 37878519 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 8) 2 53817441 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 53817441 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 53817441 11409761
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 8) 1 39603020 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 7) 2 53817441 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 53817441 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 53817441 11409761
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 7) 1 41648245 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 6) 2 53817441 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 53817441 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 53817441 11409761
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 5) 3 65227202 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 3 65227202 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 3 65227202 0
    (by decide) (by decide) down4Chunk138 down4Chunk161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 17) 2 54212527 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 17) 1 34680574 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 16) 2 54212527 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 54212527 11014675
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 16) 1 34980093 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 15) 2 54212527 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 54212527 11014675
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 15) 1 35471546 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 14) 2 54212527 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 54212527 11014675
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 14) 1 36016882 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 13) 2 54212527 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 54212527 11014675
    (by decide) (by decide) down4Chunk169 down4Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 13) 1 36211288 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 12) 2 54212527 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 54212527 11014675
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 12) 1 37284539 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 11) 2 54212527 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 54212527 11014675
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 11) 1 37520475 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 10) 2 54212527 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 54212527 11014675
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 10) 1 38014852 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 9) 2 54212527 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 54212527 11014675
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 9) 1 38273605 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 8) 2 54212527 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 54212527 11014675
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 8) 1 39998106 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 7) 2 54212527 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 54212527 11014675
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 7) 1 42043331 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 6) 2 54212527 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 54212527 11014675
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 6) 1 42802766 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 5) 2 54212527 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 54212527 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 54212527 11014675
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 4) 3 65227202 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 3 65227202 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 3 65227202 0
    (by decide) (by decide) down4Chunk162 down4Chunk187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 17) 2 55034348 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 17) 1 35502395 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 16) 2 55034348 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 55034348 10192854
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 16) 1 35801914 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 15) 2 55034348 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 55034348 10192854
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 15) 1 36293367 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 14) 2 55034348 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 55034348 10192854
    (by decide) (by decide) down4Chunk193 down4Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 14) 1 36838703 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 13) 2 55034348 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 55034348 10192854
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 13) 1 37033109 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 12) 2 55034348 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 55034348 10192854
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 12) 1 38106360 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 11) 2 55034348 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 55034348 10192854
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 11) 1 38342296 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 10) 2 55034348 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 55034348 10192854
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 10) 1 38836673 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 9) 2 55034348 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 55034348 10192854
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 9) 1 39095426 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 8) 2 55034348 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 55034348 10192854
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 8) 1 40819927 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 7) 2 55034348 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 55034348 10192854
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 7) 1 42865152 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 6) 2 55034348 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 55034348 10192854
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 6) 1 43624587 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 5) 2 55034348 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 55034348 10192854
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 5) 1 44019673 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 4) 2 55034348 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 2 55034348 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 2 55034348 10192854
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 3) 3 65227202 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 4) 3 65227202 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 4) 3 65227202 0
    (by decide) (by decide) down4Chunk188 down4Chunk215

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 17) 2 56348986 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 17) 1 36817033 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 16) 2 56348986 8878216 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 56348986 8878216
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 16) 1 37116552 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 15) 2 56348986 8878216 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 56348986 8878216
    (by decide) (by decide) down4Chunk219 down4Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 15) 1 37608005 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 14) 2 56348986 8878216 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 56348986 8878216
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 14) 1 38153341 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 13) 2 56348986 8878216 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 56348986 8878216
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 13) 1 38347747 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 12) 2 56348986 8878216 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 56348986 8878216
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 12) 1 39420998 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 11) 2 56348986 8878216 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 56348986 8878216
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 11) 1 39656934 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 10) 2 56348986 8878216 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 56348986 8878216
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 10) 1 40151311 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 9) 2 56348986 8878216 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 56348986 8878216
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 9) 1 40410064 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 8) 2 56348986 8878216 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 56348986 8878216
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 8) 1 42134565 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 7) 2 56348986 8878216 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 56348986 8878216
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 7) 1 44179790 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 6) 2 56348986 8878216 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 56348986 8878216
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 6) 1 44939225 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 5) 2 56348986 8878216 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 56348986 8878216
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 5) 1 45334311 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 4) 2 56348986 8878216 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 2 56348986 8878216
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 4) 1 46156132 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 3) 2 56348986 8878216 = false := by
  change scan (hit4) (10192854 :: downCost.drop 4) 2 56348986 8878216 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 4) 2 56348986 8878216
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 2) 3 65227202 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 3) 3 65227202 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 3) 3 65227202 0
    (by decide) (by decide) down4Chunk216 down4Chunk245

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 17) 2 56809794 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk248 : scan (hit4) (downCost.drop 17) 1 37277841 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk249 : scan (hit4) (downCost.drop 16) 2 56809794 8417408 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 56809794 8417408
    (by decide) (by decide) down4Chunk247 down4Chunk248

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk250 : scan (hit4) (downCost.drop 16) 1 37577360 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk251 : scan (hit4) (downCost.drop 15) 2 56809794 8417408 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 56809794 8417408
    (by decide) (by decide) down4Chunk249 down4Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk252 : scan (hit4) (downCost.drop 15) 1 38068813 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk253 : scan (hit4) (downCost.drop 14) 2 56809794 8417408 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 56809794 8417408
    (by decide) (by decide) down4Chunk251 down4Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk254 : scan (hit4) (downCost.drop 14) 1 38614149 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk255 : scan (hit4) (downCost.drop 13) 2 56809794 8417408 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 56809794 8417408
    (by decide) (by decide) down4Chunk253 down4Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk256 : scan (hit4) (downCost.drop 13) 1 38808555 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk257 : scan (hit4) (downCost.drop 12) 2 56809794 8417408 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 56809794 8417408
    (by decide) (by decide) down4Chunk255 down4Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk258 : scan (hit4) (downCost.drop 12) 1 39881806 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk259 : scan (hit4) (downCost.drop 11) 2 56809794 8417408 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 56809794 8417408
    (by decide) (by decide) down4Chunk257 down4Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk260 : scan (hit4) (downCost.drop 11) 1 40117742 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk261 : scan (hit4) (downCost.drop 10) 2 56809794 8417408 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 56809794 8417408
    (by decide) (by decide) down4Chunk259 down4Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk262 : scan (hit4) (downCost.drop 10) 1 40612119 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk263 : scan (hit4) (downCost.drop 9) 2 56809794 8417408 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 56809794 8417408
    (by decide) (by decide) down4Chunk261 down4Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk264 : scan (hit4) (downCost.drop 9) 1 40870872 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk265 : scan (hit4) (downCost.drop 8) 2 56809794 8417408 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 56809794 8417408
    (by decide) (by decide) down4Chunk263 down4Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk266 : scan (hit4) (downCost.drop 8) 1 42595373 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk267 : scan (hit4) (downCost.drop 7) 2 56809794 8417408 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 56809794 8417408
    (by decide) (by decide) down4Chunk265 down4Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk268 : scan (hit4) (downCost.drop 7) 1 44640598 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk269 : scan (hit4) (downCost.drop 6) 2 56809794 8417408 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 56809794 8417408
    (by decide) (by decide) down4Chunk267 down4Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk270 : scan (hit4) (downCost.drop 6) 1 45400033 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk271 : scan (hit4) (downCost.drop 5) 2 56809794 8417408 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 56809794 8417408
    (by decide) (by decide) down4Chunk269 down4Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk272 : scan (hit4) (downCost.drop 5) 1 45795119 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk273 : scan (hit4) (downCost.drop 4) 2 56809794 8417408 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 2 56809794 8417408
    (by decide) (by decide) down4Chunk271 down4Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk274 : scan (hit4) (downCost.drop 4) 1 46616940 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk275 : scan (hit4) (downCost.drop 3) 2 56809794 8417408 = false := by
  change scan (hit4) (10192854 :: downCost.drop 4) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 4) 2 56809794 8417408
    (by decide) (by decide) down4Chunk273 down4Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk276 : scan (hit4) (downCost.drop 3) 1 47931578 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk277 : scan (hit4) (downCost.drop 2) 2 56809794 8417408 = false := by
  change scan (hit4) (8878216 :: downCost.drop 3) 2 56809794 8417408 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 3) 2 56809794 8417408
    (by decide) (by decide) down4Chunk275 down4Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk278 : scan (hit4) (downCost.drop 1) 3 65227202 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 2) 3 65227202 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 2) 3 65227202 0
    (by decide) (by decide) down4Chunk246 down4Chunk277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk279 : scan (hit4) (downCost.drop 17) 2 59291975 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk280 : scan (hit4) (downCost.drop 17) 1 39760022 25467180 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk281 : scan (hit4) (downCost.drop 16) 2 59291975 5935227 = false := by
  change scan (hit4) (19531953 :: downCost.drop 17) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 17) 2 59291975 5935227
    (by decide) (by decide) down4Chunk279 down4Chunk280

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk282 : scan (hit4) (downCost.drop 16) 1 40059541 25167661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk283 : scan (hit4) (downCost.drop 15) 2 59291975 5935227 = false := by
  change scan (hit4) (19232434 :: downCost.drop 16) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 16) 2 59291975 5935227
    (by decide) (by decide) down4Chunk281 down4Chunk282

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk284 : scan (hit4) (downCost.drop 15) 1 40550994 24676208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk285 : scan (hit4) (downCost.drop 14) 2 59291975 5935227 = false := by
  change scan (hit4) (18740981 :: downCost.drop 15) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 15) 2 59291975 5935227
    (by decide) (by decide) down4Chunk283 down4Chunk284

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk286 : scan (hit4) (downCost.drop 14) 1 41096330 24130872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk287 : scan (hit4) (downCost.drop 13) 2 59291975 5935227 = false := by
  change scan (hit4) (18195645 :: downCost.drop 14) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 14) 2 59291975 5935227
    (by decide) (by decide) down4Chunk285 down4Chunk286

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk288 : scan (hit4) (downCost.drop 13) 1 41290736 23936466 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk289 : scan (hit4) (downCost.drop 12) 2 59291975 5935227 = false := by
  change scan (hit4) (18001239 :: downCost.drop 13) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 13) 2 59291975 5935227
    (by decide) (by decide) down4Chunk287 down4Chunk288

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk290 : scan (hit4) (downCost.drop 12) 1 42363987 22863215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk291 : scan (hit4) (downCost.drop 11) 2 59291975 5935227 = false := by
  change scan (hit4) (16927988 :: downCost.drop 12) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 12) 2 59291975 5935227
    (by decide) (by decide) down4Chunk289 down4Chunk290

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk292 : scan (hit4) (downCost.drop 11) 1 42599923 22627279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk293 : scan (hit4) (downCost.drop 10) 2 59291975 5935227 = false := by
  change scan (hit4) (16692052 :: downCost.drop 11) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 11) 2 59291975 5935227
    (by decide) (by decide) down4Chunk291 down4Chunk292

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk294 : scan (hit4) (downCost.drop 10) 1 43094300 22132902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk295 : scan (hit4) (downCost.drop 9) 2 59291975 5935227 = false := by
  change scan (hit4) (16197675 :: downCost.drop 10) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 10) 2 59291975 5935227
    (by decide) (by decide) down4Chunk293 down4Chunk294

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk296 : scan (hit4) (downCost.drop 9) 1 43353053 21874149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk297 : scan (hit4) (downCost.drop 8) 2 59291975 5935227 = false := by
  change scan (hit4) (15938922 :: downCost.drop 9) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 9) 2 59291975 5935227
    (by decide) (by decide) down4Chunk295 down4Chunk296

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk298 : scan (hit4) (downCost.drop 8) 1 45077554 20149648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk299 : scan (hit4) (downCost.drop 7) 2 59291975 5935227 = false := by
  change scan (hit4) (14214421 :: downCost.drop 8) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 8) 2 59291975 5935227
    (by decide) (by decide) down4Chunk297 down4Chunk298

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk300 : scan (hit4) (downCost.drop 7) 1 47122779 18104423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk301 : scan (hit4) (downCost.drop 6) 2 59291975 5935227 = false := by
  change scan (hit4) (12169196 :: downCost.drop 7) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 7) 2 59291975 5935227
    (by decide) (by decide) down4Chunk299 down4Chunk300

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk302 : scan (hit4) (downCost.drop 6) 1 47882214 17344988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk303 : scan (hit4) (downCost.drop 5) 2 59291975 5935227 = false := by
  change scan (hit4) (11409761 :: downCost.drop 6) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 6) 2 59291975 5935227
    (by decide) (by decide) down4Chunk301 down4Chunk302

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk304 : scan (hit4) (downCost.drop 5) 1 48277300 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk305 : scan (hit4) (downCost.drop 4) 2 59291975 5935227 = false := by
  change scan (hit4) (11014675 :: downCost.drop 5) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 5) 2 59291975 5935227
    (by decide) (by decide) down4Chunk303 down4Chunk304

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk306 : scan (hit4) (downCost.drop 4) 1 49099121 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk307 : scan (hit4) (downCost.drop 3) 2 59291975 5935227 = false := by
  change scan (hit4) (10192854 :: downCost.drop 4) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 4) 2 59291975 5935227
    (by decide) (by decide) down4Chunk305 down4Chunk306

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk308 : scan (hit4) (downCost.drop 3) 1 50413759 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk309 : scan (hit4) (downCost.drop 2) 2 59291975 5935227 = false := by
  change scan (hit4) (8878216 :: downCost.drop 3) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 3) 2 59291975 5935227
    (by decide) (by decide) down4Chunk307 down4Chunk308

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk310 : scan (hit4) (downCost.drop 2) 1 50874567 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk311 : scan (hit4) (downCost.drop 1) 2 59291975 5935227 = false := by
  change scan (hit4) (8417408 :: downCost.drop 2) 2 59291975 5935227 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 2) 2 59291975 5935227
    (by decide) (by decide) down4Chunk309 down4Chunk310

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 65227202 0 = false := by
  change scan (hit4) (5935227 :: downCost.drop 1) 3 65227202 0 = false
  exact scan_reassemble (hit4) 5935227 (downCost.drop 1) 3 65227202 0
    (by decide) (by decide) down4Chunk278 down4Chunk311

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 83277851 3 4 23230851 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([5935227,8417408,8878216] : List ℕ).toFinset downCost.toFinset 3 8878216 23230851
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := SparseExchangePoints.answer
