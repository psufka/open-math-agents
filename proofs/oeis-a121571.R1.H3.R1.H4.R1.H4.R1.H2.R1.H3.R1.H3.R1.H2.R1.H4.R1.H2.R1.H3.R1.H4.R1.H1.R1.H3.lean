import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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



private def downCost : List ℕ := [10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 252235976+94785507 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 32674679 then (if q < 25980836 then (if q < 23392513 then (if q < 22321027 then (if q < 21690953 then (if q < 21452654 then (if q < 21308061 then (if q < 21250789 then (if q < 21218797 then (q == 21209192) else (q == 21218797)) else (if q < 21258326 then (q == 21250789) else (if q < 21286991 then (q == 21258326) else (q == 21286991)))) else (if q < 21379991 then (if q < 21308704 then (q == 21308061) else (if q < 21330090 then (q == 21308704) else (q == 21330090))) else (if q < 21417985 then (q == 21379991) else (if q < 21425522 then (q == 21417985) else (q == 21425522))))) else (if q < 21551844 then (if q < 21473666 then (if q < 21454955 then (q == 21452654) else (if q < 21462492 then (q == 21454955) else (q == 21462492))) else (if q < 21539781 then (q == 21473666) else (if q < 21549234 then (q == 21539781) else (q == 21549234)))) else (if q < 21592333 then (if q < 21569433 then (q == 21551844) else (if q < 21574135 then (q == 21569433) else (q == 21574135))) else (if q < 21622752 then (q == 21592333) else (if q < 21651424 then (q == 21622752) else (q == 21651424)))))) else (if q < 22086375 then (if q < 21888183 then (if q < 21845084 then (if q < 21719134 then (q == 21690953) else (if q < 21769863 then (q == 21719134) else (q == 21769863))) else (if q < 21885498 then (q == 21845084) else (if q < 21887605 then (q == 21885498) else (q == 21887605)))) else (if q < 22055596 then (if q < 21888400 then (q == 21888183) else (if q < 21984565 then (q == 21888400) else (q == 21984565))) else (if q < 22058206 then (q == 22055596) else (if q < 22059695 then (q == 22058206) else (q == 22059695))))) else (if q < 22210027 then (if q < 22137104 then (if q < 22109937 then (q == 22086375) else (if q < 22127526 then (q == 22109937) else (q == 22127526))) else (if q < 22144641 then (q == 22137104) else (if q < 22202490 then (q == 22144641) else (q == 22202490)))) else (if q < 22280035 then (if q < 22218639 then (q == 22210027) else (if q < 22226891 then (q == 22218639) else (q == 22226891))) else (if q < 22299379 then (q == 22280035) else (if q < 22320449 then (q == 22299379) else (q == 22320449))))))) else (if q < 22873439 then (if q < 22635140 then (if q < 22391678 then (if q < 22339868 then (if q < 22338969 then (q == 22321027) else (q == 22338969)) else (if q < 22342478 then (q == 22339868) else (if q < 22388737 then (q == 22342478) else (q == 22388737)))) else (if q < 22552169 then (if q < 22472270 then (q == 22391678) else (if q < 22474880 then (q == 22472270) else (q == 22474880))) else (if q < 22555071 then (q == 22552169) else (if q < 22562477 then (q == 22555071) else (q == 22562477))))) else (if q < 22734908 then (if q < 22666714 then (if q < 22637441 then (q == 22635140) else (if q < 22644978 then (q == 22637441) else (q == 22644978))) else (if q < 22672110 then (q == 22666714) else (if q < 22722267 then (q == 22672110) else (q == 22722267)))) else (if q < 22807230 then (if q < 22756621 then (q == 22734908) else (if q < 22772996 then (q == 22756621) else (q == 22772996))) else (if q < 22833910 then (q == 22807230) else (if q < 22857472 then (q == 22833910) else (q == 22857472)))))) else (if q < 23167051 then (if q < 22997151 then (if q < 22900571 then (if q < 22884639 then (q == 22873439) else (if q < 22892176 then (q == 22884639) else (q == 22892176))) else (if q < 22900788 then (q == 22900571) else (if q < 22987698 then (q == 22900788) else (q == 22987698)))) else (if q < 23070669 then (if q < 23027570 then (q == 22997151) else (if q < 23067984 then (q == 23027570) else (q == 23067984))) else (if q < 23104954 then (q == 23070669) else (if q < 23157029 then (q == 23104954) else (q == 23157029))))) else (if q < 23293001 then (if q < 23222415 then (if q < 23217780 then (q == 23167051) else (if q < 23221772 then (q == 23217780) else (q == 23221772))) else (if q < 23225317 then (q == 23222415) else (if q < 23292423 then (q == 23225317) else (q == 23292423)))) else (if q < 23333415 then (if q < 23302606 then (q == 23293001) else (if q < 23310012 then (q == 23302606) else (q == 23310012))) else (if q < 23354259 then (q == 23333415) else (if q < 23384976 then (q == 23354259) else (q == 23384976)))))))) else (if q < 24759077 then (if q < 24039958 then (if q < 23735233 then (if q < 23521455 then (if q < 23419645 then (if q < 23401125 then (q == 23392513) else (q == 23401125)) else (if q < 23487560 then (q == 23419645) else (if q < 23503513 then (q == 23487560) else (q == 23503513)))) else (if q < 23657366 then (if q < 23567459 then (q == 23521455) else (if q < 23654756 then (q == 23567459) else (q == 23654756))) else (if q < 23657944 then (q == 23657366) else (if q < 23734655 then (q == 23657944) else (q == 23734655))))) else (if q < 23852489 then (if q < 23747296 then (if q < 23743787 then (q == 23735233) else (if q < 23744686 then (q == 23743787) else (q == 23744686))) else (if q < 23785384 then (q == 23747296) else (if q < 23786886 then (q == 23785384) else (q == 23786886)))) else (if q < 23920187 then (if q < 23854596 then (q == 23852489) else (if q < 23904564 then (q == 23854596) else (q == 23904564))) else (if q < 23969307 then (q == 23920187) else (if q < 24000086 then (q == 23969307) else (q == 24000086)))))) else (if q < 24404258 then (if q < 24235095 then (if q < 24101794 then (if q < 24076928 then (q == 24039958) else (if q < 24083057 then (q == 24076928) else (q == 24083057))) else (if q < 24170184 then (q == 24101794) else (if q < 24220913 then (q == 24170184) else (q == 24220913)))) else (if q < 24305389 then (if q < 24237705 then (q == 24235095) else (if q < 24287440 then (q == 24237705) else (q == 24287440))) else (if q < 24314994 then (q == 24305389) else (if q < 24340093 then (q == 24314994) else (q == 24340093))))) else (if q < 24534421 then (if q < 24475487 then (if q < 24404901 then (q == 24404258) else (if q < 24422778 then (q == 24404901) else (q == 24422778))) else (if q < 24515901 then (q == 24475487) else (if q < 24519160 then (q == 24515901) else (q == 24519160)))) else (if q < 24670332 then (if q < 24602131 then (q == 24534421) else (if q < 24667722 then (q == 24602131) else (q == 24667722))) else (if q < 24747621 then (q == 24670332) else (if q < 24750523 then (q == 24747621) else (q == 24750523))))))) else (if q < 25435166 then (if q < 25124020 then (if q < 24926273 then (if q < 24867562 then (if q < 24824463 then (q == 24759077) else (if q < 24840430 then (q == 24824463) else (q == 24840430))) else (if q < 24867779 then (q == 24867562) else (if q < 24917719 then (q == 24867779) else (q == 24917719)))) else (if q < 24984597 then (if q < 24968448 then (q == 24926273) else (if q < 24969372 then (q == 24968448) else (q == 24969372))) else (if q < 25034975 then (q == 24984597) else (if q < 25102673 then (q == 25034975) else (q == 25102673))))) else (if q < 25233301 then (if q < 25188763 then (if q < 25151793 then (q == 25124020) else (if q < 25182572 then (q == 25151793) else (q == 25182572))) else (if q < 25191704 then (q == 25188763) else (if q < 25201309 then (q == 25191704) else (q == 25201309)))) else (if q < 25300406 then (if q < 25240838 then (q == 25233301) else (if q < 25259414 then (q == 25240838) else (q == 25259414))) else (if q < 25352481 then (q == 25300406) else (if q < 25417224 then (q == 25352481) else (q == 25417224)))))) else (if q < 25752375 then (if q < 25605264 then (if q < 25506612 then (if q < 25438068 then (q == 25435166) else (if q < 25487875 then (q == 25438068) else (q == 25487875))) else (if q < 25534450 then (q == 25506612) else (if q < 25549711 then (q == 25534450) else (q == 25549711)))) else (if q < 25683012 then (if q < 25677411 then (q == 25605264) else (if q < 25682113 then (q == 25677411) else (q == 25682113))) else (if q < 25701646 then (q == 25683012) else (if q < 25716907 then (q == 25701646) else (q == 25716907))))) else (if q < 25870912 then (if q < 25850208 then (if q < 25762911 then (q == 25752375) else (if q < 25827596 then (q == 25762911) else (q == 25827596))) else (if q < 25852818 then (q == 25850208) else (if q < 25870695 then (q == 25852818) else (q == 25870695)))) else (if q < 25936298 then (if q < 25871555 then (q == 25870912) else (if q < 25930107 then (q == 25871555) else (q == 25930107))) else (if q < 25939239 then (q == 25936298) else (if q < 25967077 then (q == 25939239) else (q == 25967077))))))))) else (if q < 28948408 then (if q < 27396761 then (if q < 26839984 then (if q < 26374190 then (if q < 26185603 then (if q < 26006949 then (if q < 25988373 then (q == 25980836) else (q == 25988373)) else (if q < 26050048 then (q == 26006949) else (if q < 26110038 then (q == 26050048) else (q == 26110038)))) else (if q < 26281985 then (if q < 26201151 then (q == 26185603) else (if q < 26272380 then (q == 26201151) else (q == 26272380))) else (if q < 26310468 then (q == 26281985) else (if q < 26371249 then (q == 26310468) else (q == 26371249))))) else (if q < 26618230 then (if q < 26482892 then (if q < 26429648 then (q == 26374190) else (if q < 26450456 then (q == 26429648) else (q == 26450456))) else (if q < 26599710 then (q == 26482892) else (if q < 26617652 then (q == 26599710) else (q == 26617652)))) else (if q < 26649226 then (if q < 26618447 then (q == 26618230) else (if q < 26621057 then (q == 26618447) else (q == 26621057))) else (if q < 26714612 then (q == 26649226) else (if q < 26789742 then (q == 26714612) else (q == 26789742)))))) else (if q < 27125328 then (if q < 26951588 then (if q < 26883083 then (if q < 26842886 then (q == 26839984) else (if q < 26864599 then (q == 26842886) else (q == 26864599))) else (if q < 26883300 then (q == 26883083) else (if q < 26948686 then (q == 26883300) else (q == 26948686)))) else (if q < 27053181 then (if q < 26954529 then (q == 26951588) else (if q < 27010082 then (q == 26954529) else (q == 27010082))) else (if q < 27118784 then (q == 27053181) else (if q < 27121725 then (q == 27118784) else (q == 27121725))))) else (if q < 27275513 then (if q < 27197991 then (if q < 27149563 then (q == 27125328) else (if q < 27179150 then (q == 27149563) else (q == 27179150))) else (if q < 27200292 then (q == 27197991) else (if q < 27207829 then (q == 27200292) else (q == 27207829)))) else (if q < 27319472 then (if q < 27285118 then (q == 27275513) else (if q < 27292524 then (q == 27285118) else (q == 27292524))) else (if q < 27383637 then (q == 27319472) else (if q < 27384215 then (q == 27383637) else (q == 27384215))))))) else (if q < 28066364 then (if q < 27765922 then (if q < 27612134 then (if q < 27454866 then (if q < 27402157 then (q == 27396761) else (if q < 27436290 then (q == 27402157) else (q == 27436290))) else (if q < 27492954 then (q == 27454866) else (if q < 27590421 then (q == 27492954) else (q == 27590421)))) else (if q < 27633520 then (if q < 27630618 then (q == 27612134) else (if q < 27630835 then (q == 27630618) else (q == 27630835))) else (if q < 27729902 then (q == 27633520) else (if q < 27758385 then (q == 27729902) else (q == 27758385))))) else (if q < 27947827 then (if q < 27872863 then (if q < 27800716 then (q == 27765922) else (if q < 27855274 then (q == 27800716) else (q == 27855274))) else (if q < 27877565 then (q == 27872863) else (if q < 27897098 then (q == 27877565) else (q == 27897098)))) else (if q < 28022470 then (if q < 27955364 then (q == 27947827) else (if q < 27963976 then (q == 27955364) else (q == 27963976))) else (if q < 28023048 then (q == 28022470) else (if q < 28065569 then (q == 28023048) else (q == 28065569)))))) else (if q < 28513457 then (if q < 28297506 then (if q < 28217607 then (if q < 28084306 then (q == 28066364) else (if q < 28131172 then (q == 28084306) else (q == 28131172))) else (if q < 28220217 then (q == 28217607) else (if q < 28287901 then (q == 28220217) else (q == 28287901)))) else (if q < 28417447 then (if q < 28361636 then (q == 28297506) else (if q < 28396603 then (q == 28361636) else (q == 28396603))) else (if q < 28457999 then (q == 28417447) else (if q < 28505920 then (q == 28457999) else (q == 28505920))))) else (if q < 28778310 then (if q < 28602809 then (if q < 28566701 then (q == 28513457) else (if q < 28584643 then (q == 28566701) else (q == 28584643))) else (if q < 28645908 then (q == 28602809) else (if q < 28733035 then (q == 28645908) else (q == 28733035)))) else (if q < 28850074 then (if q < 28806975 then (q == 28778310) else (if q < 28813104 then (q == 28806975) else (q == 28813104))) else (if q < 28850291 then (q == 28850074) else (if q < 28940871 then (q == 28850291) else (q == 28940871)))))))) else (if q < 30745301 then (if q < 29714644 then (if q < 29408384 then (if q < 29060051 then (if q < 28967752 then (if q < 28967109 then (q == 28948408) else (q == 28967109)) else (if q < 29035436 then (q == 28967752) else (if q < 29038338 then (q == 29035436) else (q == 29038338)))) else (if q < 29164982 then (if q < 29078752 then (q == 29060051) else (if q < 29146141 then (q == 29078752) else (q == 29146141))) else (if q < 29205534 then (q == 29164982) else (if q < 29403281 then (q == 29205534) else (q == 29403281))))) else (if q < 29579089 then (if q < 29489124 then (if q < 29470387 then (q == 29408384) else (if q < 29480570 then (q == 29470387) else (q == 29480570))) else (if q < 29525845 then (q == 29489124) else (if q < 29532223 then (q == 29525845) else (q == 29532223)))) else (if q < 29665524 then (if q < 29597609 then (q == 29579089) else (if q < 29597826 then (q == 29597609) else (q == 29597826))) else (if q < 29688406 then (q == 29665524) else (if q < 29695943 then (q == 29688406) else (q == 29695943)))))) else (if q < 30254892 then (if q < 30032560 then (if q < 29960796 then (if q < 29745423 then (q == 29714644) else (if q < 29822265 then (q == 29745423) else (q == 29822265))) else (if q < 29961374 then (q == 29960796) else (if q < 29989461 then (q == 29961374) else (q == 29989461)))) else (if q < 30158529 then (if q < 30050726 then (q == 30032560) else (if q < 30155919 then (q == 30050726) else (q == 30155919))) else (if q < 30168115 then (q == 30158529) else (if q < 30217922 then (q == 30168115) else (q == 30217922))))) else (if q < 30415669 then (if q < 30328627 then (if q < 30264497 then (q == 30254892) else (if q < 30279758 then (q == 30264497) else (q == 30279758))) else (if q < 30412160 then (q == 30328627) else (if q < 30413059 then (q == 30412160) else (q == 30413059)))) else (if q < 30590870 then (if q < 30492958 then (q == 30415669) else (if q < 30569800 then (q == 30492958) else (q == 30569800))) else (if q < 30612899 then (q == 30590870) else (if q < 30708331 then (q == 30612899) else (q == 30708331))))))) else (if q < 31712414 then (if q < 31338405 then (if q < 31002427 then (if q < 30934100 then (if q < 30780095 then (q == 30745301) else (if q < 30822590 then (q == 30780095) else (q == 30822590))) else (if q < 30937041 then (q == 30934100) else (if q < 30973762 then (q == 30937041) else (q == 30973762)))) else (if q < 31161662 then (if q < 31045743 then (q == 31002427) else (if q < 31143860 then (q == 31045743) else (q == 31143860))) else (if q < 31162561 then (q == 31161662) else (if q < 31180503 then (q == 31162561) else (q == 31180503))))) else (if q < 31572933 then (if q < 31437378 then (if q < 31341015 then (q == 31338405) else (if q < 31427450 then (q == 31341015) else (q == 31427450))) else (if q < 31492193 then (q == 31437378) else (if q < 31492836 then (q == 31492193) else (q == 31492836)))) else (if q < 31616032 then (if q < 31594646 then (q == 31572933) else (if q < 31603836 then (q == 31594646) else (q == 31603836))) else (if q < 31681635 then (q == 31616032) else (if q < 31684576 then (q == 31681635) else (q == 31684576)))))) else (if q < 32239728 then (if q < 32005076 then (if q < 31909197 then (if q < 31855375 then (q == 31712414) else (if q < 31860077 then (q == 31855375) else (q == 31860077))) else (if q < 31927787 then (q == 31909197) else (if q < 31946488 then (q == 31927787) else (q == 31946488)))) else (if q < 32156248 then (if q < 32017717 then (q == 32005076) else (if q < 32055805 then (q == 32017717) else (q == 32055805))) else (if q < 32174985 then (q == 32156248) else (if q < 32184913 then (q == 32174985) else (q == 32184913))))) else (if q < 32488432 then (if q < 32344148 then (if q < 32242338 then (q == 32239728) else (if q < 32270507 then (q == 32242338) else (q == 32270507))) else (if q < 32363567 then (q == 32344148) else (if q < 32459949 then (q == 32363567) else (q == 32459949)))) else (if q < 32585321 then (if q < 32495969 then (q == 32488432) else (if q < 32504581 then (q == 32495969) else (q == 32504581))) else (if q < 32607612 then (q == 32585321) else (if q < 32628420 then (q == 32607612) else (q == 32628420)))))))))) else (if q < 42470855 then (if q < 36747764 then (if q < 34690843 then (if q < 33670918 then (if q < 33129552 then (if q < 32940753 then (if q < 32694023 then (if q < 32675322 then (q == 32674679) else (q == 32675322)) else (if q < 32786322 then (q == 32694023) else (if q < 32924487 then (q == 32786322) else (q == 32924487)))) else (if q < 33042563 then (if q < 33018042 then (q == 32940753) else (if q < 33020850 then (q == 33018042) else (q == 33020850))) else (if q < 33091683 then (q == 33042563) else (if q < 33128653 then (q == 33091683) else (q == 33128653))))) else (if q < 33424824 then (if q < 33357114 then (if q < 33147494 then (q == 33129552) else (if q < 33252116 then (q == 33147494) else (q == 33252116))) else (if q < 33375955 then (q == 33357114) else (if q < 33422214 then (q == 33375955) else (q == 33422214)))) else (if q < 33508357 then (if q < 33452993 then (q == 33424824) else (if q < 33503722 then (q == 33452993) else (q == 33503722))) else (if q < 33511259 then (q == 33508357) else (if q < 33622902 then (q == 33511259) else (q == 33622902)))))) else (if q < 34141041 then (if q < 33790098 then (if q < 33687645 then (if q < 33678455 then (q == 33670918) else (if q < 33687067 then (q == 33678455) else (q == 33687067))) else (if q < 33705587 then (q == 33687645) else (if q < 33768385 then (q == 33705587) else (q == 33768385)))) else (if q < 34033238 then (if q < 33876188 then (q == 33790098) else (if q < 33943886 then (q == 33876188) else (q == 33943886))) else (if q < 34123239 then (q == 34033238) else (if q < 34138431 then (q == 34123239) else (q == 34138431))))) else (if q < 34434602 then (if q < 34251257 then (if q < 34141940 then (q == 34141041) else (if q < 34200528 then (q == 34141940) else (q == 34200528))) else (if q < 34258794 then (q == 34251257) else (if q < 34311139 then (q == 34258794) else (q == 34311139)))) else (if q < 34539600 then (if q < 34471572 then (q == 34434602) else (if q < 34523647 then (q == 34471572) else (q == 34523647))) else (if q < 34552312 then (q == 34539600) else (if q < 34595411 then (q == 34552312) else (q == 34595411))))))) else (if q < 35706711 then (if q < 35153504 then (if q < 34888576 then (if q < 34780773 then (if q < 34691421 then (q == 34690843) else (if q < 34700033 then (q == 34691421) else (q == 34700033))) else (if q < 34870131 then (q == 34780773) else (if q < 34888073 then (q == 34870131) else (q == 34888073)))) else (if q < 35058674 then (if q < 34891478 then (q == 34888576) else (if q < 34956274 then (q == 34891478) else (q == 34956274))) else (if q < 35110405 then (q == 35058674) else (if q < 35126372 then (q == 35110405) else (q == 35126372))))) else (if q < 35324105 then (if q < 35271182 then (if q < 35153721 then (q == 35153504) else (if q < 35219107 then (q == 35153721) else (q == 35219107))) else (if q < 35320917 then (q == 35271182) else (if q < 35323527 then (q == 35320917) else (q == 35323527)))) else (if q < 35586348 then (if q < 35342946 then (q == 35324105) else (if q < 35475348 then (q == 35342946) else (q == 35475348))) else (if q < 35654058 then (q == 35586348) else (if q < 35703809 then (q == 35654058) else (q == 35703809)))))) else (if q < 36292891 then (if q < 36000229 then (if q < 35901039 then (if q < 35873907 then (q == 35706711) else (if q < 35882519 then (q == 35873907) else (q == 35882519))) else (if q < 35901256 then (q == 35901039) else (if q < 35903866 then (q == 35901256) else (q == 35903866)))) else (if q < 36157497 then (if q < 36071062 then (q == 36000229) else (if q < 36138760 then (q == 36071062) else (q == 36138760))) else (if q < 36222240 then (q == 36157497) else (if q < 36224850 then (q == 36222240) else (q == 36224850))))) else (if q < 36506591 then (if q < 36336493 then (if q < 36333883 then (q == 36292891) else (if q < 36335990 then (q == 36333883) else (q == 36335990))) else (if q < 36401593 then (q == 36336493) else (if q < 36490638 then (q == 36401593) else (q == 36490638)))) else (if q < 36657834 then (if q < 36558322 then (q == 36506591) else (if q < 36567927 then (q == 36558322) else (q == 36567927))) else (if q < 36667024 then (q == 36657834) else (if q < 36719099 then (q == 36667024) else (q == 36719099)))))))) else (if q < 39430080 then (if q < 37985065 then (if q < 37305857 then (if q < 36972385 then (if q < 36886295 then (if q < 36768834 then (q == 36747764) else (q == 36768834)) else (if q < 36906999 then (q == 36886295) else (if q < 36923265 then (q == 36906999) else (q == 36923265)))) else (if q < 37234628 then (if q < 37000554 then (q == 36972385) else (if q < 37083525 then (q == 37000554) else (q == 37083525))) else (if q < 37237530 then (q == 37234628) else (if q < 37238173 then (q == 37237530) else (q == 37238173))))) else (if q < 37605414 then (if q < 37407336 then (if q < 37349173 then (q == 37305857) else (if q < 37404726 then (q == 37349173) else (q == 37404726))) else (if q < 37516369 then (q == 37407336) else (if q < 37518979 then (q == 37516369) else (q == 37518979)))) else (if q < 37670800 then (if q < 37654534 then (q == 37605414) else (if q < 37670157 then (q == 37654534) else (q == 37670157))) else (if q < 37740808 then (q == 37670800) else (if q < 37849510 then (q == 37740808) else (q == 37849510)))))) else (if q < 38420302 then (if q < 38233769 then (if q < 38105751 then (if q < 37987675 then (q == 37985065) else (if q < 38015844 then (q == 37987675) else (q == 38015844))) else (if q < 38154871 then (q == 38105751) else (if q < 38183040 then (q == 38154871) else (q == 38183040)))) else (if q < 38352949 then (if q < 38241306 then (q == 38233769) else (if q < 38249918 then (q == 38241306) else (q == 38249918))) else (if q < 38417114 then (q == 38352949) else (if q < 38417692 then (q == 38417114) else (q == 38417692))))) else (if q < 38853286 then (if q < 38686090 then (if q < 38488343 then (q == 38420302) else (if q < 38682545 then (q == 38488343) else (q == 38682545))) else (if q < 38763379 then (q == 38686090) else (if q < 38852643 then (q == 38763379) else (q == 38852643)))) else (if q < 39102451 then (if q < 38873990 then (q == 38853286) else (if q < 38997453 then (q == 38873990) else (q == 38997453))) else (if q < 39201619 then (q == 39102451) else (if q < 39253694 then (q == 39201619) else (q == 39253694))))))) else (if q < 40898841 then (if q < 40179618 then (if q < 39621525 then (if q < 39450924 then (if q < 39432083 then (q == 39430080) else (if q < 39432982 then (q == 39432083) else (q == 39432982))) else (if q < 39600178 then (q == 39450924) else (if q < 39602788 then (q == 39600178) else (q == 39602788)))) else (if q < 39883551 then (if q < 39689223 then (q == 39621525) else (if q < 39865031 then (q == 39689223) else (q == 39865031))) else (if q < 39883768 then (q == 39883551) else (if q < 39886378 then (q == 39883768) else (q == 39886378))))) else (if q < 40612566 then (if q < 40436758 then (if q < 40216909 then (q == 40179618) else (if q < 40384105 then (q == 40216909) else (q == 40384105))) else (if q < 40444471 then (q == 40436758) else (if q < 40445370 then (q == 40444471) else (q == 40445370)))) else (if q < 40649536 then (if q < 40614569 then (q == 40612566) else (if q < 40633913 then (q == 40614569) else (q == 40633913))) else (if q < 40701611 then (q == 40649536) else (if q < 40855742 then (q == 40701611) else (q == 40855742)))))) else (if q < 41627535 then (if q < 41288369 then (if q < 41069442 then (if q < 40964444 then (q == 40898841) else (if q < 41066037 then (q == 40964444) else (q == 41066037))) else (if q < 41192006 then (q == 41069442) else (if q < 41220685 then (q == 41192006) else (q == 41220685)))) else (if q < 41397071 then (if q < 41331685 then (q == 41288369) else (if q < 41362104 then (q == 41331685) else (q == 41362104))) else (if q < 41449146 then (q == 41397071) else (if q < 41626957 then (q == 41449146) else (q == 41626957))))) else (if q < 42079220 then (if q < 41832022 then (if q < 41646376 then (q == 41627535) else (if q < 41778778 then (q == 41646376) else (q == 41778778))) else (if q < 41967577 then (q == 41832022) else (if q < 41970187 then (q == 41967577) else (q == 41970187)))) else (if q < 42374492 then (if q < 42081830 then (q == 42079220) else (if q < 42303659 then (q == 42081830) else (q == 42303659))) else (if q < 42411462 then (q == 42374492) else (if q < 42412361 then (q == 42411462) else (q == 42412361))))))))) else (if q < 50240608 then (if q < 46357004 then (if q < 44341483 then (if q < 43158997 then (if q < 42717722 then (if q < 42579557 then (if q < 42528280 then (q == 42470855) else (q == 42528280)) else (if q < 42639923 then (q == 42579557) else (if q < 42668602 then (q == 42639923) else (q == 42668602)))) else (if q < 42961264 then (if q < 42745891 then (q == 42717722) else (if q < 42810021 then (q == 42745891) else (q == 42810021))) else (if q < 42979965 then (q == 42961264) else (if q < 43051194 then (q == 42979965) else (q == 43051194))))) else (if q < 43710766 then (if q < 43415494 then (if q < 43226695 then (q == 43158997) else (if q < 43275815 then (q == 43226695) else (q == 43275815))) else (if q < 43416137 then (q == 43415494) else (if q < 43593948 then (q == 43416137) else (q == 43593948)))) else (if q < 44162130 then (if q < 43822409 then (q == 43710766) else (if q < 43974230 then (q == 43822409) else (q == 43974230))) else (if q < 44163029 then (q == 44162130) else (if q < 44165639 then (q == 44163029) else (q == 44165639)))))) else (if q < 45242806 then (if q < 44723732 then (if q < 44458301 then (if q < 44409181 then (q == 44341483) else (if q < 44427882 then (q == 44409181) else (q == 44427882))) else (if q < 44495271 then (q == 44458301) else (if q < 44606914 then (q == 44495271) else (q == 44606914)))) else (if q < 45174518 then (if q < 44946956 then (q == 44723732) else (if q < 45156716 then (q == 44946956) else (q == 45156716))) else (if q < 45175417 then (q == 45174518) else (if q < 45177420 then (q == 45175417) else (q == 45177420))))) else (if q < 45677757 then (if q < 45507659 then (if q < 45344616 then (q == 45242806) else (if q < 45505049 then (q == 45344616) else (q == 45505049))) else (if q < 45610047 then (q == 45507659) else (if q < 45628888 then (q == 45610047) else (q == 45628888)))) else (if q < 45924955 then (if q < 45789400 then (q == 45677757) else (if q < 45906218 then (q == 45789400) else (q == 45906218))) else (if q < 46189808 then (q == 45924955) else (if q < 46255194 then (q == 46189808) else (q == 46255194))))))) else (if q < 47956742 then (if q < 47141509 then (if q < 46690145 then (if q < 46425292 then (if q < 46357582 then (q == 46357004) else (if q < 46394873 then (q == 46357582) else (q == 46394873))) else (if q < 46622435 then (q == 46425292) else (if q < 46687535 then (q == 46622435) else (q == 46687535)))) else (if q < 46937343 then (if q < 46690723 then (q == 46690145) else (if q < 46792533 then (q == 46690723) else (q == 46792533))) else (if q < 46952966 then (q == 46937343) else (if q < 47033706 then (q == 46952966) else (q == 47033706))))) else (if q < 47524115 then (if q < 47369970 then (if q < 47142408 then (q == 47141509) else (if q < 47258327 then (q == 47142408) else (q == 47258327))) else (if q < 47372872 then (q == 47369970) else (if q < 47437680 then (q == 47372872) else (q == 47437680)))) else (if q < 47703111 then (if q < 47540068 then (q == 47524115) else (if q < 47700501 then (q == 47540068) else (q == 47700501))) else (if q < 47804921 then (q == 47703111) else (if q < 47873209 then (q == 47804921) else (q == 47873209)))))) else (if q < 48904334 then (if q < 48440813 then (if q < 48273617 then (if q < 48135452 then (q == 47956742) else (if q < 48156799 then (q == 48135452) else (q == 48156799))) else (if q < 48323995 then (q == 48273617) else (if q < 48385260 then (q == 48323995) else (q == 48385260)))) else (if q < 48706244 then (if q < 48552456 then (q == 48440813) else (if q < 48589426 then (q == 48552456) else (q == 48589426))) else (if q < 48882987 then (q == 48706244) else (if q < 48885597 then (q == 48882987) else (q == 48885597))))) else (if q < 49453779 then (if q < 49139228 then (if q < 48972032 then (q == 48904334) else (if q < 49021152 then (q == 48972032) else (q == 49021152))) else (if q < 49225318 then (q == 49139228) else (if q < 49336961 then (q == 49225318) else (q == 49336961)))) else (if q < 49888730 then (if q < 49719567 then (q == 49453779) else (if q < 49771912 then (q == 49719567) else (q == 49771912))) else (if q < 49907467 then (q == 49888730) else (if q < 50237706 then (q == 49907467) else (q == 50237706)))))))) else (if q < 56711234 then (if q < 52698303 then (if q < 51355384 then (if q < 50636265 then (if q < 50407804 then (if q < 50352251 then (q == 50240608) else (q == 50352251)) else (if q < 50469069 then (q == 50407804) else (if q < 50519447 then (q == 50469069) else (q == 50519447)))) else (if q < 50988143 then (if q < 50673235 then (q == 50636265) else (if q < 50919855 then (q == 50673235) else (q == 50919855))) else (if q < 51250386 then (q == 50988143) else (if q < 51252996 then (q == 51250386) else (q == 51252996))))) else (if q < 52000531 then (if q < 51683013 then (if q < 51420192 then (q == 51355384) else (if q < 51420770 then (q == 51420192) else (q == 51420770))) else (if q < 51685623 then (q == 51683013) else (if q < 51855721 then (q == 51685623) else (q == 51855721)))) else (if q < 52433158 then (if q < 52102919 then (q == 52000531) else (if q < 52367772 then (q == 52102919) else (q == 52367772))) else (if q < 52436060 then (q == 52433158) else (if q < 52603256 then (q == 52436060) else (q == 52603256)))))) else (if q < 54451581 then (if q < 53444939 then (if q < 52886846 then (if q < 52865499 then (q == 52698303) else (if q < 52868109 then (q == 52865499) else (q == 52868109))) else (if q < 53003664 then (q == 52886846) else (if q < 53115307 then (q == 53003664) else (q == 53115307)))) else (if q < 53615644 then (if q < 53445838 then (q == 53444939) else (if q < 53448448 then (q == 53445838) else (q == 53448448))) else (if q < 53702079 then (q == 53615644) else (if q < 54334763 then (q == 53702079) else (q == 54334763))))) else (if q < 55528748 then (if q < 54970655 then (if q < 54627425 then (q == 54451581) else (if q < 54892856 then (q == 54627425) else (q == 54892856))) else (if q < 55082298 then (q == 54970655) else (if q < 55199116 then (q == 55082298) else (q == 55199116)))) else (if q < 56075342 then (if q < 55640391 then (q == 55528748) else (if q < 55983043 then (q == 55640391) else (q == 55983043))) else (if q < 56418572 then (q == 56075342) else (if q < 56541136 then (q == 56418572) else (q == 56541136))))))) else (if q < 61274085 then (if q < 58736588 then (if q < 57723622 then (if q < 57166107 then (if q < 56822877 then (q == 56711234) else (if q < 56976665 then (q == 56822877) else (q == 56976665))) else (if q < 57428350 then (q == 57166107) else (if q < 57430960 then (q == 57428350) else (q == 57430960)))) else (if q < 58159151 then (if q < 57724200 then (q == 57723622) else (if q < 57989053 then (q == 57724200) else (q == 57989053))) else (if q < 58178495 then (q == 58159151) else (if q < 58508127 then (q == 58178495) else (q == 58508127))))) else (if q < 59919074 then (if q < 59190276 then (if q < 58906686 then (q == 58736588) else (if q < 59171539 then (q == 58906686) else (q == 59171539))) else (if q < 59622903 then (q == 59190276) else (if q < 59690613 then (q == 59622903) else (q == 59690613)))) else (if q < 60703579 then (if q < 59956044 then (q == 59919074) else (if q < 60638193 then (q == 59956044) else (q == 60638193))) else (if q < 60805389 then (q == 60703579) else (if q < 61138530 then (q == 60805389) else (q == 61138530)))))) else (if q < 64481925 then (if q < 62722002 then (if q < 61886065 then (if q < 61385728 then (q == 61274085) else (if q < 61706712 then (q == 61385728) else (q == 61706712))) else (if q < 62286473 then (q == 61886065) else (if q < 62719100 then (q == 62286473) else (q == 62719100)))) else (if q < 63734390 then (if q < 62889198 then (q == 62722002) else (if q < 63469537 then (q == 62889198) else (q == 63469537))) else (if q < 63901586 then (q == 63734390) else (if q < 64253464 then (q == 63901586) else (q == 64253464))))) else (if q < 67452049 then (if q < 65701381 then (if q < 64686091 then (q == 64481925) else (if q < 65368240 then (q == 64686091) else (q == 65368240))) else (if q < 65868577 then (q == 65701381) else (if q < 66448916 then (q == 65868577) else (q == 66448916)))) else (if q < 70989521 then (if q < 68464437 then (q == 67452049) else (if q < 70431428 then (q == 68464437) else (q == 70431428))) else (if q < 72172007 then (q == 70989521) else (if q < 76734858 then (q == 72172007) else (q == 76734858)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 252235976 21207529 hit4) (upCost.drop 0) 4 73577978 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 14) 2 76734858 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 14) 1 57202905 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 13) 2 76734858 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 76734858 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 76734858 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 13) 1 57502424 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 12) 2 76734858 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 76734858 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 76734858 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 12) 1 57993877 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 11) 2 76734858 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 76734858 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 76734858 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 11) 1 58539213 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 10) 2 76734858 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 76734858 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 76734858 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 10) 1 58733619 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 9) 2 76734858 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 76734858 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 76734858 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 9) 1 59806870 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 8) 2 76734858 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 76734858 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 76734858 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 8) 1 60042806 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 7) 2 76734858 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 76734858 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 76734858 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 7) 1 60537183 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 6) 2 76734858 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 76734858 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 76734858 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 6) 1 60795936 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 5) 2 76734858 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 76734858 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 76734858 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 5) 1 62520437 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 4) 2 76734858 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 76734858 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 76734858 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 4) 1 64565662 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 3) 2 76734858 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 76734858 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 76734858 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 3) 1 65325097 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 2) 2 76734858 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 76734858 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 76734858 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 2) 1 65720183 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 1) 2 76734858 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 76734858 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 76734858 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 1) 1 66542004 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 76734858 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 2 76734858 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 2 76734858 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 252235976 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 252235976 94785507 2 4 21207529 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10192854,11014675] : List ℕ).toFinset downCost.toFinset 2 11014675 21207529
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := SparseExchangePoints.answer
