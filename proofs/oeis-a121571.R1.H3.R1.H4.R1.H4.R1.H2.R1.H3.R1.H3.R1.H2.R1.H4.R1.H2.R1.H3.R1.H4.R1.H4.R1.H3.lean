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



private def downCost : List ℕ := [11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 250076143+96945340 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 47337253 then (if q < 41760011 then (if q < 39509006 then (if q < 38650471 then (if q < 38230895 then (if q < 38042352 then (if q < 37866544 then (if q < 37863642 then (q == 37813891) else (q == 37863642)) else (if q < 38033740 then (q == 37866544) else (q == 38033740))) else (if q < 38061089 then (if q < 38060872 then (q == 38042352) else (q == 38060872)) else (if q < 38063699 then (q == 38061089) else (if q < 38160062 then (q == 38063699) else (q == 38160062))))) else (if q < 38452724 then (if q < 38317330 then (if q < 38298593 then (q == 38230895) else (q == 38298593)) else (if q < 38382073 then (q == 38317330) else (if q < 38384683 then (q == 38382073) else (q == 38384683)))) else (if q < 38495823 then (if q < 38493716 then (q == 38452724) else (q == 38493716)) else (if q < 38496326 then (q == 38495823) else (if q < 38561426 then (q == 38496326) else (q == 38561426)))))) else (if q < 39046128 then (if q < 38817667 then (if q < 38718155 then (if q < 38666424 then (q == 38650471) else (q == 38666424)) else (if q < 38727760 then (q == 38718155) else (q == 38727760))) else (if q < 38878932 then (if q < 38826857 then (q == 38817667) else (q == 38826857)) else (if q < 38907597 then (q == 38878932) else (if q < 38928667 then (q == 38907597) else (q == 38928667))))) else (if q < 39243358 then (if q < 39083098 then (if q < 39066832 then (q == 39046128) else (q == 39066832)) else (if q < 39132218 then (q == 39083098) else (if q < 39160387 then (q == 39132218) else (q == 39160387)))) else (if q < 39397363 then (if q < 39394461 then (q == 39243358) else (q == 39394461)) else (if q < 39398006 then (q == 39397363) else (if q < 39465690 then (q == 39398006) else (q == 39465690))))))) else (if q < 40409751 then (if q < 39900641 then (if q < 39678812 then (if q < 39567169 then (if q < 39564559 then (q == 39509006) else (q == 39564559)) else (if q < 39676202 then (q == 39567169) else (q == 39676202))) else (if q < 39814367 then (if q < 39765247 then (q == 39678812) else (q == 39765247)) else (if q < 39829990 then (q == 39814367) else (if q < 39830633 then (q == 39829990) else (q == 39830633))))) else (if q < 40265584 then (if q < 40144898 then (if q < 40009343 then (q == 39900641) else (q == 40009343)) else (if q < 40147508 then (q == 40144898) else (if q < 40175677 then (q == 40147508) else (q == 40175677)))) else (if q < 40342873 then (if q < 40314704 then (q == 40265584) else (q == 40314704)) else (if q < 40393602 then (q == 40342873) else (if q < 40401139 then (q == 40393602) else (q == 40401139)))))) else (if q < 41013119 then (if q < 40648176 then (if q < 40576947 then (if q < 40512782 then (q == 40409751) else (q == 40512782)) else (if q < 40577525 then (q == 40576947) else (if q < 40580135 then (q == 40577525) else (q == 40580135)))) else (if q < 40845923 then (if q < 40842378 then (q == 40648176) else (q == 40842378)) else (if q < 40923212 then (q == 40845923) else (if q < 41012476 then (q == 40923212) else (q == 41012476))))) else (if q < 41413527 then (if q < 41157286 then (if q < 41033823 then (q == 41013119) else (q == 41033823)) else (if q < 41262284 then (q == 41157286) else (if q < 41361452 then (q == 41262284) else (q == 41361452)))) else (if q < 41591916 then (if q < 41589913 then (q == 41413527) else (q == 41589913)) else (if q < 41592815 then (q == 41591916) else (if q < 41610757 then (q == 41592815) else (q == 41610757)))))))) else (if q < 44241663 then (if q < 43015575 then (if q < 42376742 then (if q < 42024864 then (if q < 41781358 then (if q < 41762621 then (q == 41760011) else (q == 41762621)) else (if q < 41849056 then (q == 41781358) else (q == 41849056))) else (if q < 42043601 then (if q < 42043384 then (q == 42024864) else (q == 42043384)) else (if q < 42046211 then (q == 42043601) else (if q < 42339451 then (q == 42046211) else (q == 42339451))))) else (if q < 42772399 then (if q < 42596591 then (if q < 42543938 then (q == 42376742) else (q == 42543938)) else (if q < 42604304 then (q == 42596591) else (if q < 42605203 then (q == 42604304) else (q == 42605203)))) else (if q < 42793746 then (if q < 42774402 then (q == 42772399) else (q == 42774402)) else (if q < 42809369 then (q == 42793746) else (if q < 42861444 then (q == 42809369) else (q == 42861444)))))) else (if q < 43556904 then (if q < 43351839 then (if q < 43124277 then (if q < 43058674 then (q == 43015575) else (q == 43058674)) else (if q < 43225870 then (q == 43124277) else (if q < 43229275 then (q == 43225870) else (q == 43229275)))) else (if q < 43448202 then (if q < 43380518 then (q == 43351839) else (q == 43380518)) else (if q < 43491518 then (q == 43448202) else (if q < 43521937 then (q == 43491518) else (q == 43521937))))) else (if q < 43938611 then (if q < 43786790 then (if q < 43608979 then (q == 43556904) else (q == 43608979)) else (if q < 43787368 then (q == 43786790) else (if q < 43806209 then (q == 43787368) else (q == 43806209)))) else (if q < 44127410 then (if q < 43991855 then (q == 43938611) else (q == 43991855)) else (if q < 44130020 then (q == 44127410) else (if q < 44239053 then (q == 44130020) else (q == 44239053))))))) else (if q < 45575327 then (if q < 44828435 then (if q < 44572194 then (if q < 44534325 then (if q < 44463492 then (q == 44241663) else (q == 44463492)) else (if q < 44571295 then (q == 44534325) else (q == 44571295))) else (if q < 44688113 then (if q < 44630688 then (q == 44572194) else (q == 44630688)) else (if q < 44739390 then (q == 44688113) else (if q < 44799756 then (q == 44739390) else (q == 44799756))))) else (if q < 45139798 then (if q < 44905724 then (if q < 44877555 then (q == 44828435) else (q == 44877555)) else (if q < 44969854 then (q == 44905724) else (if q < 45121097 then (q == 44969854) else (q == 45121097)))) else (if q < 45318830 then (if q < 45211027 then (q == 45139798) else (q == 45211027)) else (if q < 45386528 then (q == 45318830) else (if q < 45435648 then (q == 45386528) else (q == 45435648)))))) else (if q < 46569014 then (if q < 46134063 then (if q < 45753781 then (if q < 45575970 then (q == 45575327) else (q == 45575970)) else (if q < 45870599 then (q == 45753781) else (if q < 45982242 then (q == 45870599) else (q == 45982242)))) else (if q < 46322862 then (if q < 46321963 then (q == 46134063) else (q == 46321963)) else (if q < 46325472 then (q == 46322862) else (if q < 46501316 then (q == 46325472) else (q == 46501316))))) else (if q < 46883565 then (if q < 46618134 then (if q < 46587715 then (q == 46569014) else (q == 46587715)) else (if q < 46655104 then (q == 46618134) else (if q < 46766747 then (q == 46655104) else (q == 46766747)))) else (if q < 47316549 then (if q < 47106789 then (q == 46883565) else (q == 47106789)) else (if q < 47334351 then (q == 47316549) else (if q < 47335250 then (q == 47334351) else (q == 47335250))))))))) else (if q < 54160364 then (if q < 50316632 then (if q < 48849978 then (if q < 48066051 then (if q < 47667492 then (if q < 47504449 then (if q < 47402639 then (q == 47337253) else (q == 47402639)) else (if q < 47664882 then (q == 47504449) else (q == 47664882))) else (if q < 47788721 then (if q < 47769880 then (q == 47667492) else (q == 47769880)) else (if q < 47837590 then (q == 47788721) else (if q < 47949233 then (q == 47837590) else (q == 47949233))))) else (if q < 48517415 then (if q < 48349641 then (if q < 48084788 then (q == 48066051) else (q == 48084788)) else (if q < 48415027 then (q == 48349641) else (if q < 48516837 then (q == 48415027) else (q == 48516837)))) else (if q < 48585125 then (if q < 48554706 then (q == 48517415) else (q == 48554706)) else (if q < 48782268 then (q == 48585125) else (if q < 48847368 then (q == 48782268) else (q == 48847368)))))) else (if q < 49532705 then (if q < 49193539 then (if q < 48952366 then (if q < 48850556 then (q == 48849978) else (q == 48850556)) else (if q < 49097176 then (q == 48952366) else (if q < 49112799 then (q == 49097176) else (q == 49112799)))) else (if q < 49302241 then (if q < 49301342 then (q == 49193539) else (q == 49301342)) else (if q < 49418160 then (q == 49302241) else (if q < 49529803 then (q == 49418160) else (q == 49529803))))) else (if q < 49862944 then (if q < 49683948 then (if q < 49597513 then (q == 49532705) else (q == 49597513)) else (if q < 49699901 then (q == 49683948) else (if q < 49860334 then (q == 49699901) else (q == 49860334)))) else (if q < 50033042 then (if q < 49964754 then (q == 49862944) else (q == 49964754)) else (if q < 50116575 then (q == 50033042) else (if q < 50295285 then (q == 50116575) else (q == 50295285))))))) else (if q < 52048563 then (if q < 51045430 then (if q < 50600646 then (if q < 50483828 then (if q < 50433450 then (q == 50316632) else (q == 50433450)) else (if q < 50545093 then (q == 50483828) else (q == 50545093))) else (if q < 50749259 then (if q < 50712289 then (q == 50600646) else (q == 50712289)) else (if q < 50866077 then (q == 50749259) else (if q < 51042820 then (q == 50866077) else (q == 51042820))))) else (if q < 51385151 then (if q < 51131865 then (if q < 51064167 then (q == 51045430) else (q == 51064167)) else (if q < 51180985 then (q == 51131865) else (if q < 51299061 then (q == 51180985) else (q == 51299061)))) else (if q < 51613612 then (if q < 51496794 then (q == 51385151) else (q == 51496794)) else (if q < 51879400 then (q == 51613612) else (if q < 51931745 then (q == 51879400) else (q == 51931745)))))) else (if q < 53079688 then (if q < 52567637 then (if q < 52397539 then (if q < 52067300 then (q == 52048563) else (q == 52067300)) else (if q < 52400441 then (q == 52397539) else (if q < 52512084 then (q == 52400441) else (q == 52512084)))) else (if q < 52679280 then (if q < 52628902 then (q == 52567637) else (q == 52628902)) else (if q < 52796098 then (q == 52679280) else (if q < 52833068 then (q == 52796098) else (q == 52833068))))) else (if q < 53580025 then (if q < 53410219 then (if q < 53147976 then (q == 53079688) else (q == 53147976)) else (if q < 53412829 then (q == 53410219) else (if q < 53515217 then (q == 53412829) else (q == 53515217)))) else (if q < 53842846 then (if q < 53580603 then (q == 53580025) else (q == 53580603)) else (if q < 53845456 then (q == 53842846) else (if q < 54015554 then (q == 53845456) else (q == 54015554)))))))) else (if q < 60318984 then (if q < 56787258 then (if q < 55046679 then (if q < 54595893 then (if q < 54527605 then (if q < 54262752 then (q == 54160364) else (q == 54262752)) else (if q < 54592991 then (q == 54527605) else (q == 54592991))) else (if q < 54858136 then (if q < 54763089 then (q == 54595893) else (q == 54763089)) else (if q < 55025332 then (q == 54858136) else (if q < 55027942 then (q == 55025332) else (q == 55027942))))) else (if q < 55608281 then (if q < 55275140 then (if q < 55163497 then (q == 55046679) else (q == 55163497)) else (if q < 55604772 then (q == 55275140) else (if q < 55605671 then (q == 55604772) else (q == 55605671)))) else (if q < 55861912 then (if q < 55775477 then (q == 55608281) else (q == 55775477)) else (if q < 56494596 then (q == 55861912) else (if q < 56611414 then (q == 56494596) else (q == 56611414)))))) else (if q < 58700969 then (if q < 57688581 then (if q < 57130488 then (if q < 57052689 then (q == 56787258) else (q == 57052689)) else (if q < 57242131 then (q == 57130488) else (if q < 57358949 then (q == 57242131) else (q == 57358949)))) else (if q < 58142876 then (if q < 57800224 then (q == 57688581) else (q == 57800224)) else (if q < 58235175 then (q == 58142876) else (if q < 58578405 then (q == 58235175) else (q == 58578405))))) else (if q < 59588183 then (if q < 58982710 then (if q < 58871067 then (q == 58700969) else (q == 58871067)) else (if q < 59136498 then (q == 58982710) else (if q < 59325940 then (q == 59136498) else (q == 59325940)))) else (if q < 59883455 then (if q < 59590793 then (q == 59588183) else (q == 59590793)) else (if q < 59884033 then (q == 59883455) else (if q < 60148886 then (q == 59884033) else (q == 60148886))))))) else (if q < 64446306 then (if q < 62078907 then (if q < 61066519 then (if q < 60667960 then (if q < 60338328 then (q == 60318984) else (q == 60338328)) else (if q < 60896421 then (q == 60667960) else (q == 60896421))) else (if q < 61350109 then (if q < 61331372 then (q == 61066519) else (q == 61331372)) else (if q < 61782736 then (q == 61350109) else (if q < 61850446 then (q == 61782736) else (q == 61850446))))) else (if q < 63298363 then (if q < 62798026 then (if q < 62115877 then (q == 62078907) else (q == 62115877)) else (if q < 62863412 then (q == 62798026) else (if q < 62965222 then (q == 62863412) else (q == 62965222)))) else (if q < 63545561 then (if q < 63433918 then (q == 63298363) else (q == 63433918)) else (if q < 63866545 then (q == 63545561) else (if q < 64045898 then (q == 63866545) else (q == 64045898)))))) else (if q < 67528073 then (if q < 65894223 then (if q < 64881835 then (if q < 64878933 then (q == 64446306) else (q == 64878933)) else (if q < 65049031 then (q == 64881835) else (if q < 65629370 then (q == 65049031) else (q == 65629370)))) else (if q < 66413297 then (if q < 66061419 then (q == 65894223) else (q == 66061419)) else (if q < 66641758 then (q == 66413297) else (if q < 66845924 then (q == 66641758) else (q == 66845924))))) else (if q < 70624270 then (if q < 68028410 then (if q < 67861214 then (q == 67528073) else (q == 67861214)) else (if q < 68608749 then (q == 68028410) else (if q < 69611882 then (q == 68608749) else (q == 69611882)))) else (if q < 73149354 then (if q < 72591261 then (q == 70624270) else (q == 72591261)) else (if q < 74331840 then (q == 73149354) else (if q < 78894691 then (q == 74331840) else (q == 78894691))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 250076143 37793378 hit4) (upCost.drop 0) 4 59151962 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 31) 3 78894691 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 31) 2 56505402 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 30) 3 78894691 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 31) 3 78894691 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 31) 3 78894691 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 30) 2 56527321 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 29) 3 78894691 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 30) 3 78894691 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 30) 3 78894691 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 29) 2 56539765 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 28) 3 78894691 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 29) 3 78894691 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 29) 3 78894691 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 28) 2 56583731 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 27) 3 78894691 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 28) 3 78894691 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 28) 3 78894691 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 27) 2 56619182 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 26) 3 78894691 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 27) 3 78894691 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 27) 3 78894691 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 26) 2 56682865 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 25) 3 78894691 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 26) 3 78894691 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 26) 3 78894691 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 25) 2 56790311 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 24) 3 78894691 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 25) 3 78894691 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 25) 3 78894691 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 24) 2 56855024 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 23) 3 78894691 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 24) 3 78894691 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 24) 3 78894691 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 23) 2 56890401 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 22) 3 78894691 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 23) 3 78894691 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 23) 3 78894691 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 22) 2 56967604 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 21) 3 78894691 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 22) 3 78894691 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 22) 3 78894691 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 21) 2 57009598 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 20) 3 78894691 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 21) 3 78894691 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 21) 3 78894691 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 20) 2 57100803 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 19) 3 78894691 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 20) 3 78894691 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 20) 3 78894691 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 19) 2 57505375 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 18) 3 78894691 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 19) 3 78894691 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 19) 3 78894691 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 18) 2 57648522 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 17) 3 78894691 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 18) 3 78894691 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 18) 3 78894691 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 17) 2 57889253 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 16) 3 78894691 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 17) 3 78894691 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 17) 3 78894691 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 16) 2 57976860 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 15) 3 78894691 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 16) 3 78894691 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 16) 3 78894691 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 15) 2 58475124 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 14) 3 78894691 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 15) 3 78894691 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 15) 3 78894691 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 14) 2 58587629 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 13) 3 78894691 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 14) 3 78894691 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 14) 3 78894691 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 13) 2 58952994 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 12) 3 78894691 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 13) 3 78894691 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 13) 3 78894691 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 12) 2 59362738 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 11) 3 78894691 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 3 78894691 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 3 78894691 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 12) 2 59662257 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 12) 1 40130304 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 11) 2 59662257 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 59662257 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 59662257 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 10) 3 78894691 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 3 78894691 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 3 78894691 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 12) 2 60153710 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 12) 1 40621757 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 11) 2 60153710 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 60153710 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 60153710 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 11) 1 40921276 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 10) 2 60153710 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 60153710 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 60153710 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 9) 3 78894691 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 3 78894691 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 3 78894691 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 12) 2 60699046 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 12) 1 41167093 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 11) 2 60699046 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 60699046 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 60699046 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 11) 1 41466612 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 10) 2 60699046 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 60699046 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 60699046 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 10) 1 41958065 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 9) 2 60699046 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 60699046 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 60699046 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 8) 3 78894691 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 3 78894691 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 3 78894691 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 12) 2 60893452 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 12) 1 41361499 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 11) 2 60893452 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 60893452 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 60893452 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 11) 1 41661018 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 10) 2 60893452 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 60893452 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 60893452 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 10) 1 42152471 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 9) 2 60893452 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 60893452 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 60893452 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 9) 1 42697807 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 8) 2 60893452 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 60893452 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 60893452 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 7) 3 78894691 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 3 78894691 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 3 78894691 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 12) 2 61966703 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 12) 1 42434750 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 11) 2 61966703 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 61966703 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 61966703 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 11) 1 42734269 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 10) 2 61966703 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 61966703 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 61966703 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 10) 1 43225722 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 9) 2 61966703 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 61966703 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 61966703 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 9) 1 43771058 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 8) 2 61966703 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 61966703 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 61966703 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 8) 1 43965464 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 7) 2 61966703 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 61966703 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 61966703 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 6) 3 78894691 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 3 78894691 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 3 78894691 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 12) 2 62202639 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 12) 1 42670686 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 11) 2 62202639 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 62202639 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 62202639 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 11) 1 42970205 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 10) 2 62202639 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 62202639 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 62202639 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 10) 1 43461658 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 9) 2 62202639 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 62202639 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 62202639 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 9) 1 44006994 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 8) 2 62202639 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 62202639 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 62202639 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 8) 1 44201400 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 7) 2 62202639 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 62202639 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 62202639 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 7) 1 45274651 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 6) 2 62202639 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 62202639 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 62202639 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 5) 3 78894691 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 3 78894691 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 3 78894691 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 12) 2 62697016 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 12) 1 43165063 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 11) 2 62697016 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 62697016 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 62697016 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 11) 1 43464582 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 10) 2 62697016 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 62697016 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 62697016 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 10) 1 43956035 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 9) 2 62697016 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 62697016 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 62697016 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 9) 1 44501371 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 8) 2 62697016 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 62697016 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 62697016 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 8) 1 44695777 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 7) 2 62697016 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 62697016 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 62697016 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 7) 1 45769028 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 6) 2 62697016 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 62697016 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 62697016 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 6) 1 46004964 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 5) 2 62697016 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 62697016 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 62697016 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 4) 3 78894691 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 3 78894691 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 3 78894691 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 12) 2 62955769 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 12) 1 43423816 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 11) 2 62955769 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 62955769 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 62955769 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 11) 1 43723335 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 10) 2 62955769 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 62955769 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 62955769 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 10) 1 44214788 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 9) 2 62955769 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 62955769 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 62955769 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 9) 1 44760124 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 8) 2 62955769 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 62955769 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 62955769 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 8) 1 44954530 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 7) 2 62955769 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 62955769 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 62955769 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 7) 1 46027781 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 6) 2 62955769 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 62955769 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 62955769 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 6) 1 46263717 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 5) 2 62955769 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 62955769 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 62955769 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 5) 1 46758094 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 4) 2 62955769 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 62955769 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 62955769 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 3) 3 78894691 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 3 78894691 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 3 78894691 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 12) 2 64680270 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 12) 1 45148317 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 11) 2 64680270 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 64680270 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 64680270 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 11) 1 45447836 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 10) 2 64680270 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 64680270 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 64680270 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 10) 1 45939289 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 9) 2 64680270 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 64680270 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 64680270 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 9) 1 46484625 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 8) 2 64680270 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 64680270 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 64680270 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 8) 1 46679031 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 7) 2 64680270 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 64680270 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 64680270 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 7) 1 47752282 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 6) 2 64680270 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 64680270 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 64680270 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 6) 1 47988218 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 5) 2 64680270 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 64680270 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 64680270 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 5) 1 48482595 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 4) 2 64680270 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 64680270 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 64680270 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 4) 1 48741348 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 3) 2 64680270 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 2 64680270 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 2 64680270 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 2) 3 78894691 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 3) 3 78894691 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 3) 3 78894691 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 12) 2 66725495 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 12) 1 47193542 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 11) 2 66725495 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 66725495 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 66725495 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 11) 1 47493061 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 10) 2 66725495 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 66725495 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 66725495 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 10) 1 47984514 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 9) 2 66725495 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 66725495 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 66725495 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 9) 1 48529850 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 8) 2 66725495 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 66725495 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 66725495 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 8) 1 48724256 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 7) 2 66725495 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 66725495 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 66725495 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 7) 1 49797507 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 6) 2 66725495 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 66725495 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 66725495 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 6) 1 50033443 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 5) 2 66725495 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 66725495 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 66725495 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 5) 1 50527820 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 4) 2 66725495 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 66725495 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 66725495 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 4) 1 50786573 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 3) 2 66725495 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 2 66725495 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 2 66725495 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 3) 1 52511074 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 2) 2 66725495 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 3) 2 66725495 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 3) 2 66725495 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 1) 3 78894691 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 2) 3 78894691 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 2) 3 78894691 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 12) 2 67484930 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 12) 1 47952977 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 11) 2 67484930 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 67484930 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 67484930 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 11) 1 48252496 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 10) 2 67484930 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 67484930 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 67484930 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 10) 1 48743949 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 9) 2 67484930 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 67484930 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 67484930 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 9) 1 49289285 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 8) 2 67484930 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 67484930 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 67484930 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 8) 1 49483691 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 7) 2 67484930 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 67484930 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 67484930 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 7) 1 50556942 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 6) 2 67484930 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 67484930 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 67484930 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 6) 1 50792878 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 5) 2 67484930 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 67484930 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 67484930 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 5) 1 51287255 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 4) 2 67484930 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 67484930 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 67484930 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 4) 1 51546008 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 3) 2 67484930 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 2 67484930 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 2 67484930 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 3) 1 53270509 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 2) 2 67484930 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 3) 2 67484930 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 3) 2 67484930 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 2) 1 55315734 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 1) 2 67484930 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 2) 2 67484930 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 2) 2 67484930 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 78894691 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 1) 3 78894691 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 1) 3 78894691 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250076143 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250076143 96945340 3 4 37793378 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11409761,12169196,14214421] : List ℕ).toFinset downCost.toFinset 3 14214421 37793378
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := SparseExchangePoints.answer
