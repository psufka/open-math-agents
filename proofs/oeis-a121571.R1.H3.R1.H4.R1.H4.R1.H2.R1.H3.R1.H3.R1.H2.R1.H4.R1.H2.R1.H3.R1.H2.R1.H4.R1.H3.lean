import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 249910431+97111052 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 34185622 then (if q < 27514308 then (if q < 24877714 then (if q < 23633606 then (if q < 23115175 then (if q < 22765811 then (if q < 22561044 then (if q < 22472571 then (if q < 22451763 then (q == 22451120) else (if q < 22469961 then (q == 22451763) else (q == 22469961))) else (if q < 22513217 then (q == 22472571) else (if q < 22521771 then (q == 22513217) else (q == 22521771)))) else (if q < 22630473 then (if q < 22563946 then (q == 22561044) else (if q < 22568581 then (q == 22563946) else (q == 22568581))) else (if q < 22731142 then (q == 22630473) else (if q < 22747291 then (q == 22731142) else (q == 22747291))))) else (if q < 22964003 then (if q < 22865001 then (if q < 22796807 then (q == 22765811) else (if q < 22862193 then (q == 22796807) else (q == 22862193))) else (if q < 22886714 then (q == 22865001) else (if q < 22937323 then (q == 22886714) else (q == 22937323)))) else (if q < 23003532 then (if q < 22976644 then (q == 22964003) else (if q < 22995995 then (q == 22976644) else (q == 22995995))) else (if q < 23030664 then (if q < 23014732 then (q == 23003532) else (q == 23014732)) else (if q < 23093462 then (q == 23030664) else (q == 23093462)))))) else (if q < 23423094 then (if q < 23229434 then (if q < 23200762 then (if q < 23147443 then (q == 23115175) else (if q < 23198655 then (q == 23147443) else (q == 23198655))) else (if q < 23201265 then (q == 23200762) else (if q < 23220106 then (q == 23201265) else (q == 23220106)))) else (if q < 23312405 then (if q < 23269306 then (q == 23229434) else (if q < 23297144 then (q == 23269306) else (q == 23297144))) else (if q < 23347873 then (q == 23312405) else (if q < 23369950 then (q == 23347873) else (q == 23369950))))) else (if q < 23525605 then (if q < 23463508 then (if q < 23440105 then (q == 23423094) else (if q < 23445706 then (q == 23440105) else (q == 23445706))) else (if q < 23467053 then (q == 23463508) else (if q < 23515069 then (q == 23467053) else (q == 23515069)))) else (if q < 23544342 then (if q < 23531796 then (q == 23525605) else (if q < 23534737 then (q == 23531796) else (q == 23534737))) else (if q < 23583871 then (if q < 23576334 then (q == 23544342) else (q == 23576334)) else (if q < 23612536 then (q == 23583871) else (q == 23612536))))))) else (if q < 24213945 then (if q < 23877389 then (if q < 23778199 then (if q < 23705536 then (if q < 23634249 then (q == 23633606) else (if q < 23655635 then (q == 23634249) else (q == 23655635))) else (if q < 23743530 then (q == 23705536) else (if q < 23751067 then (q == 23743530) else (q == 23751067)))) else (if q < 23799211 then (if q < 23780500 then (q == 23778199) else (if q < 23788037 then (q == 23780500) else (q == 23788037))) else (if q < 23865326 then (q == 23799211) else (if q < 23874779 then (q == 23865326) else (q == 23874779))))) else (if q < 24016498 then (if q < 23917878 then (if q < 23894978 then (q == 23877389) else (if q < 23899680 then (q == 23894978) else (q == 23899680))) else (if q < 23948297 then (q == 23917878) else (if q < 23976969 then (q == 23948297) else (q == 23976969)))) else (if q < 24170629 then (if q < 24044679 then (q == 24016498) else (if q < 24095408 then (q == 24044679) else (q == 24095408))) else (if q < 24213150 then (if q < 24211043 then (q == 24170629) else (q == 24211043)) else (if q < 24213728 then (q == 24213150) else (q == 24213728)))))) else (if q < 24544184 then (if q < 24435482 then (if q < 24383751 then (if q < 24310110 then (q == 24213945) else (if q < 24381141 then (q == 24310110) else (q == 24381141))) else (if q < 24385240 then (q == 24383751) else (if q < 24411920 then (q == 24385240) else (q == 24411920)))) else (if q < 24470186 then (if q < 24453071 then (q == 24435482) else (if q < 24462649 then (q == 24453071) else (q == 24462649))) else (if q < 24528035 then (q == 24470186) else (if q < 24535572 then (q == 24528035) else (q == 24535572))))) else (if q < 24664514 then (if q < 24624924 then (if q < 24552436 then (q == 24544184) else (if q < 24605580 then (q == 24552436) else (q == 24605580))) else (if q < 24645994 then (q == 24624924) else (if q < 24646572 then (q == 24645994) else (q == 24646572)))) else (if q < 24714282 then (if q < 24665413 then (q == 24664514) else (if q < 24668023 then (q == 24665413) else (q == 24668023))) else (if q < 24797815 then (if q < 24717223 then (q == 24714282) else (q == 24717223)) else (if q < 24800425 then (q == 24797815) else (q == 24800425)))))))) else (if q < 26060778 then (if q < 25430499 then (if q < 25132775 then (if q < 24992259 then (if q < 24960685 then (if q < 24880616 then (q == 24877714) else (if q < 24888022 then (q == 24880616) else (q == 24888022))) else (if q < 24962986 then (q == 24960685) else (if q < 24970523 then (q == 24962986) else (q == 24970523)))) else (if q < 25060453 then (if q < 24997655 then (q == 24992259) else (if q < 25047812 then (q == 24997655) else (q == 25047812))) else (if q < 25082166 then (q == 25060453) else (if q < 25098541 then (q == 25082166) else (q == 25098541))))) else (if q < 25226116 then (if q < 25198984 then (if q < 25159455 then (q == 25132775) else (if q < 25183017 then (q == 25159455) else (q == 25183017))) else (if q < 25210184 then (q == 25198984) else (if q < 25217721 then (q == 25210184) else (q == 25217721)))) else (if q < 25322696 then (if q < 25226333 then (q == 25226116) else (if q < 25313243 then (q == 25226333) else (q == 25313243))) else (if q < 25393529 then (if q < 25353115 then (q == 25322696) else (q == 25353115)) else (if q < 25396214 then (q == 25393529) else (q == 25396214)))))) else (if q < 25679804 then (if q < 25550862 then (if q < 25543325 then (if q < 25482574 then (q == 25430499) else (if q < 25492596 then (q == 25482574) else (q == 25492596))) else (if q < 25547317 then (q == 25543325) else (if q < 25547960 then (q == 25547317) else (q == 25547960)))) else (if q < 25628151 then (if q < 25617968 then (q == 25550862) else (if q < 25618546 then (q == 25617968) else (q == 25618546))) else (if q < 25635557 then (q == 25628151) else (if q < 25658960 then (q == 25635557) else (q == 25658960))))) else (if q < 25829058 then (if q < 25726670 then (if q < 25710521 then (q == 25679804) else (if q < 25718058 then (q == 25710521) else (q == 25718058))) else (if q < 25745190 then (q == 25726670) else (if q < 25813105 then (q == 25745190) else (q == 25813105)))) else (if q < 25980301 then (if q < 25847000 then (q == 25829058) else (if q < 25893004 then (q == 25847000) else (q == 25893004))) else (if q < 25983489 then (if q < 25982911 then (q == 25980301) else (q == 25982911)) else (if q < 26060200 then (q == 25983489) else (q == 26060200))))))) else (if q < 26730446 then (if q < 26365503 then (if q < 26178034 then (if q < 26072841 then (if q < 26069332 then (q == 26060778) else (if q < 26070231 then (q == 26069332) else (q == 26070231))) else (if q < 26110929 then (q == 26072841) else (if q < 26112431 then (q == 26110929) else (q == 26112431)))) else (if q < 26245732 then (if q < 26180141 then (q == 26178034) else (if q < 26230109 then (q == 26180141) else (q == 26230109))) else (if q < 26294852 then (q == 26245732) else (if q < 26325631 then (q == 26294852) else (q == 26325631))))) else (if q < 26560640 then (if q < 26427339 then (if q < 26402473 then (q == 26365503) else (if q < 26408602 then (q == 26402473) else (q == 26408602))) else (if q < 26495729 then (q == 26427339) else (if q < 26546458 then (q == 26495729) else (q == 26546458)))) else (if q < 26630934 then (if q < 26563250 then (q == 26560640) else (if q < 26612985 then (q == 26563250) else (q == 26612985))) else (if q < 26665638 then (if q < 26640539 then (q == 26630934) else (q == 26640539)) else (if q < 26729803 then (q == 26665638) else (q == 26729803)))))) else (if q < 27165975 then (if q < 26927676 then (if q < 26841446 then (if q < 26748323 then (q == 26730446) else (if q < 26801032 then (q == 26748323) else (q == 26801032))) else (if q < 26844705 then (q == 26841446) else (if q < 26859966 then (q == 26844705) else (q == 26859966)))) else (if q < 27073166 then (if q < 26993267 then (q == 26927676) else (if q < 26995877 then (q == 26993267) else (q == 26995877))) else (if q < 27084622 then (if q < 27076068 then (q == 27073166) else (q == 27076068)) else (if q < 27150008 then (q == 27084622) else (q == 27150008))))) else (if q < 27294917 then (if q < 27243264 then (if q < 27193107 then (q == 27165975) else (if q < 27193324 then (q == 27193107) else (q == 27193324))) else (if q < 27251818 then (q == 27243264) else (if q < 27293993 then (q == 27251818) else (q == 27293993)))) else (if q < 27428218 then (if q < 27310142 then (q == 27294917) else (if q < 27360520 then (q == 27310142) else (q == 27360520))) else (if q < 27477338 then (if q < 27449565 then (q == 27428218) else (q == 27449565)) else (if q < 27508117 then (q == 27477338) else (q == 27508117))))))))) else (if q < 30289521 then (if q < 28943775 then (if q < 28178363 then (if q < 27832157 then (if q < 27625951 then (if q < 27558846 then (if q < 27517249 then (q == 27514308) else (if q < 27526854 then (q == 27517249) else (q == 27526854))) else (if q < 27566383 then (q == 27558846) else (if q < 27584959 then (q == 27566383) else (q == 27584959)))) else (if q < 27760711 then (if q < 27678026 then (q == 27625951) else (if q < 27742769 then (q == 27678026) else (q == 27742769))) else (if q < 27763613 then (q == 27760711) else (if q < 27813420 then (q == 27763613) else (q == 27813420))))) else (if q < 28008557 then (if q < 27930809 then (if q < 27859995 then (q == 27832157) else (if q < 27875256 then (q == 27859995) else (q == 27875256))) else (if q < 28002956 then (q == 27930809) else (if q < 28007658 then (q == 28002956) else (q == 28007658)))) else (if q < 28077920 then (if q < 28027191 then (q == 28008557) else (if q < 28042452 then (q == 28027191) else (q == 28042452))) else (if q < 28153141 then (if q < 28088456 then (q == 28077920) else (q == 28088456)) else (if q < 28175753 then (q == 28153141) else (q == 28175753)))))) else (if q < 28435583 then (if q < 28264784 then (if q < 28197100 then (if q < 28196240 then (q == 28178363) else (if q < 28196457 then (q == 28196240) else (q == 28196457))) else (if q < 28255652 then (q == 28197100) else (if q < 28261843 then (q == 28255652) else (q == 28261843)))) else (if q < 28313918 then (if q < 28292622 then (q == 28264784) else (if q < 28306381 then (q == 28292622) else (q == 28306381))) else (if q < 28332494 then (q == 28313918) else (if q < 28375593 then (q == 28332494) else (q == 28375593))))) else (if q < 28696794 then (if q < 28597925 then (if q < 28511148 then (q == 28435583) else (if q < 28526696 then (q == 28511148) else (q == 28526696))) else (if q < 28607530 then (q == 28597925) else (if q < 28636013 then (q == 28607530) else (q == 28636013)))) else (if q < 28776001 then (if q < 28699735 then (q == 28696794) else (if q < 28755193 then (q == 28699735) else (q == 28755193))) else (if q < 28925255 then (if q < 28808437 then (q == 28776001) else (q == 28808437)) else (if q < 28943197 then (q == 28925255) else (q == 28943197))))))) else (if q < 29610663 then (if q < 29277133 then (if q < 29165529 then (if q < 28974771 then (if q < 28943992 then (q == 28943775) else (if q < 28946602 then (q == 28943992) else (q == 28946602))) else (if q < 29040157 then (q == 28974771) else (if q < 29115287 then (q == 29040157) else (q == 29115287)))) else (if q < 29208628 then (if q < 29168431 then (q == 29165529) else (if q < 29190144 then (q == 29168431) else (q == 29190144))) else (if q < 29208845 then (q == 29208628) else (if q < 29274231 then (q == 29208845) else (q == 29274231))))) else (if q < 29450873 then (if q < 29378726 then (if q < 29280074 then (q == 29277133) else (if q < 29335627 then (q == 29280074) else (q == 29335627))) else (if q < 29444329 then (q == 29378726) else (if q < 29447270 then (q == 29444329) else (q == 29447270)))) else (if q < 29523536 then (if q < 29475108 then (q == 29450873) else (if q < 29504695 then (q == 29475108) else (q == 29504695))) else (if q < 29533374 then (if q < 29525837 then (q == 29523536) else (q == 29525837)) else (if q < 29601058 then (q == 29533374) else (q == 29601058)))))) else (if q < 29956163 then (if q < 29727702 then (if q < 29709182 then (if q < 29618069 then (q == 29610663) else (if q < 29645017 then (q == 29618069) else (q == 29645017))) else (if q < 29709760 then (q == 29709182) else (if q < 29722306 then (q == 29709760) else (q == 29722306)))) else (if q < 29818499 then (if q < 29761835 then (q == 29727702) else (if q < 29780411 then (q == 29761835) else (q == 29780411))) else (if q < 29915966 then (q == 29818499) else (if q < 29937679 then (q == 29915966) else (q == 29937679))))) else (if q < 30126261 then (if q < 30055447 then (if q < 29956380 then (q == 29956163) else (if q < 29959065 then (q == 29956380) else (q == 29959065))) else (if q < 30083930 then (q == 30055447) else (if q < 30091467 then (q == 30083930) else (q == 30091467)))) else (if q < 30203110 then (if q < 30180819 then (q == 30126261) else (if q < 30198408 then (q == 30180819) else (q == 30198408))) else (if q < 30273372 then (if q < 30222643 then (q == 30203110) else (q == 30222643)) else (if q < 30280909 then (q == 30273372) else (q == 30280909)))))))) else (if q < 32021488 then (if q < 31175619 then (if q < 30722148 then (if q < 30456717 then (if q < 30391114 then (if q < 30348015 then (q == 30289521) else (if q < 30348593 then (q == 30348015) else (q == 30348593))) else (if q < 30391909 then (q == 30391114) else (if q < 30409851 then (q == 30391909) else (q == 30409851)))) else (if q < 30613446 then (if q < 30543152 then (q == 30456717) else (if q < 30545762 then (q == 30543152) else (q == 30545762))) else (if q < 30623051 then (q == 30613446) else (if q < 30687181 then (q == 30623051) else (q == 30687181))))) else (if q < 30910188 then (if q < 30831465 then (if q < 30742992 then (q == 30722148) else (if q < 30783544 then (q == 30742992) else (q == 30783544))) else (if q < 30839002 then (q == 30831465) else (if q < 30892246 then (q == 30839002) else (q == 30892246)))) else (if q < 31058580 then (if q < 30928354 then (q == 30910188) else (if q < 30971453 then (q == 30928354) else (q == 30971453))) else (if q < 31132520 then (if q < 31103855 then (q == 31058580) else (q == 31103855)) else (if q < 31138649 then (q == 31132520) else (q == 31138649)))))) else (if q < 31531079 then (if q < 31360981 then (if q < 31273953 then (if q < 31175836 then (q == 31175619) else (if q < 31266416 then (q == 31175836) else (q == 31266416))) else (if q < 31292654 then (q == 31273953) else (if q < 31293297 then (q == 31292654) else (q == 31293297)))) else (if q < 31404297 then (if q < 31363883 then (q == 31360981) else (if q < 31385596 then (q == 31363883) else (q == 31385596))) else (if q < 31471686 then (q == 31404297) else (if q < 31490527 then (q == 31471686) else (q == 31490527))))) else (if q < 31851390 then (if q < 31795932 then (if q < 31728826 then (q == 31531079) else (if q < 31733929 then (q == 31728826) else (q == 31733929))) else (if q < 31806115 then (q == 31795932) else (if q < 31814669 then (q == 31806115) else (q == 31814669)))) else (if q < 31923154 then (if q < 31857768 then (q == 31851390) else (if q < 31904634 then (q == 31857768) else (q == 31904634))) else (if q < 31991069 then (if q < 31923371 then (q == 31923154) else (q == 31923371)) else (if q < 32013951 then (q == 31991069) else (q == 32013951))))))) else (if q < 33070846 then (if q < 32543467 then (if q < 32315006 then (if q < 32147810 then (if q < 32040189 then (q == 32021488) else (if q < 32070968 then (q == 32040189) else (q == 32070968))) else (if q < 32286341 then (q == 32147810) else (if q < 32286919 then (q == 32286341) else (q == 32286919)))) else (if q < 32481464 then (if q < 32358105 then (q == 32315006) else (if q < 32376271 then (q == 32358105) else (q == 32376271))) else (if q < 32484074 then (q == 32481464) else (if q < 32493660 then (q == 32484074) else (q == 32493660))))) else (if q < 32738604 then (if q < 32605303 then (if q < 32580437 then (q == 32543467) else (if q < 32590042 then (q == 32580437) else (q == 32590042))) else (if q < 32654172 then (q == 32605303) else (if q < 32737705 then (q == 32654172) else (q == 32737705)))) else (if q < 32895345 then (if q < 32741214 then (q == 32738604) else (if q < 32818503 then (q == 32741214) else (q == 32818503))) else (if q < 32938444 then (if q < 32916415 then (q == 32895345) else (q == 32916415)) else (if q < 33033876 then (q == 32938444) else (q == 33033876)))))) else (if q < 33666560 then (if q < 33327972 then (if q < 33259645 then (if q < 33105640 then (q == 33070846) else (if q < 33148135 then (q == 33105640) else (q == 33148135))) else (if q < 33262586 then (q == 33259645) else (if q < 33299307 then (q == 33262586) else (q == 33299307)))) else (if q < 33487207 then (if q < 33371288 then (q == 33327972) else (if q < 33469405 then (q == 33371288) else (q == 33469405))) else (if q < 33506048 then (if q < 33488106 then (q == 33487207) else (q == 33488106)) else (if q < 33663950 then (q == 33506048) else (q == 33663950))))) else (if q < 33920191 then (if q < 33817738 then (if q < 33752995 then (q == 33666560) else (if q < 33762923 then (q == 33752995) else (q == 33762923))) else (if q < 33818381 then (q == 33817738) else (if q < 33898478 then (q == 33818381) else (q == 33898478)))) else (if q < 34007180 then (if q < 33929381 then (q == 33920191) else (if q < 33941577 then (q == 33929381) else (q == 33941577))) else (if q < 34037959 then (if q < 34010121 then (q == 34007180) else (q == 34010121)) else (if q < 34180920 then (q == 34037959) else (q == 34180920)))))))))) else (if q < 43971921 then (if q < 38396607 then (if q < 36093930 then (if q < 35111867 then (if q < 34596052 then (if q < 34381350 then (if q < 34272033 then (if q < 34234742 then (q == 34185622) else (if q < 34253332 then (q == 34234742) else (q == 34253332))) else (if q < 34330621 then (q == 34272033) else (if q < 34343262 then (q == 34330621) else (q == 34343262)))) else (if q < 34510458 then (if q < 34481793 then (q == 34381350) else (if q < 34500530 then (q == 34481793) else (q == 34500530))) else (if q < 34565273 then (q == 34510458) else (if q < 34567883 then (q == 34565273) else (q == 34567883))))) else (if q < 34830126 then (if q < 34785494 then (if q < 34669693 then (q == 34596052) else (if q < 34689112 then (q == 34669693) else (q == 34689112))) else (if q < 34813977 then (q == 34785494) else (if q < 34821514 then (q == 34813977) else (q == 34821514)))) else (if q < 34953965 then (if q < 34910866 then (q == 34830126) else (if q < 34933157 then (q == 34910866) else (q == 34933157))) else (if q < 35000867 then (if q < 35000224 then (q == 34953965) else (q == 35000224)) else (if q < 35019568 then (q == 35000867) else (q == 35019568)))))) else (if q < 35701500 then (if q < 35417228 then (if q < 35343587 then (if q < 35250032 then (q == 35111867) else (if q < 35266298 then (q == 35250032) else (q == 35266298))) else (if q < 35346395 then (q == 35343587) else (if q < 35368108 then (q == 35346395) else (q == 35368108)))) else (if q < 35473039 then (if q < 35454198 then (q == 35417228) else (if q < 35455097 then (q == 35454198) else (q == 35455097))) else (if q < 35577661 then (q == 35473039) else (if q < 35682659 then (q == 35577661) else (q == 35682659))))) else (if q < 35836804 then (if q < 35778538 then (if q < 35747759 then (q == 35701500) else (if q < 35750369 then (q == 35747759) else (q == 35750369))) else (if q < 35829267 then (q == 35778538) else (if q < 35833902 then (q == 35829267) else (q == 35833902)))) else (if q < 36004000 then (if q < 35948447 then (q == 35836804) else (if q < 35996463 then (q == 35948447) else (q == 35996463))) else (if q < 36013190 then (if q < 36012612 then (q == 36004000) else (q == 36012612)) else (if q < 36031132 then (q == 36013190) else (q == 36031132))))))) else (if q < 37214121 then (if q < 36636684 then (if q < 36463976 then (if q < 36269431 then (if q < 36115643 then (q == 36093930) else (if q < 36201733 then (q == 36115643) else (q == 36201733))) else (if q < 36358783 then (q == 36269431) else (if q < 36448784 then (q == 36358783) else (q == 36448784)))) else (if q < 36526073 then (if q < 36466586 then (q == 36463976) else (if q < 36467485 then (q == 36466586) else (q == 36467485))) else (if q < 36576802 then (q == 36526073) else (if q < 36584339 then (q == 36576802) else (q == 36584339))))) else (if q < 36920956 then (if q < 36849192 then (if q < 36760147 then (q == 36636684) else (if q < 36797117 then (q == 36760147) else (q == 36797117))) else (if q < 36865145 then (q == 36849192) else (if q < 36877857 then (q == 36865145) else (q == 36877857)))) else (if q < 37025578 then (if q < 37016388 then (q == 36920956) else (if q < 37016966 then (q == 37016388) else (q == 37016966))) else (if q < 37195676 then (if q < 37106318 then (q == 37025578) else (q == 37106318)) else (if q < 37213618 then (q == 37195676) else (q == 37213618)))))) else (if q < 37649650 then (if q < 37479049 then (if q < 37384219 then (if q < 37217023 then (q == 37214121) else (if q < 37281819 then (q == 37217023) else (q == 37281819))) else (if q < 37435950 then (q == 37384219) else (if q < 37451917 then (q == 37435950) else (q == 37451917)))) else (if q < 37596727 then (if q < 37479266 then (q == 37479049) else (if q < 37544652 then (q == 37479266) else (q == 37544652))) else (if q < 37646462 then (q == 37596727) else (if q < 37649072 then (q == 37646462) else (q == 37649072))))) else (if q < 38032256 then (if q < 37911893 then (if q < 37668491 then (q == 37649650) else (if q < 37800893 then (q == 37668491) else (q == 37800893))) else (if q < 37979603 then (q == 37911893) else (if q < 38029354 then (q == 37979603) else (q == 38029354)))) else (if q < 38226584 then (if q < 38199452 then (q == 38032256) else (if q < 38208064 then (q == 38199452) else (q == 38208064))) else (if q < 38229411 then (if q < 38226801 then (q == 38226584) else (q == 38226801)) else (if q < 38325774 then (q == 38229411) else (q == 38325774)))))))) else (if q < 40742659 then (if q < 39560173 then (if q < 38883867 then (if q < 38659428 then (if q < 38547785 then (if q < 38464305 then (q == 38396607) else (if q < 38483042 then (q == 38464305) else (q == 38483042))) else (if q < 38550395 then (q == 38547785) else (if q < 38618436 then (q == 38550395) else (q == 38618436)))) else (if q < 38727138 then (if q < 38661535 then (q == 38659428) else (if q < 38662038 then (q == 38661535) else (q == 38662038))) else (if q < 38816183 then (q == 38727138) else (if q < 38832136 then (q == 38816183) else (q == 38832136))))) else (if q < 39094379 then (if q < 38992569 then (if q < 38893472 then (q == 38883867) else (if q < 38983379 then (q == 38893472) else (q == 38983379))) else (if q < 39044644 then (q == 38992569) else (if q < 39073309 then (q == 39044644) else (q == 39073309)))) else (if q < 39248810 then (if q < 39211840 then (q == 39094379) else (if q < 39232544 then (q == 39211840) else (q == 39232544))) else (if q < 39326099 then (if q < 39297930 then (q == 39248810) else (q == 39297930)) else (if q < 39409070 then (q == 39326099) else (q == 39409070)))))) else (if q < 39996345 then (if q < 39732881 then (if q < 39631402 then (if q < 39563075 then (q == 39560173) else (if q < 39563718 then (q == 39563075) else (q == 39563718))) else (if q < 39674718 then (q == 39631402) else (if q < 39730271 then (q == 39674718) else (q == 39730271)))) else (if q < 39930959 then (if q < 39841914 then (q == 39732881) else (if q < 39844524 then (q == 39841914) else (q == 39844524))) else (if q < 39980079 then (q == 39930959) else (if q < 39995702 then (q == 39980079) else (q == 39995702))))) else (if q < 40431296 then (if q < 40310610 then (if q < 40066353 then (q == 39996345) else (if q < 40175055 then (q == 40066353) else (q == 40175055))) else (if q < 40313220 then (q == 40310610) else (if q < 40341389 then (q == 40313220) else (q == 40341389)))) else (if q < 40559314 then (if q < 40480416 then (q == 40431296) else (if q < 40508585 then (q == 40480416) else (q == 40508585))) else (if q < 40575463 then (if q < 40566851 then (q == 40559314) else (q == 40566851)) else (if q < 40678494 then (q == 40575463) else (q == 40678494))))))) else (if q < 42211923 then (if q < 41527164 then (if q < 41088924 then (if q < 40813888 then (if q < 40743237 then (q == 40742659) else (if q < 40745847 then (q == 40743237) else (q == 40745847))) else (if q < 41008090 then (q == 40813888) else (if q < 41011635 then (q == 41008090) else (q == 41011635)))) else (if q < 41199535 then (if q < 41178188 then (q == 41088924) else (if q < 41178831 then (q == 41178188) else (q == 41178831))) else (if q < 41322998 then (q == 41199535) else (if q < 41427996 then (q == 41322998) else (q == 41427996))))) else (if q < 41925723 then (if q < 41757628 then (if q < 41579239 then (q == 41527164) else (if q < 41755625 then (q == 41579239) else (q == 41755625))) else (if q < 41758527 then (q == 41757628) else (if q < 41776469 then (q == 41758527) else (q == 41776469)))) else (if q < 42014768 then (if q < 41928333 then (q == 41925723) else (if q < 41947070 then (q == 41928333) else (q == 41947070))) else (if q < 42209096 then (if q < 42190576 then (q == 42014768) else (q == 42190576)) else (if q < 42209313 then (q == 42209096) else (q == 42209313)))))) else (if q < 43224386 then (if q < 42770915 then (if q < 42709650 then (if q < 42505163 then (q == 42211923) else (if q < 42542454 then (q == 42505163) else (q == 42542454))) else (if q < 42762303 then (q == 42709650) else (if q < 42770016 then (q == 42762303) else (q == 42770016)))) else (if q < 42959458 then (if q < 42938111 then (q == 42770915) else (if q < 42940114 then (q == 42938111) else (q == 42940114))) else (if q < 43027156 then (if q < 42975081 then (q == 42959458) else (q == 42975081)) else (if q < 43181287 then (q == 43027156) else (q == 43181287))))) else (if q < 43613914 then (if q < 43394987 then (if q < 43289989 then (q == 43224386) else (if q < 43391582 then (q == 43289989) else (q == 43391582))) else (if q < 43517551 then (q == 43394987) else (if q < 43546230 then (q == 43517551) else (q == 43546230)))) else (if q < 43722616 then (if q < 43657230 then (q == 43613914) else (if q < 43687649 then (q == 43657230) else (q == 43687649))) else (if q < 43952502 then (if q < 43774691 then (q == 43722616) else (q == 43774691)) else (if q < 43953080 then (q == 43952502) else (q == 43953080))))))))) else (if q < 51779324 then (if q < 47935592 then (if q < 45741039 then (if q < 44853825 then (if q < 44407375 then (if q < 44293122 then (if q < 44104323 then (q == 43971921) else (if q < 44157567 then (q == 44104323) else (q == 44157567))) else (if q < 44295732 then (q == 44293122) else (if q < 44404765 then (q == 44295732) else (q == 44404765)))) else (if q < 44737007 then (if q < 44629204 then (q == 44407375) else (if q < 44700037 then (q == 44629204) else (q == 44700037))) else (if q < 44737906 then (q == 44737007) else (if q < 44796400 then (q == 44737906) else (q == 44796400))))) else (if q < 45135566 then (if q < 44994147 then (if q < 44905102 then (q == 44853825) else (if q < 44965468 then (q == 44905102) else (q == 44965468))) else (if q < 45043267 then (q == 44994147) else (if q < 45071436 then (q == 45043267) else (q == 45071436)))) else (if q < 45376739 then (if q < 45286809 then (q == 45135566) else (if q < 45305510 then (q == 45286809) else (q == 45305510))) else (if q < 45552240 then (if q < 45484542 then (q == 45376739) else (q == 45484542)) else (if q < 45601360 then (q == 45552240) else (q == 45601360)))))) else (if q < 46783846 then (if q < 46487675 then (if q < 46036311 then (if q < 45741682 then (q == 45741039) else (if q < 45919493 then (q == 45741682) else (q == 45919493))) else (if q < 46147954 then (q == 46036311) else (if q < 46299775 then (q == 46147954) else (q == 46299775)))) else (if q < 46667028 then (if q < 46488574 then (q == 46487675) else (if q < 46491184 then (q == 46488574) else (q == 46491184))) else (if q < 46734726 then (q == 46667028) else (if q < 46753427 then (q == 46734726) else (q == 46753427))))) else (if q < 47500063 then (if q < 47049277 then (if q < 46820816 then (q == 46783846) else (if q < 46932459 then (q == 46820816) else (q == 46932459))) else (if q < 47272501 then (q == 47049277) else (if q < 47482261 then (q == 47272501) else (q == 47482261)))) else (if q < 47568351 then (if q < 47500962 then (q == 47500063) else (if q < 47502965 then (q == 47500962) else (q == 47502965))) else (if q < 47830594 then (if q < 47670161 then (q == 47568351) else (q == 47670161)) else (if q < 47833204 then (q == 47830594) else (q == 47833204))))))) else (if q < 49763225 then (if q < 48947980 then (if q < 48515353 then (if q < 48114945 then (if q < 47954433 then (q == 47935592) else (if q < 48003302 then (q == 47954433) else (q == 48003302))) else (if q < 48231763 then (q == 48114945) else (if q < 48250500 then (q == 48231763) else (q == 48250500)))) else (if q < 48683127 then (if q < 48580739 then (q == 48515353) else (if q < 48682549 then (q == 48580739) else (q == 48682549))) else (if q < 48720418 then (q == 48683127) else (if q < 48750837 then (q == 48720418) else (q == 48750837))))) else (if q < 49278511 then (if q < 49016268 then (if q < 49013080 then (q == 48947980) else (if q < 49015690 then (q == 49013080) else (q == 49015690))) else (if q < 49118078 then (q == 49016268) else (if q < 49262888 then (q == 49118078) else (q == 49262888)))) else (if q < 49467953 then (if q < 49359251 then (q == 49278511) else (if q < 49467054 then (q == 49359251) else (q == 49467054))) else (if q < 49695515 then (if q < 49583872 then (q == 49467953) else (q == 49583872)) else (if q < 49698417 then (q == 49695515) else (q == 49698417)))))) else (if q < 50710805 then (if q < 50198754 then (if q < 50026046 then (if q < 49849660 then (q == 49763225) else (if q < 49865613 then (q == 49849660) else (q == 49865613))) else (if q < 50028656 then (q == 50026046) else (if q < 50130466 then (q == 50028656) else (q == 50130466)))) else (if q < 50482344 then (if q < 50282287 then (q == 50198754) else (if q < 50460997 then (q == 50282287) else (q == 50460997))) else (if q < 50599162 then (q == 50482344) else (if q < 50649540 then (q == 50599162) else (q == 50649540))))) else (if q < 51211142 then (if q < 50914971 then (if q < 50766358 then (q == 50710805) else (if q < 50878001 then (q == 50766358) else (q == 50878001))) else (if q < 51031789 then (q == 50914971) else (if q < 51208532 then (q == 51031789) else (q == 51208532)))) else (if q < 51346697 then (if q < 51229879 then (q == 51211142) else (if q < 51297577 then (q == 51229879) else (q == 51297577))) else (if q < 51550863 then (if q < 51464773 then (q == 51346697) else (q == 51464773)) else (if q < 51662506 then (q == 51550863) else (q == 51662506)))))))) else (if q < 58400887 then (if q < 54693317 then (if q < 52998780 then (if q < 52566153 then (if q < 52214275 then (if q < 52045112 then (q == 51779324) else (if q < 52097457 then (q == 52045112) else (q == 52097457))) else (if q < 52233012 then (q == 52214275) else (if q < 52563251 then (q == 52233012) else (q == 52563251)))) else (if q < 52794614 then (if q < 52677796 then (q == 52566153) else (if q < 52733349 then (q == 52677796) else (q == 52733349))) else (if q < 52844992 then (q == 52794614) else (if q < 52961810 then (q == 52844992) else (q == 52961810))))) else (if q < 53745737 then (if q < 53575931 then (if q < 53245400 then (q == 52998780) else (if q < 53313688 then (q == 53245400) else (q == 53313688))) else (if q < 53578541 then (q == 53575931) else (if q < 53680929 then (q == 53578541) else (q == 53680929)))) else (if q < 54011168 then (if q < 53746315 then (q == 53745737) else (if q < 54008558 then (q == 53746315) else (q == 54008558))) else (if q < 54326076 then (if q < 54181266 then (q == 54011168) else (q == 54181266)) else (if q < 54428464 then (q == 54326076) else (q == 54428464)))))) else (if q < 55773993 then (if q < 55193654 then (if q < 54928801 then (if q < 54758703 then (q == 54693317) else (if q < 54761605 then (q == 54758703) else (q == 54761605))) else (if q < 55023848 then (q == 54928801) else (if q < 55191044 then (q == 55023848) else (q == 55191044)))) else (if q < 55440852 then (if q < 55212391 then (q == 55193654) else (if q < 55329209 then (q == 55212391) else (q == 55329209))) else (if q < 55770484 then (q == 55440852) else (if q < 55771383 then (q == 55770484) else (q == 55771383))))) else (if q < 57218401 then (if q < 56660308 then (if q < 55941189 then (q == 55773993) else (if q < 56027624 then (q == 55941189) else (q == 56027624))) else (if q < 56777126 then (q == 56660308) else (if q < 56952970 then (q == 56777126) else (q == 56952970)))) else (if q < 57524661 then (if q < 57296200 then (q == 57218401) else (if q < 57407843 then (q == 57296200) else (q == 57407843))) else (if q < 57965936 then (if q < 57854293 then (q == 57524661) else (q == 57854293)) else (if q < 58308588 then (q == 57965936) else (q == 58308588))))))) else (if q < 63130934 then (if q < 60484696 then (if q < 59491652 then (if q < 59036779 then (if q < 58744117 then (q == 58400887) else (if q < 58866681 then (q == 58744117) else (q == 58866681))) else (if q < 59148422 then (q == 59036779) else (if q < 59302210 then (q == 59148422) else (q == 59302210)))) else (if q < 60049167 then (if q < 59753895 then (q == 59491652) else (if q < 59756505 then (q == 59753895) else (q == 59756505))) else (if q < 60049745 then (q == 60049167) else (if q < 60314598 then (q == 60049745) else (q == 60314598))))) else (if q < 61515821 then (if q < 61062133 then (if q < 60504040 then (q == 60484696) else (if q < 60833672 then (q == 60504040) else (q == 60833672))) else (if q < 61232231 then (q == 61062133) else (if q < 61497084 then (q == 61232231) else (q == 61497084)))) else (if q < 62244619 then (if q < 61948448 then (q == 61515821) else (if q < 62016158 then (q == 61948448) else (q == 62016158))) else (if q < 62963738 then (if q < 62281589 then (q == 62244619) else (q == 62281589)) else (if q < 63029124 then (q == 62963738) else (q == 63029124)))))) else (if q < 66579009 then (if q < 64612018 then (if q < 63711273 then (if q < 63464075 then (q == 63130934) else (if q < 63599630 then (q == 63464075) else (q == 63599630))) else (if q < 64032257 then (q == 63711273) else (if q < 64211610 then (q == 64032257) else (q == 64211610)))) else (if q < 65214743 then (if q < 65044645 then (q == 64612018) else (if q < 65047547 then (q == 65044645) else (q == 65047547))) else (if q < 66059935 then (if q < 65795082 then (q == 65214743) else (q == 65795082)) else (if q < 66227131 then (q == 66059935) else (q == 66227131))))) else (if q < 68774461 then (if q < 67693785 then (if q < 66807470 then (q == 66579009) else (if q < 67011636 then (q == 66807470) else (q == 67011636))) else (if q < 68026926 then (q == 67693785) else (if q < 68194122 then (q == 68026926) else (q == 68194122)))) else (if q < 72756973 then (if q < 69777594 then (q == 68774461) else (if q < 70789982 then (q == 69777594) else (q == 70789982))) else (if q < 74497552 then (if q < 73315066 then (q == 72756973) else (q == 73315066)) else (if q < 79060403 then (q == 74497552) else (q == 79060403)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 249910431 22424436 hit4) (upCost.drop 0) 4 74686616 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 13) 2 79060403 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 13) 1 59528450 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 12) 2 79060403 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 13) 2 79060403 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 13) 2 79060403 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 12) 1 59827969 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 11) 2 79060403 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 12) 2 79060403 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 12) 2 79060403 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 11) 1 60319422 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 10) 2 79060403 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 11) 2 79060403 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 11) 2 79060403 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 10) 1 60864758 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 9) 2 79060403 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 10) 2 79060403 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 10) 2 79060403 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 9) 1 61059164 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 8) 2 79060403 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 9) 2 79060403 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 9) 2 79060403 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 8) 1 62132415 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 7) 2 79060403 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 8) 2 79060403 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 8) 2 79060403 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 7) 1 62368351 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 6) 2 79060403 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 7) 2 79060403 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 7) 2 79060403 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 6) 1 62862728 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 5) 2 79060403 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 6) 2 79060403 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 6) 2 79060403 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 5) 1 63121481 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 4) 2 79060403 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 5) 2 79060403 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 5) 2 79060403 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 4) 1 64845982 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 3) 2 79060403 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 4) 2 79060403 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 4) 2 79060403 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 3) 1 66891207 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 2) 2 79060403 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 3) 2 79060403 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 3) 2 79060403 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 2) 1 67650642 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 1) 2 79060403 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 2) 2 79060403 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 2) 2 79060403 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 1) 1 68045728 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 79060403 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 1) 2 79060403 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 1) 2 79060403 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249910431 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249910431 97111052 2 4 22424436 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11014675,11409761] : List ℕ).toFinset downCost.toFinset 2 11409761 22424436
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := SparseExchangePoints.answer
