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
private theorem qBound : ∀ q ∈ queries, q ≤ 248595793+98425690 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 33328589 then (if q < 26708167 then (if q < 24045780 then (if q < 22564892 then (if q < 21812240 then (if q < 21482702 then (if q < 21382406 then (if q < 21249105 then (if q < 21214436 then (q == 21209515) else (if q < 21221973 then (q == 21214436) else (q == 21221973))) else (if q < 21311903 then (if q < 21250004 then (q == 21249105) else (q == 21250004)) else (if q < 21376711 then (q == 21311903) else (q == 21376711)))) else (if q < 21426658 then (if q < 21417200 then (q == 21382406) else (if q < 21419810 then (q == 21417200) else (q == 21419810))) else (if q < 21462305 then (if q < 21438547 then (q == 21426658) else (q == 21438547)) else (if q < 21463146 then (q == 21462305) else (q == 21463146))))) else (if q < 21651747 then (if q < 21571848 then (if q < 21506245 then (q == 21482702) else (if q < 21555365 then (q == 21506245) else (q == 21555365))) else (if q < 21639532 then (if q < 21632403 then (q == 21571848) else (q == 21632403)) else (if q < 21642142 then (q == 21639532) else (q == 21642142)))) else (if q < 21744046 then (if q < 21680230 then (q == 21651747) else (if q < 21683132 then (q == 21680230) else (q == 21683132))) else (if q < 21799410 then (if q < 21794775 then (q == 21744046) else (q == 21794775)) else (if q < 21802312 then (q == 21799410) else (q == 21802312)))))) else (if q < 22212648 then (if q < 22074483 then (if q < 21961971 then (if q < 21850328 then (q == 21812240) else (if q < 21884562 then (q == 21850328) else (q == 21884562))) else (if q < 21978120 then (if q < 21969508 then (q == 21961971) else (q == 21969508)) else (if q < 21996640 then (q == 21978120) else (q == 21996640)))) else (if q < 22115759 then (if q < 22087276 then (q == 22074483) else (if q < 22095830 then (q == 22087276) else (q == 22095830))) else (if q < 22132551 then (if q < 22129941 then (q == 22115759) else (q == 22129941)) else (if q < 22209840 then (q == 22132551) else (q == 22209840))))) else (if q < 22321350 then (if q < 22234939 then (if q < 22230237 then (q == 22212648) else (if q < 22234361 then (q == 22230237) else (q == 22234361))) else (if q < 22295112 then (if q < 22253780 then (q == 22234939) else (q == 22253780)) else (if q < 22302649 then (q == 22295112) else (q == 22302649)))) else (if q < 22379938 then (if q < 22324291 then (q == 22321350) else (if q < 22349519 then (q == 22324291) else (q == 22349519))) else (if q < 22431591 then (if q < 22430667 then (q == 22379938) else (q == 22430667)) else (if q < 22495090 then (q == 22431591) else (q == 22495090))))))) else (if q < 23179126 then (if q < 22879443 then (if q < 22774821 then (if q < 22653923 then (if q < 22644791 then (q == 22564892) else (if q < 22645369 then (q == 22644791) else (q == 22645369))) else (if q < 22695520 then (if q < 22654822 then (q == 22653923) else (q == 22654822)) else (if q < 22762625 then (q == 22695520) else (q == 22762625)))) else (if q < 22824628 then (if q < 22814700 then (q == 22774821) else (if q < 22822018 then (q == 22814700) else (q == 22822018))) else (if q < 22862716 then (if q < 22843365 then (q == 22824628) else (q == 22843365)) else (if q < 22863294 then (q == 22862716) else (q == 22863294))))) else (if q < 23018866 then (if q < 22960183 then (if q < 22886464 then (q == 22879443) else (if q < 22911063 then (q == 22886464) else (q == 22911063))) else (if q < 23003282 then (if q < 22981896 then (q == 22960183) else (q == 22981896)) else (if q < 23014164 then (q == 23003282) else (q == 23014164)))) else (if q < 23097054 then (if q < 23019765 then (q == 23018866) else (if q < 23096155 then (q == 23019765) else (q == 23096155))) else (if q < 23128147 then (if q < 23099664 then (q == 23097054) else (q == 23099664)) else (if q < 23135684 then (q == 23128147) else (q == 23135684)))))) else (if q < 23572257 then (if q < 23392326 then (if q < 23298245 then (if q < 23242625 then (q == 23179126) else (if q < 23247327 then (q == 23242625) else (q == 23247327))) else (if q < 23315037 then (if q < 23312427 then (q == 23298245) else (q == 23312427)) else (if q < 23332914 then (q == 23315037) else (q == 23332914)))) else (if q < 23429296 then (if q < 23401458 then (q == 23392326) else (if q < 23417425 then (q == 23401458) else (q == 23417425))) else (if q < 23444557 then (if q < 23443055 then (q == 23429296) else (q == 23443055)) else (if q < 23522356 then (q == 23444557) else (q == 23522356))))) else (if q < 23784599 then (if q < 23657757 then (if q < 23577858 then (q == 23572257) else (if q < 23647221 then (q == 23577858) else (q == 23647221))) else (if q < 23765758 then (if q < 23658598 then (q == 23657757) else (q == 23658598)) else (if q < 23766401 then (q == 23765758) else (q == 23766401)))) else (if q < 23875682 then (if q < 23827855 then (if q < 23787209 then (q == 23784599) else (q == 23787209)) else (if q < 23836409 then (q == 23827855) else (q == 23836409))) else (if q < 23883219 then (if q < 23878584 then (q == 23875682) else (q == 23878584)) else (if q < 23945111 then (q == 23883219) else (q == 23945111)))))))) else (if q < 25262935 then (if q < 24754743 then (if q < 24408100 then (if q < 24251961 then (if q < 24111445 then (if q < 24061929 then (q == 24045780) else (if q < 24080449 then (q == 24061929) else (q == 24080449))) else (if q < 24179639 then (if q < 24176831 then (q == 24111445) else (q == 24176831)) else (if q < 24201352 then (q == 24179639) else (q == 24201352)))) else (if q < 24310633 then (if q < 24278641 then (q == 24251961) else (if q < 24291282 then (q == 24278641) else (q == 24291282))) else (if q < 24329370 then (if q < 24318170 then (q == 24310633) else (q == 24318170)) else (if q < 24345302 then (q == 24329370) else (q == 24345302))))) else (if q < 24544072 then (if q < 24513293 then (if q < 24429813 then (q == 24408100) else (if q < 24462081 then (q == 24429813) else (q == 24462081))) else (if q < 24515903 then (if q < 24515400 then (q == 24513293) else (q == 24515400)) else (if q < 24534744 then (q == 24515903) else (q == 24534744)))) else (if q < 24627043 then (if q < 24583944 then (q == 24544072) else (if q < 24611782 then (q == 24583944) else (q == 24611782))) else (if q < 24684588 then (if q < 24662511 then (q == 24627043) else (q == 24662511)) else (if q < 24737732 then (q == 24684588) else (q == 24737732)))))) else (if q < 24970273 then (if q < 24849375 then (if q < 24781691 then (if q < 24760344 then (q == 24754743) else (if q < 24778146 then (q == 24760344) else (q == 24778146))) else (if q < 24840243 then (if q < 24829707 then (q == 24781691) else (q == 24829707)) else (if q < 24846434 then (q == 24840243) else (q == 24846434)))) else (if q < 24898509 then (if q < 24858980 then (q == 24849375) else (if q < 24890972 then (q == 24858980) else (q == 24890972))) else (if q < 24948244 then (if q < 24927174 then (q == 24898509) else (q == 24927174)) else (if q < 24948887 then (q == 24948244) else (q == 24948887))))) else (if q < 25113849 then (if q < 25065705 then (if q < 25020174 then (q == 24970273) else (if q < 25058168 then (q == 25020174) else (q == 25058168))) else (if q < 25095138 then (if q < 25092837 then (q == 25065705) else (q == 25092837)) else (if q < 25102675 then (q == 25095138) else (q == 25102675)))) else (if q < 25192027 then (if q < 25179964 then (q == 25113849) else (if q < 25189417 then (q == 25179964) else (q == 25189417))) else (if q < 25214318 then (if q < 25209616 then (q == 25192027) else (q == 25209616)) else (if q < 25232516 then (q == 25214318) else (q == 25232516))))))) else (if q < 25980051 then (if q < 25726558 then (if q < 25527788 then (if q < 25359317 then (if q < 25291607 then (q == 25262935) else (if q < 25331136 then (q == 25291607) else (q == 25331136))) else (if q < 25485267 then (if q < 25410046 then (q == 25359317) else (q == 25410046)) else (if q < 25525681 then (q == 25485267) else (q == 25525681)))) else (if q < 25624748 then (if q < 25528366 then (q == 25527788) else (if q < 25528583 then (q == 25528366) else (q == 25528583))) else (if q < 25698389 then (if q < 25695779 then (q == 25624748) else (q == 25695779)) else (if q < 25699878 then (q == 25698389) else (q == 25699878))))) else (if q < 25858822 then (if q < 25777287 then (if q < 25750120 then (q == 25726558) else (if q < 25767709 then (q == 25750120) else (q == 25767709))) else (if q < 25842673 then (if q < 25784824 then (q == 25777287) else (q == 25784824)) else (if q < 25850210 then (q == 25842673) else (q == 25850210)))) else (if q < 25939562 then (if q < 25867074 then (q == 25858822) else (if q < 25920218 then (q == 25867074) else (q == 25920218))) else (if q < 25961210 then (if q < 25960632 then (q == 25939562) else (q == 25960632)) else (if q < 25979152 then (q == 25961210) else (q == 25979152)))))) else (if q < 26362450 then (if q < 26195254 then (if q < 26031861 then (if q < 25982661 then (q == 25980051) else (if q < 26028920 then (q == 25982661) else (q == 26028920))) else (if q < 26115063 then (if q < 26112453 then (q == 26031861) else (q == 26112453)) else (if q < 26192352 then (q == 26115063) else (q == 26192352)))) else (if q < 26277624 then (if q < 26202660 then (q == 26195254) else (if q < 26275323 then (q == 26202660) else (q == 26275323))) else (if q < 26306897 then (if q < 26285161 then (q == 26277624) else (q == 26285161)) else (if q < 26312293 then (q == 26306897) else (q == 26312293))))) else (if q < 26513622 then (if q < 26413179 then (if q < 26375091 then (q == 26362450) else (if q < 26396804 then (q == 26375091) else (q == 26396804))) else (if q < 26474093 then (if q < 26447413 then (q == 26413179) else (q == 26447413)) else (if q < 26497655 then (q == 26474093) else (q == 26497655)))) else (if q < 26540971 then (if q < 26532359 then (if q < 26524822 then (q == 26513622) else (q == 26524822)) else (if q < 26540754 then (q == 26532359) else (q == 26540754))) else (if q < 26637334 then (if q < 26627881 then (q == 26540971) else (q == 26627881)) else (if q < 26667753 then (q == 26637334) else (q == 26667753))))))))) else (if q < 29647132 then (if q < 28159343 then (if q < 27383970 then (if q < 26994442 then (if q < 26862598 then (if q < 26797212 then (if q < 26710852 then (q == 26708167) else (if q < 26745137 then (q == 26710852) else (q == 26745137))) else (if q < 26857963 then (if q < 26807234 then (q == 26797212) else (q == 26807234)) else (if q < 26861955 then (q == 26857963) else (q == 26861955)))) else (if q < 26933184 then (if q < 26865500 then (q == 26862598) else (if q < 26932606 then (q == 26865500) else (q == 26932606))) else (if q < 26950195 then (if q < 26942789 then (q == 26933184) else (q == 26942789)) else (if q < 26973598 then (q == 26950195) else (q == 26973598))))) else (if q < 27161638 then (if q < 27041308 then (if q < 27025159 then (q == 26994442) else (if q < 27032696 then (q == 27025159) else (q == 27032696))) else (if q < 27127743 then (if q < 27059828 then (q == 27041308) else (q == 27059828)) else (if q < 27143696 then (q == 27127743) else (q == 27143696)))) else (if q < 27297549 then (if q < 27207642 then (q == 27161638) else (if q < 27294939 then (q == 27207642) else (q == 27294939))) else (if q < 27374838 then (if q < 27298127 then (q == 27297549) else (q == 27298127)) else (if q < 27375416 then (q == 27374838) else (q == 27375416)))))) else (if q < 27741977 then (if q < 27544747 then (if q < 27425567 then (if q < 27384869 then (q == 27383970) else (if q < 27387479 then (q == 27384869) else (q == 27387479))) else (if q < 27492672 then (if q < 27427069 then (q == 27425567) else (q == 27427069)) else (if q < 27494779 then (q == 27492672) else (q == 27494779)))) else (if q < 27640269 then (if q < 27560370 then (q == 27544747) else (if q < 27609490 then (q == 27560370) else (q == 27609490))) else (if q < 27717111 then (if q < 27680141 then (q == 27640269) else (q == 27680141)) else (if q < 27723240 then (q == 27717111) else (q == 27723240))))) else (if q < 27955177 then (if q < 27875278 then (if q < 27810367 then (q == 27741977) else (if q < 27861096 then (q == 27810367) else (q == 27861096))) else (if q < 27927623 then (if q < 27877888 then (q == 27875278) else (q == 27877888)) else (if q < 27945572 then (q == 27927623) else (q == 27945572)))) else (if q < 28045084 then (if q < 27980276 then (q == 27955177) else (if q < 28044441 then (q == 27980276) else (q == 28044441))) else (if q < 28115670 then (if q < 28062961 then (q == 28045084) else (q == 28062961)) else (if q < 28156084 then (q == 28115670) else (q == 28156084))))))) else (if q < 28940589 then (if q < 28608631 then (if q < 28399260 then (if q < 28307905 then (if q < 28174604 then (q == 28159343) else (if q < 28242314 then (q == 28174604) else (q == 28242314))) else (if q < 28387804 then (if q < 28310515 then (q == 28307905) else (q == 28310515)) else (if q < 28390706 then (q == 28387804) else (q == 28390706)))) else (if q < 28507745 then (if q < 28464646 then (q == 28399260) else (if q < 28480613 then (q == 28464646) else (q == 28480613))) else (if q < 28557902 then (if q < 28507962 then (q == 28507745) else (q == 28507962)) else (if q < 28566456 then (q == 28557902) else (q == 28566456))))) else (if q < 28822755 then (if q < 28675158 then (if q < 28609555 then (q == 28608631) else (if q < 28624780 then (q == 28609555) else (q == 28624780))) else (if q < 28764203 then (if q < 28742856 then (q == 28675158) else (q == 28742856)) else (if q < 28791976 then (q == 28764203) else (q == 28791976)))) else (if q < 28841492 then (if q < 28828946 then (q == 28822755) else (if q < 28831887 then (q == 28828946) else (q == 28831887))) else (if q < 28881021 then (if q < 28873484 then (q == 28841492) else (q == 28873484)) else (if q < 28899597 then (q == 28881021) else (q == 28899597)))))) else (if q < 29357090 then (if q < 29174633 then (if q < 29075349 then (if q < 28992664 then (q == 28940589) else (if q < 29057407 then (q == 28992664) else (q == 29057407))) else (if q < 29128058 then (if q < 29078251 then (q == 29075349) else (q == 29078251)) else (if q < 29146795 then (q == 29128058) else (q == 29146795)))) else (if q < 29317594 then (if q < 29189894 then (q == 29174633) else (if q < 29245447 then (q == 29189894) else (q == 29245447))) else (if q < 29323195 then (if q < 29322296 then (q == 29317594) else (q == 29322296)) else (if q < 29341829 then (q == 29323195) else (q == 29341829))))) else (if q < 29511095 then (if q < 29467779 then (if q < 29392558 then (q == 29357090) else (if q < 29403094 then (q == 29392558) else (q == 29403094))) else (if q < 29493001 then (if q < 29490391 then (q == 29467779) else (q == 29490391)) else (if q < 29510878 then (q == 29493001) else (q == 29510878)))) else (if q < 29579422 then (if q < 29570290 then (if q < 29511738 then (q == 29511095) else (q == 29511738)) else (if q < 29576481 then (q == 29570290) else (q == 29576481))) else (if q < 29621019 then (if q < 29607260 then (q == 29579422) else (q == 29607260)) else (if q < 29628556 then (q == 29621019) else (q == 29628556)))))))) else (if q < 31406105 then (if q < 30594712 then (if q < 30257835 then (if q < 29950651 then (if q < 29825786 then (if q < 29690231 then (q == 29647132) else (if q < 29750221 then (q == 29690231) else (q == 29750221))) else (if q < 29912563 then (if q < 29841334 then (q == 29825786) else (q == 29841334)) else (if q < 29922168 then (q == 29912563) else (q == 29922168)))) else (if q < 30069831 then (if q < 30011432 then (q == 29950651) else (if q < 30014373 then (q == 30011432) else (q == 30014373))) else (if q < 30123075 then (if q < 30090639 then (q == 30069831) else (q == 30090639)) else (if q < 30239893 then (q == 30123075) else (q == 30239893))))) else (if q < 30480167 then (if q < 30261240 then (if q < 30258413 then (q == 30257835) else (if q < 30258630 then (q == 30258413) else (q == 30258630))) else (if q < 30354795 then (if q < 30289409 then (q == 30261240) else (q == 30289409)) else (if q < 30429925 then (q == 30354795) else (q == 30429925)))) else (if q < 30523266 then (if q < 30483069 then (q == 30480167) else (if q < 30504782 then (q == 30483069) else (q == 30504782))) else (if q < 30588869 then (if q < 30523483 then (q == 30523266) else (q == 30523483)) else (if q < 30591771 then (q == 30588869) else (q == 30591771)))))) else (if q < 30959655 then (if q < 30819333 then (if q < 30758967 then (if q < 30650265 then (q == 30594712) else (if q < 30693364 then (q == 30650265) else (q == 30693364))) else (if q < 30765511 then (if q < 30761908 then (q == 30758967) else (q == 30761908)) else (if q < 30789746 then (q == 30765511) else (q == 30789746)))) else (if q < 30848012 then (if q < 30838174 then (q == 30819333) else (if q < 30840475 then (q == 30838174) else (q == 30840475))) else (if q < 30925301 then (if q < 30915696 then (q == 30848012) else (q == 30915696)) else (if q < 30932707 then (q == 30925301) else (q == 30932707))))) else (if q < 31133137 then (if q < 31036944 then (if q < 31023820 then (q == 30959655) else (if q < 31024398 then (q == 31023820) else (q == 31024398))) else (if q < 31076473 then (if q < 31042340 then (q == 31036944) else (q == 31042340)) else (if q < 31095049 then (q == 31076473) else (q == 31095049)))) else (if q < 31271018 then (if q < 31252317 then (if q < 31230604 then (q == 31133137) else (q == 31230604)) else (if q < 31270801 then (q == 31252317) else (q == 31270801))) else (if q < 31370085 then (if q < 31273703 then (q == 31271018) else (q == 31273703)) else (if q < 31398568 then (q == 31370085) else (q == 31398568))))))) else (if q < 32286091 then (if q < 31771355 then (if q < 31595547 then (if q < 31513046 then (if q < 31440899 then (q == 31406105) else (if q < 31495457 then (q == 31440899) else (q == 31495457))) else (if q < 31537281 then (if q < 31517748 then (q == 31513046) else (q == 31517748)) else (if q < 31588010 then (q == 31537281) else (q == 31588010)))) else (if q < 31663231 then (if q < 31604159 then (q == 31595547) else (if q < 31662653 then (q == 31604159) else (q == 31662653))) else (if q < 31706547 then (if q < 31705752 then (q == 31663231) else (q == 31705752)) else (if q < 31724489 then (q == 31706547) else (q == 31724489))))) else (if q < 32057630 then (if q < 31928084 then (if q < 31857790 then (q == 31771355) else (if q < 31860400 then (q == 31857790) else (q == 31860400))) else (if q < 32001819 then (if q < 31937689 then (q == 31928084) else (q == 31937689)) else (if q < 32036786 then (q == 32001819) else (q == 32036786)))) else (if q < 32153640 then (if q < 32098182 then (q == 32057630) else (if q < 32146103 then (q == 32098182) else (q == 32146103))) else (if q < 32224826 then (if q < 32206884 then (q == 32153640) else (q == 32206884)) else (if q < 32242992 then (q == 32224826) else (q == 32242992)))))) else (if q < 32718935 then (if q < 32581054 then (if q < 32447158 then (if q < 32373218 then (q == 32286091) else (if q < 32418493 then (q == 32373218) else (q == 32418493))) else (if q < 32490257 then (if q < 32453287 then (q == 32447158) else (q == 32453287)) else (if q < 32490474 then (q == 32490257) else (q == 32490474)))) else (if q < 32607935 then (if q < 32588591 then (q == 32581054) else (if q < 32607292 then (q == 32588591) else (q == 32607292))) else (if q < 32678521 then (if q < 32675619 then (q == 32607935) else (q == 32675619)) else (if q < 32700234 then (q == 32678521) else (q == 32700234))))) else (if q < 33120753 then (if q < 32845717 then (if q < 32786324 then (q == 32718935) else (if q < 32805165 then (q == 32786324) else (q == 32805165))) else (if q < 33048567 then (if q < 33043464 then (q == 32845717) else (q == 33043464)) else (if q < 33110570 then (q == 33048567) else (q == 33110570)))) else (if q < 33219272 then (if q < 33166028 then (if q < 33129307 then (q == 33120753) else (q == 33129307)) else (if q < 33172406 then (q == 33166028) else (q == 33172406))) else (if q < 33238009 then (if q < 33237792 then (q == 33219272) else (q == 33237792)) else (if q < 33305707 then (q == 33238009) else (q == 33305707)))))))))) else (if q < 43526561 then (if q < 37898977 then (if q < 35645259 then (if q < 34462773 then (if q < 33895075 then (if q < 33629644 then (if q < 33385606 then (if q < 33336126 then (q == 33328589) else (if q < 33354827 then (q == 33336126) else (q == 33354827))) else (if q < 33600979 then (if q < 33462448 then (q == 33385606) else (q == 33462448)) else (if q < 33601557 then (q == 33600979) else (q == 33601557)))) else (if q < 33796102 then (if q < 33672743 then (q == 33629644) else (if q < 33690909 then (q == 33672743) else (q == 33690909))) else (if q < 33808298 then (if q < 33798712 then (q == 33796102) else (q == 33798712)) else (if q < 33858105 then (q == 33808298) else (q == 33858105))))) else (if q < 34133141 then (if q < 33968810 then (if q < 33904680 then (q == 33895075) else (if q < 33919941 then (q == 33904680) else (q == 33919941))) else (if q < 34053242 then (if q < 34052343 then (q == 33968810) else (q == 34052343)) else (if q < 34055852 then (q == 34053242) else (q == 34055852)))) else (if q < 34253082 then (if q < 34209983 then (q == 34133141) else (if q < 34231053 then (q == 34209983) else (q == 34231053))) else (if q < 34385484 then (if q < 34348514 then (q == 34253082) else (q == 34348514)) else (if q < 34420278 then (q == 34385484) else (q == 34420278)))))) else (if q < 35132376 then (if q < 34801845 then (if q < 34613945 then (if q < 34574283 then (q == 34462773) else (if q < 34577224 then (q == 34574283) else (q == 34577224))) else (if q < 34685926 then (if q < 34642610 then (q == 34613945) else (q == 34642610)) else (if q < 34784043 then (q == 34685926) else (q == 34784043)))) else (if q < 34978588 then (if q < 34802744 then (q == 34801845) else (if q < 34820686 then (q == 34802744) else (q == 34820686))) else (if q < 35067633 then (if q < 34981198 then (q == 34978588) else (q == 34981198)) else (if q < 35077561 then (q == 35067633) else (q == 35077561))))) else (if q < 35324759 then (if q < 35234829 then (if q < 35133019 then (q == 35132376) else (if q < 35213116 then (q == 35133019) else (q == 35213116))) else (if q < 35256215 then (if q < 35244019 then (q == 35234829) else (q == 35244019)) else (if q < 35321818 then (q == 35256215) else (q == 35321818)))) else (if q < 35500260 then (if q < 35352597 then (q == 35324759) else (if q < 35495558 then (q == 35352597) else (q == 35495558))) else (if q < 35567970 then (if q < 35549380 then (q == 35500260) else (q == 35549380)) else (if q < 35586671 then (q == 35567970) else (q == 35586671))))))) else (if q < 36768836 then (if q < 36144764 then (if q < 35882521 then (if q < 35796431 then (if q < 35657900 then (q == 35645259) else (if q < 35695988 then (q == 35657900) else (q == 35695988))) else (if q < 35825096 then (if q < 35815168 then (q == 35796431) else (q == 35815168)) else (if q < 35879911 then (q == 35825096) else (q == 35879911)))) else (if q < 36003750 then (if q < 35910690 then (q == 35882521) else (if q < 35984331 then (q == 35910690) else (q == 35984331))) else (if q < 36128615 then (if q < 36100132 then (q == 36003750) else (q == 36100132)) else (if q < 36136152 then (q == 36128615) else (q == 36136152))))) else (if q < 36426505 then (if q < 36268603 then (if q < 36225504 then (q == 36144764) else (if q < 36247795 then (q == 36225504) else (q == 36247795))) else (if q < 36315505 then (if q < 36314862 then (q == 36268603) else (q == 36314862)) else (if q < 36334206 then (q == 36315505) else (q == 36334206)))) else (if q < 36658225 then (if q < 36564670 then (q == 36426505) else (if q < 36580936 then (q == 36564670) else (q == 36580936))) else (if q < 36682746 then (if q < 36661033 then (q == 36658225) else (q == 36661033)) else (if q < 36731866 then (q == 36682746) else (q == 36731866)))))) else (if q < 37318638 then (if q < 37065007 then (if q < 36892299 then (if q < 36769735 then (q == 36768836) else (if q < 36787677 then (q == 36769735) else (q == 36787677))) else (if q < 37016138 then (if q < 36997297 then (q == 36892299) else (q == 36997297)) else (if q < 37062397 then (q == 37016138) else (q == 37062397)))) else (if q < 37148540 then (if q < 37093176 then (q == 37065007) else (if q < 37143905 then (q == 37093176) else (q == 37143905))) else (if q < 37263085 then (if q < 37151442 then (q == 37148540) else (q == 37151442)) else (if q < 37311101 then (q == 37263085) else (q == 37311101))))) else (if q < 37584069 then (if q < 37345770 then (if q < 37327250 then (q == 37318638) else (if q < 37327828 then (q == 37327250) else (q == 37327828))) else (if q < 37430281 then (if q < 37408568 then (q == 37345770) else (q == 37408568)) else (if q < 37516371 then (q == 37430281) else (q == 37516371)))) else (if q < 37781224 then (if q < 37763422 then (if q < 37673421 then (q == 37584069) else (q == 37673421)) else (if q < 37778614 then (q == 37763422) else (q == 37778614))) else (if q < 37840711 then (if q < 37782123 then (q == 37781224) else (q == 37782123)) else (if q < 37891440 then (q == 37840711) else (q == 37891440)))))))) else (if q < 40409017 then (if q < 39115531 then (if q < 38528759 then (if q < 38235594 then (if q < 38111755 then (if q < 37951322 then (q == 37898977) else (if q < 38074785 then (q == 37951322) else (q == 38074785))) else (if q < 38179783 then (if q < 38163830 then (q == 38111755) else (q == 38163830)) else (if q < 38192495 then (q == 38179783) else (q == 38192495)))) else (if q < 38340216 then (if q < 38331026 then (q == 38235594) else (if q < 38331604 then (q == 38331026) else (q == 38331604))) else (if q < 38510314 then (if q < 38420956 then (q == 38340216) else (q == 38420956)) else (if q < 38528256 then (q == 38510314) else (q == 38528256))))) else (if q < 38793904 then (if q < 38698857 then (if q < 38531661 then (q == 38528759) else (if q < 38596457 then (q == 38531661) else (q == 38596457))) else (if q < 38766555 then (if q < 38750588 then (q == 38698857) else (q == 38750588)) else (if q < 38793687 then (q == 38766555) else (q == 38793687)))) else (if q < 38961100 then (if q < 38859290 then (q == 38793904) else (if q < 38911365 then (q == 38859290) else (q == 38911365))) else (if q < 38964288 then (if q < 38963710 then (q == 38961100) else (q == 38963710)) else (if q < 38983129 then (q == 38964288) else (q == 38983129)))))) else (if q < 39862423 then (if q < 39541222 then (if q < 39343992 then (if q < 39226531 then (q == 39115531) else (if q < 39294241 then (q == 39226531) else (q == 39294241))) else (if q < 39514090 then (if q < 39346894 then (q == 39343992) else (q == 39346894)) else (if q < 39522702 then (q == 39514090) else (q == 39522702)))) else (if q < 39640412 then (if q < 39541439 then (q == 39541222) else (if q < 39544049 then (q == 39541439) else (q == 39544049))) else (if q < 39778943 then (if q < 39711245 then (q == 39640412) else (q == 39711245)) else (if q < 39797680 then (q == 39778943) else (q == 39797680))))) else (if q < 40130821 then (if q < 39974066 then (if q < 39865033 then (q == 39862423) else (if q < 39933074 then (q == 39865033) else (q == 39933074))) else (if q < 39976676 then (if q < 39976173 then (q == 39974066) else (q == 39976173)) else (if q < 40041776 then (q == 39976676) else (q == 40041776)))) else (if q < 40298017 then (if q < 40198505 then (if q < 40146774 then (q == 40130821) else (q == 40146774)) else (if q < 40208110 then (q == 40198505) else (q == 40208110))) else (if q < 40359282 then (if q < 40307207 then (q == 40298017) else (q == 40307207)) else (if q < 40387947 then (q == 40359282) else (q == 40387947))))))) else (if q < 41873952 then (if q < 41156552 then (if q < 40874811 then (if q < 40563448 then (if q < 40526478 then (q == 40409017) else (if q < 40547182 then (q == 40526478) else (q == 40547182))) else (if q < 40640737 then (if q < 40612568 then (q == 40563448) else (q == 40612568)) else (if q < 40723708 then (q == 40640737) else (q == 40723708)))) else (if q < 40946040 then (if q < 40877713 then (q == 40874811) else (if q < 40878356 then (q == 40877713) else (q == 40878356))) else (if q < 41044909 then (if q < 40989356 then (q == 40946040) else (q == 40989356)) else (if q < 41047519 then (q == 41044909) else (q == 41047519))))) else (if q < 41489693 then (if q < 41294717 then (if q < 41159162 then (q == 41156552) else (if q < 41245597 then (q == 41159162) else (q == 41245597))) else (if q < 41310983 then (if q < 41310340 then (q == 41294717) else (q == 41310340)) else (if q < 41380991 then (q == 41310983) else (q == 41380991)))) else (if q < 41656027 then (if q < 41625248 then (q == 41489693) else (if q < 41627858 then (q == 41625248) else (q == 41627858))) else (if q < 41795054 then (if q < 41745934 then (q == 41656027) else (q == 41745934)) else (if q < 41823223 then (q == 41795054) else (q == 41823223)))))) else (if q < 42637636 then (if q < 42128526 then (if q < 41993132 then (if q < 41881489 then (q == 41873952) else (if q < 41890101 then (q == 41881489) else (q == 41890101))) else (if q < 42057875 then (if q < 42057297 then (q == 41993132) else (q == 42057297)) else (if q < 42060485 then (q == 42057875) else (q == 42060485)))) else (if q < 42403562 then (if q < 42322728 then (q == 42128526) else (if q < 42326273 then (q == 42322728) else (q == 42326273))) else (if q < 42493469 then (if q < 42492826 then (q == 42403562) else (q == 42492826)) else (if q < 42514173 then (q == 42493469) else (q == 42514173))))) else (if q < 43091107 then (if q < 42893877 then (if q < 42742634 then (q == 42637636) else (if q < 42841802 then (q == 42742634) else (q == 42841802))) else (if q < 43072266 then (if q < 43070263 then (q == 42893877) else (q == 43070263)) else (if q < 43073165 then (q == 43072266) else (q == 43073165)))) else (if q < 43329406 then (if q < 43242971 then (if q < 43240361 then (q == 43091107) else (q == 43240361)) else (if q < 43261708 then (q == 43242971) else (q == 43261708))) else (if q < 43523734 then (if q < 43505214 then (q == 43329406) else (q == 43505214)) else (if q < 43523951 then (q == 43523734) else (q == 43523951))))))))) else (if q < 52025443 then (if q < 47614413 then (if q < 45472205 then (if q < 44604627 then (if q < 44252749 then (if q < 44024288 then (if q < 43819801 then (q == 43526561) else (if q < 43857092 then (q == 43819801) else (q == 43857092))) else (if q < 44084654 then (if q < 44076941 then (q == 44024288) else (q == 44076941)) else (if q < 44085553 then (q == 44084654) else (q == 44085553)))) else (if q < 44289719 then (if q < 44254752 then (q == 44252749) else (if q < 44274096 then (q == 44254752) else (q == 44274096))) else (if q < 44495925 then (if q < 44341794 then (q == 44289719) else (q == 44341794)) else (if q < 44539024 then (q == 44495925) else (q == 44539024))))) else (if q < 45002287 then (if q < 44832189 then (if q < 44706220 then (q == 44604627) else (if q < 44709625 then (q == 44706220) else (q == 44709625))) else (if q < 44928552 then (if q < 44860868 then (q == 44832189) else (q == 44860868)) else (if q < 44971868 then (q == 44928552) else (q == 44971868)))) else (if q < 45267140 then (if q < 45037254 then (q == 45002287) else (if q < 45089329 then (q == 45037254) else (q == 45089329))) else (if q < 45286559 then (if q < 45267718 then (q == 45267140) else (q == 45267718)) else (if q < 45418961 then (q == 45286559) else (q == 45418961)))))) else (if q < 46357905 then (if q < 46051645 then (if q < 45719403 then (if q < 45607760 then (q == 45472205) else (if q < 45610370 then (q == 45607760) else (q == 45610370))) else (if q < 45943842 then (if q < 45722013 then (q == 45719403) else (q == 45722013)) else (if q < 46014675 then (q == 45943842) else (q == 46014675)))) else (if q < 46168463 then (if q < 46052544 then (q == 46051645) else (if q < 46111038 then (q == 46052544) else (q == 46111038))) else (if q < 46280106 then (if q < 46219740 then (q == 46168463) else (q == 46219740)) else (if q < 46308785 then (q == 46280106) else (q == 46308785))))) else (if q < 46866878 then (if q < 46601447 then (if q < 46386074 then (q == 46357905) else (if q < 46450204 then (q == 46386074) else (q == 46450204))) else (if q < 46691377 then (if q < 46620148 then (q == 46601447) else (q == 46620148)) else (if q < 46799180 then (q == 46691377) else (q == 46799180)))) else (if q < 47056320 then (if q < 46915998 then (q == 46866878) else (if q < 47055677 then (q == 46915998) else (q == 47055677))) else (if q < 47350949 then (if q < 47234131 then (q == 47056320) else (q == 47234131)) else (if q < 47462592 then (q == 47350949) else (q == 47462592))))))) else (if q < 49997187 then (if q < 48815600 then (if q < 48098484 then (if q < 47805822 then (if q < 47802313 then (q == 47614413) else (if q < 47803212 then (q == 47802313) else (q == 47803212))) else (if q < 48049364 then (if q < 47981666 then (q == 47805822) else (q == 47981666)) else (if q < 48068065 then (q == 48049364) else (q == 48068065)))) else (if q < 48363915 then (if q < 48135454 then (q == 48098484) else (if q < 48247097 then (q == 48135454) else (q == 48247097))) else (if q < 48796899 then (if q < 48587139 then (q == 48363915) else (q == 48587139)) else (if q < 48814701 then (q == 48796899) else (q == 48814701))))) else (if q < 49269071 then (if q < 48984799 then (if q < 48817603 then (q == 48815600) else (if q < 48882989 then (q == 48817603) else (q == 48882989))) else (if q < 49147842 then (if q < 49145232 then (q == 48984799) else (q == 49145232)) else (if q < 49250230 then (q == 49147842) else (q == 49250230)))) else (if q < 49546401 then (if q < 49317940 then (q == 49269071) else (if q < 49429583 then (q == 49317940) else (q == 49429583))) else (if q < 49829991 then (if q < 49565138 then (q == 49546401) else (q == 49565138)) else (if q < 49895377 then (q == 49829991) else (q == 49895377)))))) else (if q < 50898510 then (if q < 50330906 then (if q < 50065475 then (if q < 49997765 then (q == 49997187) else (if q < 50035056 then (q == 49997765) else (q == 50035056))) else (if q < 50327718 then (if q < 50262618 then (q == 50065475) else (q == 50262618)) else (if q < 50330328 then (q == 50327718) else (q == 50330328)))) else (if q < 50593149 then (if q < 50432716 then (q == 50330906) else (if q < 50577526 then (q == 50432716) else (q == 50577526))) else (if q < 50781692 then (if q < 50673889 then (q == 50593149) else (q == 50673889)) else (if q < 50782591 then (q == 50781692) else (q == 50782591))))) else (if q < 51343294 then (if q < 51077863 then (if q < 51010153 then (q == 50898510) else (if q < 51013055 then (q == 51010153) else (q == 51013055))) else (if q < 51180251 then (if q < 51164298 then (q == 51077863) else (q == 51164298)) else (if q < 51340684 then (q == 51180251) else (q == 51340684)))) else (if q < 51775635 then (if q < 51513392 then (if q < 51445104 then (q == 51343294) else (q == 51445104)) else (if q < 51596925 then (q == 51513392) else (q == 51596925))) else (if q < 51913800 then (if q < 51796982 then (q == 51775635) else (q == 51796982)) else (if q < 51964178 then (q == 51913800) else (q == 51964178)))))))) else (if q < 58610838 then (if q < 54890569 then (if q < 53359750 then (if q < 52544517 then (if q < 52229609 then (if q < 52080996 then (q == 52025443) else (if q < 52192639 then (q == 52080996) else (q == 52192639))) else (if q < 52523170 then (if q < 52346427 then (q == 52229609) else (q == 52346427)) else (if q < 52525780 then (q == 52523170) else (q == 52525780)))) else (if q < 52779411 then (if q < 52612215 then (q == 52544517) else (if q < 52661335 then (q == 52612215) else (q == 52661335))) else (if q < 52977144 then (if q < 52865501 then (q == 52779411) else (q == 52865501)) else (if q < 53093962 then (q == 52977144) else (q == 53093962))))) else (if q < 54047987 then (if q < 53547650 then (if q < 53412095 then (q == 53359750) else (if q < 53528913 then (q == 53412095) else (q == 53528913))) else (if q < 53880791 then (if q < 53877889 then (q == 53547650) else (q == 53877889)) else (if q < 53992434 then (q == 53880791) else (q == 53992434)))) else (if q < 54276448 then (if q < 54109252 then (q == 54047987) else (if q < 54159630 then (q == 54109252) else (q == 54159630))) else (if q < 54560038 then (if q < 54313418 then (q == 54276448) else (q == 54313418)) else (if q < 54628326 then (q == 54560038) else (q == 54628326)))))) else (if q < 56338486 then (if q < 55495904 then (if q < 55060375 then (if q < 54893179 then (q == 54890569) else (if q < 54995567 then (q == 54893179) else (q == 54995567))) else (if q < 55323196 then (if q < 55060953 then (q == 55060375) else (q == 55060953)) else (if q < 55325806 then (q == 55323196) else (q == 55325806)))) else (if q < 56007955 then (if q < 55640714 then (q == 55495904) else (if q < 55743102 then (q == 55640714) else (q == 55743102))) else (if q < 56076243 then (if q < 56073341 then (q == 56007955) else (q == 56073341)) else (if q < 56243439 then (q == 56076243) else (q == 56243439))))) else (if q < 57086021 then (if q < 56527029 then (if q < 56505682 then (q == 56338486) else (if q < 56508292 then (q == 56505682) else (q == 56508292))) else (if q < 56755490 then (if q < 56643847 then (q == 56527029) else (q == 56643847)) else (if q < 57085122 then (q == 56755490) else (q == 57085122)))) else (if q < 57974946 then (if q < 57255827 then (if q < 57088631 then (q == 57086021) else (q == 57088631)) else (if q < 57342262 then (q == 57255827) else (q == 57342262))) else (if q < 58267608 then (if q < 58091764 then (q == 57974946) else (q == 58091764)) else (if q < 58533039 then (q == 58267608) else (q == 58533039))))))) else (if q < 63596227 then (if q < 61071143 then (if q < 60058755 then (if q < 59168931 then (if q < 58722481 then (q == 58610838) else (if q < 58839299 then (q == 58722481) else (q == 58839299))) else (if q < 59623226 then (if q < 59280574 then (q == 59168931) else (q == 59280574)) else (if q < 59715525 then (q == 59623226) else (q == 59715525)))) else (if q < 60463060 then (if q < 60181319 then (q == 60058755) else (if q < 60351417 then (q == 60181319) else (q == 60351417))) else (if q < 60806290 then (if q < 60616848 then (q == 60463060) else (q == 60616848)) else (if q < 61068533 then (q == 60806290) else (q == 61068533))))) else (if q < 62376771 then (if q < 61629236 then (if q < 61363805 then (q == 61071143) else (if q < 61364383 then (q == 61363805) else (q == 61364383))) else (if q < 61818678 then (if q < 61799334 then (q == 61629236) else (q == 61799334)) else (if q < 62148310 then (q == 61818678) else (q == 62148310)))) else (if q < 62830459 then (if q < 62546869 then (q == 62376771) else (if q < 62811722 then (q == 62546869) else (q == 62811722))) else (if q < 63330796 then (if q < 63263086 then (q == 62830459) else (q == 63263086)) else (if q < 63559257 then (q == 63330796) else (q == 63559257)))))) else (if q < 67374573 then (if q < 65346895 then (if q < 64445572 then (if q < 64278376 then (q == 63596227) else (if q < 64343762 then (q == 64278376) else (q == 64343762))) else (if q < 64914268 then (if q < 64778713 then (q == 64445572) else (q == 64778713)) else (if q < 65025911 then (q == 64914268) else (q == 65025911)))) else (if q < 66359283 then (if q < 65526248 then (q == 65346895) else (if q < 65926656 then (q == 65526248) else (q == 65926656))) else (if q < 66529381 then (if q < 66362185 then (q == 66359283) else (q == 66362185)) else (if q < 67109720 then (q == 66529381) else (q == 67109720))))) else (if q < 69508760 then (if q < 68122108 then (if q < 67541769 then (q == 67374573) else (if q < 67893647 then (q == 67541769) else (q == 67893647))) else (if q < 69008423 then (if q < 68326274 then (q == 68122108) else (q == 68326274)) else (if q < 69341564 then (q == 69008423) else (q == 69341564)))) else (if q < 74071611 then (if q < 71092232 then (if q < 70089099 then (q == 69508760) else (q == 70089099)) else (if q < 72104620 then (q == 71092232) else (q == 72104620))) else (if q < 75812190 then (if q < 74629704 then (q == 74071611) else (q == 74629704)) else (if q < 80375041 then (q == 75812190) else (q == 80375041)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 248595793 21207529 hit4) (upCost.drop 0) 4 77218161 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 14) 2 80375041 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 14) 1 60843088 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 13) 2 80375041 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 80375041 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 80375041 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 13) 1 61142607 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 12) 2 80375041 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 80375041 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 80375041 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 12) 1 61634060 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 11) 2 80375041 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 80375041 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 80375041 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 11) 1 62179396 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 10) 2 80375041 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 80375041 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 80375041 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 10) 1 62373802 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 9) 2 80375041 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 80375041 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 80375041 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 9) 1 63447053 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 8) 2 80375041 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 80375041 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 80375041 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 8) 1 63682989 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 7) 2 80375041 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 80375041 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 80375041 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 7) 1 64177366 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 6) 2 80375041 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 80375041 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 80375041 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 6) 1 64436119 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 5) 2 80375041 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 80375041 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 80375041 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 5) 1 66160620 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 4) 2 80375041 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 80375041 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 80375041 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 4) 1 68205845 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 3) 2 80375041 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 80375041 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 80375041 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 3) 1 68965280 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 2) 2 80375041 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 80375041 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 80375041 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 2) 1 69360366 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 1) 2 80375041 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 80375041 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 80375041 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 1) 1 70182187 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 80375041 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 2 80375041 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 2 80375041 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 248595793 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 248595793 98425690 2 4 21207529 18050649 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := SparseExchangePoints.answer
