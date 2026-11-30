import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 250017334+79730347 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 28718783 then (if q < 23141894 then (if q < 21023660 then (if q < 20046518 then (if q < 19575743 then (if q < 19299626 then (if q < 19203634 then (if q < 19159382 then (if q < 19086780 then (q == 19071674) else (if q < 19158739 then (q == 19086780) else (q == 19158739))) else (if q < 19186859 then (if q < 19178247 then (q == 19159382) else (q == 19178247)) else (if q < 19196097 then (q == 19186859) else (q == 19196097)))) else (if q < 19268173 then (if q < 19230909 then (q == 19203634) else (if q < 19265508 then (q == 19230909) else (q == 19265508))) else (if q < 19270382 then (if q < 19268816 then (q == 19268173) else (q == 19268816)) else (if q < 19298983 then (q == 19270382) else (q == 19298983))))) else (if q < 19443100 then (if q < 19375402 then (if q < 19315022 then (q == 19299626) else (if q < 19343687 then (q == 19315022) else (q == 19343687))) else (if q < 19386786 then (if q < 19379816 then (q == 19375402) else (q == 19379816)) else (if q < 19410626 then (q == 19386786) else (q == 19410626)))) else (if q < 19540251 then (if q < 19497152 then (if q < 19468487 then (q == 19443100) else (q == 19468487)) else (if q < 19526623 then (q == 19497152) else (q == 19526623))) else (if q < 19562083 then (if q < 19561440 then (q == 19540251) else (q == 19561440)) else (if q < 19572148 then (q == 19562083) else (q == 19572148)))))) else (if q < 19725613 then (if q < 19673083 then (if q < 19597231 then (if q < 19586709 then (q == 19575743) else (if q < 19589319 then (q == 19586709) else (q == 19589319))) else (if q < 19640330 then (if q < 19636057 then (q == 19597231) else (q == 19636057)) else (if q < 19666867 then (q == 19640330) else (q == 19666867)))) else (if q < 19698352 then (if q < 19682853 then (q == 19673083) else (if q < 19685177 then (q == 19682853) else (q == 19685177))) else (if q < 19705933 then (if q < 19700962 then (q == 19698352) else (q == 19700962)) else (if q < 19715987 then (q == 19705933) else (q == 19715987))))) else (if q < 19937053 then (if q < 19906274 then (if q < 19810931 then (q == 19725613) else (if q < 19836318 then (q == 19810931) else (q == 19836318))) else (if q < 19922791 then (if q < 19908884 then (q == 19906274) else (q == 19908884)) else (if q < 19929324 then (q == 19922791) else (q == 19929324)))) else (if q < 20015708 then (if q < 19962174 then (if q < 19945096 then (q == 19937053) else (q == 19945096)) else (if q < 19978444 then (q == 19962174) else (q == 19978444))) else (if q < 20031493 then (if q < 20018318 then (q == 20015708) else (q == 20018318)) else (if q < 20046487 then (q == 20031493) else (q == 20046487))))))) else (if q < 20498086 then (if q < 20274158 then (if q < 20154978 then (if q < 20073174 then (if q < 20049128 then (q == 20046518) else (if q < 20062557 then (q == 20049128) else (q == 20062557))) else (if q < 20098561 then (if q < 20077297 then (q == 20073174) else (q == 20077297)) else (if q < 20134321 then (q == 20098561) else (q == 20134321)))) else (if q < 20190635 then (if q < 20162515 then (q == 20154978) else (if q < 20171127 then (q == 20162515) else (q == 20171127))) else (if q < 20264412 then (if q < 20216022 then (q == 20190635) else (q == 20216022)) else (if q < 20271949 then (q == 20264412) else (q == 20271949))))) else (if q < 20311371 then (if q < 20287786 then (if q < 20280561 then (q == 20274158) else (if q < 20287734 then (q == 20280561) else (q == 20287734))) else (if q < 20302759 then (if q < 20295222 then (q == 20287786) else (q == 20295222)) else (if q < 20308975 then (q == 20302759) else (q == 20308975)))) else (if q < 20365023 then (if q < 20336854 then (if q < 20311585 then (q == 20311371) else (q == 20311585)) else (if q < 20339754 then (q == 20336854) else (q == 20339754))) else (if q < 20387865 then (if q < 20383592 then (q == 20365023) else (q == 20383592)) else (if q < 20414402 then (q == 20387865) else (q == 20414402)))))) else (if q < 20747543 then (if q < 20670326 then (if q < 20573828 then (if q < 20557679 then (q == 20498086) else (if q < 20565216 then (q == 20557679) else (q == 20565216))) else (if q < 20607299 then (if q < 20599097 then (q == 20573828) else (q == 20599097)) else (if q < 20651551 then (q == 20607299) else (q == 20651551)))) else (if q < 20695241 then (if q < 20684588 then (if q < 20676859 then (q == 20670326) else (q == 20676859)) else (if q < 20692631 then (q == 20684588) else (q == 20692631))) else (if q < 20711676 then (if q < 20709066 then (q == 20695241) else (q == 20709066)) else (if q < 20716733 then (q == 20711676) else (q == 20716733))))) else (if q < 20846096 then (if q < 20795199 then (if q < 20791604 then (q == 20747543) else (if q < 20794022 then (q == 20791604) else (q == 20794022))) else (if q < 20823319 then (if q < 20820709 then (q == 20795199) else (q == 20820709)) else (if q < 20824832 then (q == 20823319) else (q == 20824832)))) else (if q < 20935443 then (if q < 20904633 then (if q < 20848706 then (q == 20846096) else (q == 20848706)) else (if q < 20918662 then (q == 20904633) else (q == 20918662))) else (if q < 20948872 then (if q < 20945069 then (q == 20935443) else (q == 20945069)) else (if q < 21010000 then (q == 20948872) else (q == 21010000)))))))) else (if q < 22047014 then (if q < 21512377 then (if q < 21284337 then (if q < 21102337 then (if q < 21035269 then (if q < 21028096 then (q == 21023660) else (if q < 21034626 then (q == 21028096) else (q == 21034626))) else (if q < 21058906 then (if q < 21045148 then (q == 21035269) else (q == 21045148)) else (if q < 21087289 then (q == 21058906) else (q == 21087289)))) else (if q < 21163904 then (if q < 21133094 then (q == 21102337) else (if q < 21153850 then (q == 21133094) else (q == 21153850))) else (if q < 21197900 then (if q < 21174903 then (q == 21163904) else (q == 21174903)) else (if q < 21282013 then (q == 21197900) else (q == 21282013))))) else (if q < 21426361 then (if q < 21354191 then (if q < 21315147 then (q == 21284337) else (if q < 21321363 then (q == 21315147) else (q == 21321363))) else (if q < 21372133 then (if q < 21359302 then (q == 21354191) else (q == 21359302)) else (if q < 21410091 then (q == 21372133) else (q == 21410091)))) else (if q < 21481567 then (if q < 21459211 then (if q < 21435478 then (q == 21426361) else (q == 21435478)) else (if q < 21463625 then (q == 21459211) else (q == 21463625))) else (if q < 21494435 then (if q < 21487380 then (q == 21481567) else (q == 21487380)) else (if q < 21510474 then (q == 21494435) else (q == 21510474)))))) else (if q < 21774834 then (if q < 21663939 then (if q < 21542734 then (if q < 21512767 then (q == 21512377) else (if q < 21539139 then (q == 21512767) else (q == 21539139))) else (if q < 21610432 then (if q < 21577604 then (q == 21542734) else (q == 21577604)) else (if q < 21652168 then (q == 21610432) else (q == 21652168)))) else (if q < 21719866 then (if q < 21692604 then (if q < 21682978 then (q == 21663939) else (q == 21682978)) else (if q < 21698374 then (q == 21692604) else (q == 21698374))) else (if q < 21750676 then (if q < 21721454 then (q == 21719866) else (q == 21721454)) else (if q < 21756892 then (q == 21750676) else (q == 21756892))))) else (if q < 21914411 then (if q < 21792683 then (if q < 21782161 then (q == 21774834) else (if q < 21784771 then (q == 21782161) else (q == 21784771))) else (if q < 21807587 then (if q < 21804977 then (q == 21792683) else (q == 21804977)) else (if q < 21851839 then (q == 21807587) else (q == 21851839)))) else (if q < 21947831 then (if q < 21945221 then (if q < 21917021 then (q == 21914411) else (q == 21917021)) else (if q < 21945435 then (q == 21945221) else (q == 21945435))) else (if q < 22028905 then (if q < 22013133 then (q == 21947831) else (q == 22013133)) else (if q < 22029548 then (q == 22028905) else (q == 22029548))))))) else (if q < 22760668 then (if q < 22396789 then (if q < 22207678 then (if q < 22156983 then (if q < 22138118 then (q == 22047014) else (if q < 22140548 then (q == 22138118) else (q == 22140548))) else (if q < 22182370 then (if q < 22157626 then (q == 22156983) else (q == 22157626)) else (if q < 22183013 then (q == 22182370) else (q == 22183013)))) else (if q < 22278362 then (if q < 22210288 then (q == 22207678) else (if q < 22247552 then (q == 22210288) else (q == 22247552))) else (if q < 22357967 then (if q < 22294013 then (q == 22278362) else (q == 22294013)) else (if q < 22366579 then (q == 22357967) else (q == 22366579))))) else (if q < 22550254 then (if q < 22476013 then (if q < 22445909 then (q == 22396789) else (if q < 22467401 then (q == 22445909) else (q == 22467401))) else (if q < 22506823 then (if q < 22498211 then (q == 22476013) else (q == 22498211)) else (if q < 22540819 then (q == 22506823) else (q == 22540819)))) else (if q < 22622820 then (if q < 22566088 then (if q < 22555122 then (q == 22550254) else (q == 22555122)) else (if q < 22599374 then (q == 22566088) else (q == 22599374))) else (if q < 22695366 then (if q < 22664556 then (q == 22622820) else (q == 22664556)) else (if q < 22732254 then (q == 22695366) else (q == 22732254)))))) else (if q < 22929484 then (if q < 22796552 then (if q < 22776440 then (if q < 22763064 then (q == 22760668) else (if q < 22769280 then (q == 22763064) else (q == 22769280))) else (if q < 22779050 then (if q < 22776951 then (q == 22776440) else (q == 22776951)) else (if q < 22794549 then (q == 22779050) else (q == 22794549)))) else (if q < 22886385 then (if q < 22820050 then (if q < 22807219 then (q == 22796552) else (q == 22807219)) else (if q < 22885653 then (q == 22820050) else (q == 22885653))) else (if q < 22907128 then (if q < 22904518 then (q == 22886385) else (q == 22904518)) else (if q < 22917195 then (q == 22907128) else (q == 22917195))))) else (if q < 22995087 then (if q < 22957823 then (if q < 22929905 then (q == 22929484) else (if q < 22932515 then (q == 22929905) else (q == 22932515))) else (if q < 22960684 then (if q < 22960294 then (q == 22957823) else (q == 22960294)) else (if q < 22990651 then (q == 22960684) else (q == 22990651)))) else (if q < 23032681 then (if q < 23025521 then (if q < 23025144 then (q == 22995087) else (q == 23025144)) else (if q < 23025897 then (q == 23025521) else (q == 23025897))) else (if q < 23100085 then (if q < 23041293 then (q == 23032681) else (q == 23041293)) else (if q < 23130895 then (q == 23100085) else (q == 23130895))))))))) else (if q < 25390210 then (if q < 24224868 then (if q < 23688445 then (if q < 23362328 then (if q < 23222751 then (if q < 23178609 then (if q < 23144324 then (q == 23141894) else (if q < 23169371 then (q == 23144324) else (q == 23169371))) else (if q < 23186146 then (if q < 23179652 then (q == 23178609) else (q == 23179652)) else (if q < 23194758 then (q == 23186146) else (q == 23194758)))) else (if q < 23252894 then (if q < 23248020 then (q == 23222751) else (if q < 23251328 then (q == 23248020) else (q == 23251328))) else (if q < 23288354 then (if q < 23282138 then (q == 23252894) else (q == 23282138)) else (if q < 23297789 then (q == 23288354) else (q == 23297789))))) else (if q < 23544087 then (if q < 23393352 then (if q < 23370355 then (q == 23362328) else (if q < 23393138 then (q == 23370355) else (q == 23393138))) else (if q < 23479789 then (if q < 23477465 then (q == 23393352) else (q == 23477465)) else (if q < 23510599 then (q == 23479789) else (q == 23510599)))) else (if q < 23630930 then (if q < 23554754 then (if q < 23544595 then (q == 23544087) else (q == 23544595)) else (if q < 23567585 then (q == 23554754) else (q == 23567585))) else (if q < 23665365 then (if q < 23655595 then (q == 23630930) else (q == 23655595)) else (if q < 23677019 then (q == 23665365) else (q == 23677019)))))) else (if q < 23998220 then (if q < 23888786 then (if q < 23773056 then (if q < 23707829 then (q == 23688445) else (if q < 23708219 then (q == 23707829) else (q == 23708219))) else (if q < 23808940 then (if q < 23788828 then (q == 23773056) else (q == 23788828)) else (if q < 23818830 then (q == 23808940) else (q == 23818830)))) else (if q < 23916906 then (if q < 23891396 then (q == 23888786) else (if q < 23893826 then (q == 23891396) else (q == 23893826))) else (if q < 23942293 then (if q < 23918909 then (q == 23916906) else (q == 23918909)) else (if q < 23970286 then (q == 23942293) else (q == 23970286))))) else (if q < 24045069 then (if q < 24003039 then (if q < 24000429 then (q == 23998220) else (if q < 24000830 then (q == 24000429) else (q == 24000830))) else (if q < 24029030 then (if q < 24014005 then (q == 24003039) else (q == 24014005)) else (if q < 24031640 then (q == 24029030) else (q == 24031640)))) else (if q < 24140673 then (if q < 24109863 then (if q < 24047291 then (q == 24045069) else (q == 24047291)) else (if q < 24112473 then (q == 24109863) else (q == 24112473))) else (if q < 24198534 then (if q < 24143283 then (q == 24140673) else (q == 24143283)) else (if q < 24224357 then (q == 24198534) else (q == 24224357))))))) else (if q < 24736271 then (if q < 24473814 then (if q < 24370377 then (if q < 24294097 then (if q < 24242299 then (q == 24224868) else (if q < 24291487 then (q == 24242299) else (q == 24291487))) else (if q < 24334302 then (if q < 24333570 then (q == 24294097) else (q == 24333570)) else (if q < 24365112 then (q == 24334302) else (q == 24365112)))) else (if q < 24403130 then (if q < 24377822 then (q == 24370377) else (if q < 24395764 then (q == 24377822) else (q == 24395764))) else (if q < 24412900 then (if q < 24405740 then (q == 24403130) else (q == 24405740)) else (if q < 24443004 then (q == 24412900) else (q == 24443004))))) else (if q < 24638931 then (if q < 24566365 then (if q < 24480598 then (q == 24473814) else (if q < 24556475 then (q == 24480598) else (q == 24556475))) else (if q < 24627569 then (if q < 24589811 then (q == 24566365) else (q == 24589811)) else (if q < 24634063 then (q == 24627569) else (q == 24634063)))) else (if q < 24675143 then (if q < 24666444 then (if q < 24652838 then (q == 24638931) else (q == 24652838)) else (if q < 24667100 then (q == 24666444) else (q == 24667100))) else (if q < 24699245 then (if q < 24677753 then (q == 24675143) else (q == 24677753)) else (if q < 24730055 then (q == 24699245) else (q == 24730055)))))) else (if q < 25041418 then (if q < 24831218 then (if q < 24776534 then (if q < 24748365 then (q == 24736271) else (if q < 24761540 then (q == 24748365) else (q == 24761540))) else (if q < 24807344 then (if q < 24779175 then (q == 24776534) else (q == 24779175)) else (if q < 24828608 then (q == 24807344) else (q == 24828608)))) else (if q < 24992004 then (if q < 24931297 then (if q < 24901174 then (q == 24831218) else (q == 24901174)) else (if q < 24972403 then (q == 24931297) else (q == 24972403))) else (if q < 25008284 then (if q < 24992512 then (q == 24992004) else (q == 24992512)) else (if q < 25010608 then (q == 25008284) else (q == 25010608))))) else (if q < 25161749 then (if q < 25081837 then (if q < 25041632 then (q == 25041418) else (if q < 25069801 then (q == 25041632) else (q == 25069801))) else (if q < 25136362 then (if q < 25112647 then (q == 25081837) else (q == 25112647)) else (if q < 25143247 then (q == 25136362) else (q == 25143247)))) else (if q < 25336703 then (if q < 25236745 then (if q < 25228133 then (q == 25161749) else (q == 25228133)) else (if q < 25303875 then (q == 25236745) else (q == 25303875))) else (if q < 25375104 then (if q < 25337346 then (q == 25336703) else (q == 25337346)) else (if q < 25381598 then (q == 25375104) else (q == 25381598)))))))) else (if q < 27008409 then (if q < 26123060 then (if q < 25755819 then (if q < 25578753 then (if q < 25446780 then (if q < 25425288 then (q == 25390210) else (if q < 25446137 then (q == 25425288) else (q == 25446137))) else (if q < 25477590 then (if q < 25476947 then (q == 25446780) else (q == 25476947)) else (if q < 25492986 then (q == 25477590) else (q == 25492986)))) else (if q < 25678832 then (if q < 25646451 then (q == 25578753) else (if q < 25647117 then (q == 25646451) else (q == 25647117))) else (if q < 25739404 then (if q < 25690216 then (q == 25678832) else (q == 25690216)) else (if q < 25740047 then (q == 25739404) else (q == 25740047))))) else (if q < 25892749 then (if q < 25800582 then (if q < 25775195 then (q == 25755819) else (if q < 25775931 then (q == 25775195) else (q == 25775931))) else (if q < 25860817 then (if q < 25843681 then (q == 25800582) else (q == 25843681)) else (if q < 25883897 then (q == 25860817) else (q == 25883897)))) else (if q < 26014282 then (if q < 26004392 then (if q < 25909284 then (q == 25892749) else (q == 25909284)) else (if q < 26012060 then (q == 26004392) else (q == 26012060))) else (if q < 26086848 then (if q < 26084238 then (q == 26014282) else (q == 26084238)) else (if q < 26114361 then (q == 26086848) else (q == 26114361)))))) else (if q < 26489549 then (if q < 26265604 then (if q < 26196282 then (if q < 26165525 then (q == 26123060) else (if q < 26193672 then (q == 26165525) else (q == 26193672))) else (if q < 26227092 then (if q < 26224482 then (q == 26196282) else (q == 26224482)) else (if q < 26240521 then (q == 26227092) else (q == 26240521)))) else (if q < 26437751 then (if q < 26349091 then (if q < 26276525 then (q == 26265604) else (q == 26276525)) else (if q < 26393986 then (q == 26349091) else (q == 26393986))) else (if q < 26486939 then (if q < 26458525 then (q == 26437751) else (q == 26458525)) else (if q < 26489335 then (q == 26486939) else (q == 26489335))))) else (if q < 26761562 then (if q < 26591216 then (if q < 26523466 then (q == 26489549) else (if q < 26591164 then (q == 26523466) else (q == 26591164))) else (if q < 26751792 then (if q < 26640284 then (q == 26591216) else (q == 26640284)) else (if q < 26758952 then (q == 26751792) else (q == 26758952)))) else (if q < 26898288 then (if q < 26870595 then (if q < 26868165 then (q == 26761562) else (q == 26868165)) else (if q < 26873205 then (q == 26870595) else (q == 26873205))) else (if q < 26915027 then (if q < 26912417 then (q == 26898288) else (q == 26912417)) else (if q < 26977599 then (q == 26915027) else (q == 26977599))))))) else (if q < 27690731 then (if q < 27270866 then (if q < 27126749 then (if q < 27026670 then (if q < 27015106 then (q == 27008409) else (if q < 27024060 then (q == 27015106) else (q == 27024060))) else (if q < 27096626 then (if q < 27095034 then (q == 27026670) else (q == 27095034)) else (if q < 27098629 then (q == 27096626) else (q == 27098629)))) else (if q < 27208063 then (if q < 27203736 then (q == 27126749) else (if q < 27206060 then (q == 27203736) else (q == 27206060))) else (if q < 27238873 then (if q < 27236870 then (q == 27208063) else (q == 27236870)) else (if q < 27248499 then (q == 27238873) else (q == 27248499))))) else (if q < 27526599 then (if q < 27459977 then (if q < 27338699 then (q == 27270866) else (if q < 27357201 then (q == 27338699) else (q == 27357201))) else (if q < 27501330 then (if q < 27499327 then (q == 27459977) else (q == 27499327)) else (if q < 27509097 then (q == 27501330) else (q == 27509097)))) else (if q < 27645823 then (if q < 27550097 then (if q < 27537266 then (q == 27526599) else (q == 27537266)) else (if q < 27613442 then (q == 27550097) else (q == 27613442))) else (if q < 27662562 then (if q < 27659531 then (q == 27645823) else (q == 27659531)) else (if q < 27690341 then (q == 27662562) else (q == 27690341)))))) else (if q < 28206869 then (if q < 27924805 then (if q < 27771340 then (if q < 27713521 then (q == 27690731) else (if q < 27762641 then (q == 27713521) else (q == 27762641))) else (if q < 27846164 then (if q < 27842569 then (q == 27771340) else (q == 27842569)) else (if q < 27859740 then (q == 27846164) else (q == 27859740)))) else (if q < 27986408 then (if q < 27955598 then (if q < 27952798 then (q == 27924805) else (q == 27952798)) else (if q < 27971383 then (q == 27955598) else (q == 27971383))) else (if q < 28088201 then (if q < 27996034 then (q == 27986408) else (q == 27996034)) else (if q < 28111017 then (q == 28088201) else (q == 28111017))))) else (if q < 28360977 then (if q < 28248865 then (if q < 28207512 then (q == 28206869) else (if q < 28220451 then (q == 28207512) else (q == 28220451))) else (if q < 28316082 then (if q < 28251261 then (q == 28248865) else (q == 28251261)) else (if q < 28360334 then (q == 28316082) else (q == 28360334)))) else (if q < 28513718 then (if q < 28456326 then (if q < 28425516 then (q == 28360977) else (q == 28425516)) else (if q < 28461056 then (q == 28456326) else (q == 28461056))) else (if q < 28607275 then (if q < 28538987 then (q == 28513718) else (q == 28538987)) else (if q < 28648956 then (q == 28607275) else (q == 28648956)))))))))) else (if q < 35932983 then (if q < 32302061 then (if q < 30446713 then (if q < 29554758 then (if q < 29095159 then (if q < 28967986 then (if q < 28872128 then (if q < 28858552 then (q == 28718783) else (if q < 28869518 then (q == 28858552) else (q == 28869518))) else (if q < 28954915 then (if q < 28954404 then (q == 28872128) else (q == 28954404)) else (if q < 28957014 then (q == 28954915) else (q == 28957014)))) else (if q < 28998796 then (if q < 28974516 then (q == 28967986) else (if q < 28982097 then (q == 28974516) else (q == 28982097))) else (if q < 29064349 then (if q < 29063617 then (q == 28998796) else (q == 29063617)) else (if q < 29093740 then (q == 29064349) else (q == 29093740))))) else (if q < 29261253 then (if q < 29173051 then (if q < 29107869 then (q == 29095159) else (if q < 29110479 then (q == 29107869) else (q == 29110479))) else (if q < 29210558 then (if q < 29203861 then (q == 29173051) else (q == 29203861)) else (if q < 29219257 then (q == 29210558) else (q == 29219257)))) else (if q < 29403515 then (if q < 29357616 then (if q < 29294081 then (q == 29261253) else (q == 29294081)) else (if q < 29372722 then (q == 29357616) else (q == 29372722))) else (if q < 29445324 then (if q < 29434325 then (q == 29403515) else (q == 29434325)) else (if q < 29466318 then (q == 29445324) else (q == 29466318)))))) else (if q < 29994485 then (if q < 29738331 then (if q < 29661344 then (if q < 29585568 then (q == 29554758) else (if q < 29619663 then (q == 29585568) else (q == 29619663))) else (if q < 29722051 then (if q < 29696782 then (q == 29661344) else (q == 29696782)) else (if q < 29729632 then (q == 29722051) else (q == 29729632)))) else (if q < 29966792 then (if q < 29848025 then (q == 29738331) else (if q < 29891796 then (q == 29848025) else (q == 29891796))) else (if q < 29986904 then (if q < 29968795 then (q == 29966792) else (q == 29968795)) else (if q < 29991875 then (q == 29986904) else (q == 29991875))))) else (if q < 30194826 then (if q < 30096873 then (if q < 30055192 then (q == 29994485) else (if q < 30078008 then (q == 30055192) else (q == 30078008))) else (if q < 30122260 then (if q < 30120257 then (q == 30096873) else (q == 30120257)) else (if q < 30187442 then (q == 30122260) else (q == 30187442)))) else (if q < 30317435 then (if q < 30304260 then (if q < 30218252 then (q == 30194826) else (q == 30218252)) else (if q < 30306469 then (q == 30304260) else (q == 30306469))) else (if q < 30415903 then (if q < 30335070 then (q == 30317435) else (q == 30335070)) else (if q < 30420263 then (q == 30415903) else (q == 30420263))))))) else (if q < 31295942 then (if q < 30934977 then (if q < 30716330 then (if q < 30573728 then (if q < 30480709 then (q == 30446713) else (if q < 30505978 then (q == 30480709) else (q == 30505978))) else (if q < 30622796 then (if q < 30597527 then (q == 30573728) else (q == 30597527)) else (if q < 30709170 then (q == 30622796) else (q == 30709170)))) else (if q < 30825543 then (if q < 30734439 then (q == 30716330) else (if q < 30742020 then (q == 30734439) else (q == 30742020))) else (if q < 30869795 then (if q < 30844408 then (q == 30825543) else (q == 30844408)) else (if q < 30893241 then (q == 30869795) else (q == 30893241))))) else (if q < 31064970 then (if q < 30981183 then (if q < 30942361 then (q == 30934977) else (if q < 30965787 then (q == 30942361) else (q == 30965787))) else (if q < 31033485 then (if q < 31002675 then (q == 30981183) else (q == 31002675)) else (if q < 31051795 then (q == 31033485) else (q == 31051795)))) else (if q < 31134648 then (if q < 31082605 then (if q < 31067580 then (q == 31064970) else (q == 31067580)) else (if q < 31109261 then (q == 31082605) else (q == 31109261))) else (if q < 31186248 then (if q < 31177549 then (q == 31134648) else (q == 31177549)) else (if q < 31228244 then (q == 31186248) else (q == 31228244)))))) else (if q < 31933783 then (if q < 31728718 then (if q < 31345062 then (if q < 31321211 then (q == 31295942) else (if q < 31339713 then (q == 31321211) else (q == 31339713))) else (if q < 31628335 then (if q < 31439792 then (q == 31345062) else (q == 31439792)) else (if q < 31640776 then (q == 31628335) else (q == 31640776)))) else (if q < 31825081 then (if q < 31750210 then (if q < 31745153 then (q == 31728718) else (q == 31745153)) else (if q < 31781020 then (q == 31750210) else (q == 31781020))) else (if q < 31856796 then (if q < 31828676 then (q == 31825081) else (q == 31828676)) else (if q < 31882183 then (q == 31856796) else (q == 31882183))))) else (if q < 32087248 then (if q < 31968920 then (if q < 31938110 then (q == 31933783) else (if q < 31953895 then (q == 31938110) else (q == 31953895))) else (if q < 32043477 then (if q < 31978546 then (q == 31968920) else (q == 31978546)) else (if q < 32070713 then (q == 32043477) else (q == 32070713)))) else (if q < 32189937 then (if q < 32164247 then (if q < 32161817 then (q == 32087248) else (q == 32161817)) else (if q < 32187327 then (q == 32164247) else (q == 32187327))) else (if q < 32271251 then (if q < 32231377 then (q == 32189937) else (q == 32231377)) else (if q < 32273460 then (q == 32271251) else (q == 32273460)))))))) else (if q < 34133562 then (if q < 33193070 then (if q < 32792979 then (if q < 32468955 then (if q < 32382894 then (if q < 32315490 then (q == 32302061) else (if q < 32317712 then (q == 32315490) else (q == 32317712))) else (if q < 32413704 then (if q < 32390278 then (q == 32382894) else (q == 32390278)) else (if q < 32443568 then (q == 32413704) else (q == 32443568)))) else (if q < 32564518 then (if q < 32499712 then (q == 32468955) else (if q < 32530522 then (q == 32499712) else (q == 32530522))) else (if q < 32676161 then (if q < 32589787 then (q == 32564518) else (q == 32589787)) else (if q < 32701430 then (q == 32676161) else (q == 32701430))))) else (if q < 33018786 then (if q < 32909352 then (if q < 32818248 then (q == 32792979) else (if q < 32841064 then (q == 32818248) else (q == 32841064))) else (if q < 32950498 then (if q < 32948174 then (q == 32909352) else (q == 32948174)) else (if q < 32981308 then (q == 32950498) else (q == 32981308)))) else (if q < 33101639 then (if q < 33064992 then (if q < 33049596 then (q == 33018786) else (q == 33049596)) else (if q < 33076252 then (q == 33064992) else (q == 33076252))) else (if q < 33174205 then (if q < 33171595 then (q == 33101639) else (q == 33171595)) else (if q < 33176635 then (q == 33174205) else (q == 33176635)))))) else (if q < 33679294 then (if q < 33312053 then (if q < 33276593 then (if q < 33218457 then (q == 33193070) else (if q < 33243765 then (q == 33218457) else (q == 33243765))) else (if q < 33283639 then (if q < 33281029 then (q == 33276593) else (q == 33281029)) else (if q < 33311839 then (q == 33283639) else (q == 33311839)))) else (if q < 33416837 then (if q < 33330100 then (if q < 33314449 then (q == 33312053) else (q == 33314449)) else (if q < 33386027 then (q == 33330100) else (q == 33386027))) else (if q < 33576906 then (if q < 33574296 then (q == 33416837) else (q == 33574296)) else (if q < 33602175 then (q == 33576906) else (q == 33602175))))) else (if q < 33916872 then (if q < 33763407 then (if q < 33695709 then (q == 33679294) else (if q < 33712144 then (q == 33695709) else (q == 33712144))) else (if q < 33823787 then (if q < 33812527 then (q == 33763407) else (q == 33812527)) else (if q < 33849174 then (q == 33823787) else (q == 33849174)))) else (if q < 34024128 then (if q < 33940605 then (if q < 33921740 then (q == 33916872) else (q == 33921740)) else (if q < 33965992 then (q == 33940605) else (q == 33965992))) else (if q < 34037704 then (if q < 34031174 then (q == 34024128) else (q == 34031174)) else (if q < 34061984 then (q == 34037704) else (q == 34061984))))))) else (if q < 35047482 then (if q < 34698842 then (if q < 34429225 then (if q < 34324441 then (if q < 34164372 then (q == 34133562) else (if q < 34288981 then (q == 34164372) else (q == 34288981))) else (if q < 34398415 then (if q < 34357269 then (q == 34324441) else (q == 34357269)) else (if q < 34426829 then (q == 34398415) else (q == 34426829)))) else (if q < 34510942 then (if q < 34466703 then (q == 34429225) else (if q < 34497513 then (q == 34466703) else (q == 34497513))) else (if q < 34664407 then (if q < 34619512 then (q == 34510942) else (q == 34619512)) else (if q < 34691682 then (q == 34664407) else (q == 34691682))))) else (if q < 34852307 then (if q < 34759756 then (if q < 34724532 then (q == 34698842) else (if q < 34728946 then (q == 34724532) else (q == 34728946))) else (if q < 34785239 then (if q < 34759970 then (q == 34759756) else (q == 34759970)) else (if q < 34808055 then (q == 34785239) else (q == 34808055)))) else (if q < 35022213 then (if q < 34924873 then (if q < 34917489 then (q == 34852307) else (q == 34917489)) else (if q < 34948299 then (q == 34924873) else (q == 34948299))) else (if q < 35034307 then (if q < 35031983 then (q == 35022213) else (q == 35031983)) else (if q < 35036516 then (q == 35034307) else (q == 35036516)))))) else (if q < 35439217 then (if q < 35185448 then (if q < 35143626 then (if q < 35050092 then (q == 35047482) else (if q < 35065117 then (q == 35050092) else (q == 35065117))) else (if q < 35160061 then (if q < 35145950 then (q == 35143626) else (q == 35145950)) else (if q < 35176760 then (q == 35160061) else (q == 35176760)))) else (if q < 35327574 then (if q < 35260444 then (if q < 35210756 then (q == 35185448) else (q == 35210756)) else (if q < 35297091 then (q == 35260444) else (q == 35297091))) else (if q < 35369657 then (if q < 35367047 then (q == 35327574) else (q == 35367047)) else (if q < 35413909 then (q == 35369657) else (q == 35413909))))) else (if q < 35732722 then (if q < 35507291 then (if q < 35476481 then (q == 35439217) else (if q < 35479091 then (q == 35476481) else (q == 35479091))) else (if q < 35623288 then (if q < 35509901 then (q == 35507291) else (q == 35509901)) else (if q < 35711230 then (q == 35623288) else (q == 35711230)))) else (if q < 35779518 then (if q < 35769748 then (if q < 35763532 then (q == 35732722) else (q == 35763532)) else (if q < 35772358 then (q == 35769748) else (q == 35772358))) else (if q < 35864695 then (if q < 35797627 then (q == 35779518) else (q == 35797627)) else (if q < 35907596 then (q == 35864695) else (q == 35907596))))))))) else (if q < 42375800 then (if q < 38393288 then (if q < 37120325 then (if q < 36482224 then (if q < 36195226 then (if q < 36044371 then (if q < 36025989 then (q == 35932983) else (if q < 36041761 then (q == 36025989) else (q == 36041761))) else (if q < 36169839 then (if q < 36146759 then (q == 36044371) else (q == 36146759)) else (if q < 36172449 then (q == 36169839) else (q == 36172449)))) else (if q < 36300224 then (if q < 36197836 then (q == 36195226) else (if q < 36255972 then (q == 36197836) else (q == 36255972))) else (if q < 36372790 then (if q < 36365406 then (q == 36300224) else (q == 36365406)) else (if q < 36396216 then (q == 36372790) else (q == 36396216))))) else (if q < 36894294 then (if q < 36775491 then (if q < 36513034 then (q == 36482224) else (if q < 36658673 then (q == 36513034) else (q == 36658673))) else (if q < 36809408 then (if q < 36791906 then (q == 36775491) else (q == 36791906)) else (if q < 36891864 then (q == 36809408) else (q == 36891864)))) else (if q < 37003507 then (if q < 36945371 then (if q < 36919984 then (q == 36894294) else (q == 36919984)) else (if q < 37001298 then (q == 36945371) else (q == 37001298))) else (if q < 37047759 then (if q < 37032108 then (q == 37003507) else (q == 37032108)) else (if q < 37112941 then (q == 37047759) else (q == 37112941)))))) else (if q < 37795039 then (if q < 37312612 then (if q < 37227435 then (if q < 37143751 then (q == 37120325) else (if q < 37159147 then (q == 37143751) else (q == 37159147))) else (if q < 37260569 then (if q < 37229759 then (q == 37227435) else (q == 37229759)) else (if q < 37294565 then (q == 37260569) else (q == 37294565)))) else (if q < 37489678 then (if q < 37380900 then (q == 37312612) else (if q < 37406208 then (q == 37380900) else (q == 37406208))) else (if q < 37643143 then (if q < 37523026 then (q == 37489678) else (q == 37523026)) else (if q < 37678221 then (q == 37643143) else (q == 37678221))))) else (if q < 38044496 then (if q < 37906682 then (if q < 37831686 then (q == 37795039) else (if q < 37904252 then (q == 37831686) else (q == 37904252))) else (if q < 37948504 then (if q < 37931765 then (q == 37906682) else (q == 37931765)) else (if q < 38013686 then (q == 37948504) else (q == 38013686)))) else (if q < 38257325 then (if q < 38237213 then (if q < 38060147 then (q == 38044496) else (q == 38060147)) else (if q < 38239823 then (q == 38237213) else (q == 38239823))) else (if q < 38339781 then (if q < 38306953 then (q == 38257325) else (q == 38306953)) else (if q < 38390678 then (q == 38339781) else (q == 38390678))))))) else (if q < 39990491 then (if q < 39349559 then (if q < 39004860 then (if q < 38493454 then (if q < 38449215 then (q == 38393288) else (if q < 38480025 then (q == 38449215) else (q == 38480025))) else (if q < 38742482 then (if q < 38646919 then (q == 38493454) else (q == 38646919)) else (if q < 38893217 then (q == 38742482) else (q == 38893217)))) else (if q < 39196750 then (if q < 39087316 then (q == 39004860) else (if q < 39126138 then (q == 39087316) else (q == 39126138))) else (if q < 39242956 then (if q < 39227560 then (q == 39196750) else (q == 39227560)) else (if q < 39279603 then (q == 39242956) else (q == 39279603))))) else (if q < 39490017 then (if q < 39396421 then (if q < 39352169 then (q == 39349559) else (if q < 39379682 then (q == 39352169) else (q == 39379682))) else (if q < 39461603 then (if q < 39458993 then (q == 39396421) else (q == 39458993)) else (if q < 39489803 then (q == 39461603) else (q == 39489803)))) else (if q < 39762030 then (if q < 39752260 then (if q < 39492413 then (q == 39490017) else (q == 39492413)) else (if q < 39754870 then (q == 39752260) else (q == 39754870))) else (if q < 39905605 then (if q < 39873673 then (q == 39762030) else (q == 39873673)) else (if q < 39915495 then (q == 39905605) else (q == 39915495)))))) else (if q < 41209947 then (if q < 40239948 then (if q < 40099704 then (if q < 40015574 then (q == 39990491) else (if q < 40027138 then (q == 40015574) else (q == 40027138))) else (if q < 40143956 then (if q < 40127217 then (q == 40099704) else (q == 40127217)) else (if q < 40209138 then (q == 40143956) else (q == 40209138)))) else (if q < 40927883 then (if q < 40502405 then (if q < 40341134 then (q == 40239948) else (q == 40341134)) else (if q < 40774418 then (q == 40502405) else (q == 40774418))) else (if q < 41088669 then (if q < 41027962 then (q == 40927883) else (q == 41027962)) else (if q < 41111485 then (q == 41088669) else (q == 41111485))))) else (if q < 41872596 then (if q < 41353522 then (if q < 41220919 then (q == 41209947) else (if q < 41251729 then (q == 41220919) else (q == 41251729))) else (if q < 41463491 then (if q < 41363412 then (q == 41353522) else (q == 41363412)) else (if q < 41514186 then (q == 41463491) else (q == 41514186)))) else (if q < 42211026 then (if q < 42101057 then (if q < 41957482 then (q == 41872596) else (q == 41957482)) else (if q < 42110947 then (q == 42101057) else (q == 42110947))) else (if q < 42222335 then (if q < 42219725 then (q == 42211026) else (q == 42219725)) else (if q < 42373190 then (q == 42222335) else (q == 42373190)))))))) else (if q < 47077848 then (if q < 44643211 then (if q < 43320513 then (if q < 42987372 then (if q < 42668836 then (if q < 42475879 then (q == 42375800) else (if q < 42559402 then (q == 42475879) else (q == 42559402))) else (if q < 42962103 then (if q < 42699646 then (q == 42668836) else (q == 42699646)) else (if q < 42969870 then (q == 42962103) else (q == 42969870)))) else (if q < 43195294 then (if q < 42994953 then (q == 42987372) else (if q < 43123335 then (q == 42994953) else (q == 43123335))) else (if q < 43304728 then (if q < 43223414 then (q == 43195294) else (q == 43223414)) else (if q < 43306937 then (q == 43304728) else (q == 43306937))))) else (if q < 44068048 then (if q < 43447181 then (if q < 43335538 then (q == 43320513) else (if q < 43416371 then (q == 43335538) else (q == 43416371))) else (if q < 43709638 then (if q < 43597995 then (q == 43447181) else (q == 43597995)) else (if q < 43981651 then (q == 43709638) else (q == 43981651)))) else (if q < 44317116 then (if q < 44135116 then (if q < 44109729 then (q == 44068048) else (q == 44109729)) else (if q < 44207682 then (q == 44135116) else (q == 44207682))) else (if q < 44442870 then (if q < 44347926 then (q == 44317116) else (q == 44347926)) else (if q < 44610383 then (q == 44442870) else (q == 44610383)))))) else (if q < 46058300 then (if q < 45429568 then (if q < 45045912 then (if q < 44752645 then (q == 44643211) else (if q < 44783455 then (q == 44752645) else (q == 44783455))) else (if q < 45190405 then (if q < 45071181 then (q == 45045912) else (q == 45071181)) else (if q < 45390746 then (q == 45190405) else (q == 45390746)))) else (if q < 45655599 then (if q < 45530990 then (if q < 45500180 then (q == 45429568) else (q == 45500180)) else (if q < 45583033 then (q == 45530990) else (q == 45583033))) else (if q < 45793447 then (if q < 45765033 then (q == 45655599) else (q == 45765033)) else (if q < 45795843 then (q == 45793447) else (q == 45795843))))) else (if q < 46284107 then (if q < 46174673 then (if q < 46065460 then (q == 46058300) else (if q < 46083569 then (q == 46065460) else (q == 46083569))) else (if q < 46193538 then (if q < 46177103 then (q == 46174673) else (q == 46177103)) else (if q < 46218925 then (q == 46193538) else (q == 46218925)))) else (if q < 46512568 then (if q < 46330568 then (if q < 46314917 then (q == 46284107) else (q == 46314917)) else (if q < 46403134 then (q == 46330568) else (q == 46403134))) else (if q < 46577374 then (if q < 46543378 then (q == 46512568) else (q == 46543378)) else (if q < 46805835 then (q == 46577374) else (q == 46805835))))))) else (if q < 49513502 then (if q < 48260912 then (if q < 47622590 then (if q < 47289449 then (if q < 47205926 then (q == 47077848) else (if q < 47231313 then (q == 47205926) else (q == 47231313))) else (if q < 47429693 then (if q < 47398883 then (q == 47289449) else (q == 47398883)) else (if q < 47513377 then (q == 47429693) else (q == 47513377)))) else (if q < 47732024 then (if q < 47666842 then (q == 47622590) else (if q < 47692150 then (q == 47666842) else (q == 47692150))) else (if q < 48025291 then (if q < 47762834 then (q == 47732024) else (q == 47762834)) else (if q < 48050560 then (q == 48025291) else (q == 48050560))))) else (if q < 48772826 then (if q < 48479559 then (if q < 48370125 then (q == 48260912) else (if q < 48414377 then (q == 48370125) else (q == 48414377))) else (if q < 48525765 then (if q < 48510369 then (q == 48479559) else (q == 48510369)) else (if q < 48679230 then (q == 48525765) else (q == 48679230)))) else (if q < 49273300 then (if q < 49172917 then (if q < 49044839 then (q == 48772826) else (q == 49044839)) else (if q < 49198304 then (q == 49172917) else (q == 49198304))) else (if q < 49426765 then (if q < 49373258 then (q == 49273300) else (q == 49373258)) else (if q < 49482692 then (q == 49426765) else (q == 49482692)))))) else (if q < 52462071 then (if q < 50525890 then (if q < 50313080 then (if q < 49775959 then (q == 49513502) else (if q < 50159615 then (q == 49775959) else (q == 50159615))) else (if q < 50492756 then (if q < 50385646 then (q == 50313080) else (q == 50385646)) else (if q < 50495080 then (q == 50492756) else (q == 50495080)))) else (if q < 51393756 then (if q < 50788347 then (if q < 50646221 then (q == 50525890) else (q == 50646221)) else (if q < 51240291 then (q == 50788347) else (q == 51240291))) else (if q < 52352637 then (if q < 52243424 then (q == 51393756) else (q == 52243424)) else (if q < 52396889 then (q == 52352637) else (q == 52396889))))) else (if q < 55376268 then (if q < 53255812 then (if q < 52492881 then (q == 52462071) else (if q < 52755338 then (q == 52492881) else (q == 52755338))) else (if q < 54353990 then (if q < 53409277 then (q == 53255812) else (q == 53409277)) else (if q < 55222803 then (q == 54353990) else (q == 55222803)))) else (if q < 58796311 then (if q < 58656067 then (if q < 55476347 then (q == 55376268) else (q == 55476347)) else (if q < 58765501 then (q == 58656067) else (q == 58765501))) else (if q < 61526233 then (if q < 59058768 then (q == 58796311) else (q == 59058768)) else (if q < 61679698 then (q == 61526233) else (q == 61679698)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 250017334 19071070 hit4) (upCost.drop 0) 4 60659277 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 15) 2 61679698 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 15) 1 42147745 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 14) 2 61679698 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 61679698 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 61679698 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 14) 1 42447264 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 13) 2 61679698 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 61679698 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 61679698 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 1 42938717 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 12) 2 61679698 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 61679698 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 61679698 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 1 43484053 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 2 61679698 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 61679698 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 61679698 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 11) 1 43678459 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 10) 2 61679698 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 61679698 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 61679698 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 10) 1 44751710 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 9) 2 61679698 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 61679698 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 61679698 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 9) 1 44987646 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 8) 2 61679698 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 61679698 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 61679698 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 8) 1 45482023 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 7) 2 61679698 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 61679698 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 61679698 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 7) 1 45740776 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 6) 2 61679698 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 61679698 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 61679698 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 6) 1 47465277 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 5) 2 61679698 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 61679698 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 61679698 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 5) 1 49510502 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 4) 2 61679698 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 61679698 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 61679698 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 4) 1 50269937 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 3) 2 61679698 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 61679698 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 61679698 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 3) 1 50665023 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 2) 2 61679698 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 61679698 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 61679698 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 2) 1 51486844 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 1) 2 61679698 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 61679698 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 61679698 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 1) 1 52801482 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 61679698 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 2 61679698 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 2 61679698 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250017334 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250017334 79730347 2 4 19071070 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8878216,10192854] : List ℕ).toFinset downCost.toFinset 2 10192854 19071070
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := SparseExchangePoints.answer
