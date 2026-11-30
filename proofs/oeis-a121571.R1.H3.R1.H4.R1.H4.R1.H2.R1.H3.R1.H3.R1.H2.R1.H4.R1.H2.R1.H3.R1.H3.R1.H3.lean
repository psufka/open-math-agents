import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 250017334+97004149 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 31278693 then (if q < 24693522 then (if q < 21821084 then (if q < 20377869 then (if q < 19715486 then (if q < 19386289 then (if q < 19246301 then (if q < 19207635 then (if q < 19140019 then (q == 19129457) else (if q < 19205025 then (q == 19140019) else (q == 19205025))) else (if q < 19217818 then (if q < 19208213 then (q == 19207635) else (q == 19208213)) else (if q < 19225224 then (q == 19217818) else (q == 19225224)))) else (if q < 19280535 then (if q < 19248124 then (q == 19246301) else (if q < 19269471 then (q == 19248124) else (q == 19269471))) else (if q < 19365481 then (if q < 19357944 then (q == 19280535) else (q == 19357944)) else (if q < 19374093 then (q == 19365481) else (q == 19374093))))) else (if q < 19497932 then (if q < 19454833 then (if q < 19402772 then (q == 19386289) else (if q < 19425654 then (q == 19402772) else (q == 19425654))) else (if q < 19480061 then (if q < 19470456 then (q == 19454833) else (q == 19470456)) else (if q < 19482671 then (q == 19480061) else (q == 19482671)))) else (if q < 19631233 then (if q < 19625632 then (if q < 19544191 then (q == 19497932) else (q == 19544191)) else (if q < 19630334 then (q == 19625632) else (q == 19630334))) else (if q < 19698622 then (if q < 19691085 then (q == 19631233) else (q == 19691085)) else (if q < 19709796 then (q == 19698622) else (q == 19709796)))))) else (if q < 20017006 then (if q < 19828463 then (if q < 19787974 then (if q < 19775911 then (q == 19715486) else (if q < 19785364 then (q == 19775911) else (q == 19785364))) else (if q < 19800432 then (if q < 19792895 then (q == 19787974) else (q == 19792895)) else (if q < 19827564 then (q == 19800432) else (q == 19827564)))) else (if q < 19960865 then (if q < 19890362 then (q == 19828463) else (if q < 19955170 then (q == 19890362) else (q == 19955170))) else (if q < 19998269 then (if q < 19995659 then (q == 19960865) else (q == 19995659)) else (if q < 20005117 then (q == 19998269) else (q == 20005117))))) else (if q < 20210862 then (if q < 20061161 then (if q < 20040764 then (q == 20017006) else (if q < 20041605 then (q == 20040764) else (q == 20041605))) else (if q < 20133824 then (if q < 20084704 then (q == 20061161) else (q == 20084704)) else (if q < 20150307 then (q == 20133824) else (q == 20150307)))) else (if q < 20258689 then (if q < 20220601 then (if q < 20217991 then (q == 20210862) else (q == 20217991)) else (if q < 20230206 then (q == 20220601) else (q == 20230206))) else (if q < 20322505 then (if q < 20261591 then (q == 20258689) else (q == 20261591)) else (if q < 20373234 then (q == 20322505) else (q == 20373234))))))) else (if q < 21073549 then (if q < 20711010 then (if q < 20556579 then (if q < 20428787 then (if q < 20380771 then (q == 20377869) else (if q < 20390699 then (q == 20380771) else (q == 20390699))) else (if q < 20540430 then (if q < 20463021 then (q == 20428787) else (q == 20463021)) else (if q < 20547967 then (q == 20540430) else (q == 20547967)))) else (if q < 20665735 then (if q < 20575099 then (q == 20556579) else (if q < 20652942 then (q == 20575099) else (q == 20652942))) else (if q < 20694218 then (if q < 20674289 then (q == 20665735) else (q == 20674289)) else (if q < 20708400 then (q == 20694218) else (q == 20708400))))) else (if q < 20873571 then (if q < 20808696 then (if q < 20788299 then (q == 20711010) else (if q < 20791107 then (q == 20788299) else (q == 20791107))) else (if q < 20813398 then (if q < 20812820 then (q == 20808696) else (q == 20812820)) else (if q < 20832239 then (q == 20813398) else (q == 20832239)))) else (if q < 20927978 then (if q < 20899809 then (if q < 20881108 then (q == 20873571) else (q == 20881108)) else (if q < 20902750 then (q == 20899809) else (q == 20902750))) else (if q < 21009126 then (if q < 20958397 then (q == 20927978) else (q == 20958397)) else (if q < 21010050 then (q == 21009126) else (q == 21010050)))))) else (if q < 21457902 then (if q < 21341084 then (if q < 21223828 then (if q < 21143351 then (q == 21073549) else (if q < 21223250 then (q == 21143351) else (q == 21223250))) else (if q < 21233281 then (if q < 21232382 then (q == 21223828) else (q == 21232382)) else (if q < 21273979 then (q == 21233281) else (q == 21273979)))) else (if q < 21403087 then (if q < 21393159 then (if q < 21353280 then (q == 21341084) else (q == 21353280)) else (if q < 21400477 then (q == 21393159) else (q == 21400477))) else (if q < 21441175 then (if q < 21421824 then (q == 21403087) else (q == 21421824)) else (if q < 21441753 then (q == 21441175) else (q == 21441753))))) else (if q < 21597325 then (if q < 21538642 then (if q < 21464923 then (q == 21457902) else (if q < 21489522 then (q == 21464923) else (q == 21489522))) else (if q < 21581741 then (if q < 21560355 then (q == 21538642) else (q == 21560355)) else (if q < 21592623 then (q == 21581741) else (q == 21592623)))) else (if q < 21678123 then (if q < 21674614 then (if q < 21598224 then (q == 21597325) else (q == 21598224)) else (if q < 21675513 then (q == 21674614) else (q == 21675513))) else (if q < 21714143 then (if q < 21706606 then (q == 21678123) else (q == 21706606)) else (if q < 21757585 then (q == 21714143) else (q == 21757585)))))))) else (if q < 23356605 then (if q < 22640388 then (if q < 22156317 then (if q < 21979917 then (if q < 21890886 then (if q < 21825786 then (q == 21821084) else (if q < 21876704 then (q == 21825786) else (q == 21876704))) else (if q < 21911373 then (if q < 21893496 then (q == 21890886) else (q == 21893496)) else (if q < 21970785 then (q == 21911373) else (q == 21970785)))) else (if q < 22021514 then (if q < 21995884 then (q == 21979917) else (if q < 22007755 then (q == 21995884) else (q == 22007755))) else (if q < 22100815 then (if q < 22023016 then (q == 22021514) else (q == 22023016)) else (if q < 22150716 then (q == 22100815) else (q == 22150716))))) else (if q < 22365668 then (if q < 22237057 then (if q < 22225680 then (q == 22156317) else (if q < 22236216 then (q == 22225680) else (q == 22236216))) else (if q < 22344860 then (if q < 22344217 then (q == 22237057) else (q == 22344217)) else (if q < 22363058 then (q == 22344860) else (q == 22363058)))) else (if q < 22457043 then (if q < 22414868 then (if q < 22406314 then (q == 22365668) else (q == 22406314)) else (if q < 22454141 then (q == 22414868) else (q == 22454141))) else (if q < 22523570 then (if q < 22461678 then (q == 22457043) else (q == 22461678)) else (if q < 22624239 then (q == 22523570) else (q == 22624239)))))) else (if q < 23008272 then (if q < 22857100 then (if q < 22755290 then (if q < 22658908 then (q == 22640388) else (if q < 22689904 then (q == 22658908) else (q == 22689904))) else (if q < 22779811 then (if q < 22758098 then (q == 22755290) else (q == 22758098)) else (if q < 22830420 then (q == 22779811) else (q == 22830420)))) else (if q < 22896629 then (if q < 22869741 then (q == 22857100) else (if q < 22889092 then (q == 22869741) else (q == 22889092))) else (if q < 22923761 then (if q < 22907829 then (q == 22896629) else (q == 22907829)) else (if q < 22986559 then (q == 22923761) else (q == 22986559))))) else (if q < 23162403 then (if q < 23093859 then (if q < 23040540 then (q == 23008272) else (if q < 23091752 then (q == 23040540) else (q == 23091752))) else (if q < 23113203 then (if q < 23094362 then (q == 23093859) else (q == 23094362)) else (if q < 23122531 then (q == 23113203) else (q == 23122531)))) else (if q < 23263047 then (if q < 23205502 then (if q < 23190241 then (q == 23162403) else (q == 23190241)) else (if q < 23240970 then (q == 23205502) else (q == 23240970))) else (if q < 23333202 then (if q < 23316191 then (q == 23263047) else (q == 23316191)) else (if q < 23338803 then (q == 23333202) else (q == 23338803))))))) else (if q < 23937776 then (if q < 23636627 then (if q < 23469431 then (if q < 23418702 then (if q < 23360150 then (q == 23356605) else (if q < 23408166 then (q == 23360150) else (q == 23408166))) else (if q < 23427834 then (if q < 23424893 then (q == 23418702) else (q == 23424893)) else (if q < 23437439 then (q == 23427834) else (q == 23437439)))) else (if q < 23526703 then (if q < 23476968 then (q == 23469431) else (if q < 23505633 then (q == 23476968) else (q == 23505633))) else (if q < 23548732 then (if q < 23527346 then (q == 23526703) else (q == 23527346)) else (if q < 23598633 then (q == 23548732) else (q == 23598633))))) else (if q < 23767876 then (if q < 23673597 then (if q < 23644164 then (q == 23636627) else (if q < 23671296 then (q == 23644164) else (q == 23671296))) else (if q < 23692308 then (if q < 23681134 then (q == 23673597) else (q == 23681134)) else (if q < 23758423 then (q == 23692308) else (q == 23758423)))) else (if q < 23810975 then (if q < 23788075 then (if q < 23770486 then (q == 23767876) else (q == 23770486)) else (if q < 23792777 then (q == 23788075) else (q == 23792777))) else (if q < 23870066 then (if q < 23841394 then (q == 23810975) else (q == 23841394)) else (if q < 23909595 then (q == 23870066) else (q == 23909595)))))) else (if q < 24363283 then (if q < 24203207 then (if q < 24104140 then (if q < 23988505 then (q == 23937776) else (if q < 24063726 then (q == 23988505) else (q == 24063726))) else (if q < 24106825 then (if q < 24106247 then (q == 24104140) else (q == 24106247)) else (if q < 24107042 then (q == 24106825) else (q == 24107042)))) else (if q < 24305017 then (if q < 24276848 then (if q < 24274238 then (q == 24203207) else (q == 24274238)) else (if q < 24278337 then (q == 24276848) else (q == 24278337))) else (if q < 24346168 then (if q < 24328579 then (q == 24305017) else (q == 24328579)) else (if q < 24355746 then (q == 24346168) else (q == 24355746))))) else (if q < 24539091 then (if q < 24437281 then (if q < 24421132 then (q == 24363283) else (if q < 24428669 then (q == 24421132) else (q == 24428669))) else (if q < 24498677 then (if q < 24445533 then (q == 24437281) else (q == 24445533)) else (if q < 24518021 then (q == 24498677) else (q == 24518021)))) else (if q < 24561120 then (if q < 24557611 then (if q < 24539669 then (q == 24539091) else (q == 24539669)) else (if q < 24558510 then (q == 24557611) else (q == 24558510))) else (if q < 24610320 then (if q < 24607379 then (q == 24561120) else (q == 24607379)) else (if q < 24690912 then (q == 24610320) else (q == 24690912))))))))) else (if q < 27823906 then (if q < 26073238 then (if q < 25436422 then (if q < 25052552 then (if q < 24885356 then (if q < 24781119 then (if q < 24770811 then (q == 24693522) else (if q < 24773713 then (q == 24770811) else (q == 24773713))) else (if q < 24856083 then (if q < 24853782 then (q == 24781119) else (q == 24853782)) else (if q < 24863620 then (q == 24856083) else (q == 24863620)))) else (if q < 24953550 then (if q < 24890752 then (q == 24885356) else (if q < 24940909 then (q == 24890752) else (q == 24940909))) else (if q < 24991638 then (if q < 24975263 then (q == 24953550) else (q == 24975263)) else (if q < 25025872 then (q == 24991638) else (q == 25025872))))) else (if q < 25206340 then (if q < 25103281 then (if q < 25076114 then (q == 25052552) else (if q < 25092081 then (q == 25076114) else (q == 25092081))) else (if q < 25119213 then (if q < 25110818 then (q == 25103281) else (q == 25110818)) else (if q < 25119430 then (q == 25119213) else (q == 25119430)))) else (if q < 25289311 then (if q < 25246212 then (if q < 25215793 then (q == 25206340) else (q == 25215793)) else (if q < 25286626 then (q == 25246212) else (q == 25286626))) else (if q < 25375671 then (if q < 25323596 then (q == 25289311) else (q == 25323596)) else (if q < 25385693 then (q == 25375671) else (q == 25385693)))))) else (if q < 25706202 then (if q < 25528654 then (if q < 25443959 then (if q < 25440414 then (q == 25436422) else (if q < 25441057 then (q == 25440414) else (q == 25441057))) else (if q < 25511643 then (if q < 25511065 then (q == 25443959) else (q == 25511065)) else (if q < 25521248 then (q == 25511643) else (q == 25521248)))) else (if q < 25603618 then (if q < 25552057 then (q == 25528654) else (if q < 25572901 then (q == 25552057) else (q == 25572901))) else (if q < 25619767 then (if q < 25611155 then (q == 25603618) else (q == 25611155)) else (if q < 25638287 then (q == 25619767) else (q == 25638287))))) else (if q < 25953297 then (if q < 25786101 then (if q < 25722155 then (q == 25706202) else (if q < 25740097 then (q == 25722155) else (q == 25740097))) else (if q < 25876008 then (if q < 25873398 then (q == 25786101) else (q == 25873398)) else (if q < 25876586 then (q == 25876008) else (q == 25876586)))) else (if q < 25965938 then (if q < 25962429 then (if q < 25953875 then (q == 25953297) else (q == 25953875)) else (if q < 25963328 then (q == 25962429) else (q == 25963328))) else (if q < 26005528 then (if q < 26004026 then (q == 25965938) else (q == 26004026)) else (if q < 26071131 then (q == 26005528) else (q == 26071131))))))) else (if q < 26977719 then (if q < 26524031 then (if q < 26301699 then (if q < 26187949 then (if q < 26123206 then (q == 26073238) else (if q < 26138829 then (q == 26123206) else (q == 26138829))) else (if q < 26258600 then (if q < 26218728 then (q == 26187949) else (q == 26218728)) else (if q < 26295570 then (q == 26258600) else (q == 26295570)))) else (if q < 26439555 then (if q < 26320436 then (q == 26301699) else (if q < 26388826 then (q == 26320436) else (q == 26388826))) else (if q < 26456347 then (if q < 26453737 then (q == 26439555) else (q == 26453737)) else (if q < 26506082 then (q == 26456347) else (q == 26506082))))) else (if q < 26734543 then (if q < 26622900 then (if q < 26533636 then (q == 26524031) else (if q < 26558735 then (q == 26533636) else (q == 26558735))) else (if q < 26641420 then (if q < 26623543 then (q == 26622900) else (q == 26623543)) else (if q < 26694129 then (q == 26641420) else (q == 26694129)))) else (if q < 26886364 then (if q < 26753063 then (if q < 26737802 then (q == 26734543) else (q == 26737802)) else (if q < 26820773 then (q == 26753063) else (q == 26820773))) else (if q < 26966263 then (if q < 26888974 then (q == 26886364) else (q == 26888974)) else (if q < 26969165 then (q == 26966263) else (q == 26969165)))))) else (if q < 27407405 then (if q < 27187090 then (if q < 27086204 then (if q < 27043105 then (q == 26977719) else (if q < 27059072 then (q == 27043105) else (q == 27059072))) else (if q < 27136361 then (if q < 27086421 then (q == 27086204) else (q == 27086421)) else (if q < 27144915 then (q == 27136361) else (q == 27144915)))) else (if q < 27321315 then (if q < 27203239 then (if q < 27188014 then (q == 27187090) else (q == 27188014)) else (if q < 27253617 then (q == 27203239) else (q == 27253617))) else (if q < 27370435 then (if q < 27342662 then (q == 27321315) else (q == 27342662)) else (if q < 27401214 then (q == 27370435) else (q == 27401214))))) else (if q < 27571123 then (if q < 27451943 then (if q < 27410346 then (q == 27407405) else (if q < 27419951 then (q == 27410346) else (q == 27419951))) else (if q < 27478056 then (if q < 27459480 then (q == 27451943) else (q == 27459480)) else (if q < 27519048 then (q == 27478056) else (q == 27519048)))) else (if q < 27706517 then (if q < 27653808 then (if q < 27635866 then (q == 27571123) else (q == 27635866)) else (if q < 27656710 then (q == 27653808) else (q == 27656710))) else (if q < 27753092 then (if q < 27725254 then (q == 27706517) else (q == 27725254)) else (if q < 27768353 then (q == 27753092) else (q == 27768353)))))))) else (if q < 29494155 then (if q < 28592832 then (if q < 28148749 then (if q < 27981553 then (if q < 27901654 then (if q < 27896053 then (q == 27823906) else (if q < 27900755 then (q == 27896053) else (q == 27900755))) else (if q < 27935549 then (if q < 27920288 then (q == 27901654) else (q == 27920288)) else (if q < 27971017 then (q == 27935549) else (q == 27971017)))) else (if q < 28071460 then (if q < 28046238 then (q == 27981553) else (if q < 28068850 then (q == 28046238) else (q == 28068850))) else (if q < 28089554 then (if q < 28089337 then (q == 28071460) else (q == 28089337)) else (if q < 28090197 then (q == 28089554) else (q == 28090197))))) else (if q < 28268690 then (if q < 28185719 then (if q < 28154940 then (q == 28148749) else (if q < 28157881 then (q == 28154940) else (q == 28157881))) else (if q < 28207015 then (if q < 28199478 then (q == 28185719) else (q == 28199478)) else (if q < 28225591 then (q == 28207015) else (q == 28225591)))) else (if q < 28491022 then (if q < 28404245 then (if q < 28328680 then (q == 28268690) else (q == 28328680)) else (if q < 28419793 then (q == 28404245) else (q == 28419793))) else (if q < 28529110 then (if q < 28500627 then (q == 28491022) else (q == 28500627)) else (if q < 28589891 then (q == 28529110) else (q == 28589891)))))) else (if q < 29101725 then (if q < 28837089 then (if q < 28701534 then (if q < 28648290 then (q == 28592832) else (if q < 28669098 then (q == 28648290) else (q == 28669098))) else (if q < 28836294 then (if q < 28818352 then (q == 28701534) else (q == 28818352)) else (if q < 28836872 then (q == 28836294) else (q == 28836872)))) else (if q < 29008384 then (if q < 28867868 then (if q < 28839699 then (q == 28837089) else (q == 28839699)) else (if q < 28933254 then (q == 28867868) else (q == 28933254))) else (if q < 29061528 then (if q < 29058626 then (q == 29008384) else (q == 29058626)) else (if q < 29083241 then (q == 29061528) else (q == 29083241))))) else (if q < 29337426 then (if q < 29170230 then (if q < 29101942 then (q == 29101725) else (if q < 29167328 then (q == 29101942) else (q == 29167328))) else (if q < 29228724 then (if q < 29173171 then (q == 29170230) else (q == 29173171)) else (if q < 29271823 then (q == 29228724) else (q == 29271823)))) else (if q < 29397792 then (if q < 29343970 then (if q < 29340367 then (q == 29337426) else (q == 29340367)) else (if q < 29368205 then (q == 29343970) else (q == 29368205))) else (if q < 29418934 then (if q < 29416633 then (q == 29397792) else (q == 29416633)) else (if q < 29426471 then (q == 29418934) else (q == 29426471))))))) else (if q < 30284211 then (if q < 29849477 then (if q < 29620799 then (if q < 29538114 then (if q < 29503760 then (q == 29494155) else (if q < 29511166 then (q == 29503760) else (q == 29511166))) else (if q < 29602857 then (if q < 29602279 then (q == 29538114) else (q == 29602279)) else (if q < 29615403 then (q == 29602857) else (q == 29615403)))) else (if q < 29711596 then (if q < 29654932 then (q == 29620799) else (if q < 29673508 then (q == 29654932) else (q == 29673508))) else (if q < 29830776 then (if q < 29809063 then (q == 29711596) else (q == 29809063)) else (if q < 29849260 then (q == 29830776) else (q == 29849260))))) else (if q < 30091505 then (if q < 29977027 then (if q < 29852162 then (q == 29849477) else (if q < 29948544 then (q == 29852162) else (q == 29948544))) else (if q < 30019358 then (if q < 29984564 then (q == 29977027) else (q == 29984564)) else (if q < 30073916 then (q == 30019358) else (q == 30073916)))) else (if q < 30174006 then (if q < 30115740 then (if q < 30096207 then (q == 30091505) else (q == 30096207)) else (if q < 30166469 then (q == 30115740) else (q == 30166469))) else (if q < 30241112 then (if q < 30182618 then (q == 30174006) else (q == 30182618)) else (if q < 30241690 then (q == 30241112) else (q == 30241690)))))) else (if q < 30803285 then (if q < 30516148 then (if q < 30349814 then (if q < 30285006 then (q == 30284211) else (if q < 30302948 then (q == 30285006) else (q == 30302948))) else (if q < 30438859 then (if q < 30436249 then (q == 30349814) else (q == 30436249)) else (if q < 30506543 then (q == 30438859) else (q == 30506543)))) else (if q < 30676641 then (if q < 30615245 then (if q < 30580278 then (q == 30516148) else (q == 30580278)) else (if q < 30636089 then (q == 30615245) else (q == 30636089))) else (if q < 30732099 then (if q < 30724562 then (q == 30676641) else (q == 30724562)) else (if q < 30785343 then (q == 30732099) else (q == 30785343))))) else (if q < 31068716 then (if q < 30951677 then (if q < 30821451 then (q == 30803285) else (if q < 30864550 then (q == 30821451) else (q == 30864550))) else (if q < 31025617 then (if q < 30996952 then (q == 30951677) else (q == 30996952)) else (if q < 31031746 then (q == 31025617) else (q == 31031746)))) else (if q < 31185751 then (if q < 31159513 then (if q < 31068933 then (q == 31068716) else (q == 31068933)) else (if q < 31167050 then (q == 31159513) else (q == 31167050))) else (if q < 31254078 then (if q < 31186394 then (q == 31185751) else (q == 31186394)) else (if q < 31256980 then (q == 31254078) else (q == 31256980)))))))))) else (if q < 41669566 then (if q < 35924229 then (if q < 33710835 then (if q < 32436564 then (if q < 31816468 then (if q < 31689029 then (if q < 31383624 then (if q < 31297394 then (q == 31278693) else (if q < 31364783 then (q == 31297394) else (q == 31364783))) else (if q < 31621923 then (if q < 31424176 then (q == 31383624) else (q == 31424176)) else (if q < 31627026 then (q == 31621923) else (q == 31627026)))) else (if q < 31744487 then (if q < 31699212 then (q == 31689029) else (if q < 31707766 then (q == 31699212) else (q == 31707766))) else (if q < 31797731 then (if q < 31750865 then (q == 31744487) else (q == 31750865)) else (if q < 31816251 then (q == 31797731) else (q == 31816251))))) else (if q < 32179438 then (if q < 31914585 then (if q < 31884166 then (q == 31816468) else (if q < 31907048 then (q == 31884166) else (q == 31907048))) else (if q < 31964065 then (if q < 31933286 then (q == 31914585) else (q == 31933286)) else (if q < 32040907 then (q == 31964065) else (q == 32040907)))) else (if q < 32269368 then (if q < 32208103 then (if q < 32180016 then (q == 32179438) else (q == 32180016)) else (if q < 32251202 then (q == 32208103) else (q == 32251202))) else (if q < 32377171 then (if q < 32374561 then (q == 32269368) else (q == 32374561)) else (if q < 32386757 then (q == 32377171) else (q == 32386757)))))) else (if q < 32998737 then (if q < 32634311 then (if q < 32498400 then (if q < 32473534 then (q == 32436564) else (if q < 32483139 then (q == 32473534) else (q == 32483139))) else (if q < 32630802 then (if q < 32547269 then (q == 32498400) else (q == 32547269)) else (if q < 32631701 then (q == 32630802) else (q == 32631701)))) else (if q < 32809512 then (if q < 32711600 then (q == 32634311) else (if q < 32788442 then (q == 32711600) else (q == 32788442))) else (if q < 32926973 then (if q < 32831541 then (q == 32809512) else (q == 32831541)) else (if q < 32963943 then (q == 32926973) else (q == 32963943))))) else (if q < 33362502 then (if q < 33155683 then (if q < 33041232 then (q == 32998737) else (if q < 33152742 then (q == 33041232) else (q == 33152742))) else (if q < 33221069 then (if q < 33192404 then (q == 33155683) else (q == 33192404)) else (if q < 33264385 then (q == 33221069) else (q == 33264385)))) else (if q < 33557047 then (if q < 33381203 then (if q < 33380304 then (q == 33362502) else (q == 33380304)) else (if q < 33399145 then (q == 33381203) else (q == 33399145))) else (if q < 33646092 then (if q < 33559657 then (q == 33557047) else (q == 33559657)) else (if q < 33656020 then (q == 33646092) else (q == 33656020))))))) else (if q < 34803963 then (if q < 34223718 then (if q < 33903218 then (if q < 33813288 then (if q < 33711478 then (q == 33710835) else (if q < 33791575 then (q == 33711478) else (q == 33791575))) else (if q < 33834674 then (if q < 33822478 then (q == 33813288) else (q == 33822478)) else (if q < 33900277 then (q == 33834674) else (q == 33900277)))) else (if q < 34078719 then (if q < 33931056 then (q == 33903218) else (if q < 34074017 then (q == 33931056) else (q == 34074017))) else (if q < 34146429 then (if q < 34127839 then (q == 34078719) else (q == 34127839)) else (if q < 34165130 then (q == 34146429) else (q == 34165130))))) else (if q < 34460980 then (if q < 34374890 then (if q < 34236359 then (q == 34223718) else (if q < 34274447 then (q == 34236359) else (q == 34274447))) else (if q < 34403555 then (if q < 34393627 then (q == 34374890) else (q == 34393627)) else (if q < 34458370 then (q == 34403555) else (q == 34458370)))) else (if q < 34678591 then (if q < 34562790 then (if q < 34489149 then (q == 34460980) else (q == 34489149)) else (if q < 34582209 then (q == 34562790) else (q == 34582209))) else (if q < 34714611 then (if q < 34707074 then (q == 34678591) else (q == 34707074)) else (if q < 34723223 then (q == 34714611) else (q == 34723223)))))) else (if q < 35366136 then (if q < 35143129 then (if q < 34893321 then (if q < 34826254 then (q == 34803963) else (if q < 34847062 then (q == 34826254) else (q == 34847062))) else (if q < 34912665 then (if q < 34893964 then (q == 34893321) else (q == 34893964)) else (if q < 35004964 then (q == 34912665) else (q == 35004964)))) else (if q < 35261205 then (if q < 35236684 then (if q < 35159395 then (q == 35143129) else (q == 35159395)) else (if q < 35239492 then (q == 35236684) else (q == 35239492))) else (if q < 35347295 then (if q < 35310325 then (q == 35261205) else (q == 35310325)) else (if q < 35348194 then (q == 35347295) else (q == 35348194))))) else (if q < 35722364 then (if q < 35594597 then (if q < 35470758 then (q == 35366136) else (if q < 35575756 then (q == 35470758) else (q == 35575756))) else (if q < 35643466 then (if q < 35640856 then (q == 35594597) else (q == 35640856)) else (if q < 35671635 then (q == 35643466) else (q == 35671635)))) else (if q < 35889560 then (if q < 35729901 then (if q < 35726999 then (q == 35722364) else (q == 35726999)) else (if q < 35841544 then (q == 35729901) else (q == 35841544))) else (if q < 35905709 then (if q < 35897097 then (q == 35889560) else (q == 35897097)) else (if q < 35906287 then (q == 35905709) else (q == 35906287)))))))) else (if q < 38555135 then (if q < 37277316 then (if q < 36653244 then (if q < 36357073 then (if q < 36094830 then (if q < 35987027 then (q == 35924229) else (if q < 36008740 then (q == 35987027) else (q == 36008740))) else (if q < 36251880 then (if q < 36162528 then (q == 36094830) else (q == 36162528)) else (if q < 36341881 then (q == 36251880) else (q == 36341881)))) else (if q < 36419170 then (if q < 36359683 then (q == 36357073) else (if q < 36360582 then (q == 36359683) else (q == 36360582))) else (if q < 36477436 then (if q < 36469899 then (q == 36419170) else (q == 36469899)) else (if q < 36529781 then (q == 36477436) else (q == 36529781))))) else (if q < 36910063 then (if q < 36758242 then (if q < 36690214 then (q == 36653244) else (if q < 36742289 then (q == 36690214) else (q == 36742289))) else (if q < 36814053 then (if q < 36770954 then (q == 36758242) else (q == 36770954)) else (if q < 36909485 then (q == 36814053) else (q == 36909485)))) else (if q < 37106715 then (if q < 36999415 then (if q < 36918675 then (q == 36910063) else (q == 36918675)) else (if q < 37088773 then (q == 36999415) else (q == 37088773))) else (if q < 37110120 then (if q < 37107218 then (q == 37106715) else (q == 37107218)) else (if q < 37174916 then (q == 37110120) else (q == 37174916)))))) else (if q < 37925353 then (if q < 37539559 then (if q < 37372146 then (if q < 37329047 then (q == 37277316) else (if q < 37345014 then (q == 37329047) else (q == 37345014))) else (if q < 37437749 then (if q < 37372363 then (q == 37372146) else (q == 37372363)) else (if q < 37489824 then (q == 37437749) else (q == 37489824)))) else (if q < 37693990 then (if q < 37542747 then (if q < 37542169 then (q == 37539559) else (q == 37542169)) else (if q < 37561588 then (q == 37542747) else (q == 37561588))) else (if q < 37872700 then (if q < 37804990 then (q == 37693990) else (q == 37804990)) else (if q < 37922451 then (q == 37872700) else (q == 37922451))))) else (if q < 38289704 then (if q < 38119681 then (if q < 38092549 then (q == 37925353) else (if q < 38101161 then (q == 38092549) else (q == 38101161))) else (if q < 38122508 then (if q < 38119898 then (q == 38119681) else (q == 38119898)) else (if q < 38218871 then (q == 38122508) else (q == 38218871)))) else (if q < 38443492 then (if q < 38376139 then (if q < 38357402 then (q == 38289704) else (q == 38357402)) else (if q < 38440882 then (q == 38376139) else (q == 38440882))) else (if q < 38552525 then (if q < 38511533 then (q == 38443492) else (q == 38511533)) else (if q < 38554632 then (q == 38552525) else (q == 38554632))))))) else (if q < 39889442 then (if q < 39191027 then (if q < 38885666 then (if q < 38725233 then (if q < 38620235 then (q == 38555135) else (if q < 38709280 then (q == 38620235) else (q == 38709280))) else (if q < 38786569 then (if q < 38776964 then (q == 38725233) else (q == 38776964)) else (if q < 38876476 then (q == 38786569) else (q == 38876476)))) else (if q < 38987476 then (if q < 38937741 then (q == 38885666) else (if q < 38966406 then (q == 38937741) else (q == 38966406))) else (if q < 39125641 then (if q < 39104937 then (q == 38987476) else (q == 39104937)) else (if q < 39141907 then (q == 39125641) else (q == 39141907))))) else (if q < 39567815 then (if q < 39453270 then (if q < 39219196 then (q == 39191027) else (if q < 39302167 then (q == 39219196) else (q == 39302167))) else (if q < 39456815 then (if q < 39456172 then (q == 39453270) else (q == 39456172)) else (if q < 39524499 then (q == 39456815) else (q == 39524499)))) else (if q < 39737621 then (if q < 39625978 then (if q < 39623368 then (q == 39567815) else (q == 39623368)) else (if q < 39735011 then (q == 39625978) else (q == 39735011))) else (if q < 39873176 then (if q < 39824056 then (q == 39737621) else (q == 39824056)) else (if q < 39888799 then (q == 39873176) else (q == 39888799)))))) else (if q < 40638944 then (if q < 40373513 then (if q < 40203707 then (if q < 39959450 then (q == 39889442) else (if q < 40068152 then (q == 39959450) else (q == 40068152))) else (if q < 40234486 then (if q < 40206317 then (q == 40203707) else (q == 40206317)) else (if q < 40324393 then (q == 40234486) else (q == 40324393)))) else (if q < 40468560 then (if q < 40452411 then (if q < 40401682 then (q == 40373513) else (q == 40401682)) else (if q < 40459948 then (q == 40452411) else (q == 40459948))) else (if q < 40635756 then (if q < 40571591 then (q == 40468560) else (q == 40571591)) else (if q < 40636334 then (q == 40635756) else (q == 40636334))))) else (if q < 41092632 then (if q < 40904732 then (if q < 40706985 then (q == 40638944) else (if q < 40901187 then (q == 40706985) else (q == 40901187))) else (if q < 41071285 then (if q < 40982021 then (q == 40904732) else (q == 40982021)) else (if q < 41071928 then (q == 41071285) else (q == 41071928)))) else (if q < 41472336 then (if q < 41321093 then (if q < 41216095 then (q == 41092632) else (q == 41216095)) else (if q < 41420261 then (q == 41321093) else (q == 41420261))) else (if q < 41650725 then (if q < 41648722 then (q == 41472336) else (q == 41648722)) else (if q < 41651624 then (q == 41650725) else (q == 41651624))))))))) else (if q < 50354094 then (if q < 45494457 then (if q < 43580746 then (if q < 42664012 then (if q < 42102410 then (if q < 41840167 then (if q < 41818820 then (q == 41669566) else (if q < 41821430 then (q == 41818820) else (q == 41821430))) else (if q < 42083673 then (if q < 41907865 then (q == 41840167) else (q == 41907865)) else (if q < 42102193 then (q == 42083673) else (q == 42102193)))) else (if q < 42435551 then (if q < 42105020 then (q == 42102410) else (if q < 42398260 then (q == 42105020) else (q == 42398260))) else (if q < 42655400 then (if q < 42602747 then (q == 42435551) else (q == 42602747)) else (if q < 42663113 then (q == 42655400) else (q == 42663113))))) else (if q < 43117483 then (if q < 42852555 then (if q < 42831208 then (q == 42664012) else (if q < 42833211 then (q == 42831208) else (q == 42833211))) else (if q < 42920253 then (if q < 42868178 then (q == 42852555) else (q == 42868178)) else (if q < 43074384 then (q == 42920253) else (q == 43074384)))) else (if q < 43410648 then (if q < 43284679 then (if q < 43183086 then (q == 43117483) else (q == 43183086)) else (if q < 43288084 then (q == 43284679) else (q == 43288084))) else (if q < 43507011 then (if q < 43439327 then (q == 43410648) else (q == 43439327)) else (if q < 43550327 then (q == 43507011) else (q == 43550327)))))) else (if q < 44630104 then (if q < 44050664 then (if q < 43845599 then (if q < 43615713 then (q == 43580746) else (if q < 43667788 then (q == 43615713) else (q == 43667788))) else (if q < 43865018 then (if q < 43846177 then (q == 43845599) else (q == 43846177)) else (if q < 43997420 then (q == 43865018) else (q == 43997420)))) else (if q < 44297862 then (if q < 44186219 then (q == 44050664) else (if q < 44188829 then (q == 44186219) else (q == 44188829))) else (if q < 44522301 then (if q < 44300472 then (q == 44297862) else (q == 44300472)) else (if q < 44593134 then (q == 44522301) else (q == 44593134))))) else (if q < 44936364 then (if q < 44746922 then (if q < 44631003 then (q == 44630104) else (if q < 44689497 then (q == 44631003) else (q == 44689497))) else (if q < 44858565 then (if q < 44798199 then (q == 44746922) else (q == 44798199)) else (if q < 44887244 then (q == 44858565) else (q == 44887244)))) else (if q < 45198607 then (if q < 45028663 then (if q < 44964533 then (q == 44936364) else (q == 44964533)) else (if q < 45179906 then (q == 45028663) else (q == 45179906))) else (if q < 45377639 then (if q < 45269836 then (q == 45198607) else (q == 45269836)) else (if q < 45445337 then (q == 45377639) else (q == 45445337))))))) else (if q < 48008042 then (if q < 46713913 then (if q < 46380772 then (if q < 45812590 then (if q < 45634136 then (q == 45494457) else (if q < 45634779 then (q == 45634136) else (q == 45634779))) else (if q < 46041051 then (if q < 45929408 then (q == 45812590) else (q == 45929408)) else (if q < 46192872 then (q == 46041051) else (q == 46192872)))) else (if q < 46560125 then (if q < 46381671 then (q == 46380772) else (if q < 46384281 then (q == 46381671) else (q == 46384281))) else (if q < 46646524 then (if q < 46627823 then (q == 46560125) else (q == 46627823)) else (if q < 46676943 then (q == 46646524) else (q == 46676943))))) else (if q < 47396062 then (if q < 47165598 then (if q < 46825556 then (q == 46713913) else (if q < 46942374 then (q == 46825556) else (q == 46942374))) else (if q < 47393160 then (if q < 47375358 then (q == 47165598) else (q == 47375358)) else (if q < 47394059 then (q == 47393160) else (q == 47394059)))) else (if q < 47726301 then (if q < 47563258 then (if q < 47461448 then (q == 47396062) else (q == 47461448)) else (if q < 47723691 then (q == 47563258) else (q == 47723691))) else (if q < 47847530 then (if q < 47828689 then (q == 47726301) else (q == 47828689)) else (if q < 47896399 then (q == 47847530) else (q == 47896399)))))) else (if q < 49171608 then (if q < 48613515 then (if q < 48408450 then (if q < 48124860 then (q == 48008042) else (if q < 48143597 then (q == 48124860) else (q == 48143597))) else (if q < 48575646 then (if q < 48473836 then (q == 48408450) else (q == 48473836)) else (if q < 48576224 then (q == 48575646) else (q == 48576224)))) else (if q < 48908787 then (if q < 48841077 then (if q < 48643934 then (q == 48613515) else (q == 48643934)) else (if q < 48906177 then (q == 48841077) else (q == 48906177))) else (if q < 49011175 then (if q < 48909365 then (q == 48908787) else (q == 48909365)) else (if q < 49155985 then (q == 49011175) else (q == 49155985))))) else (if q < 49656322 then (if q < 49361050 then (if q < 49252348 then (q == 49171608) else (if q < 49360151 then (q == 49252348) else (q == 49360151))) else (if q < 49588612 then (if q < 49476969 then (q == 49361050) else (q == 49476969)) else (if q < 49591514 then (q == 49588612) else (q == 49591514)))) else (if q < 49921753 then (if q < 49758710 then (if q < 49742757 then (q == 49656322) else (q == 49742757)) else (if q < 49919143 then (q == 49758710) else (q == 49919143))) else (if q < 50091851 then (if q < 50023563 then (q == 49921753) else (q == 50023563)) else (if q < 50175384 then (q == 50091851) else (q == 50175384)))))))) else (if q < 56846067 then (if q < 52891877 then (if q < 51357870 then (if q < 50808068 then (if q < 50542637 then (if q < 50375441 then (q == 50354094) else (if q < 50492259 then (q == 50375441) else (q == 50492259))) else (if q < 50659455 then (if q < 50603902 then (q == 50542637) else (q == 50603902)) else (if q < 50771098 then (q == 50659455) else (q == 50771098)))) else (if q < 51104239 then (if q < 50924886 then (q == 50808068) else (if q < 51101629 then (q == 50924886) else (q == 51101629))) else (if q < 51190674 then (if q < 51122976 then (q == 51104239) else (q == 51122976)) else (if q < 51239794 then (q == 51190674) else (q == 51239794))))) else (if q < 52126109 then (if q < 51672421 then (if q < 51443960 then (q == 51357870) else (if q < 51555603 then (q == 51443960) else (q == 51555603))) else (if q < 51990554 then (if q < 51938209 then (q == 51672421) else (q == 51938209)) else (if q < 52107372 then (q == 51990554) else (q == 52107372)))) else (if q < 52626446 then (if q < 52459250 then (if q < 52456348 then (q == 52126109) else (q == 52456348)) else (if q < 52570893 then (q == 52459250) else (q == 52570893))) else (if q < 52738089 then (if q < 52687711 then (q == 52626446) else (q == 52687711)) else (if q < 52854907 then (q == 52738089) else (q == 52854907)))))) else (if q < 54654702 then (if q < 53639412 then (if q < 53469028 then (if q < 53138497 then (q == 52891877) else (if q < 53206785 then (q == 53138497) else (q == 53206785))) else (if q < 53574026 then (if q < 53471638 then (q == 53469028) else (q == 53471638)) else (if q < 53638834 then (q == 53574026) else (q == 53638834)))) else (if q < 54219173 then (if q < 53904265 then (if q < 53901655 then (q == 53639412) else (q == 53901655)) else (if q < 54074363 then (q == 53904265) else (q == 54074363))) else (if q < 54586414 then (if q < 54321561 then (q == 54219173) else (q == 54321561)) else (if q < 54651800 then (q == 54586414) else (q == 54651800))))) else (if q < 55333949 then (if q < 55084141 then (if q < 54821898 then (q == 54654702) else (if q < 54916945 then (q == 54821898) else (q == 54916945))) else (if q < 55105488 then (if q < 55086751 then (q == 55084141) else (q == 55086751)) else (if q < 55222306 then (q == 55105488) else (q == 55222306)))) else (if q < 55834286 then (if q < 55664480 then (if q < 55663581 then (q == 55333949) else (q == 55663581)) else (if q < 55667090 then (q == 55664480) else (q == 55667090))) else (if q < 56553405 then (if q < 55920721 then (q == 55834286) else (q == 55920721)) else (if q < 56670223 then (q == 56553405) else (q == 56670223))))))) else (if q < 62137716 then (if q < 59384749 then (if q < 58201685 then (if q < 57300940 then (if q < 57111498 then (q == 56846067) else (if q < 57189297 then (q == 57111498) else (q == 57189297))) else (if q < 57747390 then (if q < 57417758 then (q == 57300940) else (q == 57417758)) else (if q < 57859033 then (q == 57747390) else (q == 57859033)))) else (if q < 58759778 then (if q < 58293984 then (q == 58201685) else (if q < 58637214 then (q == 58293984) else (q == 58637214))) else (if q < 59041519 then (if q < 58929876 then (q == 58759778) else (q == 58929876)) else (if q < 59195307 then (q == 59041519) else (q == 59195307))))) else (if q < 60397137 then (if q < 59942264 then (if q < 59646992 then (q == 59384749) else (if q < 59649602 then (q == 59646992) else (q == 59649602))) else (if q < 60207695 then (if q < 59942842 then (q == 59942264) else (q == 59942842)) else (if q < 60377793 then (q == 60207695) else (q == 60377793)))) else (if q < 61390181 then (if q < 60955230 then (if q < 60726769 then (q == 60397137) else (q == 60726769)) else (if q < 61125328 then (q == 60955230) else (q == 61125328))) else (if q < 61841545 then (if q < 61408918 then (q == 61390181) else (q == 61408918)) else (if q < 61909255 then (q == 61841545) else (q == 61909255)))))) else (if q < 65953032 then (if q < 63604370 then (if q < 62922221 then (if q < 62174686 then (q == 62137716) else (if q < 62856835 then (q == 62174686) else (q == 62856835))) else (if q < 63357172 then (if q < 63024031 then (q == 62922221) else (q == 63024031)) else (if q < 63492727 then (q == 63357172) else (q == 63492727)))) else (if q < 64937742 then (if q < 64104707 then (if q < 63925354 then (q == 63604370) else (q == 63925354)) else (if q < 64505115 then (q == 64104707) else (q == 64505115))) else (if q < 65107840 then (if q < 64940644 then (q == 64937742) else (q == 64940644)) else (if q < 65688179 then (q == 65107840) else (q == 65688179))))) else (if q < 68087219 then (if q < 66700567 then (if q < 66120228 then (q == 65953032) else (if q < 66472106 then (q == 66120228) else (q == 66472106))) else (if q < 67586882 then (if q < 66904733 then (q == 66700567) else (q == 66904733)) else (if q < 67920023 then (q == 67586882) else (q == 67920023)))) else (if q < 72650070 then (if q < 69670691 then (if q < 68667558 then (q == 68087219) else (q == 68667558)) else (if q < 70683079 then (q == 69670691) else (q == 70683079))) else (if q < 74390649 then (if q < 73208163 then (q == 72650070) else (q == 73208163)) else (if q < 78953500 then (q == 74390649) else (q == 78953500)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 250017334 19071070 hit4) (upCost.drop 0) 4 77933079 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 15) 2 78953500 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 15) 1 59421547 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 14) 2 78953500 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 78953500 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 78953500 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 14) 1 59721066 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 13) 2 78953500 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 78953500 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 78953500 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 1 60212519 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 12) 2 78953500 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 78953500 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 78953500 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 1 60757855 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 2 78953500 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 78953500 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 78953500 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 11) 1 60952261 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 10) 2 78953500 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 78953500 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 78953500 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 10) 1 62025512 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 9) 2 78953500 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 78953500 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 78953500 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 9) 1 62261448 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 8) 2 78953500 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 78953500 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 78953500 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 8) 1 62755825 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 7) 2 78953500 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 78953500 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 78953500 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 7) 1 63014578 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 6) 2 78953500 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 78953500 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 78953500 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 6) 1 64739079 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 5) 2 78953500 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 78953500 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 78953500 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 5) 1 66784304 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 4) 2 78953500 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 78953500 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 78953500 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 4) 1 67543739 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 3) 2 78953500 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 78953500 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 78953500 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 3) 1 67938825 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 2) 2 78953500 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 78953500 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 78953500 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 2) 1 68760646 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 1) 2 78953500 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 78953500 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 78953500 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 1) 1 70075284 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 78953500 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 2 78953500 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 2 78953500 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250017334 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250017334 97004149 2 4 19071070 18050649 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := SparseExchangePoints.answer
