import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 254531020+92490463 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29353431 then (if q < 24793768 then (if q < 22855456 then (if q < 22018876 then (if q < 21519182 then (if q < 21400002 then (if q < 21329740 then (if q < 21325038 then (q == 21252891) else (q == 21325038)) else (if q < 21349273 then (q == 21329740) else (if q < 21378860 then (q == 21349273) else (q == 21378860)))) else (if q < 21416151 then (if q < 21407539 then (q == 21400002) else (q == 21407539)) else (if q < 21475223 then (q == 21416151) else (if q < 21518539 then (q == 21475223) else (q == 21518539))))) else (if q < 21813811 then (if q < 21583925 then (if q < 21583347 then (q == 21519182) else (q == 21583347)) else (if q < 21636000 then (q == 21583925) else (if q < 21654576 then (q == 21636000) else (q == 21654576)))) else (if q < 21929612 then (if q < 21833230 then (q == 21813811) else (if q < 21848778 then (q == 21833230) else (q == 21848778))) else (if q < 21958095 then (q == 21929612) else (if q < 21965632 then (q == 21958095) else (q == 21965632)))))) else (if q < 22512226 then (if q < 22265279 then (if q < 22077275 then (if q < 22054984 then (q == 22018876) else (q == 22054984)) else (if q < 22098083 then (q == 22077275) else (if q < 22163686 then (q == 22098083) else (q == 22163686)))) else (if q < 22419927 then (if q < 22266074 then (q == 22265279) else (if q < 22268684 then (q == 22266074) else (q == 22268684))) else (if q < 22487611 then (q == 22419927) else (if q < 22490513 then (q == 22487611) else (q == 22490513))))) else (if q < 22599215 then (if q < 22561346 then (if q < 22530927 then (q == 22512226) else (q == 22530927)) else (if q < 22596313 then (q == 22561346) else (if q < 22598316 then (q == 22596313) else (q == 22598316)))) else (if q < 22766411 then (if q < 22617157 then (q == 22599215) else (if q < 22657709 then (q == 22617157) else (q == 22657709))) else (if q < 22826777 then (q == 22766411) else (if q < 22845618 then (q == 22826777) else (q == 22845618))))))) else (if q < 23778799 then (if q < 23259761 then (if q < 23050001 then (if q < 22978020 then (if q < 22932745 then (q == 22855456) else (q == 22932745)) else (if q < 23031264 then (q == 22978020) else (if q < 23049784 then (q == 23031264) else (q == 23049784)))) else (if q < 23148118 then (if q < 23140581 then (q == 23050001) else (q == 23140581)) else (if q < 23166819 then (q == 23148118) else (if q < 23238048 then (q == 23166819) else (q == 23238048))))) else (if q < 23602991 then (if q < 23345851 then (if q < 23278462 then (q == 23259761) else (q == 23278462)) else (if q < 23413549 then (q == 23345851) else (if q < 23502901 then (q == 23413549) else (q == 23502901)))) else (if q < 23611603 then (if q < 23608094 then (q == 23602991) else (if q < 23610704 then (q == 23608094) else (q == 23610704))) else (if q < 23670097 then (q == 23611603) else (if q < 23731933 then (q == 23670097) else (q == 23731933)))))) else (if q < 24250436 then (if q < 24009263 then (if q < 23865234 then (if q < 23780802 then (q == 23778799) else (q == 23780802)) else (if q < 23867844 then (q == 23865234) else (if q < 23945133 then (q == 23867844) else (q == 23945133)))) else (if q < 24160506 then (if q < 24021975 then (q == 24009263) else (if q < 24065074 then (q == 24021975) else (q == 24065074))) else (if q < 24161084 then (q == 24160506) else (if q < 24232270 then (q == 24161084) else (q == 24232270))))) else (if q < 24528337 then (if q < 24425937 then (if q < 24358239 then (q == 24250436) else (q == 24358239)) else (if q < 24454602 then (q == 24425937) else (if q < 24497918 then (q == 24454602) else (q == 24497918)))) else (if q < 24615379 then (if q < 24596035 then (q == 24528337) else (if q < 24614736 then (q == 24596035) else (q == 24614736))) else (if q < 24790580 then (q == 24615379) else (if q < 24793190 then (q == 24790580) else (q == 24793190)))))))) else (if q < 27124197 then (if q < 25912124 then (if q < 25362271 then (if q < 25136751 then (if q < 24945011 then (if q < 24812609 then (q == 24793768) else (q == 24812609)) else (if q < 25056011 then (q == 24945011) else (if q < 25133810 then (q == 25056011) else (q == 25133810)))) else (if q < 25245453 then (if q < 25173472 then (q == 25136751) else (q == 25173472)) else (if q < 25343570 then (q == 25245453) else (if q < 25361372 then (q == 25343570) else (q == 25361372))))) else (if q < 25637088 then (if q < 25540725 then (if q < 25469892 then (q == 25362271) else (q == 25469892)) else (if q < 25608423 then (q == 25540725) else (if q < 25627160 then (q == 25608423) else (q == 25627160)))) else (if q < 25803546 then (if q < 25691903 then (q == 25637088) else (if q < 25694513 then (q == 25691903) else (q == 25694513))) else (if q < 25806156 then (q == 25803546) else (if q < 25815742 then (q == 25806156) else (q == 25815742)))))) else (if q < 26470217 then (if q < 26217427 then (if q < 26059787 then (if q < 25976254 then (q == 25912124) else (q == 25976254)) else (if q < 26127497 then (q == 26059787) else (if q < 26146198 then (q == 26127497) else (q == 26146198)))) else (if q < 26376662 then (if q < 26238497 then (q == 26217427) else (if q < 26355958 then (q == 26238497) else (q == 26355958))) else (if q < 26392928 then (q == 26376662) else (if q < 26442048 then (q == 26392928) else (q == 26442048))))) else (if q < 26828130 then (if q < 26581727 then (if q < 26543858 then (q == 26470217) else (q == 26543858)) else (if q < 26704291 then (q == 26581727) else (if q < 26809289 then (q == 26704291) else (q == 26809289)))) else (if q < 26986032 then (if q < 26874389 then (q == 26828130) else (if q < 26876999 then (q == 26874389) else (q == 26876999))) else (if q < 26988642 then (q == 26986032) else (if q < 27075077 then (q == 26988642) else (q == 27075077))))))) else (if q < 28232948 then (if q < 27624534 then (if q < 27328363 then (if q < 27140463 then (if q < 27139820 then (q == 27124197) else (q == 27139820)) else (if q < 27220560 then (q == 27140463) else (if q < 27242273 then (q == 27220560) else (q == 27242273)))) else (if q < 27556824 then (if q < 27329262 then (q == 27328363) else (q == 27329262)) else (if q < 27575414 then (q == 27556824) else (if q < 27594115 then (q == 27575414) else (q == 27594115))))) else (if q < 27886777 then (if q < 27703432 then (if q < 27652703 then (q == 27624534) else (q == 27652703)) else (if q < 27710969 then (q == 27703432) else (if q < 27822612 then (q == 27710969) else (q == 27822612)))) else (if q < 27991775 then (if q < 27887355 then (q == 27886777) else (if q < 27889965 then (q == 27887355) else (q == 27889965))) else (if q < 28143596 then (q == 27991775) else (if q < 28152208 then (q == 28143596) else (q == 28152208)))))) else (if q < 28776280 then (if q < 28343653 then (if q < 28322949 then (if q < 28322306 then (q == 28232948) else (q == 28322306)) else (if q < 28340751 then (q == 28322949) else (if q < 28341650 then (q == 28340751) else (q == 28341650)))) else (if q < 28671282 then (if q < 28510849 then (q == 28343653) else (if q < 28572114 then (q == 28510849) else (q == 28572114))) else (if q < 28723357 then (q == 28671282) else (if q < 28739310 then (q == 28723357) else (q == 28739310))))) else (if q < 29091188 then (if q < 28899743 then (if q < 28795121 then (q == 28776280) else (q == 28795121)) else (if q < 29069841 then (q == 28899743) else (if q < 29072451 then (q == 29069841) else (q == 29072451)))) else (if q < 29326082 then (if q < 29155984 then (q == 29091188) else (if q < 29158886 then (q == 29155984) else (q == 29158886))) else (if q < 29334694 then (q == 29326082) else (if q < 29353214 then (q == 29334694) else (q == 29353214))))))))) else (if q < 36727990 then (if q < 32215554 then (if q < 30758032 then (if q < 30103576 then (if q < 29788668 then (if q < 29523237 then (if q < 29356041 then (q == 29353431) else (q == 29356041)) else (if q < 29523815 then (q == 29523237) else (if q < 29786058 then (q == 29523815) else (q == 29786058)))) else (if q < 29906421 then (if q < 29853768 then (q == 29788668) else (q == 29853768)) else (if q < 29958766 then (q == 29906421) else (if q < 30082229 then (q == 29958766) else (q == 30082229))))) else (if q < 30424560 then (if q < 30171274 then (if q < 30119199 then (q == 30103576) else (q == 30119199)) else (if q < 30199939 then (q == 30171274) else (if q < 30338470 then (q == 30199939) else (q == 30338470)))) else (if q < 30539105 then (if q < 30535700 then (q == 30424560) else (if q < 30536203 then (q == 30535700) else (q == 30536203))) else (if q < 30690348 then (q == 30539105) else (if q < 30706301 then (q == 30690348) else (q == 30706301)))))) else (if q < 31548883 then (if q < 30971154 then (if q < 30866734 then (if q < 30801348 then (q == 30758032) else (q == 30801348)) else (if q < 30918809 then (q == 30866734) else (if q < 30968544 then (q == 30918809) else (q == 30968544)))) else (if q < 31301685 then (if q < 31106709 then (q == 30971154) else (if q < 31122975 then (q == 31106709) else (q == 31122975))) else (if q < 31437240 then (q == 31301685) else (if q < 31439850 then (q == 31437240) else (q == 31439850))))) else (if q < 31869867 then (if q < 31607046 then (if q < 31551493 then (q == 31548883) else (q == 31551493)) else (if q < 31718689 then (q == 31607046) else (if q < 31805124 then (q == 31718689) else (q == 31805124)))) else (if q < 32049220 then (if q < 31872477 then (q == 31869867) else (if q < 31940518 then (q == 31872477) else (q == 31940518))) else (if q < 32138265 then (q == 32049220) else (if q < 32187385 then (q == 32138265) else (q == 32187385))))))) else (if q < 34521617 then (if q < 33073700 then (if q < 32882255 then (if q < 32449628 then (if q < 32305461 then (q == 32215554) else (q == 32305461)) else (if q < 32554626 then (q == 32449628) else (if q < 32620012 then (q == 32554626) else (q == 32620012)))) else (if q < 32885800 then (if q < 32885157 then (q == 32882255) else (q == 32885157)) else (if q < 33052353 then (q == 32885800) else (if q < 33054963 then (q == 33052353) else (q == 33054963))))) else (if q < 33802498 then (if q < 33631793 then (if q < 33302161 then (q == 33073700) else (q == 33302161)) else (if q < 33632692 then (q == 33631793) else (if q < 33635302 then (q == 33632692) else (q == 33635302)))) else (if q < 34064741 then (if q < 33888933 then (q == 33802498) else (if q < 33897545 then (q == 33888933) else (q == 33897545))) else (if q < 34086088 then (q == 34064741) else (if q < 34416619 then (q == 34086088) else (q == 34416619)))))) else (if q < 35826667 then (if q < 34901321 then (if q < 34645080 then (if q < 34644181 then (q == 34521617) else (q == 34644181)) else (if q < 34814279 then (q == 34645080) else (if q < 34849246 then (q == 34814279) else (q == 34849246)))) else (if q < 35269152 then (if q < 35079710 then (q == 34901321) else (if q < 35098551 then (q == 35079710) else (q == 35098551))) else (if q < 35531395 then (q == 35269152) else (if q < 35534005 then (q == 35531395) else (q == 35534005))))) else (if q < 36169897 then (if q < 35864536 then (if q < 35827245 then (q == 35826667) else (q == 35827245)) else (if q < 36031732 then (q == 35864536) else (if q < 36092098 then (q == 36031732) else (q == 36092098)))) else (if q < 36503369 then (if q < 36262196 then (q == 36169897) else (if q < 36281540 then (q == 36262196) else (q == 36281540))) else (if q < 36611172 then (q == 36503369) else (if q < 36612071 then (q == 36611172) else (q == 36612071)))))))) else (if q < 42335162 then (if q < 39377130 then (if q < 38022119 then (if q < 37426405 then (if q < 36868312 then (if q < 36839633 then (q == 36727990) else (q == 36839633)) else (if q < 37009731 then (q == 36868312) else (if q < 37274584 then (q == 37009731) else (q == 37274584)))) else (if q < 37617814 then (if q < 37615204 then (q == 37426405) else (q == 37615204)) else (if q < 37793658 then (q == 37617814) else (if q < 37910476 then (q == 37793658) else (q == 37910476))))) else (if q < 38627592 then (if q < 38175907 then (if q < 38059089 then (q == 38022119) else (q == 38059089)) else (if q < 38365349 then (q == 38175907) else (if q < 38608891 then (q == 38365349) else (q == 38608891)))) else (if q < 38923442 then (if q < 38694981 then (q == 38627592) else (if q < 38806624 then (q == 38694981) else (q == 38806624))) else (if q < 39241575 then (q == 38923442) else (if q < 39358393 then (q == 39241575) else (q == 39358393)))))) else (if q < 40889855 then (if q < 40105928 then (if q < 39809757 then (if q < 39707369 then (q == 39377130) else (q == 39707369)) else (if q < 39877467 then (q == 39809757) else (if q < 39989110 then (q == 39877467) else (q == 39989110)))) else (if q < 40594583 then (if q < 40142898 then (q == 40105928) else (if q < 40389518 then (q == 40142898) else (q == 40389518))) else (if q < 40822145 then (q == 40594583) else (if q < 40825047 then (q == 40822145) else (q == 40825047))))) else (if q < 41325384 then (if q < 40992243 then (if q < 40890433 then (q == 40889855) else (q == 40890433)) else (if q < 41152676 then (q == 40992243) else (if q < 41155286 then (q == 41152676) else (q == 41155286)))) else (if q < 41902821 then (if q < 41572582 then (q == 41325384) else (if q < 41837435 then (q == 41572582) else (q == 41837435))) else (if q < 42004631 then (q == 41902821) else (if q < 42072919 then (q == 42004631) else (q == 42072919))))))) else (if q < 46567482 then (if q < 43971622 then (if q < 42789136 then (if q < 42356509 then (if q < 42337772 then (q == 42335162) else (q == 42337772)) else (if q < 42473327 then (q == 42356509) else (if q < 42584970 then (q == 42473327) else (q == 42584970)))) else (if q < 43171742 then (if q < 42905954 then (q == 42789136) else (if q < 43085307 then (q == 42905954) else (q == 43085307))) else (if q < 43804426 then (q == 43171742) else (if q < 43921244 then (q == 43804426) else (q == 43921244))))) else (if q < 44872945 then (if q < 44440318 then (if q < 44088440 then (q == 43971622) else (q == 44088440)) else (if q < 44551961 then (q == 44440318) else (if q < 44668779 then (q == 44551961) else (q == 44668779)))) else (if q < 45885333 then (if q < 45452706 then (q == 44872945) else (if q < 45555094 then (q == 45452706) else (q == 45555094))) else (if q < 45888235 then (q == 45885333) else (if q < 46055431 then (q == 45888235) else (q == 46055431)))))) else (if q < 51176375 then (if q < 47648158 then (if q < 46898013 then (if q < 46635770 then (q == 46567482) else (q == 46635770)) else (if q < 46900623 then (q == 46898013) else (if q < 47067819 then (q == 46900623) else (q == 47067819)))) else (if q < 49092566 then (if q < 48534473 then (q == 47648158) else (if q < 48651291 then (q == 48534473) else (q == 48651291))) else (if q < 50275052 then (q == 49092566) else (if q < 50618282 then (q == 50275052) else (q == 50618282))))) else (if q < 54155754 then (if q < 52188763 then (if q < 51630670 then (q == 51176375) else (q == 51630670)) else (if q < 52358861 then (q == 52188763) else (if q < 53371249 then (q == 52358861) else (q == 53371249)))) else (if q < 56921712 then (if q < 54837903 then (q == 54155754) else (if q < 55338240 then (q == 54837903) else (q == 55338240))) else (if q < 57934100 then (q == 56921712) else (if q < 59901091 then (q == 57934100) else (q == 59901091))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 254531020 21207529 hit5) (upCost.drop 0) 5 71282934 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 14) 2 59901091 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 14) 1 40369138 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 13) 2 59901091 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 59901091 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 59901091 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 13) 1 40668657 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 12) 2 59901091 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 59901091 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 59901091 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 12) 1 41160110 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 11) 2 59901091 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 59901091 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 59901091 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 11) 1 41705446 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 10) 2 59901091 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 59901091 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 59901091 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 10) 1 41899852 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 9) 2 59901091 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 59901091 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 59901091 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 9) 1 42973103 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 8) 2 59901091 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 59901091 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 59901091 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 8) 1 43209039 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 7) 2 59901091 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 59901091 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 59901091 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 7) 1 43703416 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 2 59901091 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 59901091 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 59901091 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 6) 1 43962169 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 2 59901091 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 59901091 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 59901091 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 5) 1 45686670 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 4) 2 59901091 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 59901091 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 59901091 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 4) 1 47731895 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 3) 2 59901091 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 59901091 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 59901091 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 3) 1 48491330 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 2) 2 59901091 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 59901091 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 59901091 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 2) 1 48886416 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 1) 2 59901091 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 59901091 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 59901091 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 1) 1 49708237 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 59901091 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 2 59901091 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 2 59901091 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 254531020 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 254531020 92490463 2 5 21207529 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([10192854,11014675] : List ℕ).toFinset downCost.toFinset 2 11014675 21207529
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := SparseExchangePoints.answer
