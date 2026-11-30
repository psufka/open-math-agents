import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 253874911+93146572 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29451230 then (if q < 24678084 then (if q < 22754192 then (if q < 21981147 then (if q < 21544574 then (if q < 21338711 then (if q < 21287434 then (if q < 21230009 then (q == 21227068) else (q == 21230009)) else (if q < 21288333 then (q == 21287434) else (if q < 21306275 then (q == 21288333) else (q == 21306275)))) else (if q < 21476876 then (if q < 21427756 then (q == 21338711) else (if q < 21455529 then (q == 21427756) else (q == 21455529))) else (if q < 21492499 then (q == 21476876) else (if q < 21505045 then (q == 21492499) else (q == 21505045))))) else (if q < 21739119 then (if q < 21698705 then (if q < 21563150 then (q == 21544574) else (q == 21563150)) else (if q < 21720418 then (q == 21698705) else (if q < 21738902 then (q == 21720418) else (q == 21738902)))) else (if q < 21810348 then (if q < 21741804 then (q == 21739119) else (if q < 21807407 then (q == 21741804) else (q == 21807407))) else (if q < 21838186 then (q == 21810348) else (if q < 21909000 then (q == 21838186) else (q == 21909000)))))) else (if q < 22240034 then (if q < 22063648 then (if q < 22005382 then (if q < 21985849 then (q == 21981147) else (q == 21985849)) else (if q < 22034969 then (q == 22005382) else (if q < 22056111 then (q == 22034969) else (q == 22056111)))) else (if q < 22174648 then (if q < 22072260 then (q == 22063648) else (if q < 22131332 then (q == 22072260) else (q == 22131332))) else (if q < 22175291 then (q == 22174648) else (if q < 22239456 then (q == 22175291) else (q == 22239456))))) else (if q < 22585721 then (if q < 22469920 then (if q < 22292109 then (q == 22240034) else (if q < 22310685 then (q == 22292109) else (q == 22310685))) else (if q < 22489339 then (q == 22469920) else (if q < 22504887 then (q == 22489339) else (q == 22504887)))) else (if q < 22674985 then (if q < 22614204 then (q == 22585721) else (if q < 22621741 then (q == 22614204) else (q == 22621741))) else (if q < 22711093 then (q == 22674985) else (if q < 22733384 then (q == 22711093) else (q == 22733384))))))) else (if q < 23705893 then (if q < 23252422 then (if q < 23076036 then (if q < 22921388 then (if q < 22819795 then (q == 22754192) else (q == 22819795)) else (if q < 22922183 then (q == 22921388) else (if q < 22924793 then (q == 22922183) else (q == 22924793)))) else (if q < 23168335 then (if q < 23143720 then (q == 23076036) else (if q < 23146622 then (q == 23143720) else (q == 23146622))) else (if q < 23187036 then (q == 23168335) else (if q < 23217455 then (q == 23187036) else (q == 23217455))))) else (if q < 23482886 then (if q < 23273266 then (if q < 23254425 then (q == 23252422) else (if q < 23255324 then (q == 23254425) else (q == 23255324))) else (if q < 23313818 then (q == 23273266) else (if q < 23422520 then (q == 23313818) else (q == 23422520)))) else (if q < 23588854 then (if q < 23501727 then (q == 23482886) else (if q < 23511565 then (q == 23501727) else (q == 23511565))) else (if q < 23634129 then (q == 23588854) else (if q < 23687373 then (q == 23634129) else (q == 23687373)))))) else (if q < 24259100 then (if q < 23894157 then (if q < 23796690 then (if q < 23706110 then (q == 23705893) else (q == 23706110)) else (if q < 23804227 then (q == 23796690) else (if q < 23822928 then (q == 23804227) else (q == 23822928)))) else (if q < 24001960 then (if q < 23915870 then (q == 23894157) else (if q < 23934571 then (q == 23915870) else (q == 23934571))) else (if q < 24069658 then (q == 24001960) else (if q < 24159010 then (q == 24069658) else (q == 24159010))))) else (if q < 24434908 then (if q < 24267712 then (if q < 24264203 then (q == 24259100) else (if q < 24266813 then (q == 24264203) else (q == 24266813))) else (if q < 24326206 then (q == 24267712) else (if q < 24388042 then (q == 24326206) else (q == 24388042)))) else (if q < 24523953 then (if q < 24436911 then (q == 24434908) else (if q < 24521343 then (q == 24436911) else (q == 24521343))) else (if q < 24601242 then (q == 24523953) else (if q < 24665372 then (q == 24601242) else (q == 24665372)))))))) else (if q < 27049037 then (if q < 25901562 then (if q < 25252144 then (if q < 24906545 then (if q < 24816615 then (if q < 24721183 then (q == 24678084) else (q == 24721183)) else (if q < 24817193 then (q == 24816615) else (if q < 24888379 then (q == 24817193) else (q == 24888379)))) else (if q < 25110711 then (if q < 25014348 then (q == 24906545) else (if q < 25082046 then (q == 25014348) else (q == 25082046))) else (if q < 25154027 then (q == 25110711) else (if q < 25184446 then (q == 25154027) else (q == 25184446))))) else (if q < 25468718 then (if q < 25446689 then (if q < 25270845 then (q == 25252144) else (if q < 25271488 then (q == 25270845) else (q == 25271488))) else (if q < 25449299 then (q == 25446689) else (if q < 25449877 then (q == 25449299) else (q == 25449877)))) else (if q < 25789919 then (if q < 25601120 then (q == 25468718) else (if q < 25712120 then (q == 25601120) else (q == 25712120))) else (if q < 25792860 then (q == 25789919) else (if q < 25829581 then (q == 25792860) else (q == 25829581)))))) else (if q < 26459655 then (if q < 26196834 then (if q < 26017481 then (if q < 25999679 then (q == 25901562) else (q == 25999679)) else (if q < 26018380 then (q == 26017481) else (if q < 26126001 then (q == 26018380) else (q == 26126001)))) else (if q < 26293197 then (if q < 26264532 then (q == 26196834) else (if q < 26283269 then (q == 26264532) else (q == 26283269))) else (if q < 26348012 then (q == 26293197) else (if q < 26350622 then (q == 26348012) else (q == 26350622))))) else (if q < 26783606 then (if q < 26568233 then (if q < 26462265 then (q == 26459655) else (if q < 26471851 then (q == 26462265) else (q == 26471851))) else (if q < 26632363 then (q == 26568233) else (if q < 26715896 then (q == 26632363) else (q == 26715896)))) else (if q < 26894606 then (if q < 26802307 then (q == 26783606) else (if q < 26873536 then (q == 26802307) else (q == 26873536))) else (if q < 27012067 then (q == 26894606) else (if q < 27032771 then (q == 27012067) else (q == 27032771))))))) else (if q < 28280643 then (if q < 27644751 then (if q < 27360400 then (if q < 27126326 then (if q < 27098157 then (q == 27049037) else (q == 27098157)) else (if q < 27199967 then (q == 27126326) else (if q < 27237836 then (q == 27199967) else (q == 27237836)))) else (if q < 27530498 then (if q < 27465398 then (q == 27360400) else (if q < 27484239 then (q == 27465398) else (q == 27484239))) else (if q < 27533108 then (q == 27530498) else (if q < 27642141 then (q == 27533108) else (q == 27642141))))) else (if q < 27898382 then (if q < 27795929 then (if q < 27731186 then (q == 27644751) else (if q < 27780306 then (q == 27731186) else (q == 27780306))) else (if q < 27796572 then (q == 27795929) else (if q < 27876669 then (q == 27796572) else (q == 27876669)))) else (if q < 28212933 then (if q < 27984472 then (q == 27898382) else (if q < 27985371 then (q == 27984472) else (q == 27985371))) else (if q < 28231523 then (q == 28212933) else (if q < 28250224 then (q == 28231523) else (q == 28250224)))))) else (if q < 28889057 then (if q < 28542886 then (if q < 28359541 then (if q < 28308812 then (q == 28280643) else (q == 28308812)) else (if q < 28367078 then (q == 28359541) else (if q < 28478721 then (q == 28367078) else (q == 28478721)))) else (if q < 28647884 then (if q < 28543464 then (q == 28542886) else (if q < 28546074 then (q == 28543464) else (q == 28546074))) else (if q < 28799705 then (q == 28647884) else (if q < 28808317 then (q == 28799705) else (q == 28808317))))) else (if q < 29166958 then (if q < 28996860 then (if q < 28978415 then (q == 28889057) else (if q < 28979058 then (q == 28978415) else (q == 28979058))) else (if q < 28997759 then (q == 28996860) else (if q < 28999762 then (q == 28997759) else (q == 28999762)))) else (if q < 29379466 then (if q < 29228223 then (q == 29166958) else (if q < 29327391 then (q == 29228223) else (q == 29327391))) else (if q < 29395419 then (q == 29379466) else (if q < 29432389 then (q == 29395419) else (q == 29432389))))))))) else (if q < 36918305 then (if q < 32374798 then (if q < 30827383 then (if q < 30012150 then (if q < 29812093 then (if q < 29725950 then (if q < 29555852 then (q == 29451230) else (q == 29555852)) else (if q < 29728560 then (q == 29725950) else (if q < 29747297 then (q == 29728560) else (q == 29747297)))) else (if q < 29990803 then (if q < 29814995 then (q == 29812093) else (if q < 29982191 then (q == 29814995) else (q == 29982191))) else (if q < 30009323 then (q == 29990803) else (if q < 30009540 then (q == 30009323) else (q == 30009540))))) else (if q < 30509877 then (if q < 30179924 then (if q < 30179346 then (q == 30012150) else (q == 30179346)) else (if q < 30442167 then (q == 30179924) else (if q < 30444777 then (q == 30442167) else (q == 30444777)))) else (if q < 30738338 then (if q < 30562530 then (q == 30509877) else (if q < 30614875 then (q == 30562530) else (q == 30614875))) else (if q < 30759685 then (q == 30738338) else (if q < 30775308 then (q == 30759685) else (q == 30775308)))))) else (if q < 31522843 then (if q < 31192312 then (if q < 30994579 then (if q < 30856048 then (q == 30827383) else (q == 30856048)) else (if q < 31080669 then (q == 30994579) else (if q < 31191809 then (q == 31080669) else (q == 31191809)))) else (if q < 31362410 then (if q < 31195214 then (q == 31192312) else (if q < 31346457 then (q == 31195214) else (q == 31346457))) else (if q < 31414141 then (q == 31362410) else (if q < 31457457 then (q == 31414141) else (q == 31457457))))) else (if q < 31957794 then (if q < 31627263 then (if q < 31574918 then (q == 31522843) else (if q < 31624653 then (q == 31574918) else (q == 31624653))) else (if q < 31762818 then (q == 31627263) else (if q < 31779084 then (q == 31762818) else (q == 31779084)))) else (if q < 32204992 then (if q < 32093349 then (q == 31957794) else (if q < 32095959 then (q == 32093349) else (q == 32095959))) else (if q < 32207602 then (q == 32204992) else (if q < 32263155 then (q == 32207602) else (q == 32263155))))))) else (if q < 34458607 then (if q < 33210735 then (if q < 32705329 then (if q < 32525976 then (if q < 32461233 then (q == 32374798) else (q == 32461233)) else (if q < 32528586 then (q == 32525976) else (if q < 32596627 then (q == 32528586) else (q == 32596627)))) else (if q < 32871663 then (if q < 32794374 then (q == 32705329) else (if q < 32843494 then (q == 32794374) else (q == 32843494))) else (if q < 32961570 then (q == 32871663) else (if q < 33105737 then (q == 32961570) else (q == 33105737))))) else (if q < 33711072 then (if q < 33541266 then (if q < 33276121 then (q == 33210735) else (if q < 33538364 then (q == 33276121) else (q == 33538364))) else (if q < 33541909 then (q == 33541266) else (if q < 33708462 then (q == 33541909) else (q == 33708462)))) else (if q < 34287902 then (if q < 33729809 then (q == 33711072) else (if q < 33958270 then (q == 33729809) else (q == 33958270))) else (if q < 34288801 then (q == 34287902) else (if q < 34291411 then (q == 34288801) else (q == 34291411)))))) else (if q < 35557430 then (if q < 35072728 then (if q < 34553654 then (if q < 34545042 then (q == 34458607) else (q == 34545042)) else (if q < 34720850 then (q == 34553654) else (if q < 34742197 then (q == 34720850) else (q == 34742197)))) else (if q < 35301189 then (if q < 35177726 then (q == 35072728) else (if q < 35300290 then (q == 35177726) else (q == 35300290))) else (if q < 35470388 then (q == 35301189) else (if q < 35505355 then (q == 35470388) else (q == 35505355))))) else (if q < 36482776 then (if q < 35925261 then (if q < 35735819 then (q == 35557430) else (if q < 35754660 then (q == 35735819) else (q == 35754660))) else (if q < 36187504 then (q == 35925261) else (if q < 36190114 then (q == 36187504) else (q == 36190114)))) else (if q < 36687841 then (if q < 36483354 then (q == 36482776) else (if q < 36520645 then (q == 36483354) else (q == 36520645))) else (if q < 36748207 then (q == 36687841) else (if q < 36826006 then (q == 36748207) else (q == 36826006)))))))) else (if q < 42660740 then (if q < 39579551 then (if q < 38271313 then (if q < 37384099 then (if q < 37159478 then (if q < 36937649 then (q == 36918305) else (q == 36937649)) else (if q < 37267281 then (q == 37159478) else (if q < 37268180 then (q == 37267281) else (q == 37268180)))) else (if q < 37665840 then (if q < 37495742 then (q == 37384099) else (if q < 37524421 then (q == 37495742) else (q == 37524421))) else (if q < 37930693 then (q == 37665840) else (if q < 38082514 then (q == 37930693) else (q == 38082514))))) else (if q < 38832016 then (if q < 38566585 then (if q < 38273923 then (q == 38271313) else (if q < 38449767 then (q == 38273923) else (q == 38449767))) else (if q < 38678228 then (q == 38566585) else (if q < 38715198 then (q == 38678228) else (q == 38715198)))) else (if q < 39283701 then (if q < 39021458 then (q == 38832016) else (if q < 39265000 then (q == 39021458) else (q == 39265000))) else (if q < 39351090 then (q == 39283701) else (if q < 39462733 then (q == 39351090) else (q == 39462733)))))) else (if q < 41250692 then (if q < 40465866 then (if q < 40014502 then (if q < 39897684 then (q == 39579551) else (q == 39897684)) else (if q < 40033239 then (q == 40014502) else (if q < 40363478 then (q == 40033239) else (q == 40363478)))) else (if q < 40762037 then (if q < 40533576 then (q == 40465866) else (if q < 40645219 then (q == 40533576) else (q == 40645219))) else (if q < 40799007 then (q == 40762037) else (if q < 41045627 then (q == 40799007) else (q == 41045627))))) else (if q < 41808785 then (if q < 41545964 then (if q < 41478254 then (q == 41250692) else (if q < 41481156 then (q == 41478254) else (q == 41481156))) else (if q < 41546542 then (q == 41545964) else (if q < 41648352 then (q == 41546542) else (q == 41648352)))) else (if q < 42228691 then (if q < 41811395 then (q == 41808785) else (if q < 41981493 then (q == 41811395) else (q == 41981493))) else (if q < 42493544 then (q == 42228691) else (if q < 42558930 then (q == 42493544) else (q == 42558930))))))) else (if q < 46711540 then (if q < 44460535 then (if q < 43129436 then (if q < 42991271 then (if q < 42729028 then (q == 42660740) else (q == 42729028)) else (if q < 42993881 then (q == 42991271) else (if q < 43012618 then (q == 42993881) else (q == 43012618)))) else (if q < 43562063 then (if q < 43241079 then (q == 43129436) else (if q < 43445245 then (q == 43241079) else (q == 43445245))) else (if q < 43741416 then (q == 43562063) else (if q < 43827851 then (q == 43741416) else (q == 43827851))))) else (if q < 45324888 then (if q < 44744549 then (if q < 44577353 then (q == 44460535) else (if q < 44627731 then (q == 44577353) else (q == 44627731))) else (if q < 45096427 then (q == 44744549) else (if q < 45208070 then (q == 45096427) else (q == 45208070)))) else (if q < 46211203 then (if q < 45529054 then (q == 45324888) else (if q < 46108815 then (q == 45529054) else (q == 46108815))) else (if q < 46541442 then (q == 46211203) else (if q < 46544344 then (q == 46541442) else (q == 46544344)))))) else (if q < 51274391 then (if q < 47723928 then (if q < 47291879 then (if q < 47223591 then (q == 46711540) else (q == 47223591)) else (if q < 47554122 then (q == 47291879) else (if q < 47556732 then (q == 47554122) else (q == 47556732)))) else (if q < 49307400 then (if q < 48304267 then (q == 47723928) else (if q < 49190582 then (q == 48304267) else (q == 49190582))) else (if q < 49748675 then (q == 49307400) else (if q < 50931161 then (q == 49748675) else (q == 50931161))))) else (if q < 54811863 then (if q < 52844872 then (if q < 51832484 then (q == 51274391) else (if q < 52286779 then (q == 51832484) else (q == 52286779))) else (if q < 53014970 then (q == 52844872) else (if q < 54027358 then (q == 53014970) else (q == 54027358)))) else (if q < 57577821 then (if q < 55494012 then (q == 54811863) else (if q < 55994349 then (q == 55494012) else (q == 55994349))) else (if q < 58590209 then (q == 57577821) else (if q < 60557200 then (q == 58590209) else (q == 60557200))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 253874911 21207529 hit5) (upCost.drop 0) 5 71939043 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 14) 2 60557200 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 14) 1 41025247 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 13) 2 60557200 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 60557200 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 60557200 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 13) 1 41324766 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 12) 2 60557200 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 60557200 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 60557200 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 12) 1 41816219 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 11) 2 60557200 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 60557200 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 60557200 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 11) 1 42361555 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 10) 2 60557200 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 60557200 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 60557200 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 10) 1 42555961 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 9) 2 60557200 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 60557200 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 60557200 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 9) 1 43629212 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 8) 2 60557200 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 60557200 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 60557200 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 8) 1 43865148 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 7) 2 60557200 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 60557200 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 60557200 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 7) 1 44359525 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 2 60557200 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 60557200 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 60557200 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 6) 1 44618278 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 2 60557200 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 60557200 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 60557200 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 5) 1 46342779 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 4) 2 60557200 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 60557200 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 60557200 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 4) 1 48388004 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 3) 2 60557200 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 60557200 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 60557200 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 3) 1 49147439 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 2) 2 60557200 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 60557200 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 60557200 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 2) 1 49542525 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 1) 2 60557200 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 60557200 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 60557200 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 1) 1 50364346 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 60557200 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 2 60557200 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 2 60557200 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 253874911 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 253874911 93146572 2 5 21207529 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := SparseExchangePoints.answer
