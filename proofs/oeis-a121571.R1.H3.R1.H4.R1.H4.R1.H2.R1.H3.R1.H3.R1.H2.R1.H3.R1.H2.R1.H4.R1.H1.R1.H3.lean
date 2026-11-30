import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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



private def downCost : List ℕ := [4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 241599926+88147755 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 34967354 then (if q < 30358299 then (if q < 28831071 then (if q < 28106920 then (if q < 27819290 then (if q < 27681442 then (if q < 27642092 then (if q < 27557979 then (q == 27534982) else (q == 27557979)) else (if q < 27644416 then (q == 27642092) else (if q < 27675226 then (q == 27644416) else (q == 27675226)))) else (if q < 27719381 then (if q < 27691212 then (q == 27681442) else (if q < 27708714 then (q == 27691212) else (q == 27708714))) else (if q < 27732212 then (q == 27719381) else (if q < 27795557 then (q == 27732212) else (q == 27795557))))) else (if q < 27937683 then (if q < 27872456 then (if q < 27841646 then (q == 27819290) else (if q < 27844677 then (q == 27841646) else (q == 27844677))) else (if q < 27872846 then (q == 27872456) else (if q < 27902813 then (q == 27872846) else (q == 27902813)))) else (if q < 28043057 then (if q < 27953455 then (q == 27937683) else (if q < 28012247 then (q == 27953455) else (q == 28012247))) else (if q < 28058453 then (q == 28043057) else (if q < 28081533 then (q == 28058453) else (q == 28081533)))))) else (if q < 28498197 then (if q < 28277100 then (if q < 28167666 then (if q < 28134913 then (q == 28106920) else (if q < 28165056 then (q == 28134913) else (q == 28165056))) else (if q < 28211918 then (q == 28167666) else (if q < 28274490 then (q == 28211918) else (q == 28274490)))) else (if q < 28307910 then (if q < 28305300 then (q == 28277100) else (if q < 28305514 then (q == 28305300) else (q == 28305514))) else (if q < 28388984 then (q == 28307910) else (if q < 28389627 then (q == 28388984) else (q == 28389627))))) else (if q < 28607631 then (if q < 28567757 then (if q < 28542449 then (q == 28498197) else (if q < 28543092 then (q == 28542449) else (q == 28543092))) else (if q < 28570367 then (q == 28567757) else (if q < 28577527 then (q == 28570367) else (q == 28577527)))) else (if q < 28730992 then (if q < 28638441 then (q == 28607631) else (if q < 28721102 then (q == 28638441) else (q == 28721102))) else (if q < 28803558 then (q == 28730992) else (if q < 28805988 then (q == 28803558) else (q == 28805988))))))) else (if q < 29401372 then (if q < 29139129 then (if q < 28943802 then (if q < 28912992 then (if q < 28900898 then (q == 28831071) else (q == 28900898)) else (if q < 28915201 then (q == 28912992) else (if q < 28926167 then (q == 28915201) else (q == 28926167)))) else (if q < 29055445 then (if q < 28959453 then (q == 28943802) else (if q < 29024635 then (q == 28959453) else (q == 29024635))) else (if q < 29136519 then (q == 29055445) else (if q < 29137030 then (q == 29136519) else (q == 29137030))))) else (if q < 29289984 then (if q < 29245732 then (if q < 29156631 then (q == 29139129) else (if q < 29206259 then (q == 29156631) else (q == 29206259))) else (if q < 29246464 then (q == 29245732) else (if q < 29277274 then (q == 29246464) else (q == 29277274)))) else (if q < 29355166 then (if q < 29292594 then (q == 29289984) else (if q < 29317902 then (q == 29292594) else (q == 29317902))) else (if q < 29385976 then (q == 29355166) else (if q < 29392760 then (q == 29385976) else (q == 29392760)))))) else (if q < 29904674 then (if q < 29611407 then (if q < 29546225 then (if q < 29501973 then (q == 29401372) else (if q < 29539731 then (q == 29501973) else (q == 29539731))) else (if q < 29554837 then (q == 29546225) else (if q < 29589915 then (q == 29554837) else (q == 29589915)))) else (if q < 29743380 then (if q < 29642217 then (q == 29611407) else (if q < 29648433 then (q == 29642217) else (q == 29648433))) else (if q < 29843459 then (q == 29743380) else (if q < 29904166 then (q == 29843459) else (q == 29904166))))) else (if q < 30169019 then (if q < 30048524 then (if q < 29920446 then (q == 29904674) else (if q < 30025444 then (q == 29920446) else (q == 30025444))) else (if q < 30073911 then (q == 30048524) else (if q < 30148907 then (q == 30073911) else (q == 30148907)))) else (if q < 30251475 then (if q < 30178909 then (q == 30169019) else (if q < 30248865 then (q == 30178909) else (q == 30248865))) else (if q < 30278988 then (q == 30251475) else (if q < 30302372 then (q == 30278988) else (q == 30302372)))))))) else (if q < 32269363 then (if q < 31261253 then (if q < 30772979 then (if q < 30558613 then (if q < 30389109 then (if q < 30360909 then (q == 30358299) else (q == 30360909)) else (if q < 30391719 then (q == 30389109) else (if q < 30405148 then (q == 30391719) else (q == 30405148)))) else (if q < 30654176 then (if q < 30602378 then (q == 30558613) else (if q < 30651566 then (q == 30602378) else (q == 30651566))) else (if q < 30688093 then (q == 30654176) else (if q < 30755843 then (q == 30688093) else (q == 30755843))))) else (if q < 31035222 then (if q < 30926444 then (if q < 30804911 then (q == 30772979) else (if q < 30916554 then (q == 30804911) else (q == 30916554))) else (if q < 30999010 then (q == 30926444) else (if q < 31026523 then (q == 30999010) else (q == 31026523)))) else (if q < 31139254 then (if q < 31037832 then (q == 31035222) else (if q < 31108444 then (q == 31037832) else (q == 31108444))) else (if q < 31188687 then (q == 31139254) else (if q < 31191297 then (q == 31188687) else (q == 31191297)))))) else (if q < 31827189 then (if q < 31503326 then (if q < 31370687 then (if q < 31291376 then (q == 31261253) else (if q < 31368363 then (q == 31291376) else (q == 31368363))) else (if q < 31401497 then (q == 31370687) else (if q < 31401711 then (q == 31401497) else (q == 31401711)))) else (if q < 31673724 then (if q < 31521828 then (q == 31503326) else (if q < 31663954 then (q == 31521828) else (q == 31663954))) else (if q < 31785367 then (q == 31673724) else (if q < 31810450 then (q == 31785367) else (q == 31810450))))) else (if q < 32115898 then (if q < 32007196 then (if q < 31927268 then (q == 31827189) else (if q < 31938832 then (q == 31927268) else (q == 31938832))) else (if q < 32010791 then (q == 32007196) else (if q < 32038911 then (q == 32010791) else (q == 32038911)))) else (if q < 32151035 then (if q < 32120225 then (q == 32115898) else (if q < 32136010 then (q == 32120225) else (q == 32136010))) else (if q < 32160661 then (q == 32151035) else (if q < 32252828 then (q == 32160661) else (q == 32252828))))))) else (if q < 33598952 then (if q < 33132613 then (if q < 32771902 then (if q < 32413492 then (if q < 32372139 then (q == 32269363) else (q == 32372139)) else (if q < 32525604 then (q == 32413492) else (if q < 32625683 then (q == 32525604) else (q == 32625683)))) else (if q < 33023179 then (if q < 32883545 then (q == 32771902) else (if q < 33000363 then (q == 32883545) else (q == 33000363))) else (if q < 33119031 then (q == 33023179) else (if q < 33121641 then (q == 33119031) else (q == 33121641))))) else (if q < 33337678 then (if q < 33258367 then (if q < 33163423 then (q == 33132613) else (if q < 33228244 then (q == 33163423) else (q == 33228244))) else (if q < 33272496 then (q == 33258367) else (if q < 33275106 then (q == 33272496) else (q == 33275106)))) else (if q < 33425880 then (if q < 33368488 then (q == 33337678) else (if q < 33375185 then (q == 33368488) else (q == 33375185))) else (if q < 33458708 then (q == 33425880) else (if q < 33568142 then (q == 33458708) else (q == 33568142)))))) else (if q < 34219819 then (if q < 33894259 then (if q < 33861409 then (if q < 33630945 then (q == 33598952) else (if q < 33784290 then (q == 33630945) else (q == 33784290))) else (if q < 33869176 then (q == 33861409) else (if q < 33886678 then (q == 33869176) else (q == 33886678)))) else (if q < 34122720 then (if q < 34005902 then (q == 33894259) else (if q < 34022641 then (q == 34005902) else (q == 34022641))) else (if q < 34131419 then (q == 34122720) else (if q < 34206243 then (q == 34131419) else (q == 34206243))))) else (if q < 34608944 then (if q < 34346487 then (if q < 34284884 then (q == 34219819) else (if q < 34315677 then (q == 34284884) else (q == 34315677))) else (if q < 34471096 then (q == 34346487) else (if q < 34580530 then (q == 34471096) else (q == 34580530)))) else (if q < 34880957 then (if q < 34611340 then (q == 34608944) else (if q < 34873797 then (q == 34611340) else (q == 34873797))) else (if q < 34899066 then (q == 34880957) else (if q < 34906647 then (q == 34899066) else (q == 34906647))))))))) else (if q < 39578536 then (if q < 37185622 then (if q < 36021423 then (if q < 35247232 then (if q < 35106988 then (if q < 35009035 then (if q < 34990170 then (q == 34967354) else (q == 34990170)) else (if q < 35034422 then (q == 35009035) else (if q < 35099604 then (q == 35034422) else (q == 35099604)))) else (if q < 35218631 then (if q < 35130414 then (q == 35106988) else (if q < 35216422 then (q == 35130414) else (q == 35216422))) else (if q < 35229597 then (q == 35218631) else (if q < 35232207 then (q == 35229597) else (q == 35232207))))) else (if q < 35621332 then (if q < 35358875 then (if q < 35328065 then (q == 35247232) else (if q < 35342176 then (q == 35328065) else (q == 35342176))) else (if q < 35392871 then (q == 35358875) else (if q < 35509689 then (q == 35392871) else (q == 35509689)))) else (if q < 35914837 then (if q < 35805403 then (q == 35621332) else (if q < 35893345 then (q == 35805403) else (q == 35893345))) else (if q < 35945647 then (q == 35914837) else (if q < 35979742 then (q == 35945647) else (q == 35979742)))))) else (if q < 36554905 then (if q < 36328874 then (if q < 36098410 then (if q < 36046810 then (q == 36021423) else (if q < 36089711 then (q == 36046810) else (q == 36089711))) else (if q < 36208104 then (q == 36098410) else (if q < 36251875 then (q == 36208104) else (q == 36251875)))) else (if q < 36438087 then (if q < 36351954 then (q == 36328874) else (if q < 36354564 then (q == 36351954) else (q == 36354564))) else (if q < 36482339 then (q == 36438087) else (if q < 36547521 then (q == 36482339) else (q == 36547521))))) else (if q < 36957606 then (if q < 36695149 then (if q < 36578331 then (q == 36554905) else (if q < 36664339 then (q == 36578331) else (q == 36664339))) else (if q < 36840788 then (q == 36695149) else (if q < 36866057 then (q == 36840788) else (q == 36866057)))) else (if q < 37076409 then (if q < 36982875 then (q == 36957606) else (if q < 37073979 then (q == 36982875) else (q == 37073979))) else (if q < 37102099 then (q == 37076409) else (if q < 37183413 then (q == 37102099) else (q == 37183413))))))) else (if q < 38226611 then (if q < 37588323 then (if q < 37325866 then (if q < 37229874 then (if q < 37214223 then (q == 37185622) else (q == 37214223)) else (if q < 37295056 then (q == 37229874) else (if q < 37302440 then (q == 37295056) else (q == 37302440)))) else (if q < 37442684 then (if q < 37341262 then (q == 37325866) else (if q < 37411874 then (q == 37341262) else (q == 37411874))) else (if q < 37476680 then (q == 37442684) else (if q < 37494727 then (q == 37476680) else (q == 37494727))))) else (if q < 38086367 then (if q < 37977154 then (if q < 37705141 then (q == 37588323) else (if q < 37860336 then (q == 37705141) else (q == 37860336))) else (if q < 37988414 then (q == 37977154) else (if q < 38013801 then (q == 37988414) else (q == 38013801)))) else (if q < 38130619 then (if q < 38088797 then (q == 38086367) else (if q < 38105232 then (q == 38088797) else (q == 38105232))) else (if q < 38188755 then (q == 38130619) else (if q < 38195801 then (q == 38188755) else (q == 38195801)))))) else (if q < 38949866 then (if q < 38591456 then (if q < 38328999 then (if q < 38242262 then (q == 38226611) else (if q < 38298189 then (q == 38242262) else (q == 38298189))) else (if q < 38489068 then (q == 38328999) else (if q < 38521896 then (q == 38489068) else (q == 38521896)))) else (if q < 38675569 then (if q < 38631330 then (q == 38591456) else (if q < 38662140 then (q == 38631330) else (q == 38662140))) else (if q < 38829034 then (q == 38675569) else (if q < 38924597 then (q == 38829034) else (q == 38924597))))) else (if q < 39378865 then (if q < 39308253 then (if q < 39201143 then (q == 38949866) else (if q < 39269431 then (q == 39201143) else (q == 39269431))) else (if q < 39310577 then (q == 39308253) else (if q < 39341387 then (q == 39310577) else (q == 39341387)))) else (if q < 39461718 then (if q < 39409675 then (q == 39378865) else (if q < 39425071 then (q == 39409675) else (q == 39425071))) else (if q < 39531674 then (q == 39461718) else (if q < 39534284 then (q == 39531674) else (q == 39534284)))))))) else (if q < 43305450 then (if q < 41084611 then (if q < 40055788 then (if q < 39672132 then (if q < 39641108 then (if q < 39603844 then (q == 39578536) else (q == 39603844)) else (if q < 39643718 then (q == 39641108) else (if q < 39671918 then (q == 39643718) else (q == 39671918)))) else (if q < 39936985 then (if q < 39674528 then (q == 39672132) else (if q < 39934375 then (q == 39674528) else (q == 39934375))) else (if q < 39944145 then (q == 39936985) else (if q < 39962254 then (q == 39944145) else (q == 39962254))))) else (if q < 40326071 then (if q < 40172606 then (if q < 40072223 then (q == 40055788) else (if q < 40097610 then (q == 40072223) else (q == 40097610))) else (if q < 40209253 then (q == 40172606) else (if q < 40281819 then (q == 40209253) else (q == 40281819)))) else (if q < 40684520 then (if q < 40391253 then (q == 40326071) else (if q < 40422063 then (q == 40391253) else (q == 40422063))) else (if q < 40956533 then (q == 40684520) else (if q < 41058921 then (q == 40956533) else (q == 41058921)))))) else (if q < 41687653 then (if q < 41308378 then (if q < 41212386 then (if q < 41109998 then (q == 41084611) else (if q < 41168134 then (q == 41109998) else (q == 41168134))) else (if q < 41277568 then (q == 41212386) else (if q < 41284952 then (q == 41277568) else (q == 41284952)))) else (if q < 41425196 then (if q < 41392062 then (q == 41308378) else (if q < 41394386 then (q == 41392062) else (q == 41394386))) else (if q < 41545527 then (q == 41425196) else (if q < 41570835 then (q == 41545527) else (q == 41570835))))) else (if q < 42404450 then (if q < 42224774 then (if q < 42071309 then (q == 41687653) else (if q < 42139597 then (q == 42071309) else (q == 42139597))) else (if q < 42293062 then (q == 42224774) else (if q < 42401840 then (q == 42293062) else (q == 42401840)))) else (if q < 43151985 then (if q < 42555305 then (q == 42404450) else (if q < 42557915 then (q == 42555305) else (q == 42557915))) else (if q < 43169487 then (q == 43151985) else (if q < 43251943 then (q == 43169487) else (q == 43251943))))))) else (if q < 47611808 then (if q < 44404575 then (if q < 44155118 then (if q < 43392187 then (if q < 43361377 then (q == 43305450) else (q == 43361377)) else (if q < 43654644 then (q == 43392187) else (if q < 44038300 then (q == 43654644) else (q == 44038300)))) else (if q < 44291844 then (if q < 44191765 then (q == 44155118) else (if q < 44264331 then (q == 44191765) else (q == 44264331))) else (if q < 44308583 then (q == 44291844) else (if q < 44373765 then (q == 44308583) else (q == 44373765))))) else (if q < 46375653 then (if q < 46122109 then (if q < 44667032 then (q == 44404575) else (if q < 45253296 then (q == 44667032) else (q == 45253296))) else (if q < 46265684 then (q == 46122109) else (if q < 46275574 then (q == 46265684) else (q == 46275574)))) else (if q < 47388041 then (if q < 47134497 then (q == 46375653) else (if q < 47287962 then (q == 47134497) else (q == 47287962))) else (if q < 47471564 then (q == 47388041) else (if q < 47580998 then (q == 47471564) else (q == 47580998)))))) else (if q < 50708005 then (if q < 49695617 then (if q < 49355032 then (if q < 47874265 then (q == 47611808) else (if q < 48232675 then (q == 47874265) else (q == 48232675))) else (if q < 49555373 then (q == 49355032) else (if q < 49664807 then (q == 49555373) else (q == 49664807)))) else (if q < 50495195 then (if q < 49958074 then (q == 49695617) else (if q < 50341730 then (q == 49958074) else (q == 50341730))) else (if q < 50567761 then (q == 50495195) else (if q < 50677195 then (q == 50567761) else (q == 50677195))))) else (if q < 52674996 then (if q < 52534752 then (if q < 50970462 then (q == 50708005) else (if q < 52425539 then (q == 50970462) else (q == 52425539))) else (if q < 52579004 then (q == 52534752) else (if q < 52644186 then (q == 52579004) else (q == 52644186)))) else (if q < 53591392 then (if q < 52937453 then (q == 52674996) else (if q < 53437927 then (q == 52937453) else (q == 53437927))) else (if q < 55404918 then (q == 53591392) else (if q < 55558383 then (q == 55404918) else (q == 55558383))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 241599926 27527143 hit5) (upCost.drop 0) 5 60620612 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 4) 4 55558383 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 4) 3 46680167 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 3) 4 55558383 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 4) 4 55558383 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 4) 4 55558383 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 4) 3 47140975 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 4) 2 38262759 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 3) 3 47140975 8417408 = false := by
  change scan (hit5) (8878216 :: downCost.drop 4) 3 47140975 8417408 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 4) 3 47140975 8417408
    (by decide) (by decide) down5Chunk3 down5Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 2) 4 55558383 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 3) 4 55558383 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 3) 4 55558383 0
    (by decide) (by decide) down5Chunk2 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 5) 3 49623156 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 5) 2 39430302 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 4) 3 49623156 5935227 = false := by
  change scan (hit5) (10192854 :: downCost.drop 5) 3 49623156 5935227 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 5) 3 49623156 5935227
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 4) 2 40744940 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 3) 3 49623156 5935227 = false := by
  change scan (hit5) (8878216 :: downCost.drop 4) 3 49623156 5935227 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 4) 3 49623156 5935227
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 3) 2 41205748 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 2) 3 49623156 5935227 = false := by
  change scan (hit5) (8417408 :: downCost.drop 3) 3 49623156 5935227 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 3) 3 49623156 5935227
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 1) 4 55558383 0 = false := by
  change scan (hit5) (5935227 :: downCost.drop 2) 4 55558383 0 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 2) 4 55558383 0
    (by decide) (by decide) down5Chunk6 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 6) 3 51262091 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 2 40247416 15310967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 5) 3 51262091 4296292 = false := by
  change scan (hit5) (11014675 :: downCost.drop 6) 3 51262091 4296292 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 6) 3 51262091 4296292
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 2 41069237 14489146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 4) 3 51262091 4296292 = false := by
  change scan (hit5) (10192854 :: downCost.drop 5) 3 51262091 4296292 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 5) 3 51262091 4296292
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 5) 2 42383875 13174508 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 5) 1 32191021 23367362 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 4) 2 42383875 13174508 = false := by
  change scan (hit5) (10192854 :: downCost.drop 5) 2 42383875 13174508 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 5) 2 42383875 13174508
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 3) 3 51262091 4296292 = false := by
  change scan (hit5) (8878216 :: downCost.drop 4) 3 51262091 4296292 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 4) 3 51262091 4296292
    (by decide) (by decide) down5Chunk19 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 6) 2 42844683 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 6) 1 31830008 23728375 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 5) 2 42844683 12713700 = false := by
  change scan (hit5) (11014675 :: downCost.drop 6) 2 42844683 12713700 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 6) 2 42844683 12713700
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 5) 1 32651829 22906554 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 4) 2 42844683 12713700 = false := by
  change scan (hit5) (10192854 :: downCost.drop 5) 2 42844683 12713700 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 5) 2 42844683 12713700
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 4) 1 33966467 21591916 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 3) 2 42844683 12713700 = false := by
  change scan (hit5) (8878216 :: downCost.drop 4) 2 42844683 12713700 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 4) 2 42844683 12713700
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 2) 3 51262091 4296292 = false := by
  change scan (hit5) (8417408 :: downCost.drop 3) 3 51262091 4296292 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 3) 3 51262091 4296292
    (by decide) (by decide) down5Chunk23 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 18) 2 45326864 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 18) 1 25794911 29763472 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 17) 2 45326864 10231519 = false := by
  change scan (hit5) (19531953 :: downCost.drop 18) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 18) 2 45326864 10231519
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 17) 1 26094430 29463953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 16) 2 45326864 10231519 = false := by
  change scan (hit5) (19232434 :: downCost.drop 17) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 17) 2 45326864 10231519
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 16) 1 26585883 28972500 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 15) 2 45326864 10231519 = false := by
  change scan (hit5) (18740981 :: downCost.drop 16) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 16) 2 45326864 10231519
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 15) 1 27131219 28427164 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 14) 2 45326864 10231519 = false := by
  change scan (hit5) (18195645 :: downCost.drop 15) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 15) 2 45326864 10231519
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 14) 1 27325625 28232758 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 13) 2 45326864 10231519 = false := by
  change scan (hit5) (18001239 :: downCost.drop 14) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 14) 2 45326864 10231519
    (by decide) (by decide) down5Chunk40 down5Chunk41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 13) 1 28398876 27159507 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 12) 2 45326864 10231519 = false := by
  change scan (hit5) (16927988 :: downCost.drop 13) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 13) 2 45326864 10231519
    (by decide) (by decide) down5Chunk42 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 12) 1 28634812 26923571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 11) 2 45326864 10231519 = false := by
  change scan (hit5) (16692052 :: downCost.drop 12) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 12) 2 45326864 10231519
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 11) 1 29129189 26429194 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 10) 2 45326864 10231519 = false := by
  change scan (hit5) (16197675 :: downCost.drop 11) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 11) 2 45326864 10231519
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 10) 1 29387942 26170441 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 9) 2 45326864 10231519 = false := by
  change scan (hit5) (15938922 :: downCost.drop 10) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 10) 2 45326864 10231519
    (by decide) (by decide) down5Chunk48 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 9) 1 31112443 24445940 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 8) 2 45326864 10231519 = false := by
  change scan (hit5) (14214421 :: downCost.drop 9) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 9) 2 45326864 10231519
    (by decide) (by decide) down5Chunk50 down5Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 8) 1 33157668 22400715 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 7) 2 45326864 10231519 = false := by
  change scan (hit5) (12169196 :: downCost.drop 8) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 8) 2 45326864 10231519
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 7) 1 33917103 21641280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 6) 2 45326864 10231519 = false := by
  change scan (hit5) (11409761 :: downCost.drop 7) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 7) 2 45326864 10231519
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 6) 1 34312189 21246194 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 5) 2 45326864 10231519 = false := by
  change scan (hit5) (11014675 :: downCost.drop 6) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 6) 2 45326864 10231519
    (by decide) (by decide) down5Chunk56 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 5) 1 35134010 20424373 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 4) 2 45326864 10231519 = false := by
  change scan (hit5) (10192854 :: downCost.drop 5) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 5) 2 45326864 10231519
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 4) 1 36448648 19109735 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 3) 2 45326864 10231519 = false := by
  change scan (hit5) (8878216 :: downCost.drop 4) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 4) 2 45326864 10231519
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 3) 1 36909456 18648927 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 2) 2 45326864 10231519 = false := by
  change scan (hit5) (8417408 :: downCost.drop 3) 2 45326864 10231519 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 3) 2 45326864 10231519
    (by decide) (by decide) down5Chunk62 down5Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 1) 3 51262091 4296292 = false := by
  change scan (hit5) (5935227 :: downCost.drop 2) 3 51262091 4296292 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 2) 3 51262091 4296292
    (by decide) (by decide) down5Chunk31 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 4 55558383 0 = false := by
  change scan (hit5) (4296292 :: downCost.drop 1) 4 55558383 0 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 1) 4 55558383 0
    (by decide) (by decide) down5Chunk14 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 241599926 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 241599926 88147755 4 5 27527143 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([4296292,5935227,8417408,8878216] : List ℕ).toFinset downCost.toFinset 4 8878216 27527143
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := SparseExchangePoints.answer
