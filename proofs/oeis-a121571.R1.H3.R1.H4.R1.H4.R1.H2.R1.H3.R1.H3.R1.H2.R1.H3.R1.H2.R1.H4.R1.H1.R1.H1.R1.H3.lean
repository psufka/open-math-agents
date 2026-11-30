import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 243357760+86389921 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 30378176 then (if q < 26195621 then (if q < 24700806 then (if q < 23977647 then (if q < 23652414 then (if q < 23442062 then (if q < 23325455 then (if q < 23252889 then (q == 23231625) else (if q < 23255499 then (q == 23252889) else (q == 23255499))) else (if q < 23430453 then (if q < 23416793 then (q == 23325455) else (q == 23416793)) else (if q < 23434889 then (q == 23430453) else (q == 23434889)))) else (if q < 23494082 then (if q < 23465699 then (q == 23442062) else (if q < 23465913 then (q == 23465699) else (q == 23465913))) else (if q < 23560643 then (if q < 23539887 then (q == 23494082) else (q == 23539887)) else (if q < 23570697 then (q == 23560643) else (q == 23570697))))) else (if q < 23866004 then (if q < 23761627 then (if q < 23728156 then (q == 23652414) else (if q < 23760984 then (q == 23728156) else (q == 23760984))) else (if q < 23833154 then (if q < 23805879 then (q == 23761627) else (q == 23805879)) else (if q < 23849569 then (q == 23833154) else (q == 23849569)))) else (if q < 23901871 then (if q < 23871061 then (if q < 23870418 then (q == 23866004) else (q == 23870418)) else (if q < 23901228 then (q == 23871061) else (q == 23901228))) else (if q < 23945932 then (if q < 23917267 then (q == 23901871) else (q == 23917267)) else (if q < 23949527 then (q == 23945932) else (q == 23949527)))))) else (if q < 24318232 then (if q < 24164328 then (if q < 24070732 then (if q < 24003034 then (q == 23977647) else (if q < 24058961 then (q == 24003034) else (q == 24058961))) else (if q < 24099397 then (if q < 24089771 then (q == 24070732) else (q == 24089771)) else (if q < 24163685 then (q == 24099397) else (q == 24163685)))) else (if q < 24199476 then (if q < 24188954 then (if q < 24177988 then (q == 24164328) else (q == 24177988)) else (if q < 24191564 then (q == 24188954) else (q == 24191564))) else (if q < 24287422 then (if q < 24285098 then (q == 24199476) else (q == 24285098)) else (if q < 24308178 then (q == 24287422) else (q == 24308178))))) else (if q < 24564419 then (if q < 24438563 then (if q < 24352228 then (q == 24318232) else (if q < 24436341 then (q == 24352228) else (q == 24436341))) else (if q < 24511129 then (if q < 24508519 then (q == 24438563) else (q == 24508519)) else (if q < 24547341 then (q == 24511129) else (q == 24547341)))) else (if q < 24620563 then (if q < 24589806 then (if q < 24580689 then (q == 24564419) else (q == 24580689)) else (if q < 24617953 then (q == 24589806) else (q == 24617953))) else (if q < 24651373 then (if q < 24648763 then (q == 24620563) else (q == 24648763)) else (if q < 24664802 then (q == 24651373) else (q == 24664802))))))) else (if q < 25401880 then (if q < 25102159 then (if q < 24905004 then (if q < 24818267 then (if q < 24764760 then (q == 24700806) else (if q < 24773372 then (q == 24764760) else (q == 24773372))) else (if q < 24874194 then (if q < 24852702 then (q == 24818267) else (q == 24852702)) else (if q < 24882806 then (q == 24874194) else (q == 24882806)))) else (if q < 24939099 then (if q < 24913616 then (if q < 24911220 then (q == 24905004) else (q == 24911220)) else (if q < 24913830 then (q == 24913616) else (q == 24913830))) else (if q < 25006167 then (if q < 24961915 then (q == 24939099) else (q == 24961915)) else (if q < 25071349 then (q == 25006167) else (q == 25071349))))) else (if q < 25294876 then (if q < 25183233 then (if q < 25167461 then (q == 25102159) else (if q < 25176073 then (q == 25167461) else (q == 25176073))) else (if q < 25201342 then (if q < 25185843 then (q == 25183233) else (q == 25185843)) else (if q < 25292446 then (q == 25201342) else (q == 25292446)))) else (if q < 25336698 then (if q < 25311311 then (if q < 25297486 then (q == 25294876) else (q == 25297486)) else (if q < 25313921 then (q == 25311311) else (q == 25313921))) else (if q < 25364616 then (if q < 25339308 then (q == 25336698) else (q == 25339308)) else (if q < 25397444 then (q == 25364616) else (q == 25397444)))))) else (if q < 25886582 then (if q < 25551117 then (if q < 25450951 then (if q < 25432690 then (q == 25401880) else (if q < 25448341 then (q == 25432690) else (q == 25448341))) else (if q < 25520907 then (if q < 25506878 then (q == 25450951) else (q == 25506878)) else (if q < 25537688 then (q == 25520907) else (q == 25537688)))) else (if q < 25704582 then (if q < 25661151 then (if q < 25630341 then (q == 25551117) else (q == 25630341)) else (if q < 25695147 then (q == 25661151) else (q == 25695147))) else (if q < 25800145 then (if q < 25777148 then (q == 25704582) else (q == 25777148)) else (if q < 25884258 then (q == 25800145) else (q == 25884258))))) else (if q < 26037723 then (if q < 25933378 then (if q < 25917392 then (q == 25886582) else (if q < 25923608 then (q == 25917392) else (q == 25923608))) else (if q < 25961547 then (if q < 25950880 then (q == 25933378) else (q == 25950880)) else (if q < 25974378 then (q == 25961547) else (q == 25974378)))) else (if q < 26114622 then (if q < 26083812 then (if q < 26061456 then (q == 26037723) else (q == 26061456)) else (if q < 26086843 then (q == 26083812) else (q == 26086843))) else (if q < 26144979 then (if q < 26115012 then (q == 26114622) else (q == 26115012)) else (if q < 26179849 then (q == 26144979) else (q == 26179849)))))))) else (if q < 27884383 then (if q < 27073237 then (if q < 26550076 then (if q < 26407222 then (if q < 26300619 then (if q < 26254413 then (q == 26195621) else (if q < 26285223 then (q == 26254413) else (q == 26285223))) else (if q < 26349086 then (if q < 26323699 then (q == 26300619) else (q == 26323699)) else (if q < 26377079 then (q == 26349086) else (q == 26377079)))) else (if q < 26516656 then (if q < 26409832 then (q == 26407222) else (if q < 26454084 then (q == 26409832) else (q == 26454084))) else (if q < 26547466 then (if q < 26519266 then (q == 26516656) else (q == 26519266)) else (if q < 26547680 then (q == 26547466) else (q == 26547680))))) else (if q < 26812533 then (if q < 26740363 then (if q < 26631150 then (q == 26550076) else (if q < 26631793 then (q == 26631150) else (q == 26631793))) else (if q < 26785258 then (if q < 26784615 then (q == 26740363) else (q == 26784615)) else (if q < 26809923 then (q == 26785258) else (q == 26809923)))) else (if q < 26963268 then (if q < 26849797 then (if q < 26819693 then (q == 26812533) else (q == 26819693)) else (if q < 26880607 then (q == 26849797) else (q == 26880607))) else (if q < 27045724 then (if q < 26973158 then (q == 26963268) else (q == 26973158)) else (if q < 27048154 then (q == 27045724) else (q == 27048154)))))) else (if q < 27488630 then (if q < 27266801 then (if q < 27157367 then (if q < 27143064 then (q == 27073237) else (if q < 27155158 then (q == 27143064) else (q == 27155158))) else (if q < 27185968 then (if q < 27168333 then (q == 27157367) else (q == 27168333)) else (if q < 27201619 then (q == 27185968) else (q == 27201619)))) else (if q < 27381295 then (if q < 27378685 then (if q < 27297611 then (q == 27266801) else (q == 27297611)) else (if q < 27379196 then (q == 27378685) else (q == 27379196))) else (if q < 27448425 then (if q < 27398797 then (q == 27381295) else (q == 27398797)) else (if q < 27487898 then (q == 27448425) else (q == 27487898))))) else (if q < 27634926 then (if q < 27534760 then (if q < 27519440 then (q == 27488630) else (if q < 27532150 then (q == 27519440) else (q == 27532150))) else (if q < 27597332 then (if q < 27560068 then (q == 27534760) else (q == 27560068)) else (if q < 27628142 then (q == 27597332) else (q == 27628142)))) else (if q < 27788391 then (if q < 27744139 then (if q < 27643538 then (q == 27634926) else (q == 27643538)) else (if q < 27781897 then (q == 27744139) else (q == 27781897))) else (if q < 27832081 then (if q < 27797003 then (q == 27788391) else (q == 27797003)) else (if q < 27853573 then (q == 27832081) else (q == 27853573))))))) else (if q < 29158720 then (if q < 28521154 then (if q < 28267610 then (if q < 28085625 then (if q < 27890599 then (q == 27884383) else (if q < 27985546 then (q == 27890599) else (q == 27985546))) else (if q < 28146840 then (if q < 28146332 then (q == 28085625) else (q == 28146332)) else (if q < 28162612 then (q == 28146840) else (q == 28162612)))) else (if q < 28411185 then (if q < 28316077 then (if q < 28290690 then (q == 28267610) else (q == 28290690)) else (if q < 28391073 then (q == 28316077) else (q == 28391073))) else (if q < 28491031 then (if q < 28421075 then (q == 28411185) else (q == 28421075)) else (if q < 28493641 then (q == 28491031) else (q == 28493641))))) else (if q < 28800779 then (if q < 28603075 then (if q < 28544538 then (q == 28521154) else (if q < 28600465 then (q == 28544538) else (q == 28600465))) else (if q < 28633885 then (if q < 28631275 then (q == 28603075) else (q == 28631275)) else (if q < 28647314 then (q == 28633885) else (q == 28647314)))) else (if q < 28930259 then (if q < 28893732 then (if q < 28844544 then (q == 28800779) else (q == 28844544)) else (if q < 28896342 then (q == 28893732) else (q == 28896342))) else (if q < 29015145 then (if q < 28998009 then (q == 28930259) else (q == 28998009)) else (if q < 29047077 then (q == 29015145) else (q == 29047077)))))) else (if q < 29643877 then (if q < 29381420 then (if q < 29268689 then (if q < 29168610 then (q == 29158720) else (if q < 29241176 then (q == 29168610) else (q == 29241176))) else (if q < 29279998 then (if q < 29277388 then (q == 29268689) else (q == 29277388)) else (if q < 29350610 then (q == 29279998) else (q == 29350610)))) else (if q < 29533542 then (if q < 29433463 then (if q < 29430853 then (q == 29381420) else (q == 29430853)) else (if q < 29503419 then (q == 29433463) else (q == 29503419))) else (if q < 29612853 then (if q < 29610529 then (q == 29533542) else (q == 29610529)) else (if q < 29643663 then (q == 29612853) else (q == 29643663))))) else (if q < 30069355 then (if q < 29906120 then (if q < 29745492 then (q == 29643877) else (if q < 29763994 then (q == 29745492) else (q == 29763994))) else (if q < 30027533 then (if q < 29915890 then (q == 29906120) else (q == 29915890)) else (if q < 30052616 then (q == 30027533) else (q == 30052616)))) else (if q < 30252957 then (if q < 30180998 then (if q < 30169434 then (q == 30069355) else (q == 30169434)) else (if q < 30249362 then (q == 30180998) else (q == 30249362))) else (if q < 30358064 then (if q < 30281077 then (q == 30252957) else (q == 30281077)) else (if q < 30362391 then (q == 30358064) else (q == 30362391))))))))) else (if q < 36430921 then (if q < 33460797 then (if q < 32026456 then (if q < 31363807 then (if q < 30767770 then (if q < 30494994 then (if q < 30393201 then (q == 30378176) else (if q < 30402827 then (q == 30393201) else (q == 30402827))) else (if q < 30614305 then (if q < 30511529 then (q == 30494994) else (q == 30511529)) else (if q < 30655658 then (q == 30614305) else (q == 30655658)))) else (if q < 31125711 then (if q < 30867849 then (q == 30767770) else (if q < 31014068 then (q == 30867849) else (q == 31014068))) else (if q < 31265345 then (if q < 31242529 then (q == 31125711) else (q == 31242529)) else (if q < 31361197 then (q == 31265345) else (q == 31361197))))) else (if q < 31579844 then (if q < 31470410 then (if q < 31374779 then (q == 31363807) else (if q < 31405589 then (q == 31374779) else (q == 31405589))) else (if q < 31514662 then (if q < 31500533 then (q == 31470410) else (q == 31500533)) else (if q < 31517272 then (q == 31514662) else (q == 31517272)))) else (if q < 31700874 then (if q < 31617351 then (if q < 31610654 then (q == 31579844) else (q == 31610654)) else (if q < 31668046 then (q == 31617351) else (q == 31668046))) else (if q < 31841118 then (if q < 31810308 then (q == 31700874) else (q == 31810308)) else (if q < 31873111 then (q == 31841118) else (q == 31873111)))))) else (if q < 32822696 then (if q < 32364886 then (if q < 32128844 then (if q < 32103575 then (q == 32026456) else (if q < 32111342 then (q == 32103575) else (q == 32111342))) else (if q < 32248068 then (if q < 32136425 then (q == 32128844) else (q == 32136425)) else (if q < 32264807 then (q == 32248068) else (q == 32264807)))) else (if q < 32527050 then (if q < 32448409 then (if q < 32373585 then (q == 32364886) else (q == 32373585)) else (if q < 32461985 then (q == 32448409) else (q == 32461985))) else (if q < 32588653 then (if q < 32557843 then (q == 32527050) else (q == 32557843)) else (if q < 32713262 then (q == 32588653) else (q == 32713262))))) else (if q < 33209520 then (if q < 33115963 then (if q < 32851110 then (q == 32822696) else (if q < 32853506 then (q == 32851110) else (q == 32853506))) else (if q < 33141232 then (if q < 33123123 then (q == 33115963) else (q == 33123123)) else (if q < 33148813 then (q == 33141232) else (q == 33148813)))) else (if q < 33341770 then (if q < 33251201 then (if q < 33232336 then (q == 33209520) else (q == 33232336)) else (if q < 33276588 then (q == 33251201) else (q == 33276588))) else (if q < 33372580 then (if q < 33349154 then (q == 33341770) else (q == 33349154)) else (if q < 33458588 then (q == 33372580) else (q == 33458588))))))) else (if q < 34937315 then (if q < 34263589 then (if q < 33635037 then (if q < 33489398 then (if q < 33471763 then (q == 33460797) else (if q < 33474373 then (q == 33471763) else (q == 33474373))) else (if q < 33584342 then (if q < 33570231 then (q == 33489398) else (q == 33570231)) else (if q < 33601041 then (q == 33584342) else (q == 33601041)))) else (if q < 34135511 then (if q < 33863498 then (if q < 33751855 then (q == 33635037) else (q == 33751855)) else (if q < 34047569 then (q == 33863498) else (q == 34047569))) else (if q < 34187813 then (if q < 34157003 then (q == 34135511) else (q == 34157003)) else (if q < 34221908 then (q == 34187813) else (q == 34221908))))) else (if q < 34594120 then (if q < 34340576 then (if q < 34288976 then (q == 34263589) else (if q < 34331877 then (q == 34288976) else (q == 34331877))) else (if q < 34494041 then (if q < 34450270 then (q == 34340576) else (q == 34450270)) else (if q < 34571040 then (q == 34494041) else (q == 34571040)))) else (if q < 34789687 then (if q < 34680253 then (if q < 34596730 then (q == 34594120) else (q == 34596730)) else (if q < 34724505 then (q == 34680253) else (q == 34724505))) else (if q < 34820497 then (if q < 34797071 then (q == 34789687) else (q == 34797071)) else (if q < 34906505 then (q == 34820497) else (q == 34906505)))))) else (if q < 35583428 then (if q < 35344265 then (if q < 35199772 then (if q < 35082954 then (q == 34937315) else (if q < 35108223 then (q == 35082954) else (q == 35108223))) else (if q < 35316145 then (if q < 35225041 then (q == 35199772) else (q == 35225041)) else (if q < 35318575 then (q == 35316145) else (q == 35318575)))) else (if q < 35472040 then (if q < 35427788 then (if q < 35425579 then (q == 35344265) else (q == 35425579)) else (if q < 35456389 then (q == 35427788) else (q == 35456389))) else (if q < 35544606 then (if q < 35537222 then (q == 35472040) else (q == 35537222)) else (if q < 35568032 then (q == 35544606) else (q == 35568032))))) else (if q < 36102502 then (if q < 35718846 then (if q < 35654040 then (q == 35583428) else (if q < 35684850 then (q == 35654040) else (q == 35684850))) else (if q < 35830489 then (if q < 35736893 then (q == 35718846) else (q == 35736893)) else (if q < 35947307 then (q == 35830489) else (q == 35947307)))) else (if q < 36328533 then (if q < 36230580 then (if q < 36219320 then (q == 36102502) else (q == 36219320)) else (if q < 36255967 then (q == 36230580) else (q == 36255967))) else (if q < 36347398 then (if q < 36330963 then (q == 36328533) else (q == 36330963)) else (if q < 36372785 then (q == 36347398) else (q == 36372785)))))))) else (if q < 39813001 then (if q < 37914084 then (if q < 37443309 then (if q < 36764062 then (if q < 36484428 then (if q < 36437967 then (q == 36430921) else (if q < 36468777 then (q == 36437967) else (q == 36468777))) else (if q < 36571165 then (if q < 36540355 then (q == 36484428) else (q == 36540355)) else (if q < 36731234 then (q == 36571165) else (q == 36731234)))) else (if q < 36917735 then (if q < 36873496 then (if q < 36833622 then (q == 36764062) else (q == 36833622)) else (if q < 36904306 then (q == 36873496) else (q == 36904306))) else (if q < 37166763 then (if q < 37071200 then (q == 36917735) else (q == 37071200)) else (if q < 37192032 then (q == 37166763) else (q == 37192032))))) else (if q < 37667237 then (if q < 37552743 then (if q < 37511597 then (q == 37443309) else (if q < 37550419 then (q == 37511597) else (q == 37550419))) else (if q < 37621031 then (if q < 37583553 then (q == 37552743) else (q == 37583553)) else (if q < 37651841 then (q == 37621031) else (q == 37651841)))) else (if q < 37820702 then (if q < 37773840 then (if q < 37703884 then (q == 37667237) else (q == 37703884)) else (if q < 37776450 then (q == 37773840) else (q == 37776450))) else (if q < 37883274 then (if q < 37846010 then (q == 37820702) else (q == 37846010)) else (if q < 37885884 then (q == 37883274) else (q == 37885884)))))) else (if q < 38664229 then (if q < 38297954 then (if q < 38176541 then (if q < 37914298 then (q == 37914084) else (if q < 37916694 then (q == 37914298) else (q == 37916694))) else (if q < 38186311 then (if q < 38179151 then (q == 38176541) else (q == 38179151)) else (if q < 38204420 then (q == 38186311) else (q == 38204420)))) else (if q < 38451419 then (if q < 38339776 then (if q < 38314389 then (q == 38297954) else (q == 38314389)) else (if q < 38414772 then (q == 38339776) else (q == 38414772))) else (if q < 38568237 then (if q < 38523985 then (q == 38451419) else (q == 38523985)) else (if q < 38633419 then (q == 38568237) else (q == 38633419))))) else (if q < 39454552 then (if q < 39301087 then (if q < 38926686 then (q == 38664229) else (if q < 39198699 then (q == 38926686) else (q == 39198699))) else (if q < 39352164 then (if q < 39326777 then (q == 39301087) else (q == 39326777)) else (if q < 39410300 then (q == 39352164) else (q == 39410300)))) else (if q < 39634228 then (if q < 39527118 then (if q < 39519734 then (q == 39454552) else (q == 39519734)) else (if q < 39550544 then (q == 39527118) else (q == 39550544))) else (if q < 39667362 then (if q < 39636552 then (q == 39634228) else (q == 39636552)) else (if q < 39787693 then (q == 39667362) else (q == 39787693))))))) else (if q < 44617819 then (if q < 41634353 then (if q < 40646616 then (if q < 40381763 then (if q < 39929819 then (q == 39813001) else (if q < 40313475 then (q == 39929819) else (q == 40313475))) else (if q < 40535228 then (if q < 40466940 then (q == 40381763) else (q == 40466940)) else (if q < 40644006 then (q == 40535228) else (q == 40644006)))) else (if q < 41411653 then (if q < 40800081 then (if q < 40797471 then (q == 40646616) else (q == 40797471)) else (if q < 41394151 then (q == 40800081) else (q == 41394151))) else (if q < 41547616 then (if q < 41494109 then (q == 41411653) else (q == 41494109)) else (if q < 41603543 then (q == 41547616) else (q == 41603543))))) else (if q < 42550749 then (if q < 42397284 then (if q < 41896810 then (q == 41634353) else (if q < 42280466 then (q == 41896810) else (q == 42280466))) else (if q < 42506497 then (if q < 42433931 then (q == 42397284) else (q == 42433931)) else (if q < 42534010 then (q == 42506497) else (q == 42534010)))) else (if q < 43495462 then (if q < 42646741 then (if q < 42615931 then (q == 42550749) else (q == 42615931)) else (if q < 42909198 then (q == 42646741) else (q == 42909198))) else (if q < 44507850 then (if q < 44364275 then (q == 43495462) else (q == 44364275)) else (if q < 44517740 then (q == 44507850) else (q == 44517740)))))) else (if q < 48737361 then (if q < 46116431 then (if q < 45630207 then (if q < 45376663 then (q == 44617819) else (if q < 45530128 then (q == 45376663) else (q == 45530128))) else (if q < 45823164 then (if q < 45713730 then (q == 45630207) else (q == 45713730)) else (if q < 45853974 then (q == 45823164) else (q == 45853974)))) else (if q < 47906973 then (if q < 47597198 then (if q < 46474841 then (q == 46116431) else (q == 46474841)) else (if q < 47797539 then (q == 47597198) else (q == 47797539))) else (if q < 48200240 then (if q < 47937783 then (q == 47906973) else (q == 47937783)) else (if q < 48583896 then (q == 48200240) else (q == 48583896))))) else (if q < 50821170 then (if q < 48950171 then (if q < 48809927 then (q == 48737361) else (if q < 48919361 then (q == 48809927) else (q == 48919361))) else (if q < 50667705 then (if q < 49212628 then (q == 48950171) else (q == 49212628)) else (if q < 50776918 then (q == 50667705) else (q == 50776918)))) else (if q < 51680093 then (if q < 50917162 then (if q < 50886352 then (q == 50821170) else (q == 50886352)) else (if q < 51179619 then (q == 50917162) else (q == 51179619))) else (if q < 53647084 then (if q < 51833558 then (q == 51680093) else (q == 51833558)) else (if q < 53800549 then (q == 53647084) else (q == 53800549))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 243357760 23230851 hit5) (upCost.drop 0) 5 63159070 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 7) 3 53800549 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 7) 2 41631353 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 6) 3 53800549 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 7) 3 53800549 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 7) 3 53800549 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 6) 2 42390788 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 5) 3 53800549 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 6) 3 53800549 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 6) 3 53800549 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 5) 2 42785874 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 4) 3 53800549 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 5) 3 53800549 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 5) 3 53800549 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 6) 2 43607695 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 6) 1 32197934 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 5) 2 43607695 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 6) 2 43607695 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 6) 2 43607695 10192854
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 5) 1 32593020 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 4) 2 43607695 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 5) 2 43607695 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 5) 2 43607695 10192854
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 3) 3 53800549 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 3 53800549 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 3 53800549 0
    (by decide) (by decide) down5Chunk6 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 15) 2 44922333 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 15) 1 26181352 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 14) 2 44922333 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 15) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 15) 2 44922333 8878216
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 14) 1 26726688 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 13) 2 44922333 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 14) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 14) 2 44922333 8878216
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 13) 1 26921094 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 12) 2 44922333 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 13) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 13) 2 44922333 8878216
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 12) 1 27994345 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 11) 2 44922333 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 12) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 12) 2 44922333 8878216
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 11) 1 28230281 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 10) 2 44922333 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 11) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 11) 2 44922333 8878216
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 10) 1 28724658 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 9) 2 44922333 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 10) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 10) 2 44922333 8878216
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 9) 1 28983411 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 8) 2 44922333 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 9) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 9) 2 44922333 8878216
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 8) 1 30707912 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 7) 2 44922333 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 8) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 8) 2 44922333 8878216
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 7) 1 32753137 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 6) 2 44922333 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 7) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 7) 2 44922333 8878216
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 6) 1 33512572 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 5) 2 44922333 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 6) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 6) 2 44922333 8878216
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 5) 1 33907658 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 4) 2 44922333 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 5) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 5) 2 44922333 8878216
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 4) 1 34729479 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 3) 2 44922333 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 2 44922333 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 2 44922333 8878216
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 2) 3 53800549 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 3) 3 53800549 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 3) 3 53800549 0
    (by decide) (by decide) down5Chunk12 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 17) 2 45383141 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 17) 1 25851188 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 16) 2 45383141 8417408 = false := by
  change scan (hit5) (19531953 :: downCost.drop 17) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 17) 2 45383141 8417408
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 16) 1 26150707 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 15) 2 45383141 8417408 = false := by
  change scan (hit5) (19232434 :: downCost.drop 16) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 16) 2 45383141 8417408
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 15) 1 26642160 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 14) 2 45383141 8417408 = false := by
  change scan (hit5) (18740981 :: downCost.drop 15) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 15) 2 45383141 8417408
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 14) 1 27187496 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 13) 2 45383141 8417408 = false := by
  change scan (hit5) (18195645 :: downCost.drop 14) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 14) 2 45383141 8417408
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 13) 1 27381902 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 12) 2 45383141 8417408 = false := by
  change scan (hit5) (18001239 :: downCost.drop 13) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 13) 2 45383141 8417408
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 12) 1 28455153 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 11) 2 45383141 8417408 = false := by
  change scan (hit5) (16927988 :: downCost.drop 12) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 12) 2 45383141 8417408
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 11) 1 28691089 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 10) 2 45383141 8417408 = false := by
  change scan (hit5) (16692052 :: downCost.drop 11) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 11) 2 45383141 8417408
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 10) 1 29185466 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 9) 2 45383141 8417408 = false := by
  change scan (hit5) (16197675 :: downCost.drop 10) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 10) 2 45383141 8417408
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 9) 1 29444219 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 8) 2 45383141 8417408 = false := by
  change scan (hit5) (15938922 :: downCost.drop 9) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 9) 2 45383141 8417408
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 8) 1 31168720 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 7) 2 45383141 8417408 = false := by
  change scan (hit5) (14214421 :: downCost.drop 8) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 8) 2 45383141 8417408
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 7) 1 33213945 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 6) 2 45383141 8417408 = false := by
  change scan (hit5) (12169196 :: downCost.drop 7) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 7) 2 45383141 8417408
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 6) 1 33973380 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 5) 2 45383141 8417408 = false := by
  change scan (hit5) (11409761 :: downCost.drop 6) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 6) 2 45383141 8417408
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 5) 1 34368466 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 4) 2 45383141 8417408 = false := by
  change scan (hit5) (11014675 :: downCost.drop 5) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 5) 2 45383141 8417408
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 4) 1 35190287 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 3) 2 45383141 8417408 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 2 45383141 8417408
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 3) 1 36504925 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 2) 2 45383141 8417408 = false := by
  change scan (hit5) (8878216 :: downCost.drop 3) 2 45383141 8417408 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 3) 2 45383141 8417408
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 1) 3 53800549 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 2) 3 53800549 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 2) 3 53800549 0
    (by decide) (by decide) down5Chunk38 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 17) 2 47865322 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 17) 1 28333369 25467180 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 16) 2 47865322 5935227 = false := by
  change scan (hit5) (19531953 :: downCost.drop 17) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 17) 2 47865322 5935227
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 16) 1 28632888 25167661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 15) 2 47865322 5935227 = false := by
  change scan (hit5) (19232434 :: downCost.drop 16) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 16) 2 47865322 5935227
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 15) 1 29124341 24676208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 14) 2 47865322 5935227 = false := by
  change scan (hit5) (18740981 :: downCost.drop 15) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 15) 2 47865322 5935227
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 14) 1 29669677 24130872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 13) 2 47865322 5935227 = false := by
  change scan (hit5) (18195645 :: downCost.drop 14) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 14) 2 47865322 5935227
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 13) 1 29864083 23936466 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 12) 2 47865322 5935227 = false := by
  change scan (hit5) (18001239 :: downCost.drop 13) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 13) 2 47865322 5935227
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 12) 1 30937334 22863215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 11) 2 47865322 5935227 = false := by
  change scan (hit5) (16927988 :: downCost.drop 12) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 12) 2 47865322 5935227
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 11) 1 31173270 22627279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 10) 2 47865322 5935227 = false := by
  change scan (hit5) (16692052 :: downCost.drop 11) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 11) 2 47865322 5935227
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 10) 1 31667647 22132902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 9) 2 47865322 5935227 = false := by
  change scan (hit5) (16197675 :: downCost.drop 10) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 10) 2 47865322 5935227
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 9) 1 31926400 21874149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 8) 2 47865322 5935227 = false := by
  change scan (hit5) (15938922 :: downCost.drop 9) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 9) 2 47865322 5935227
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 8) 1 33650901 20149648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 7) 2 47865322 5935227 = false := by
  change scan (hit5) (14214421 :: downCost.drop 8) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 8) 2 47865322 5935227
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 7) 1 35696126 18104423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 6) 2 47865322 5935227 = false := by
  change scan (hit5) (12169196 :: downCost.drop 7) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 7) 2 47865322 5935227
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 6) 1 36455561 17344988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 5) 2 47865322 5935227 = false := by
  change scan (hit5) (11409761 :: downCost.drop 6) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 6) 2 47865322 5935227
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 5) 1 36850647 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 4) 2 47865322 5935227 = false := by
  change scan (hit5) (11014675 :: downCost.drop 5) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 5) 2 47865322 5935227
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 4) 1 37672468 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 3) 2 47865322 5935227 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 2 47865322 5935227
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 3) 1 38987106 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 2) 2 47865322 5935227 = false := by
  change scan (hit5) (8878216 :: downCost.drop 3) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 3) 2 47865322 5935227
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 2) 1 39447914 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 1) 2 47865322 5935227 = false := by
  change scan (hit5) (8417408 :: downCost.drop 2) 2 47865322 5935227 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 2) 2 47865322 5935227
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 53800549 0 = false := by
  change scan (hit5) (5935227 :: downCost.drop 1) 3 53800549 0 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 1) 3 53800549 0
    (by decide) (by decide) down5Chunk70 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 243357760 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 243357760 86389921 3 5 23230851 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([5935227,8417408,8878216] : List ℕ).toFinset downCost.toFinset 3 8878216 23230851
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := SparseExchangePoints.answer
