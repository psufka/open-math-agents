import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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



private def downCost : List ℕ := [8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [300826816,301448189,305397408,305724604,308450574,309558226,313874798,317820142,319283240,319721795,320643716,322339319]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 244996695+77342624 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 29264313 then (if q < 22967395 then (if q < 20218613 then (if q < 18647684 then (if q < 18058079 then (if q < 17700683 then (if q < 17481610 then (if q < 17436706 then (if q < 17392102 then (if q < 17349035 then (q == 17339868) else (q == 17349035)) else (if q < 17425395 then (q == 17392102) else (q == 17425395))) else (if q < 17444442 then (if q < 17444299 then (q == 17436706) else (q == 17444299)) else (if q < 17462241 then (q == 17444442) else (q == 17462241)))) else (if q < 17599071 then (if q < 17553524 then (if q < 17514254 then (q == 17481610) else (q == 17514254)) else (if q < 17558596 then (q == 17553524) else (q == 17558596))) else (if q < 17665167 then (if q < 17635296 then (q == 17599071) else (q == 17635296)) else (if q < 17696096 then (q == 17665167) else (if q < 17699616 then (q == 17696096) else (q == 17699616)))))) else (if q < 17796301 then (if q < 17743998 then (if q < 17719298 then (if q < 17703633 then (q == 17700683) else (q == 17703633)) else (if q < 17742715 then (q == 17719298) else (q == 17742715))) else (if q < 17759407 then (if q < 17746939 then (q == 17743998) else (q == 17746939)) else (if q < 17787057 then (q == 17759407) else (q == 17787057)))) else (if q < 17990401 then (if q < 17868109 then (if q < 17802506 then (q == 17796301) else (q == 17802506)) else (if q < 17917738 then (q == 17868109) else (q == 17917738))) else (if q < 17997151 then (if q < 17995698 then (q == 17990401) else (q == 17995698)) else (if q < 18024786 then (q == 17997151) else (if q < 18034600 then (q == 18024786) else (q == 18034600))))))) else (if q < 18290950 then (if q < 18225612 then (if q < 18135145 then (if q < 18111113 then (if q < 18098573 then (q == 18058079) else (q == 18098573)) else (if q < 18118168 then (q == 18111113) else (q == 18118168))) else (if q < 18174897 then (if q < 18141604 then (q == 18135145) else (q == 18141604)) else (if q < 18184241 then (q == 18174897) else (q == 18184241)))) else (if q < 18237348 then (if q < 18229145 then (if q < 18228226 then (q == 18225612) else (q == 18228226)) else (if q < 18231755 then (q == 18229145) else (q == 18231755))) else (if q < 18261789 then (if q < 18251939 then (q == 18237348) else (q == 18251939)) else (if q < 18277466 then (q == 18261789) else (if q < 18286540 then (q == 18277466) else (q == 18286540)))))) else (if q < 18453584 then (if q < 18349230 then (if q < 18306131 then (if q < 18301059 then (q == 18290950) else (q == 18301059)) else (if q < 18329038 then (q == 18306131) else (q == 18329038))) else (if q < 18382831 then (if q < 18351982 then (q == 18349230) else (q == 18351982)) else (if q < 18425930 then (q == 18382831) else (if q < 18448218 then (q == 18425930) else (q == 18448218))))) else (if q < 18550041 then (if q < 18468800 then (if q < 18456687 then (q == 18453584) else (q == 18456687)) else (if q < 18522312 then (q == 18468800) else (q == 18522312))) else (if q < 18617071 then (if q < 18562286 then (q == 18550041) else (q == 18562286)) else (if q < 18618017 then (q == 18617071) else (if q < 18625554 then (q == 18618017) else (q == 18625554)))))))) else (if q < 19346095 then (if q < 18919072 then (if q < 18818527 then (if q < 18756386 then (if q < 18716021 then (if q < 18665273 then (q == 18647684) else (q == 18665273)) else (if q < 18744686 then (q == 18716021) else (q == 18744686))) else (if q < 18787785 then (if q < 18781359 then (q == 18756386) else (q == 18781359)) else (if q < 18805614 then (q == 18787785) else (q == 18805614)))) else (if q < 18867059 then (if q < 18858648 then (if q < 18840019 then (q == 18818527) else (q == 18840019)) else (if q < 18865703 then (q == 18858648) else (q == 18865703))) else (if q < 18895816 then (if q < 18873312 then (q == 18867059) else (q == 18873312)) else (if q < 18907540 then (q == 18895816) else (if q < 18910158 then (q == 18907540) else (q == 18910158)))))) else (if q < 19163781 then (if q < 19027919 then (if q < 18975761 then (if q < 18922432 then (q == 18919072) else (q == 18922432)) else (if q < 18999474 then (q == 18975761) else (q == 18999474))) else (if q < 19110961 then (if q < 19046988 then (q == 19027919) else (q == 19046988)) else (if q < 19147533 then (q == 19110961) else (q == 19147533)))) else (if q < 19206225 then (if q < 19197720 then (if q < 19167215 then (q == 19163781) else (q == 19167215)) else (if q < 19201119 then (q == 19197720) else (q == 19201119))) else (if q < 19209857 then (if q < 19207324 then (q == 19206225) else (q == 19207324)) else (if q < 19244218 then (q == 19209857) else (if q < 19316026 then (q == 19244218) else (q == 19316026))))))) else (if q < 19709706 then (if q < 19574211 then (if q < 19520515 then (if q < 19395219 then (if q < 19355115 then (q == 19346095) else (q == 19355115)) else (if q < 19438318 then (q == 19395219) else (q == 19438318))) else (if q < 19565419 then (if q < 19528251 then (q == 19520515) else (q == 19528251)) else (if q < 19566062 then (q == 19565419) else (q == 19566062)))) else (if q < 19637942 then (if q < 19620847 then (if q < 19602336 then (q == 19574211) else (q == 19602336)) else (if q < 19632158 then (q == 19620847) else (q == 19632158))) else (if q < 19666607 then (if q < 19657693 then (q == 19637942) else (q == 19657693)) else (if q < 19677062 then (q == 19666607) else (if q < 19697733 then (q == 19677062) else (q == 19697733)))))) else (if q < 19911316 then (if q < 19776955 then (if q < 19754048 then (if q < 19748976 then (q == 19709706) else (q == 19748976)) else (if q < 19775454 then (q == 19754048) else (q == 19775454))) else (if q < 19792136 then (if q < 19784492 then (q == 19776955) else (q == 19784492)) else (if q < 19830748 then (q == 19792136) else (if q < 19896135 then (q == 19830748) else (q == 19896135))))) else (if q < 20040307 then (if q < 19957392 then (if q < 19954859 then (q == 19911316) else (q == 19954859)) else (if q < 20012766 then (q == 19957392) else (q == 20012766))) else (if q < 20108595 then (if q < 20102650 then (q == 20040307) else (q == 20102650)) else (if q < 20141888 then (q == 20108595) else (if q < 20192603 then (q == 20141888) else (q == 20192603))))))))) else (if q < 21445569 then (if q < 20787842 then (if q < 20370838 then (if q < 20313620 then (if q < 20268016 then (if q < 20244457 then (if q < 20230691 then (q == 20218613) else (q == 20230691)) else (if q < 20253531 then (q == 20244457) else (q == 20253531))) else (if q < 20306565 then (if q < 20268050 then (q == 20268016) else (q == 20268050)) else (if q < 20312954 then (q == 20306565) else (q == 20312954)))) else (if q < 20321746 then (if q < 20315564 then (if q < 20314976 then (q == 20313620) else (q == 20314976)) else (if q < 20321157 then (q == 20315564) else (q == 20321157))) else (if q < 20349871 then (if q < 20343733 then (q == 20321746) else (q == 20343733)) else (if q < 20367503 then (q == 20349871) else (if q < 20370349 then (q == 20367503) else (q == 20370349)))))) else (if q < 20532903 then (if q < 20524257 then (if q < 20435791 then (if q < 20423678 then (q == 20370838) else (q == 20423678)) else (if q < 20445268 then (q == 20435791) else (q == 20445268))) else (if q < 20530293 then (if q < 20524490 then (q == 20524257) else (q == 20524490)) else (if q < 20532027 then (q == 20530293) else (q == 20532027)))) else (if q < 20649036 then (if q < 20577807 then (if q < 20540639 then (q == 20532903) else (q == 20540639)) else (if q < 20614675 then (q == 20577807) else (q == 20614675))) else (if q < 20683012 then (if q < 20660818 then (q == 20649036) else (q == 20660818)) else (if q < 20698034 then (q == 20683012) else (if q < 20760301 then (q == 20698034) else (q == 20760301))))))) else (if q < 21151666 then (if q < 21013979 then (if q < 20889423 then (if q < 20805385 then (if q < 20796880 then (q == 20787842) else (q == 20796880)) else (if q < 20843136 then (q == 20805385) else (q == 20843136))) else (if q < 20991349 then (if q < 20934687 then (q == 20889423) else (q == 20934687)) else (if q < 20994110 then (q == 20991349) else (q == 20994110)))) else (if q < 21099373 then (if q < 21077952 then (if q < 21062511 then (q == 21013979) else (q == 21062511)) else (if q < 21091268 then (q == 21077952) else (q == 21091268))) else (if q < 21115038 then (if q < 21114524 then (q == 21099373) else (q == 21114524)) else (if q < 21118373 then (q == 21115038) else (if q < 21120983 then (q == 21118373) else (q == 21120983)))))) else (if q < 21280438 then (if q < 21194770 then (if q < 21154276 then (if q < 21152612 then (q == 21151666) else (q == 21152612)) else (if q < 21164711 then (q == 21154276) else (q == 21164711))) else (if q < 21240053 then (if q < 21223371 then (q == 21194770) else (q == 21223371)) else (if q < 21247590 then (q == 21240053) else (if q < 21271792 then (q == 21247590) else (q == 21271792))))) else (if q < 21362210 then (if q < 21333545 then (if q < 21325342 then (q == 21280438) else (q == 21325342)) else (if q < 21359233 then (q == 21333545) else (q == 21359233))) else (if q < 21405309 then (if q < 21374614 then (q == 21362210) else (q == 21374614)) else (if q < 21426954 then (q == 21405309) else (if q < 21429904 then (q == 21426954) else (q == 21429904)))))))) else (if q < 22302422 then (if q < 21901811 then (if q < 21686145 then (if q < 21552920 then (if q < 21544415 then (if q < 21448179 then (q == 21445569) else (q == 21448179)) else (if q < 21550567 then (q == 21544415) else (q == 21550567))) else (if q < 21678608 then (if q < 21604933 then (q == 21552920) else (q == 21604933)) else (if q < 21682222 then (q == 21678608) else (q == 21682222)))) else (if q < 21760871 then (if q < 21715967 then (if q < 21701810 then (q == 21686145) else (q == 21701810)) else (if q < 21741645 then (q == 21715967) else (q == 21741645))) else (if q < 21778813 then (if q < 21769663 then (q == 21760871) else (q == 21769663)) else (if q < 21797788 then (q == 21778813) else (if q < 21893185 then (q == 21797788) else (q == 21893185)))))) else (if q < 22081085 then (if q < 21987588 then (if q < 21978210 then (if q < 21963619 then (q == 21901811) else (q == 21963619)) else (if q < 21979944 then (q == 21978210) else (q == 21979944))) else (if q < 22003737 then (if q < 21995125 then (q == 21987588) else (q == 21995125)) else (if q < 22007298 then (q == 22003737) else (if q < 22021294 then (q == 22007298) else (q == 22021294))))) else (if q < 22185604 then (if q < 22174489 then (if q < 22124116 then (q == 22081085) else (q == 22124116)) else (if q < 22177099 then (q == 22174489) else (q == 22177099))) else (if q < 22219860 then (if q < 22208218 then (q == 22185604) else (q == 22208218)) else (if q < 22235759 then (q == 22219860) else (if q < 22259978 then (q == 22235759) else (q == 22259978))))))) else (if q < 22627809 then (if q < 22451312 then (if q < 22398928 then (if q < 22337340 then (if q < 22334494 then (q == 22302422) else (q == 22334494)) else (if q < 22351825 then (q == 22337340) else (q == 22351825))) else (if q < 22433680 then (if q < 22426143 then (q == 22398928) else (q == 22426143)) else (if q < 22442292 then (q == 22433680) else (q == 22442292)))) else (if q < 22562955 then (if q < 22507630 then (if q < 22457208 then (q == 22451312) else (q == 22457208)) else (if q < 22544798 then (q == 22507630) else (q == 22544798))) else (if q < 22599583 then (if q < 22566290 then (q == 22562955) else (q == 22566290)) else (if q < 22600529 then (q == 22599583) else (if q < 22608066 then (q == 22600529) else (q == 22608066)))))) else (if q < 22810127 then (if q < 22725745 then (if q < 22698533 then (if q < 22630290 then (q == 22627809) else (q == 22630290)) else (if q < 22719709 then (q == 22698533) else (q == 22719709))) else (if q < 22754833 then (if q < 22728355 then (q == 22725745) else (q == 22728355)) else (if q < 22763871 then (q == 22754833) else (if q < 22773259 then (q == 22763871) else (q == 22773259))))) else (if q < 22848215 then (if q < 22828620 then (if q < 22822531 then (q == 22810127) else (q == 22822531)) else (if q < 22841160 then (q == 22828620) else (q == 22841160))) else (if q < 22890052 then (if q < 22871651 then (q == 22848215) else (q == 22871651)) else (if q < 22893486 then (q == 22890052) else (if q < 22895763 then (q == 22893486) else (q == 22895763)))))))))) else (if q < 25752175 then (if q < 24361509 then (if q < 23622406 then (if q < 23292333 then (if q < 23146463 then (if q < 23066364 then (if q < 23000837 then (if q < 22992332 then (q == 22967395) else (q == 22992332)) else (if q < 23007513 then (q == 23000837) else (q == 23007513))) else (if q < 23093473 then (if q < 23082029 then (q == 23066364) else (q == 23082029)) else (if q < 23130139 then (q == 23093473) else (q == 23130139)))) else (if q < 23188737 then (if q < 23161761 then (if q < 23149727 then (q == 23146463) else (q == 23149727)) else (if q < 23183631 then (q == 23161761) else (q == 23183631))) else (if q < 23198847 then (if q < 23189562 then (q == 23188737) else (q == 23189562)) else (if q < 23204743 then (q == 23198847) else (if q < 23226730 then (q == 23204743) else (q == 23226730)))))) else (if q < 23377825 then (if q < 23348064 then (if q < 23328607 then (if q < 23300536 then (q == 23292333) else (q == 23300536)) else (if q < 23347118 then (q == 23328607) else (q == 23347118))) else (if q < 23355601 then (if q < 23349728 then (q == 23348064) else (q == 23349728)) else (if q < 23364213 then (q == 23355601) else (q == 23364213)))) else (if q < 23510763 then (if q < 23443042 then (if q < 23424004 then (q == 23377825) else (q == 23424004)) else (if q < 23446068 then (q == 23443042) else (q == 23446068))) else (if q < 23522797 then (if q < 23511406 then (q == 23510763) else (q == 23511406)) else (if q < 23570066 then (q == 23522797) else (if q < 23620454 then (q == 23570066) else (q == 23620454))))))) else (if q < 24078752 then (if q < 23862026 then (if q < 23716897 then (if q < 23640197 then (if q < 23637587 then (q == 23622406) else (q == 23637587)) else (if q < 23643298 then (q == 23640197) else (q == 23643298))) else (if q < 23817684 then (if q < 23740136 then (q == 23716897) else (q == 23740136)) else (if q < 23841008 then (q == 23817684) else (q == 23841008)))) else (if q < 23970728 then (if q < 23897262 then (if q < 23881597 then (q == 23862026) else (q == 23881597)) else (if q < 23936272 then (q == 23897262) else (q == 23936272))) else (if q < 23988285 then (if q < 23974265 then (q == 23970728) else (q == 23974265)) else (if q < 24047428 then (q == 23988285) else (if q < 24076142 then (q == 24047428) else (q == 24076142)))))) else (if q < 24260908 then (if q < 24201125 then (if q < 24171539 then (if q < 24091107 then (q == 24078752) else (q == 24091107)) else (if q < 24174149 then (q == 24171539) else (q == 24174149))) else (if q < 24226969 then (if q < 24202750 then (q == 24201125) else (q == 24202750)) else (if q < 24250528 then (q == 24226969) else (if q < 24258298 then (q == 24250528) else (q == 24258298))))) else (if q < 24296132 then (if q < 24276537 then (if q < 24269413 then (q == 24260908) else (q == 24269413)) else (if q < 24289077 then (q == 24276537) else (q == 24289077))) else (if q < 24303669 then (if q < 24300581 then (q == 24296132) else (q == 24300581)) else (if q < 24304258 then (q == 24303669) else (if q < 24319568 then (q == 24304258) else (q == 24319568)))))))) else (if q < 25051204 then (if q < 24652660 then (if q < 24523151 then (if q < 24418303 then (if q < 24409283 then (if q < 24367989 then (q == 24361509) else (q == 24367989)) else (if q < 24415312 then (q == 24409283) else (q == 24415312))) else (if q < 24455430 then (if q < 24427780 then (q == 24418303) else (q == 24427780)) else (if q < 24487671 then (q == 24455430) else (q == 24487671)))) else (if q < 24565219 then (if q < 24531656 then (if q < 24529946 then (q == 24523151) else (q == 24529946)) else (if q < 24535185 then (q == 24531656) else (q == 24535185))) else (if q < 24609561 then (if q < 24594380 then (q == 24565219) else (q == 24594380)) else (if q < 24631548 then (q == 24609561) else (if q < 24646764 then (q == 24631548) else (q == 24646764)))))) else (if q < 24948660 then (if q < 24803518 then (if q < 24740250 then (if q < 24665524 then (q == 24652660) else (q == 24665524)) else (if q < 24742813 then (q == 24740250) else (q == 24742813))) else (if q < 24838642 then (if q < 24825742 then (q == 24803518) else (q == 24825742)) else (if q < 24893985 then (q == 24838642) else (q == 24893985)))) else (if q < 24998063 then (if q < 24973861 then (if q < 24959323 then (q == 24948660) else (q == 24959323)) else (if q < 24974504 then (q == 24973861) else (q == 24974504))) else (if q < 25036612 then (if q < 25000673 then (q == 24998063) else (q == 25000673)) else (if q < 25043667 then (q == 25036612) else (if q < 25048116 then (q == 25043667) else (q == 25048116))))))) else (if q < 25331204 then (if q < 25121957 then (if q < 25091215 then (if q < 25060464 then (if q < 25059816 then (q == 25051204) else (q == 25059816)) else (if q < 25085504 then (q == 25060464) else (q == 25085504))) else (if q < 25103495 then (if q < 25100885 then (q == 25091215) else (q == 25100885)) else (if q < 25109044 then (q == 25103495) else (q == 25109044)))) else (if q < 25270686 then (if q < 25177282 then (if q < 25165838 then (q == 25121957) else (q == 25165838)) else (if q < 25222502 then (q == 25177282) else (q == 25222502))) else (if q < 25281801 then (if q < 25279191 then (q == 25270686) else (q == 25279191)) else (if q < 25288925 then (q == 25281801) else (if q < 25316057 then (q == 25288925) else (q == 25316057)))))) else (if q < 25535432 then (if q < 25413059 then (if q < 25384189 then (if q < 25379083 then (q == 25331204) else (q == 25379083)) else (if q < 25412416 then (q == 25384189) else (q == 25412416))) else (if q < 25430691 then (if q < 25428081 then (q == 25413059) else (q == 25428081)) else (if q < 25513287 then (q == 25430691) else (if q < 25524059 then (q == 25513287) else (q == 25524059))))) else (if q < 25683888 then (if q < 25619456 then (if q < 25587445 then (q == 25535432) else (q == 25587445)) else (if q < 25664734 then (q == 25619456) else (q == 25664734))) else (if q < 25721396 then (if q < 25706215 then (q == 25683888) else (q == 25706215)) else (if q < 25724006 then (q == 25721396) else (if q < 25724157 then (q == 25724006) else (q == 25724157))))))))) else (if q < 27298947 then (if q < 26502176 then (if q < 26168116 then (if q < 25935588 then (if q < 25851030 then (if q < 25815906 then (if q < 25807999 then (q == 25752175) else (q == 25807999)) else (if q < 25823945 then (q == 25815906) else (q == 25823945))) else (if q < 25875697 then (if q < 25869492 then (q == 25851030) else (q == 25869492)) else (if q < 25924817 then (q == 25875697) else (q == 25924817)))) else (if q < 26013136 then (if q < 25970037 then (if q < 25946131 then (q == 25935588) else (q == 25946131)) else (if q < 25986249 then (q == 25970037) else (q == 25986249))) else (if q < 26063592 then (if q < 26057478 then (q == 26013136) else (q == 26057478)) else (if q < 26159951 then (q == 26063592) else (if q < 26162561 then (q == 26159951) else (q == 26162561)))))) else (if q < 26396577 then (if q < 26284934 then (if q < 26190730 then (if q < 26178226 then (q == 26168116) else (q == 26178226)) else (if q < 26260822 then (q == 26190730) else (q == 26260822))) else (if q < 26334337 then (if q < 26286559 then (q == 26284934) else (q == 26286559)) else (if q < 26334980 then (q == 26334337) else (q == 26334980)))) else (if q < 26445980 then (if q < 26424804 then (if q < 26422421 then (q == 26396577) else (q == 26422421)) else (if q < 26445318 then (q == 26424804) else (q == 26445318))) else (if q < 26496033 then (if q < 26490142 then (q == 26445980) else (q == 26490142)) else (if q < 26499121 then (q == 26496033) else (if q < 26499710 then (q == 26499121) else (q == 26499710))))))) else (if q < 26938265 then (if q < 26696276 then (if q < 26613755 then (if q < 26556961 then (if q < 26548802 then (q == 26502176) else (q == 26548802)) else (if q < 26571480 then (q == 26556961) else (q == 26571480))) else (if q < 26623232 then (if q < 26618994 then (q == 26613755) else (q == 26618994)) else (if q < 26693666 then (q == 26623232) else (q == 26693666)))) else (if q < 26836333 then (if q < 26727108 then (if q < 26718603 then (q == 26696276) else (q == 26718603)) else (if q < 26733784 then (q == 26727108) else (q == 26733784))) else (if q < 26875998 then (if q < 26860976 then (q == 26836333) else (q == 26860976)) else (if q < 26915651 then (q == 26875998) else (if q < 26918105 then (q == 26915651) else (q == 26918105)))))) else (if q < 27169313 then (if q < 27081872 then (if q < 27026807 then (if q < 26983349 then (q == 26938265) else (q == 26983349)) else (if q < 27032469 then (q == 27026807) else (q == 27032469))) else (if q < 27112651 then (if q < 27084482 then (q == 27081872) else (q == 27084482)) else (if q < 27128975 then (q == 27112651) else (if q < 27144273 then (q == 27128975) else (q == 27144273))))) else (if q < 27192853 then (if q < 27172339 then (if q < 27172074 then (q == 27169313) else (q == 27172074)) else (if q < 27187255 then (q == 27172339) else (q == 27187255))) else (if q < 27255916 then (if q < 27237677 then (q == 27192853) else (q == 27237677)) else (if q < 27283048 then (q == 27255916) else (if q < 27296337 then (q == 27283048) else (q == 27296337)))))))) else (if q < 28363568 then (if q < 27730884 then (if q < 27505309 then (if q < 27372734 then (if q < 27346725 then (if q < 27317409 then (q == 27298947) else (q == 27317409)) else (if q < 27360337 then (q == 27346725) else (q == 27360337))) else (if q < 27457706 then (if q < 27417954 then (q == 27372734) else (q == 27417954)) else (if q < 27468141 then (q == 27457706) else (q == 27468141)))) else (if q < 27623533 then (if q < 27583868 then (if q < 27511509 then (q == 27505309) else (q == 27511509)) else (if q < 27607868 then (q == 27583868) else (q == 27607868))) else (if q < 27626143 then (if q < 27625810 then (q == 27623533) else (q == 27625810)) else (if q < 27665640 then (q == 27626143) else (if q < 27708739 then (q == 27665640) else (q == 27708739)))))) else (if q < 28094260 then (if q < 27919609 then (if q < 27860186 then (if q < 27782897 then (q == 27730884) else (q == 27782897)) else (if q < 27891808 then (q == 27860186) else (q == 27891808))) else (if q < 28019397 then (if q < 27953240 then (q == 27919609) else (q == 27953240)) else (if q < 28029940 then (q == 28019397) else (if q < 28030583 then (q == 28029940) else (q == 28030583))))) else (if q < 28181701 then (if q < 28154051 then (if q < 28141583 then (q == 28094260) else (q == 28141583)) else (if q < 28156661 then (q == 28154051) else (q == 28156661))) else (if q < 28251925 then (if q < 28205241 then (q == 28181701) else (q == 28205241)) else (if q < 28252844 then (q == 28251925) else (if q < 28310728 then (q == 28252844) else (q == 28310728))))))) else (if q < 28777475 then (if q < 28576892 then (if q < 28480529 then (if q < 28470183 then (if q < 28391795 then (q == 28363568) else (q == 28391795)) else (if q < 28480386 then (q == 28470183) else (q == 28480386))) else (if q < 28529789 then (if q < 28517697 then (q == 28480529) else (q == 28517697)) else (if q < 28547731 then (q == 28529789) else (q == 28547731)))) else (if q < 28635172 then (if q < 28592073 then (if q < 28585985 then (q == 28576892) else (q == 28585985)) else (if q < 28620256 then (q == 28592073) else (q == 28620256))) else (if q < 28640770 then (if q < 28637924 then (q == 28635172) else (q == 28637924)) else (if q < 28685594 then (q == 28640770) else (if q < 28700775 then (q == 28685594) else (q == 28700775)))))) else (if q < 29031785 then (if q < 28848228 then (if q < 28803324 then (if q < 28780085 then (q == 28777475) else (q == 28780085)) else (if q < 28808254 then (q == 28803324) else (q == 28808254))) else (if q < 28931239 then (if q < 28904196 then (q == 28848228) else (q == 28904196)) else (if q < 28999460 then (q == 28931239) else (if q < 29030628 then (q == 28999460) else (q == 29030628))))) else (if q < 29073727 then (if q < 29058263 then (if q < 29042328 then (q == 29031785) else (q == 29042328)) else (if q < 29067301 then (q == 29058263) else (q == 29067301))) else (if q < 29113557 then (if q < 29091556 then (q == 29073727) else (q == 29091556)) else (if q < 29139330 then (q == 29113557) else (if q < 29261703 then (q == 29139330) else (q == 29261703))))))))))) else (if q < 38177750 then (if q < 33602377 then (if q < 31304103 then (if q < 30349503 then (if q < 29700761 then (if q < 29424697 then (if q < 29339725 then (if q < 29313716 then (if q < 29265232 then (q == 29264313) else (q == 29265232)) else (if q < 29324427 then (q == 29313716) else (q == 29324427))) else (if q < 29382707 then (if q < 29369794 then (q == 29339725) else (q == 29369794)) else (if q < 29385459 then (q == 29382707) else (q == 29385459)))) else (if q < 29555789 then (if q < 29542177 then (if q < 29478500 then (q == 29424697) else (q == 29478500)) else (if q < 29550859 then (q == 29542177) else (q == 29550859))) else (if q < 29598373 then (if q < 29595763 then (q == 29555789) else (q == 29595763)) else (if q < 29601968 then (q == 29598373) else (if q < 29653158 then (q == 29601968) else (q == 29653158)))))) else (if q < 29995648 then (if q < 29852004 then (if q < 29814836 then (if q < 29789863 then (q == 29700761) else (q == 29789863)) else (if q < 29821262 then (q == 29814836) else (q == 29821262))) else (if q < 29943627 then (if q < 29918100 then (q == 29852004) else (q == 29918100)) else (if q < 29952549 then (q == 29943627) else (q == 29952549)))) else (if q < 30148692 then (if q < 30039990 then (if q < 30011848 then (q == 29995648) else (q == 30011848)) else (if q < 30061251 then (q == 30039990) else (q == 30061251))) else (if q < 30225392 then (if q < 30172232 then (q == 30148692) else (q == 30172232)) else (if q < 30243334 then (q == 30225392) else (if q < 30291715 then (q == 30243334) else (q == 30291715))))))) else (if q < 30713149 then (if q < 30506180 then (if q < 30447377 then (if q < 30382182 then (if q < 30352113 then (q == 30349503) else (q == 30352113)) else (if q < 30394537 then (q == 30382182) else (q == 30394537))) else (if q < 30478545 then (if q < 30447520 then (q == 30447377) else (q == 30447520)) else (if q < 30484688 then (q == 30478545) else (q == 30484688)))) else (if q < 30564338 then (if q < 30539473 then (if q < 30530399 then (q == 30506180) else (q == 30530399)) else (if q < 30553992 then (q == 30539473) else (q == 30553992))) else (if q < 30601506 then (if q < 30587247 then (q == 30564338) else (q == 30587247)) else (if q < 30665635 then (q == 30601506) else (if q < 30709620 then (q == 30665635) else (q == 30709620)))))) else (if q < 31142072 then (if q < 30833376 then (if q < 30743183 then (if q < 30721733 then (q == 30713149) else (q == 30721733)) else (if q < 30787525 then (q == 30743183) else (q == 30787525))) else (if q < 30998776 then (if q < 30968954 then (q == 30833376) else (q == 30968954)) else (if q < 31009319 then (q == 30998776) else (if q < 31043680 then (q == 31009319) else (q == 31043680))))) else (if q < 31237780 then (if q < 31226080 then (if q < 31175365 then (q == 31142072) else (q == 31175365)) else (if q < 31232223 then (q == 31226080) else (q == 31232223))) else (if q < 31277934 then (if q < 31262753 then (q == 31237780) else (q == 31262753)) else (if q < 31287008 then (q == 31277934) else (if q < 31299921 then (q == 31287008) else (q == 31299921)))))))) else (if q < 32531329 then (if q < 31890875 then (if q < 31469268 then (if q < 31406925 then (if q < 31363894 then (if q < 31349041 then (q == 31304103) else (q == 31349041)) else (if q < 31400466 then (q == 31363894) else (q == 31400466))) else (if q < 31457155 then (if q < 31450653 then (q == 31406925) else (q == 31450653)) else (if q < 31459765 then (q == 31457155) else (q == 31459765)))) else (if q < 31648152 then (if q < 31566380 then (if q < 31509168 then (q == 31469268) else (q == 31509168)) else (if q < 31620149 then (q == 31566380) else (q == 31620149))) else (if q < 31716489 then (if q < 31691251 then (q == 31648152) else (q == 31691251)) else (if q < 31734121 then (q == 31716489) else (if q < 31756854 then (q == 31734121) else (q == 31756854)))))) else (if q < 32154460 then (if q < 32027436 then (if q < 31987318 then (if q < 31910618 then (q == 31890875) else (q == 31910618)) else (if q < 32001909 then (q == 31987318) else (q == 32001909))) else (if q < 32111429 then (if q < 32047456 then (q == 32027436) else (q == 32047456)) else (if q < 32148001 then (q == 32111429) else (q == 32148001)))) else (if q < 32438786 then (if q < 32198188 then (if q < 32187753 then (q == 32154460) else (q == 32187753)) else (if q < 32349173 then (q == 32198188) else (q == 32349173))) else (if q < 32465991 then (if q < 32463041 then (q == 32438786) else (q == 32463041)) else (if q < 32471546 then (q == 32465991) else (if q < 32481656 then (q == 32471546) else (q == 32481656))))))) else (if q < 33204771 then (if q < 32793572 then (if q < 32638410 then (if q < 32589989 then (if q < 32568497 then (q == 32531329) else (q == 32568497)) else (if q < 32623282 then (q == 32589989) else (q == 32623282))) else (if q < 32725851 then (if q < 32680140 then (q == 32638410) else (q == 32680140)) else (if q < 32749444 then (q == 32725851) else (q == 32749444)))) else (if q < 32999706 then (if q < 32913751 then (if q < 32796958 then (q == 32793572) else (q == 32796958)) else (if q < 32917185 then (q == 32913751) else (q == 32917185))) else (if q < 33040775 then (if q < 33014297 then (q == 32999706) else (q == 33014297)) else (if q < 33096069 then (q == 33040775) else (if q < 33164406 then (q == 33096069) else (q == 33164406)))))) else (if q < 33387912 then (if q < 33316032 then (if q < 33219081 then (if q < 33210576 then (q == 33204771) else (q == 33210576)) else (if q < 33271094 then (q == 33219081) else (q == 33271094))) else (if q < 33367971 then (if q < 33352306 then (q == 33316032) else (q == 33352306)) else (if q < 33370817 then (q == 33367971) else (if q < 33373916 then (q == 33370817) else (q == 33373916))))) else (if q < 33543717 then (if q < 33533371 then (if q < 33447703 then (q == 33387912) else (q == 33447703)) else (if q < 33541107 then (q == 33533371) else (q == 33541107))) else (if q < 33578275 then (if q < 33559346 then (q == 33543717) else (q == 33559346)) else (if q < 33580885 then (q == 33578275) else (if q < 33586478 then (q == 33580885) else (q == 33586478))))))))) else (if q < 35781930 then (if q < 34815888 then (if q < 34274227 then (if q < 33926139 then (if q < 33701112 then (if q < 33646105 then (if q < 33635670 then (q == 33602377) else (q == 33635670)) else (if q < 33661286 then (q == 33646105) else (q == 33661286))) else (if q < 33797348 then (if q < 33761832 then (q == 33701112) else (q == 33761832)) else (if q < 33843604 then (q == 33797348) else (q == 33843604)))) else (if q < 34099841 then (if q < 33994427 then (if q < 33929573 then (q == 33926139) else (q == 33929573)) else (if q < 34086327 then (q == 33994427) else (q == 34086327))) else (if q < 34154744 then (if q < 34121451 then (q == 34099841) else (q == 34121451)) else (if q < 34195238 then (q == 34154744) else (if q < 34256670 then (q == 34195238) else (q == 34256670)))))) else (if q < 34460091 then (if q < 34383205 then (if q < 34334013 then (if q < 34328420 then (q == 34274227) else (q == 34328420)) else (if q < 34364694 then (q == 34334013) else (q == 34364694))) else (if q < 34432982 then (if q < 34430032 then (q == 34383205) else (q == 34430032)) else (if q < 34448647 then (q == 34432982) else (q == 34448647)))) else (if q < 34658493 then (if q < 34546850 then (if q < 34488692 then (q == 34460091) else (q == 34488692)) else (if q < 34555355 then (q == 34546850) else (q == 34555355))) else (if q < 34673674 then (if q < 34666998 then (q == 34658493) else (q == 34666998)) else (if q < 34695225 then (q == 34673674) else (if q < 34763949 then (q == 34695225) else (q == 34763949))))))) else (if q < 35286615 then (if q < 35083515 then (if q < 35004205 then (if q < 34981288 then (if q < 34966697 then (q == 34815888) else (q == 34966697)) else (if q < 34989024 then (q == 34981288) else (q == 34989024))) else (if q < 35021762 then (if q < 35006815 then (q == 35004205) else (q == 35006815)) else (if q < 35026192 then (q == 35021762) else (q == 35026192)))) else (if q < 35177567 then (if q < 35112229 then (if q < 35109203 then (q == 35083515) else (q == 35109203)) else (if q < 35124584 then (q == 35112229) else (q == 35124584))) else (if q < 35236227 then (if q < 35207626 then (q == 35177567) else (q == 35207626)) else (if q < 35245265 then (q == 35236227) else (if q < 35260446 then (q == 35245265) else (q == 35260446)))))) else (if q < 35567743 then (if q < 35442760 then (if q < 35302890 then (if q < 35294385 then (q == 35286615) else (q == 35294385)) else (if q < 35354903 then (q == 35302890) else (q == 35354903))) else (if q < 35451780 then (if q < 35445370 then (q == 35442760) else (q == 35445370)) else (if q < 35547758 then (q == 35451780) else (if q < 35563423 then (q == 35547758) else (q == 35563423))))) else (if q < 35643155 then (if q < 35602661 then (if q < 35569368 then (q == 35567743) else (q == 35569368)) else (if q < 35617146 then (q == 35602661) else (q == 35617146))) else (if q < 35728823 then (if q < 35699001 then (q == 35643155) else (q == 35699001)) else (if q < 35773727 then (q == 35728823) else (if q < 35776337 then (q == 35773727) else (q == 35776337)))))))) else (if q < 36982218 then (if q < 36452122 then (if q < 36121591 then (if q < 35992800 then (if q < 35896564 then (if q < 35893130 then (q == 35781930) else (q == 35893130)) else (if q < 35969830 then (q == 35896564) else (q == 35969830))) else (if q < 36034150 then (if q < 36009948 then (q == 35992800) else (q == 36009948)) else (if q < 36093941 then (q == 36034150) else (q == 36093941)))) else (if q < 36350196 then (if q < 36315278 then (if q < 36136972 then (q == 36121591) else (q == 36136972)) else (if q < 36331685 then (q == 36315278) else (q == 36331685))) else (if q < 36367291 then (if q < 36364681 then (q == 36350196) else (q == 36364681)) else (if q < 36427082 then (q == 36367291) else (if q < 36448503 then (q == 36427082) else (q == 36448503)))))) else (if q < 36655543 then (if q < 36560146 then (if q < 36469679 then (if q < 36464168 then (q == 36452122) else (q == 36464168)) else (if q < 36513841 then (q == 36469679) else (q == 36513841))) else (if q < 36620922 then (if q < 36572501 then (q == 36560146) else (q == 36572501)) else (if q < 36625484 then (q == 36620922) else (if q < 36640665 then (q == 36625484) else (q == 36640665))))) else (if q < 36750807 then (if q < 36717365 then (if q < 36708363 then (q == 36655543) else (q == 36708363)) else (if q < 36742302 then (q == 36717365) else (q == 36742302))) else (if q < 36788118 then (if q < 36757483 then (q == 36750807) else (q == 36757483)) else (if q < 36890677 then (q == 36788118) else (if q < 36899697 then (q == 36890677) else (q == 36899697))))))) else (if q < 37535653 then (if q < 37261376 then (if q < 37174617 then (if q < 37079220 then (if q < 37050506 then (q == 36982218) else (q == 37050506)) else (if q < 37146918 then (q == 37079220) else (q == 37146918))) else (if q < 37201593 then (if q < 37196038 then (q == 37174617) else (q == 37196038)) else (if q < 37253606 then (q == 37201593) else (q == 37253606)))) else (if q < 37455898 then (if q < 37320036 then (if q < 37312749 then (q == 37261376) else (q == 37312749)) else (if q < 37370424 then (q == 37320036) else (q == 37370424))) else (if q < 37523619 then (if q < 37482067 then (q == 37455898) else (q == 37482067)) else (if q < 37526229 then (q == 37523619) else (if q < 37534734 then (q == 37526229) else (q == 37534734)))))) else (if q < 37976939 then (if q < 37729753 then (if q < 37584889 then (if q < 37541858 then (q == 37535653) else (q == 37541858)) else (if q < 37647232 then (q == 37584889) else (q == 37647232))) else (if q < 37812598 then (if q < 37763195 then (q == 37729753) else (q == 37763195)) else (if q < 37894453 then (q == 37812598) else (if q < 37912085 then (q == 37894453) else (q == 37912085))))) else (if q < 38068839 then (if q < 38060284 then (if q < 38001141 then (q == 37976939) else (q == 38001141)) else (if q < 38062894 then (q == 38060284) else (q == 38062894))) else (if q < 38103963 then (if q < 38088582 then (q == 38068839) else (q == 38088582)) else (if q < 38117959 then (q == 38103963) else (if q < 38165282 then (q == 38117959) else (q == 38165282)))))))))) else (if q < 45797426 then (if q < 41144661 then (if q < 39551880 then (if q < 38871927 then (if q < 38431159 then (if q < 38289393 then (if q < 38273764 then (if q < 38205400 then (q == 38177750) else (q == 38205400)) else (if q < 38282269 then (q == 38273764) else (q == 38282269))) else (if q < 38332424 then (if q < 38316525 then (q == 38289393) else (q == 38316525)) else (if q < 38415494 then (q == 38332424) else (q == 38415494)))) else (if q < 38649510 then (if q < 38622534 then (if q < 38527137 then (q == 38431159) else (q == 38527137)) else (if q < 38643955 then (q == 38622534) else (q == 38643955))) else (if q < 38709293 then (if q < 38659620 then (q == 38649510) else (q == 38659620)) else (if q < 38724474 then (q == 38709293) else (if q < 38816374 then (q == 38724474) else (q == 38816374)))))) else (if q < 39177670 then (if q < 38986717 then (if q < 38971536 then (if q < 38949209 then (q == 38871927) else (q == 38949209)) else (if q < 38983570 then (q == 38971536) else (q == 38983570))) else (if q < 39066027 then (if q < 38989327 then (q == 38986717) else (q == 38989327)) else (if q < 39163029 then (q == 39066027) else (q == 39163029)))) else (if q < 39397045 then (if q < 39285402 then (if q < 39190138 then (q == 39177670) else (q == 39190138)) else (if q < 39337415 then (q == 39285402) else (q == 39337415))) else (if q < 39427882 then (if q < 39425272 then (q == 39397045) else (q == 39425272)) else (if q < 39449058 then (q == 39427882) else (if q < 39508201 then (q == 39449058) else (q == 39508201))))))) else (if q < 40297790 then (if q < 39736862 then (if q < 39696744 then (if q < 39619462 then (if q < 39565876 then (q == 39551880) else (q == 39565876)) else (if q < 39625667 then (q == 39619462) else (q == 39625667))) else (if q < 39721681 then (if q < 39719071 then (q == 39696744) else (q == 39719071)) else (if q < 39730186 then (q == 39721681) else (q == 39730186)))) else (if q < 39879076 then (if q < 39813562 then (if q < 39764442 then (q == 39736862) else (q == 39764442)) else (if q < 39836801 then (q == 39813562) else (q == 39836801))) else (if q < 40084950 then (if q < 39884315 then (q == 39879076) else (q == 39884315)) else (if q < 40172391 then (q == 40084950) else (if q < 40175417 then (q == 40172391) else (q == 40175417)))))) else (if q < 40626611 then (if q < 40373202 then (if q < 40347193 then (if q < 40299415 then (q == 40297790) else (q == 40299415)) else (if q < 40349803 then (q == 40347193) else (q == 40349803))) else (if q < 40458174 then (if q < 40434634 then (q == 40373202) else (q == 40434634)) else (if q < 40511977 then (q == 40458174) else (if q < 40610946 then (q == 40511977) else (q == 40610946))))) else (if q < 40733462 then (if q < 40638055 then (if q < 40631850 then (q == 40626611) else (q == 40631850)) else (if q < 40733319 then (q == 40638055) else (q == 40733319))) else (if q < 41033018 then (if q < 40873189 then (q == 40733462) else (q == 40873189)) else (if q < 41067379 then (q == 41033018) else (if q < 41097338 then (q == 41067379) else (q == 41097338)))))))) else (if q < 42966082 then (if q < 41906091 then (if q < 41480997 then (if q < 41261479 then (if q < 41182169 then (if q < 41157129 then (q == 41144661) else (q == 41157129)) else (if q < 41184779 then (q == 41182169) else (q == 41184779))) else (if q < 41385590 then (if q < 41284718 then (q == 41261479) else (q == 41284718)) else (if q < 41480854 then (q == 41385590) else (q == 41480854)))) else (if q < 41623334 then (if q < 41532867 then (if q < 41518165 then (q == 41480997) else (q == 41518165)) else (if q < 41620724 then (q == 41532867) else (q == 41620724))) else (if q < 41780553 then (if q < 41745707 then (q == 41623334) else (q == 41745707)) else (if q < 41795110 then (q == 41780553) else (if q < 41851306 then (q == 41795110) else (q == 41851306)))))) else (if q < 42545255 then (if q < 42079767 then (if q < 42042796 then (if q < 42032253 then (q == 41906091) else (q == 42032253)) else (if q < 42045406 then (q == 42042796) else (q == 42045406))) else (if q < 42264781 then (if q < 42196560 then (q == 42079767) else (q == 42196560)) else (if q < 42493242 then (q == 42264781) else (if q < 42542645 then (q == 42493242) else (q == 42542645))))) else (if q < 42653626 then (if q < 42605046 then (if q < 42598841 then (q == 42545255) else (q == 42598841)) else (if q < 42635115 then (q == 42605046) else (q == 42635115))) else (if q < 42817271 then (if q < 42792941 then (q == 42653626) else (q == 42792941)) else (if q < 42928914 then (q == 42817271) else (if q < 42944095 then (q == 42928914) else (q == 42944095))))))) else (if q < 44407393 then (if q < 43712698 then (if q < 43490713 then (if q < 43352581 then (if q < 43228470 then (q == 42966082) else (q == 43228470)) else (if q < 43382650 then (q == 43352581) else (q == 43382650))) else (if q < 43564806 then (if q < 43557036 then (q == 43490713) else (q == 43557036)) else (if q < 43601974 then (q == 43564806) else (q == 43601974)))) else (if q < 44238248 then (if q < 43829659 then (if q < 43713617 then (q == 43712698) else (q == 43713617)) else (if q < 44046758 then (q == 43829659) else (q == 44046758))) else (if q < 44280369 then (if q < 44240858 then (q == 44238248) else (q == 44240858)) else (if q < 44304571 then (q == 44280369) else (if q < 44392012 then (q == 44304571) else (q == 44392012)))))) else (if q < 45049891 then (if q < 44718924 then (if q < 44577194 then (if q < 44460233 then (q == 44407393) else (q == 44460233)) else (if q < 44614362 then (q == 44577194) else (q == 44614362))) else (if q < 44830567 then (if q < 44734589 then (q == 44718924) else (q == 44734589)) else (if q < 45012723 then (q == 44830567) else (if q < 45027904 then (q == 45012723) else (q == 45027904))))) else (if q < 45466459 then (if q < 45292757 then (if q < 45252639 then (q == 45049891) else (q == 45252639)) else (if q < 45463509 then (q == 45292757) else (q == 45463509))) else (if q < 45731312 then (if q < 45640845 then (q == 45466459) else (q == 45640845)) else (if q < 45752488 then (q == 45731312) else (if q < 45796650 then (q == 45752488) else (q == 45796650))))))))) else (if q < 50482535 then (if q < 48007283 then (if q < 46911426 then (if q < 46388380 then (if q < 46025111 then (if q < 46000174 then (if q < 45855310 then (q == 45797426) else (q == 45855310)) else (if q < 46014765 then (q == 46000174) else (q == 46014765))) else (if q < 46062279 then (if q < 46040292 then (q == 46025111) else (q == 46040292)) else (if q < 46182506 then (q == 46062279) else (q == 46182506)))) else (if q < 46581353 then (if q < 46478847 then (if q < 46475821 then (q == 46388380) else (q == 46475821)) else (if q < 46544185 then (q == 46478847) else (q == 46544185))) else (if q < 46636138 then (if q < 46602845 then (q == 46581353) else (q == 46602845)) else (if q < 46653233 then (q == 46636138) else (if q < 46809814 then (q == 46653233) else (q == 46809814)))))) else (if q < 47448091 then (if q < 47259748 then (if q < 46926607 then (if q < 46914376 then (q == 46911426) else (q == 46914376)) else (if q < 46930041 then (q == 46926607) else (q == 46930041))) else (if q < 47365162 then (if q < 47336448 then (q == 47259748) else (q == 47336448)) else (if q < 47400768 then (q == 47365162) else (q == 47400768)))) else (if q < 47658961 then (if q < 47488209 then (if q < 47460559 then (q == 47448091) else (q == 47460559)) else (if q < 47547318 then (q == 47488209) else (q == 47547318))) else (if q < 47836297 then (if q < 47698303 then (q == 47658961) else (q == 47698303)) else (if q < 47926764 then (q == 47836297) else (if q < 47992102 then (q == 47926764) else (q == 47992102))))))) else (if q < 49122059 then (if q < 48568211 then (if q < 48348836 then (if q < 48083983 then (if q < 48029270 then (q == 48007283) else (q == 48029270)) else (if q < 48287083 then (q == 48083983) else (q == 48287083))) else (if q < 48445838 then (if q < 48374524 then (q == 48348836) else (q == 48374524)) else (if q < 48559706 then (q == 48445838) else (q == 48559706)))) else (if q < 48848685 then (if q < 48776805 then (if q < 48620224 then (q == 48568211) else (q == 48620224)) else (if q < 48813079 then (q == 48776805) else (q == 48813079))) else (if q < 48995235 then (if q < 48908476 then (q == 48848685) else (q == 48908476)) else (if q < 49010416 then (q == 48995235) else (if q < 49096371 then (q == 49010416) else (q == 49096371)))))) else (if q < 49893755 then (if q < 49531900 then (if q < 49448971 then (if q < 49367759 then (q == 49122059) else (q == 49367759)) else (if q < 49455200 then (q == 49448971) else (q == 49455200))) else (if q < 49656011 then (if q < 49560614 then (q == 49531900) else (q == 49560614)) else (if q < 49735000 then (q == 49656011) else (if q < 49742770 then (q == 49735000) else (q == 49742770))))) else (if q < 50022804 then (if q < 50007623 then (if q < 49982686 then (q == 49893755) else (q == 49982686)) else (if q < 50016128 then (q == 50007623) else (q == 50016128))) else (if q < 50370892 then (if q < 50315827 then (q == 50022804) else (q == 50315827)) else (if q < 50458333 then (q == 50370892) else (if q < 50461359 then (q == 50458333) else (q == 50461359)))))))) else (if q < 53876267 then (if q < 51974614 then (if q < 50912553 then (if q < 50755158 then (if q < 50544288 then (if q < 50526697 then (q == 50482535) else (q == 50526697)) else (if q < 50585357 then (q == 50544288) else (q == 50585357))) else (if q < 50815676 then (if q < 50763663 then (q == 50755158) else (q == 50763663)) else (if q < 50896888 then (q == 50815676) else (q == 50896888)))) else (if q < 51430603 then (if q < 51205868 then (if q < 51063362 then (q == 50912553) else (q == 51063362)) else (if q < 51383280 then (q == 51205868) else (q == 51383280))) else (if q < 51644423 then (if q < 51470721 then (q == 51430603) else (q == 51470721)) else (if q < 51818809 then (q == 51644423) else (if q < 51909276 then (q == 51818809) else (q == 51909276)))))) else (if q < 52722149 then (if q < 52218256 then (if q < 52066495 then (if q < 51989795 then (q == 51974614) else (q == 51989795)) else (if q < 52178138 then (q == 52066495) else (q == 52178138))) else (if q < 52511279 then (if q < 52428350 then (q == 52218256) else (q == 52428350)) else (if q < 52566344 then (q == 52511279) else (if q < 52656811 then (q == 52566344) else (q == 52656811))))) else (if q < 53350271 then (if q < 52884783 then (if q < 52831197 then (q == 52722149) else (q == 52831197)) else (if q < 53078883 then (q == 52884783) else (q == 53078883))) else (if q < 53514412 then (if q < 53437712 then (q == 53350271) else (q == 53437712)) else (if q < 53578732 then (q == 53514412) else (if q < 53638523 then (q == 53578732) else (q == 53638523))))))) else (if q < 58731780 then (if q < 55045874 then (if q < 54526800 then (if q < 54261947 then (if q < 54185247 then (q == 53876267) else (q == 54185247)) else (if q < 54332700 then (q == 54261947) else (q == 54332700))) else (if q < 54746175 then (if q < 54623802 then (q == 54526800) else (q == 54623802)) else (if q < 54798188 then (q == 54746175) else (q == 54798188)))) else (if q < 56493791 then (if q < 55274335 then (if q < 55080235 then (q == 55045874) else (q == 55080235)) else (if q < 55545723 then (q == 55274335) else (q == 55545723))) else (if q < 57241326 then (if q < 56830127 then (q == 56493791) else (q == 56830127)) else (if q < 58278044 then (q == 57241326) else (if q < 58293225 then (q == 58278044) else (q == 58293225)))))) else (if q < 61349304 then (if q < 59741142 then (if q < 59062747 then (if q < 59025579 then (q == 58731780) else (q == 59025579)) else (if q < 59653701 then (q == 59062747) else (q == 59653701))) else (if q < 60488677 then (if q < 60179697 then (q == 59741142) else (q == 60179697)) else (if q < 60927232 then (q == 60488677) else (if q < 61101618 then (q == 60927232) else (q == 61101618))))) else (if q < 63544756 then (if q < 62797221 then (if q < 61849153 then (q == 61349304) else (q == 61849153)) else (if q < 63008091 then (q == 62797221) else (q == 63008091))) else (if q < 64909744 then (if q < 64471189 then (q == 63544756) else (q == 64471189)) else (if q < 65831665 then (q == 64909744) else (if q < 67527268 then (q == 65831665) else (q == 67527268))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 244996695 17295624 hit3) (upCost.drop 0) 3 60047000 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 16) 2 67527268 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 16) 1 47995315 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 15) 2 67527268 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 16) 2 67527268 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 16) 2 67527268 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 15) 1 48294834 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 14) 2 67527268 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 15) 2 67527268 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 15) 2 67527268 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 14) 1 48786287 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 13) 2 67527268 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 14) 2 67527268 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 14) 2 67527268 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 13) 1 49331623 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 12) 2 67527268 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 13) 2 67527268 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 13) 2 67527268 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 12) 1 49526029 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 11) 2 67527268 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 12) 2 67527268 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 12) 2 67527268 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 11) 1 50599280 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 10) 2 67527268 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 11) 2 67527268 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 11) 2 67527268 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 10) 1 50835216 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 9) 2 67527268 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 10) 2 67527268 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 10) 2 67527268 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 9) 1 51329593 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 8) 2 67527268 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 9) 2 67527268 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 9) 2 67527268 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 8) 1 51588346 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 7) 2 67527268 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 8) 2 67527268 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 8) 2 67527268 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 7) 1 53312847 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 6) 2 67527268 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 7) 2 67527268 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 7) 2 67527268 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 6) 1 55358072 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 5) 2 67527268 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 6) 2 67527268 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 6) 2 67527268 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 5) 1 56117507 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 4) 2 67527268 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 5) 2 67527268 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 5) 2 67527268 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 4) 1 56512593 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 3) 2 67527268 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 4) 2 67527268 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 4) 2 67527268 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 3) 1 57334414 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 2) 2 67527268 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 3) 2 67527268 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 3) 2 67527268 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 2) 1 58649052 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 1) 2 67527268 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 2) 2 67527268 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 2) 2 67527268 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 1) 1 59109860 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 2 67527268 0 = false := by
  change scan (hit3) (8417408 :: downCost.drop 1) 2 67527268 0 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 1) 2 67527268 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 244996695 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 244996695 77342624 2 3 17295624 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781] : List ℕ).toFinset upCost.toFinset 3 4252781 9815356
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up3
  · simpa only [List.drop_zero] using down3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := SparseExchangePoints.answer
