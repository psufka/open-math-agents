import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 252892085+94129398 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29871883 then (if q < 24898696 then (if q < 23017795 then (if q < 22212835 then (if q < 21691463 then (if q < 21520758 then (if q < 21363490 then (if q < 21276713 then (q == 21255869) else (if q < 21326520 then (q == 21276713) else (q == 21326520))) else (if q < 21373095 then (q == 21363490) else (if q < 21388356 then (q == 21373095) else (q == 21388356)))) else (if q < 21574002 then (if q < 21521657 then (q == 21520758) else (if q < 21524267 then (q == 21521657) else (q == 21524267))) else (if q < 21601556 then (q == 21574002) else (if q < 21690820 then (q == 21601556) else (q == 21690820))))) else (if q < 22039796 then (if q < 21712167 then (if q < 21709340 then (q == 21691463) else (if q < 21709557 then (q == 21709340) else (q == 21709557))) else (if q < 21805722 then (q == 21712167) else (if q < 21888693 then (q == 21805722) else (q == 21888693)))) else (if q < 22111025 then (if q < 22042698 then (q == 22039796) else (if q < 22045639 then (q == 22042698) else (q == 22045639))) else (if q < 22154341 then (q == 22111025) else (if q < 22209894 then (q == 22154341) else (q == 22209894)))))) else (if q < 22681531 then (if q < 22438355 then (if q < 22289101 then (if q < 22270260 then (q == 22212835) else (if q < 22271159 then (q == 22270260) else (q == 22271159))) else (if q < 22321537 then (q == 22289101) else (if q < 22410582 then (q == 22321537) else (q == 22410582)))) else (if q < 22487871 then (if q < 22459702 then (q == 22438355) else (if q < 22475325 then (q == 22459702) else (q == 22475325))) else (if q < 22527400 then (q == 22487871) else (if q < 22545976 then (q == 22527400) else (q == 22545976))))) else (if q < 22793174 then (if q < 22721945 then (if q < 22703244 then (q == 22681531) else (if q < 22721728 then (q == 22703244) else (q == 22721728))) else (if q < 22724630 then (q == 22721945) else (if q < 22790233 then (q == 22724630) else (q == 22790233)))) else (if q < 22963973 then (if q < 22821012 then (q == 22793174) else (if q < 22891826 then (q == 22821012) else (q == 22891826))) else (if q < 22968675 then (q == 22963973) else (if q < 22988208 then (q == 22968675) else (q == 22988208))))))) else (if q < 23907619 then (if q < 23472165 then (if q < 23158117 then (if q < 23055086 then (if q < 23038937 then (q == 23017795) else (if q < 23046474 then (q == 23038937) else (q == 23046474))) else (if q < 23114158 then (q == 23055086) else (if q < 23157474 then (q == 23114158) else (q == 23157474)))) else (if q < 23274935 then (if q < 23222282 then (q == 23158117) else (if q < 23222860 then (q == 23222282) else (q == 23222860))) else (if q < 23293511 then (q == 23274935) else (if q < 23452746 then (q == 23293511) else (q == 23452746))))) else (if q < 23693919 then (if q < 23597030 then (if q < 23487713 then (q == 23472165) else (if q < 23568547 then (q == 23487713) else (q == 23568547))) else (if q < 23604567 then (q == 23597030) else (if q < 23657811 then (q == 23604567) else (q == 23657811)))) else (if q < 23802621 then (if q < 23716210 then (q == 23693919) else (if q < 23737018 then (q == 23716210) else (q == 23737018))) else (if q < 23904214 then (q == 23802621) else (if q < 23905009 then (q == 23904214) else (q == 23905009)))))) else (if q < 24405346 then (if q < 24200281 then (if q < 24129448 then (if q < 24058862 then (q == 23907619) else (if q < 24126546 then (q == 24058862) else (q == 24126546))) else (if q < 24151161 then (q == 24129448) else (if q < 24169862 then (q == 24151161) else (q == 24169862)))) else (if q < 24238150 then (if q < 24235248 then (q == 24200281) else (if q < 24237251 then (q == 24235248) else (q == 24237251))) else (if q < 24256092 then (q == 24238150) else (if q < 24296644 then (q == 24256092) else (q == 24296644))))) else (if q < 24670199 then (if q < 24494391 then (if q < 24465712 then (q == 24405346) else (if q < 24484553 then (q == 24465712) else (q == 24484553))) else (if q < 24571680 then (q == 24494391) else (if q < 24616955 then (q == 24571680) else (q == 24616955)))) else (if q < 24779516 then (if q < 24688719 then (q == 24670199) else (if q < 24688936 then (q == 24688719) else (q == 24688936))) else (if q < 24805754 then (if q < 24787053 then (q == 24779516) else (q == 24787053)) else (if q < 24876983 then (q == 24805754) else (q == 24876983)))))))) else (if q < 27276023 then (if q < 26064872 then (if q < 25419737 then (if q < 25247029 then (if q < 25052484 then (if q < 24917397 then (q == 24898696) else (if q < 24984786 then (q == 24917397) else (q == 24984786))) else (if q < 25141836 then (q == 25052484) else (if q < 25241926 then (q == 25141836) else (q == 25241926)))) else (if q < 25309032 then (if q < 25249639 then (q == 25247029) else (if q < 25250538 then (q == 25249639) else (q == 25250538))) else (if q < 25370868 then (q == 25309032) else (if q < 25417734 then (q == 25370868) else (q == 25417734))))) else (if q < 25704009 then (if q < 25584068 then (if q < 25504169 then (q == 25419737) else (if q < 25506779 then (q == 25504169) else (q == 25506779))) else (if q < 25648198 then (q == 25584068) else (if q < 25660910 then (q == 25648198) else (q == 25660910)))) else (if q < 25871205 then (if q < 25799441 then (q == 25704009) else (if q < 25800019 then (q == 25799441) else (q == 25800019))) else (if q < 25889371 then (q == 25871205) else (if q < 25997174 then (q == 25889371) else (q == 25997174)))))) else (if q < 26694946 then (if q < 26254314 then (if q < 26167272 then (if q < 26093537 then (q == 26064872) else (if q < 26136853 then (q == 26093537) else (q == 26136853))) else (if q < 26234970 then (q == 26167272) else (if q < 26253671 then (q == 26234970) else (q == 26253671)))) else (if q < 26432703 then (if q < 26429515 then (q == 26254314) else (if q < 26432125 then (q == 26429515) else (q == 26432125))) else (if q < 26451544 then (q == 26432703) else (if q < 26583946 then (q == 26451544) else (q == 26583946))))) else (if q < 27000307 then (if q < 26812407 then (if q < 26772745 then (q == 26694946) else (if q < 26775686 then (q == 26772745) else (q == 26775686))) else (if q < 26884388 then (q == 26812407) else (if q < 26982505 then (q == 26884388) else (q == 26982505)))) else (if q < 27179660 then (if q < 27001206 then (q == 27000307) else (if q < 27108827 then (q == 27001206) else (q == 27108827))) else (if q < 27247358 then (q == 27179660) else (if q < 27266095 then (q == 27247358) else (q == 27266095))))))) else (if q < 28515934 then (if q < 27877432 then (if q < 27551059 then (if q < 27442481 then (if q < 27330838 then (q == 27276023) else (if q < 27333448 then (q == 27330838) else (q == 27333448))) else (if q < 27445091 then (q == 27442481) else (if q < 27454677 then (q == 27445091) else (q == 27454677)))) else (if q < 27766432 then (if q < 27615189 then (q == 27551059) else (if q < 27698722 then (q == 27615189) else (q == 27698722))) else (if q < 27785133 then (q == 27766432) else (if q < 27856362 then (q == 27785133) else (q == 27856362))))) else (if q < 28182793 then (if q < 28031863 then (if q < 27994893 then (q == 27877432) else (if q < 28015597 then (q == 27994893) else (q == 28015597))) else (if q < 28080983 then (q == 28031863) else (if q < 28109152 then (q == 28080983) else (q == 28109152)))) else (if q < 28448224 then (if q < 28220662 then (q == 28182793) else (if q < 28343226 then (q == 28220662) else (q == 28343226))) else (if q < 28467065 then (q == 28448224) else (if q < 28513324 then (q == 28467065) else (q == 28513324)))))) else (if q < 29214349 then (if q < 28779398 then (if q < 28714012 then (if q < 28624967 then (q == 28515934) else (if q < 28627577 then (q == 28624967) else (q == 28627577))) else (if q < 28763132 then (q == 28714012) else (if q < 28778755 then (q == 28763132) else (q == 28778755)))) else (if q < 28967298 then (if q < 28859495 then (q == 28779398) else (if q < 28881208 then (q == 28859495) else (q == 28881208))) else (if q < 28968197 then (q == 28967298) else (if q < 29195759 then (q == 28968197) else (q == 29195759))))) else (if q < 29461547 then (if q < 29291638 then (if q < 29233050 then (q == 29214349) else (if q < 29263469 then (q == 29233050) else (q == 29263469))) else (if q < 29342367 then (q == 29291638) else (if q < 29349904 then (q == 29342367) else (q == 29349904)))) else (if q < 29528900 then (if q < 29525712 then (q == 29461547) else (if q < 29526290 then (q == 29525712) else (q == 29526290))) else (if q < 29782531 then (if q < 29630710 then (q == 29528900) else (q == 29630710)) else (if q < 29791143 then (q == 29782531) else (q == 29791143))))))))) else (if q < 37465602 then (if q < 32610089 then (if q < 31162172 then (if q < 30434056 then (if q < 30149784 then (if q < 29979686 then (if q < 29961241 then (q == 29871883) else (if q < 29961884 then (q == 29961241) else (q == 29961884))) else (if q < 29980585 then (q == 29979686) else (if q < 29982588 then (q == 29980585) else (q == 29982588)))) else (if q < 30362292 then (if q < 30211049 then (q == 30149784) else (if q < 30310217 then (q == 30211049) else (q == 30310217))) else (if q < 30378245 then (q == 30362292) else (if q < 30415215 then (q == 30378245) else (q == 30415215))))) else (if q < 30797821 then (if q < 30711386 then (if q < 30538678 then (q == 30434056) else (if q < 30708776 then (q == 30538678) else (q == 30708776))) else (if q < 30730123 then (q == 30711386) else (if q < 30794919 then (q == 30730123) else (q == 30794919)))) else (if q < 30992149 then (if q < 30965017 then (q == 30797821) else (if q < 30973629 then (q == 30965017) else (q == 30973629))) else (if q < 30992366 then (q == 30992149) else (if q < 30994976 then (q == 30992366) else (q == 30994976)))))) else (if q < 31977405 then (if q < 31597701 then (if q < 31427603 then (if q < 31162750 then (q == 31162172) else (if q < 31424993 then (q == 31162750) else (q == 31424993))) else (if q < 31492703 then (q == 31427603) else (if q < 31545356 then (q == 31492703) else (q == 31545356)))) else (if q < 31758134 then (if q < 31721164 then (q == 31597701) else (if q < 31742511 then (q == 31721164) else (q == 31742511))) else (if q < 31810209 then (q == 31758134) else (if q < 31838874 then (q == 31810209) else (q == 31838874))))) else (if q < 32345236 then (if q < 32175138 then (if q < 32063495 then (q == 31977405) else (if q < 32174635 then (q == 32063495) else (q == 32174635))) else (if q < 32178040 then (q == 32175138) else (if q < 32329283 then (q == 32178040) else (q == 32329283)))) else (if q < 32505669 then (if q < 32396967 then (q == 32345236) else (if q < 32440283 then (q == 32396967) else (q == 32440283))) else (if q < 32557744 then (q == 32505669) else (if q < 32607479 then (q == 32557744) else (q == 32607479))))))) else (if q < 34524735 then (if q < 33511412 then (if q < 33187818 then (if q < 32940620 then (if q < 32745644 then (q == 32610089) else (if q < 32761910 then (q == 32745644) else (q == 32761910))) else (if q < 33076175 then (q == 32940620) else (if q < 33078785 then (q == 33076175) else (q == 33078785)))) else (if q < 33357624 then (if q < 33190428 then (q == 33187818) else (if q < 33245981 then (q == 33190428) else (q == 33245981))) else (if q < 33444059 then (q == 33357624) else (if q < 33508802 then (q == 33444059) else (q == 33508802))))) else (if q < 33944396 then (if q < 33777200 then (if q < 33579453 then (q == 33511412) else (if q < 33688155 then (q == 33579453) else (q == 33688155))) else (if q < 33826320 then (q == 33777200) else (if q < 33854489 then (q == 33826320) else (q == 33854489)))) else (if q < 34258947 then (if q < 34088563 then (q == 33944396) else (if q < 34193561 then (q == 34088563) else (q == 34193561))) else (if q < 34521190 then (q == 34258947) else (if q < 34524092 then (q == 34521190) else (q == 34524092)))))) else (if q < 35725023 then (if q < 35271627 then (if q < 34712635 then (if q < 34691288 then (q == 34524735) else (if q < 34693898 then (q == 34691288) else (q == 34693898))) else (if q < 34941096 then (q == 34712635) else (if q < 35270728 then (q == 34941096) else (q == 35270728)))) else (if q < 35527868 then (if q < 35274237 then (q == 35271627) else (if q < 35441433 then (q == 35274237) else (q == 35441433))) else (if q < 35536480 then (q == 35527868) else (if q < 35703676 then (q == 35536480) else (q == 35703676))))) else (if q < 36488181 then (if q < 36283116 then (if q < 36055554 then (q == 35725023) else (if q < 36160552 then (q == 36055554) else (q == 36160552))) else (if q < 36284015 then (q == 36283116) else (if q < 36453214 then (q == 36284015) else (q == 36453214)))) else (if q < 36737486 then (if q < 36540256 then (q == 36488181) else (if q < 36718645 then (q == 36540256) else (q == 36718645))) else (if q < 37170330 then (if q < 36908087 then (q == 36737486) else (q == 36908087)) else (if q < 37172940 then (q == 37170330) else (q == 37172940)))))))) else (if q < 43211517 then (if q < 40004284 then (if q < 38478568 then (if q < 37901131 then (if q < 37670667 then (if q < 37466180 then (q == 37465602) else (if q < 37503471 then (q == 37466180) else (q == 37503471))) else (if q < 37731033 then (q == 37670667) else (if q < 37808832 then (q == 37731033) else (q == 37808832)))) else (if q < 38250107 then (if q < 37920475 then (q == 37901131) else (if q < 38142304 then (q == 37920475) else (q == 38142304))) else (if q < 38251006 then (q == 38250107) else (if q < 38366925 then (q == 38251006) else (q == 38366925))))) else (if q < 39256749 then (if q < 38913519 then (if q < 38507247 then (q == 38478568) else (if q < 38648666 then (q == 38507247) else (q == 38648666))) else (if q < 39065340 then (q == 38913519) else (if q < 39254139 then (q == 39065340) else (q == 39254139)))) else (if q < 39661054 then (if q < 39432593 then (q == 39256749) else (if q < 39549411 then (q == 39432593) else (q == 39549411))) else (if q < 39698024 then (q == 39661054) else (if q < 39814842 then (q == 39698024) else (q == 39814842)))))) else (if q < 41628045 then (if q < 40880510 then (if q < 40333916 then (if q < 40247826 then (q == 40004284) else (if q < 40266527 then (q == 40247826) else (q == 40266527))) else (if q < 40445559 then (q == 40333916) else (if q < 40562377 then (q == 40445559) else (q == 40562377)))) else (if q < 41346304 then (if q < 40997328 then (q == 40880510) else (if q < 41016065 then (q == 40997328) else (q == 41016065))) else (if q < 41448692 then (q == 41346304) else (if q < 41516402 then (q == 41448692) else (q == 41516402))))) else (if q < 42463982 then (if q < 42028453 then (if q < 41744863 then (q == 41628045) else (if q < 41781833 then (q == 41744863) else (q == 41781833))) else (if q < 42233518 then (q == 42028453) else (if q < 42461080 then (q == 42233518) else (q == 42461080)))) else (if q < 42631178 then (if q < 42528790 then (q == 42463982) else (if q < 42529368 then (q == 42528790) else (q == 42529368))) else (if q < 42794221 then (if q < 42791611 then (q == 42631178) else (q == 42791611)) else (if q < 42964319 then (q == 42794221) else (q == 42964319))))))) else (if q < 47524268 then (if q < 44724242 then (if q < 43976707 then (if q < 43643566 then (if q < 43476370 then (q == 43211517) else (if q < 43541756 then (q == 43476370) else (q == 43541756))) else (if q < 43711854 then (q == 43643566) else (if q < 43974097 then (q == 43711854) else (q == 43974097)))) else (if q < 44223905 then (if q < 43995444 then (q == 43976707) else (if q < 44112262 then (q == 43995444) else (q == 44112262))) else (if q < 44428071 then (q == 44223905) else (if q < 44544889 then (q == 44428071) else (q == 44544889))))) else (if q < 46079253 then (if q < 45560179 then (if q < 44810677 then (q == 44724242) else (if q < 45443361 then (q == 44810677) else (q == 45443361))) else (if q < 45610557 then (q == 45560179) else (if q < 45727375 then (q == 45610557) else (q == 45727375)))) else (if q < 46511880 then (if q < 46190896 then (q == 46079253) else (if q < 46307714 then (q == 46190896) else (q == 46307714))) else (if q < 47091641 then (q == 46511880) else (if q < 47194029 then (q == 47091641) else (q == 47194029)))))) else (if q < 51913987 then (if q < 48539558 then (if q < 48206417 then (if q < 47527170 then (q == 47524268) else (if q < 47694366 then (q == 47527170) else (q == 47694366))) else (if q < 48274705 then (q == 48206417) else (if q < 48536948 then (q == 48274705) else (q == 48536948)))) else (if q < 50173408 then (if q < 48706754 then (q == 48539558) else (if q < 49287093 then (q == 48706754) else (q == 49287093))) else (if q < 50290226 then (q == 50173408) else (if q < 50731501 then (q == 50290226) else (q == 50731501))))) else (if q < 55010184 then (if q < 53269605 then (if q < 52257217 then (q == 51913987) else (if q < 52815310 then (q == 52257217) else (q == 52815310))) else (if q < 53827698 then (q == 53269605) else (if q < 53997796 then (q == 53827698) else (q == 53997796)))) else (if q < 56977175 then (if q < 55794689 then (q == 55010184) else (if q < 56476838 then (q == 55794689) else (q == 56476838))) else (if q < 59573035 then (if q < 58560647 then (q == 56977175) else (q == 58560647)) else (if q < 61540026 then (q == 59573035) else (q == 61540026))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 252892085 21207529 hit5) (upCost.drop 0) 5 72921869 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 14) 2 61540026 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 14) 1 42008073 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 13) 2 61540026 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 14) 2 61540026 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 14) 2 61540026 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 13) 1 42307592 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 12) 2 61540026 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 13) 2 61540026 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 13) 2 61540026 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 12) 1 42799045 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 11) 2 61540026 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 12) 2 61540026 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 12) 2 61540026 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 11) 1 43344381 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 10) 2 61540026 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 11) 2 61540026 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 11) 2 61540026 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 10) 1 43538787 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 9) 2 61540026 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 10) 2 61540026 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 10) 2 61540026 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 9) 1 44612038 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 8) 2 61540026 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 9) 2 61540026 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 9) 2 61540026 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 8) 1 44847974 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 7) 2 61540026 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 8) 2 61540026 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 8) 2 61540026 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 7) 1 45342351 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 6) 2 61540026 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 7) 2 61540026 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 7) 2 61540026 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 6) 1 45601104 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 5) 2 61540026 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 6) 2 61540026 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 6) 2 61540026 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 5) 1 47325605 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 4) 2 61540026 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 5) 2 61540026 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 5) 2 61540026 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 4) 1 49370830 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 3) 2 61540026 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 4) 2 61540026 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 4) 2 61540026 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 3) 1 50130265 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 2) 2 61540026 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 3) 2 61540026 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 3) 2 61540026 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 2) 1 50525351 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 1) 2 61540026 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 2) 2 61540026 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 2) 2 61540026 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 1) 1 51347172 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 61540026 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 1) 2 61540026 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 1) 2 61540026 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 252892085 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 252892085 94129398 2 5 21207529 32589372 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := SparseExchangePoints.answer
