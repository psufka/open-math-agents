import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 241599926+105421557 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 32470621 then (if q < 20273499 then (if q < 15091131 then (if q < 12513437 then (if q < 11469196 then (if q < 10860660 then (if q < 10625747 then (if q < 10453819 then (if q < 10426340 then (if q < 10400677 then (q == 10308248) else (q == 10400677)) else (if q < 10448764 then (q == 10426340) else (if q < 10451374 then (q == 10448764) else (q == 10451374)))) else (if q < 10567873 then (if q < 10528280 then (q == 10453819) else (q == 10528280)) else (if q < 10621472 then (q == 10567873) else (if q < 10623917 then (q == 10621472) else (q == 10623917))))) else (if q < 10750612 then (if q < 10715405 then (if q < 10647460 then (q == 10625747) else (q == 10647460)) else (if q < 10721661 then (q == 10715405) else (if q < 10722129 then (q == 10721661) else (q == 10722129)))) else (if q < 10827048 then (if q < 10784350 then (q == 10750612) else (q == 10784350)) else (if q < 10833304 then (q == 10827048) else (if q < 10859314 then (q == 10833304) else (q == 10859314)))))) else (if q < 11040591 then (if q < 10883715 then (if q < 10869792 then (if q < 10865090 then (q == 10860660) else (q == 10865090)) else (if q < 10878025 then (q == 10869792) else (if q < 10880635 then (q == 10878025) else (q == 10880635)))) else (if q < 10901014 then (if q < 10888958 then (q == 10883715) else (q == 10888958)) else (if q < 10908189 then (q == 10901014) else (if q < 10911389 then (q == 10908189) else (q == 10911389))))) else (if q < 11280222 then (if q < 11108619 then (if q < 11057890 then (q == 11040591) else (q == 11057890)) else (if q < 11133523 then (q == 11108619) else (if q < 11275815 then (q == 11133523) else (q == 11275815)))) else (if q < 11438728 then (if q < 11327385 then (q == 11280222) else (q == 11327385)) else (if q < 11462940 then (q == 11438728) else (if q < 11464054 then (q == 11462940) else (q == 11464054))))))) else (if q < 11966836 then (if q < 11638135 then (if q < 11548783 then (if q < 11498147 then (if q < 11490734 then (q == 11469196) else (q == 11490734)) else (if q < 11541246 then (q == 11498147) else (if q < 11541463 then (q == 11541246) else (q == 11541463)))) else (if q < 11631250 then (if q < 11608826 then (q == 11548783) else (q == 11608826)) else (if q < 11633860 then (q == 11631250) else (if q < 11636305 then (q == 11633860) else (q == 11636305))))) else (if q < 11788126 then (if q < 11720295 then (if q < 11645165 then (q == 11638135) else (q == 11645165)) else (if q < 11727793 then (q == 11720295) else (if q < 11734049 then (q == 11727793) else (q == 11734049)))) else (if q < 11904147 then (if q < 11896681 then (q == 11788126) else (q == 11896681)) else (if q < 11904248 then (q == 11904147) else (if q < 11933098 then (q == 11904248) else (q == 11933098)))))) else (if q < 12327314 then (if q < 12208134 then (if q < 12041800 then (if q < 12015790 then (q == 11966836) else (q == 12015790)) else (if q < 12052278 then (q == 12041800) else (if q < 12071444 then (q == 12052278) else (q == 12071444)))) else (if q < 12313007 then (if q < 12223077 then (q == 12208134) else (q == 12223077)) else (if q < 12325043 then (q == 12313007) else (if q < 12325942 then (q == 12325043) else (q == 12325942))))) else (if q < 12462708 then (if q < 12392057 then (if q < 12336875 then (q == 12327314) else (q == 12336875)) else (if q < 12399442 then (q == 12392057) else (if q < 12420810 then (q == 12399442) else (q == 12420810)))) else (if q < 12475328 then (if q < 12467830 then (q == 12462708) else (q == 12467830)) else (if q < 12481584 then (q == 12475328) else (if q < 12484486 then (q == 12481584) else (q == 12484486)))))))) else (if q < 13720114 then (if q < 13079167 then (if q < 12827651 then (if q < 12651783 then (if q < 12561171 then (if q < 12537628 then (q == 12513437) else (q == 12537628)) else (if q < 12621214 then (q == 12561171) else (if q < 12651682 then (q == 12621214) else (q == 12651682)))) else (if q < 12723732 then (if q < 12680633 then (q == 12651783) else (q == 12680633)) else (if q < 12731269 then (q == 12723732) else (if q < 12803416 then (q == 12731269) else (q == 12803416))))) else (if q < 12946064 then (if q < 12910857 then (if q < 12878380 then (q == 12827651) else (q == 12878380)) else (if q < 12916535 then (q == 12910857) else (if q < 12917113 then (q == 12916535) else (q == 12917113)))) else (if q < 12955669 then (if q < 12953601 then (q == 12946064) else (q == 12953601)) else (if q < 12970612 then (q == 12955669) else (if q < 13072578 then (q == 12970612) else (q == 13072578)))))) else (if q < 13507529 then (if q < 13236043 then (if q < 13100514 then (if q < 13084410 then (q == 13079167) else (q == 13084410)) else (if q < 13191245 then (q == 13100514) else (if q < 13217332 then (q == 13191245) else (q == 13217332)))) else (if q < 13405719 then (if q < 13404445 then (q == 13236043) else (q == 13404445)) else (if q < 13436473 then (q == 13405719) else (if q < 13496874 then (q == 13436473) else (q == 13496874))))) else (if q < 13625272 then (if q < 13574543 then (if q < 13519361 then (q == 13507529) else (q == 13519361)) else (if q < 13603296 then (q == 13574543) else (if q < 13605126 then (q == 13603296) else (q == 13605126)))) else (if q < 13664070 then (if q < 13658607 then (q == 13625272) else (q == 13658607)) else (if q < 13694784 then (q == 13664070) else (if q < 13701040 then (q == 13694784) else (q == 13701040))))))) else (if q < 14408852 then (if q < 14099700 then (if q < 13923245 then (if q < 13847359 then (if q < 13743657 then (q == 13720114) else (q == 13743657)) else (if q < 13857916 then (q == 13847359) else (if q < 13915747 then (q == 13857916) else (q == 13915747)))) else (if q < 13965989 then (if q < 13929501 then (q == 13923245) else (q == 13929501)) else (if q < 14087868 then (q == 13965989) else (if q < 14099599 then (q == 14087868) else (q == 14099599))))) else (if q < 14255064 then (if q < 14136087 then (if q < 14128550 then (q == 14099700) else (q == 14128550)) else (if q < 14163219 then (q == 14136087) else (if q < 14252877 then (q == 14163219) else (q == 14252877)))) else (if q < 14373731 then (if q < 14266896 then (q == 14255064) else (q == 14266896)) else (if q < 14383189 then (q == 14373731) else (if q < 14403586 then (q == 14383189) else (q == 14403586)))))) else (if q < 14594894 then (if q < 14504619 then (if q < 14418529 then (if q < 14411123 then (q == 14408852) else (q == 14411123)) else (if q < 14442319 then (q == 14418529) else (if q < 14448575 then (q == 14442319) else (q == 14448575)))) else (if q < 14528162 then (if q < 14520495 then (q == 14504619) else (q == 14520495)) else (if q < 14586931 then (q == 14528162) else (if q < 14588205 then (q == 14586931) else (q == 14588205))))) else (if q < 14766862 then (if q < 14605451 then (if q < 14596063 then (q == 14594894) else (q == 14596063)) else (if q < 14618959 then (q == 14605451) else (if q < 14637660 then (q == 14618959) else (q == 14637660)))) else (if q < 14883526 then (if q < 14841093 then (q == 14766862) else (q == 14841093)) else (if q < 15000412 then (q == 14883526) else (if q < 15040402 then (q == 15000412) else (q == 15040402))))))))) else (if q < 17390502 then (if q < 16194101 then (if q < 15620741 then (if q < 15345705 then (if q < 15184323 then (if q < 15130724 then (if q < 15111987 then (q == 15091131) else (q == 15111987)) else (if q < 15148475 then (q == 15130724) else (if q < 15156387 then (q == 15148475) else (q == 15156387)))) else (if q < 15210311 then (if q < 15186768 then (q == 15184323) else (q == 15186768)) else (if q < 15262734 then (q == 15210311) else (if q < 15275054 then (q == 15262734) else (q == 15275054))))) else (if q < 15446566 then (if q < 15421240 then (if q < 15371436 then (q == 15345705) else (q == 15371436)) else (if q < 15423511 then (q == 15421240) else (if q < 15435363 then (q == 15423511) else (q == 15435363)))) else (if q < 15514397 then (if q < 15463865 then (q == 15446566) else (q == 15463865)) else (if q < 15517007 then (q == 15514397) else (if q < 15591338 then (q == 15517007) else (q == 15591338)))))) else (if q < 15890236 then (if q < 15742416 then (if q < 15687105 then (if q < 15631061 then (q == 15620741) else (q == 15631061)) else (if q < 15702981 then (q == 15687105) else (if q < 15710648 then (q == 15702981) else (q == 15710648)))) else (if q < 15787937 then (if q < 15778549 then (q == 15742416) else (q == 15778549)) else (if q < 15819825 then (q == 15787937) else (if q < 15838666 then (q == 15819825) else (q == 15838666))))) else (if q < 16053368 then (if q < 15932980 then (if q < 15896492 then (q == 15890236) else (q == 15896492)) else (if q < 15949348 then (q == 15932980) else (if q < 16010269 then (q == 15949348) else (q == 16010269)))) else (if q < 16168775 then (if q < 16053585 then (q == 16053368) else (q == 16053585)) else (if q < 16171677 then (q == 16168775) else (if q < 16182898 then (q == 16171677) else (q == 16182898))))))) else (if q < 16699493 then (if q < 16529687 then (if q < 16445220 then (if q < 16199156 then (if q < 16196711 then (q == 16194101) else (q == 16196711)) else (if q < 16287442 then (q == 16199156) else (if q < 16338873 then (q == 16287442) else (q == 16338873)))) else (if q < 16457540 then (if q < 16448329 then (q == 16445220) else (q == 16448329)) else (if q < 16466998 then (q == 16457540) else (if q < 16495949 then (q == 16466998) else (q == 16495949))))) else (if q < 16604651 then (if q < 16578641 then (if q < 16553922 then (q == 16529687) else (q == 16553922)) else (if q < 16603726 then (q == 16578641) else (if q < 16604304 then (q == 16603726) else (q == 16604304)))) else (if q < 16634295 then (if q < 16615129 then (q == 16604651) else (q == 16615129)) else (if q < 16679872 then (q == 16634295) else (if q < 16696883 then (q == 16679872) else (q == 16696883)))))) else (if q < 17162744 then (if q < 16962314 then (if q < 16785928 then (if q < 16754804 then (q == 16699493) else (q == 16754804)) else (if q < 16832213 then (q == 16785928) else (if q < 16924902 then (q == 16832213) else (q == 16924902)))) else (if q < 17025559 then (if q < 17002311 then (q == 16962314) else (q == 17002311)) else (if q < 17078978 then (q == 17025559) else (if q < 17115466 then (q == 17078978) else (q == 17115466))))) else (if q < 17243484 then (if q < 17192755 then (if q < 17184065 then (q == 17162744) else (q == 17184065)) else (if q < 17214533 then (q == 17192755) else (if q < 17235854 then (q == 17214533) else (q == 17235854)))) else (if q < 17294120 then (if q < 17286583 then (q == 17243484) else (q == 17286583)) else (if q < 17351261 then (q == 17294120) else (if q < 17388231 then (q == 17351261) else (q == 17388231)))))))) else (if q < 18817915 then (if q < 18144800 then (if q < 17692260 then (if q < 17533463 then (if q < 17458186 then (if q < 17418985 then (q == 17390502) else (q == 17418985)) else (if q < 17469928 then (q == 17458186) else (if q < 17479386 then (q == 17469928) else (q == 17479386)))) else (if q < 17630815 then (if q < 17616692 then (q == 17533463) else (q == 17616692)) else (if q < 17641119 then (q == 17630815) else (if q < 17642018 then (q == 17641119) else (q == 17642018))))) else (if q < 18014699 then (if q < 17862358 then (if q < 17786790 then (q == 17692260) else (q == 17786790)) else (if q < 17937290 then (q == 17862358) else (if q < 17948595 then (q == 17937290) else (q == 17948595)))) else (if q < 18082212 then (if q < 18070380 then (q == 18014699) else (q == 18070380)) else (if q < 18135766 then (q == 18082212) else (if q < 18137394 then (q == 18135766) else (q == 18137394)))))) else (if q < 18570717 then (if q < 18254433 then (if q < 18166147 then (if q < 18145731 then (q == 18144800) else (q == 18145731)) else (if q < 18166520 then (q == 18166147) else (if q < 18226921 then (q == 18166520) else (q == 18226921)))) else (if q < 18306508 then (if q < 18282965 then (q == 18254433) else (q == 18282965)) else (if q < 18345230 then (q == 18306508) else (if q < 18388654 then (q == 18345230) else (q == 18388654))))) else (if q < 18698938 then (if q < 18640672 then (if q < 18601471 then (q == 18570717) else (q == 18601471)) else (if q < 18662450 then (q == 18640672) else (if q < 18691401 then (q == 18662450) else (q == 18691401)))) else (if q < 18724240 then (if q < 18721795 then (q == 18698938) else (q == 18721795)) else (if q < 18799178 then (q == 18724240) else (if q < 18799204 then (q == 18799178) else (q == 18799204))))))) else (if q < 19583683 then (if q < 19149782 then (if q < 18916022 then (if q < 18829747 then (if q < 18823605 then (q == 18817915) else (q == 18823605)) else (if q < 18874746 then (q == 18829747) else (if q < 18893266 then (q == 18874746) else (q == 18893266)))) else (if q < 18981380 then (if q < 18936582 then (q == 18916022) else (q == 18936582)) else (if q < 18982924 then (q == 18981380) else (if q < 19131081 then (q == 18982924) else (q == 19131081))))) else (if q < 19349006 then (if q < 19181810 then (if q < 19151056 then (q == 19149782) else (q == 19151056)) else (if q < 19318252 then (q == 19181810) else (if q < 19328217 then (q == 19318252) else (q == 19328217)))) else (if q < 19436919 then (if q < 19403944 then (q == 19349006) else (q == 19403944)) else (if q < 19446377 then (q == 19436919) else (if q < 19571140 then (q == 19446377) else (q == 19571140)))))) else (if q < 19908556 then (if q < 19711326 then (if q < 19614437 then (if q < 19603253 then (q == 19583683) else (q == 19603253)) else (if q < 19659251 then (q == 19614437) else (if q < 19674838 then (q == 19659251) else (q == 19674838)))) else (if q < 19836571 then (if q < 19724928 then (q == 19711326) else (q == 19724928)) else (if q < 19904281 then (q == 19836571) else (if q < 19906726 then (q == 19904281) else (q == 19906726))))) else (if q < 20098508 then (if q < 19998214 then (if q < 19981690 then (q == 19908556) else (q == 19981690)) else (if q < 20004470 then (q == 19998214) else (if q < 20075752 then (q == 20004470) else (q == 20075752)))) else (if q < 20193912 then (if q < 20154189 then (q == 20098508) else (if q < 20165410 then (q == 20154189) else (q == 20165410))) else (if q < 20249956 then (q == 20193912) else (if q < 20265832 then (q == 20249956) else (q == 20265832)))))))))) else (if q < 26182434 then (if q < 23164322 then (if q < 21678317 then (if q < 21019057 then (if q < 20752005 then (if q < 20430841 then (if q < 20341183 then (if q < 20331947 then (q == 20273499) else (q == 20331947)) else (if q < 20341400 then (q == 20341183) else (if q < 20350788 then (q == 20341400) else (q == 20350788)))) else (if q < 20512199 then (if q < 20472463 then (q == 20430841) else (q == 20472463)) else (if q < 20737316 then (q == 20512199) else (if q < 20745749 then (q == 20737316) else (q == 20745749))))) else (if q < 20841737 then (if q < 20796923 then (if q < 20766169 then (q == 20752005) else (q == 20766169)) else (if q < 20808049 then (q == 20796923) else (if q < 20831592 then (q == 20808049) else (q == 20831592)))) else (if q < 20901724 then (if q < 20883013 then (q == 20841737) else (q == 20883013)) else (if q < 20907414 then (q == 20901724) else (if q < 21008071 then (q == 20907414) else (q == 21008071)))))) else (if q < 21344335 then (if q < 21178376 then (if q < 21116773 then (if q < 21020391 then (q == 21019057) else (q == 21020391)) else (if q < 21145256 then (q == 21116773) else (if q < 21166577 then (q == 21145256) else (q == 21166577)))) else (if q < 21259734 then (if q < 21186956 then (q == 21178376) else (q == 21186956)) else (if q < 21262344 then (q == 21259734) else (if q < 21264436 then (q == 21262344) else (q == 21264436))))) else (if q < 21565162 then (if q < 21487753 then (if q < 21484851 then (q == 21344335) else (q == 21484851)) else (if q < 21514433 then (q == 21487753) else (if q < 21523669 then (q == 21514433) else (q == 21523669)))) else (if q < 21641829 then (if q < 21613327 then (q == 21565162) else (q == 21613327)) else (if q < 21654949 then (q == 21641829) else (if q < 21674866 then (q == 21654949) else (q == 21674866))))))) else (if q < 22360862 then (if q < 21934491 then (if q < 21895401 then (if q < 21798705 then (if q < 21755606 then (q == 21678317) else (q == 21755606)) else (if q < 21820437 then (q == 21798705) else (if q < 21892791 then (q == 21820437) else (q == 21892791)))) else (if q < 21919802 then (if q < 21914112 then (q == 21895401) else (q == 21914112)) else (if q < 21920380 then (q == 21919802) else (if q < 21931107 then (q == 21920380) else (q == 21931107))))) else (if q < 22193666 then (if q < 22014078 then (if q < 21990535 then (q == 21934491) else (q == 21990535)) else (if q < 22032779 then (q == 22014078) else (if q < 22065499 then (q == 22032779) else (q == 22065499)))) else (if q < 22236410 then (if q < 22199922 then (q == 22193666) else (q == 22199922)) else (if q < 22327742 then (q == 22236410) else (if q < 22349641 then (q == 22327742) else (q == 22349641)))))) else (if q < 22707651 then (if q < 22577550 then (if q < 22446922 then (if q < 22425209 then (q == 22360862) else (q == 22425209)) else (if q < 22500141 then (q == 22446922) else (if q < 22526821 then (q == 22500141) else (q == 22526821)))) else (if q < 22678642 then (if q < 22667337 then (q == 22577550) else (q == 22667337)) else (if q < 22704307 then (q == 22678642) else (if q < 22706752 then (q == 22704307) else (q == 22706752))))) else (if q < 23075277 then (if q < 22908081 then (if q < 22857352 then (q == 22707651) else (q == 22857352)) else (if q < 22932768 then (q == 22908081) else (if q < 23002923 then (q == 22932768) else (q == 23002923)))) else (if q < 23102866 then (if q < 23077887 then (q == 23075277) else (q == 23077887)) else (if q < 23113593 then (q == 23102866) else (if q < 23133568 then (q == 23113593) else (q == 23133568)))))))) else (if q < 24634328 then (if q < 23889238 then (if q < 23428144 then (if q < 23348245 then (if q < 23214944 then (if q < 23203523 then (q == 23164322) else (q == 23203523)) else (if q < 23311326 then (q == 23214944) else (if q < 23340708 then (q == 23311326) else (q == 23340708)))) else (if q < 23382408 then (if q < 23362029 then (q == 23348245) else (q == 23362029)) else (if q < 23386456 then (q == 23382408) else (if q < 23418896 then (q == 23386456) else (q == 23418896))))) else (if q < 23693932 then (if q < 23451842 then (if q < 23437597 then (q == 23428144) else (q == 23437597)) else (if q < 23454287 then (q == 23451842) else (if q < 23691661 then (q == 23454287) else (q == 23691661)))) else (if q < 23861128 then (if q < 23787428 then (q == 23693932) else (q == 23787428)) else (if q < 23881103 then (q == 23861128) else (if q < 23886793 then (q == 23881103) else (q == 23886793)))))) else (if q < 24439196 then (if q < 24126559 then (if q < 23911857 then (if q < 23891068 then (q == 23889238) else (q == 23891068)) else (if q < 23999770 then (q == 23911857) else (if q < 24115254 then (q == 23999770) else (q == 24115254)))) else (if q < 24227332 then (if q < 24133991 then (q == 24126559) else (q == 24133991)) else (if q < 24360633 then (q == 24227332) else (if q < 24397430 then (q == 24360633) else (q == 24397430))))) else (if q < 24530731 then (if q < 24469577 then (if q < 24467132 then (q == 24439196) else (q == 24467132)) else (if q < 24493812 then (q == 24469577) else (if q < 24523194 then (q == 24493812) else (q == 24523194)))) else (if q < 24557863 then (if q < 24544541 then (q == 24530731) else (q == 24544541)) else (if q < 24610630 then (q == 24557863) else (if q < 24619762 then (q == 24610630) else (q == 24619762))))))) else (if q < 25538096 then (if q < 24902204 then (if q < 24734517 then (if q < 24638603 then (if q < 24636773 then (q == 24634328) else (q == 24636773)) else (if q < 24661359 then (q == 24638603) else (if q < 24728261 then (q == 24661359) else (q == 24728261)))) else (if q < 24814104 then (if q < 24790561 then (q == 24734517) else (q == 24790561)) else (if q < 24874147 then (q == 24814104) else (if q < 24899759 then (q == 24874147) else (q == 24899759))))) else (if q < 25359774 then (if q < 25102634 then (if q < 24969914 then (q == 24902204) else (q == 24969914)) else (if q < 25309045 then (q == 25102634) else (if q < 25329020 then (q == 25309045) else (q == 25329020)))) else (if q < 25404588 then (if q < 25395135 then (q == 25359774) else (q == 25395135)) else (if q < 25409818 then (q == 25404588) else (if q < 25470265 then (q == 25409818) else (q == 25470265)))))) else (if q < 25802949 then (if q < 25632150 then (if q < 25561639 then (if q < 25543119 then (q == 25538096) else (q == 25543119)) else (if q < 25581908 then (q == 25561639) else (if q < 25621682 then (q == 25581908) else (q == 25621682)))) else (if q < 25740349 then (if q < 25657378 then (q == 25632150) else (q == 25657378)) else (if q < 25749807 then (q == 25740349) else (if q < 25802248 then (q == 25749807) else (q == 25802248))))) else (if q < 25996590 then (if q < 25917003 then (if q < 25887113 then (q == 25802949) else (q == 25887113)) else (if q < 25962681 then (q == 25917003) else (if q < 25973047 then (q == 25962681) else (q == 25973047)))) else (if q < 26084690 then (if q < 26077284 then (q == 25996590) else (if q < 26082245 then (q == 26077284) else (q == 26082245))) else (if q < 26086520 then (q == 26084690) else (if q < 26176178 then (q == 26086520) else (q == 26176178))))))))) else (if q < 29180887 then (if q < 27587399 then (if q < 26890593 then (if q < 26497342 then (if q < 26311141 then (if q < 26217800 then (if q < 26194323 then (q == 26182434) else (q == 26194323)) else (if q < 26218922 then (q == 26217800) else (if q < 26285120 then (q == 26218922) else (q == 26285120)))) else (if q < 26404913 then (if q < 26327624 then (q == 26311141) else (q == 26327624)) else (if q < 26407523 then (q == 26404913) else (if q < 26482653 then (q == 26407523) else (q == 26482653))))) else (if q < 26628350 then (if q < 26553386 then (if q < 26550484 then (q == 26497342) else (q == 26550484)) else (if q < 26576929 then (q == 26553386) else (if q < 26577621 then (q == 26576929) else (q == 26577621)))) else (if q < 26744125 then (if q < 26720582 then (q == 26628350) else (q == 26720582)) else (if q < 26814636 then (q == 26744125) else (if q < 26839864 then (q == 26814636) else (q == 26839864)))))) else (if q < 27145167 then (if q < 26986013 then (if q < 26929969 then (if q < 26923713 then (q == 26890593) else (q == 26923713)) else (if q < 26966457 then (q == 26929969) else (if q < 26985435 then (q == 26966457) else (q == 26985435)))) else (if q < 27009773 then (if q < 27009556 then (q == 26986013) else (q == 27009556)) else (if q < 27069599 then (q == 27009773) else (if q < 27089672 then (q == 27069599) else (q == 27089672))))) else (if q < 27401408 then (if q < 27230188 then (if q < 27186443 then (q == 27145167) else (q == 27186443)) else (if q < 27364920 then (q == 27230188) else (if q < 27376809 then (q == 27364920) else (q == 27376809)))) else (if q < 27493627 then (if q < 27420203 then (q == 27401408) else (q == 27420203)) else (if q < 27510110 then (q == 27493627) else (if q < 27565774 then (q == 27510110) else (q == 27565774))))))) else (if q < 28368929 then (if q < 27852830 then (if q < 27665717 then (if q < 27599141 then (if q < 27590009 then (q == 27587399) else (q == 27590009)) else (if q < 27638128 then (q == 27599141) else (if q < 27640738 then (q == 27638128) else (q == 27640738)))) else (if q < 27715959 then (if q < 27676444 then (q == 27665717) else (q == 27676444)) else (if q < 27732970 then (q == 27715959) else (if q < 27769940 then (q == 27732970) else (q == 27769940))))) else (if q < 28148943 then (if q < 27981747 then (if q < 27945259 then (q == 27852830) else (q == 27945259)) else (if q < 27998401 then (q == 27981747) else (if q < 28112455 then (q == 27998401) else (q == 28112455)))) else (if q < 28192042 then (if q < 28168499 then (q == 28148943) else (q == 28168499)) else (if q < 28198831 then (q == 28192042) else (if q < 28278132 then (q == 28198831) else (q == 28278132)))))) else (if q < 28898445 then (if q < 28452089 then (if q < 28421708 then (if q < 28414374 then (q == 28368929) else (q == 28414374)) else (if q < 28423979 then (q == 28421708) else (if q < 28449644 then (q == 28423979) else (q == 28449644)))) else (if q < 28540375 then (if q < 28517475 then (q == 28452089) else (q == 28517475)) else (if q < 28678105 then (q == 28540375) else (if q < 28781627 then (q == 28678105) else (q == 28781627))))) else (if q < 29056663 then (if q < 28960281 then (if q < 28952426 then (q == 28898445) else (q == 28952426)) else (if q < 29007737 then (q == 28960281) else (if q < 29035316 then (q == 29007737) else (q == 29035316)))) else (if q < 29086045 then (if q < 29085146 then (q == 29056663) else (q == 29085146)) else (if q < 29093582 then (q == 29086045) else (if q < 29173481 then (q == 29093582) else (q == 29173481)))))))) else (if q < 30797242 then (if q < 29965392 then (if q < 29604194 then (if q < 29381317 then (if q < 29199624 then (if q < 29197179 then (q == 29180887) else (q == 29197179)) else (if q < 29287910 then (q == 29199624) else (if q < 29290520 then (q == 29287910) else (q == 29290520)))) else (if q < 29460618 then (if q < 29436998 then (q == 29381317) else (q == 29436998)) else (if q < 29532765 then (q == 29460618) else (if q < 29596860 then (q == 29532765) else (q == 29596860))))) else (if q < 29755272 then (if q < 29682950 then (if q < 29614756 then (q == 29604194) else (q == 29614756)) else (if q < 29699961 then (q == 29682950) else (if q < 29722861 then (q == 29699961) else (q == 29722861)))) else (if q < 29869625 then (if q < 29832681 then (q == 29755272) else (q == 29832681)) else (if q < 29871896 then (q == 29869625) else (if q < 29945193 then (q == 29871896) else (q == 29945193)))))) else (if q < 30473006 then (if q < 30190223 then (if q < 30105970 then (if q < 29972669 then (q == 29965392) else (q == 29972669)) else (if q < 30165822 then (q == 30105970) else (if q < 30184533 then (q == 30165822) else (q == 30184533)))) else (if q < 30303200 then (if q < 30267632 then (q == 30190223) else (q == 30267632)) else (if q < 30365099 then (q == 30303200) else (if q < 30470396 then (q == 30365099) else (q == 30470396))))) else (if q < 30645096 then (if q < 30535898 then (if q < 30479854 then (q == 30473006) else (q == 30479854)) else (if q < 30559441 then (q == 30535898) else (if q < 30617160 then (q == 30559441) else (q == 30617160)))) else (if q < 30692728 then (if q < 30647541 then (q == 30645096) else (q == 30647541)) else (if q < 30695338 then (q == 30692728) else (if q < 30735827 then (q == 30695338) else (q == 30735827))))))) else (if q < 31698565 then (if q < 31203189 then (if q < 31052111 then (if q < 30865436 then (if q < 30847971 then (q == 30797242) else (q == 30847971)) else (if q < 30937758 then (q == 30865436) else (if q < 31015167 then (q == 30937758) else (q == 31015167)))) else (if q < 31140472 then (if q < 31127679 then (q == 31052111) else (q == 31127679)) else (if q < 31147878 then (q == 31140472) else (if q < 31168955 then (q == 31147878) else (q == 31168955))))) else (if q < 31348308 then (if q < 31283433 then (if q < 31280598 then (q == 31203189) else (q == 31280598)) else (if q < 31288135 then (q == 31283433) else (if q < 31306976 then (q == 31288135) else (q == 31306976)))) else (if q < 31402715 then (if q < 31377487 then (q == 31348308) else (q == 31377487)) else (if q < 31548286 then (q == 31402715) else (if q < 31632450 then (q == 31548286) else (q == 31632450)))))) else (if q < 32056478 then (if q < 31916490 then (if q < 31799646 then (if q < 31708018 then (q == 31698565) else (q == 31708018)) else (if q < 31875214 then (q == 31799646) else (if q < 31877824 then (q == 31875214) else (q == 31877824)))) else (if q < 31927771 then (if q < 31918313 then (q == 31916490) else (q == 31918313)) else (if q < 31939660 then (q == 31927771) else (if q < 31964259 then (q == 31939660) else (q == 31964259))))) else (if q < 32181343 then (if q < 32140645 then (if q < 32072961 then (q == 32056478) else (q == 32072961)) else (if q < 32150250 then (q == 32140645) else (if q < 32152860 then (q == 32150250) else (q == 32152860)))) else (if q < 32351441 then (if q < 32295821 then (q == 32181343) else (if q < 32300523 then (q == 32295821) else (q == 32300523))) else (if q < 32385675 then (q == 32351441) else (if q < 32463084 then (q == 32385675) else (q == 32463084))))))))))) else (if q < 48693608 then (if q < 40012851 then (if q < 36343786 then (if q < 34546893 then (if q < 33598167 then (if q < 32931780 then (if q < 32711794 then (if q < 32631054 then (if q < 32497753 then (q == 32470621) else (q == 32497753)) else (if q < 32675306 then (q == 32631054) else (if q < 32710953 then (q == 32675306) else (q == 32710953)))) else (if q < 32754893 then (if q < 32731350 then (q == 32711794) else (q == 32731350)) else (if q < 32881051 then (q == 32754893) else (if q < 32928878 then (q == 32881051) else (q == 32928878))))) else (if q < 33364407 then (if q < 33323131 then (if q < 33098976 then (q == 32931780) else (q == 33098976)) else (if q < 33344478 then (q == 33323131) else (if q < 33363829 then (q == 33344478) else (q == 33363829)))) else (if q < 33483009 then (if q < 33461296 then (q == 33364407) else (q == 33461296)) else (if q < 33515277 then (q == 33483009) else (if q < 33597268 then (q == 33515277) else (q == 33597268)))))) else (if q < 34111364 then (if q < 33893439 then (if q < 33737784 then (if q < 33680239 then (q == 33598167) else (q == 33680239)) else (if q < 33743738 then (q == 33737784) else (if q < 33813540 then (q == 33743738) else (q == 33813540)))) else (if q < 33944168 then (if q < 33902571 then (q == 33893439) else (q == 33902571)) else (if q < 34023469 then (q == 33944168) else (if q < 34073370 then (q == 34023469) else (q == 34073370))))) else (if q < 34267514 then (if q < 34159711 then (if q < 34148334 then (q == 34111364) else (q == 34148334)) else (if q < 34167045 then (q == 34159711) else (if q < 34262812 then (q == 34167045) else (q == 34262812)))) else (if q < 34344803 then (if q < 34285712 then (q == 34267514) else (q == 34285712)) else (if q < 34376795 then (q == 34344803) else (if q < 34384332 then (q == 34376795) else (q == 34384332))))))) else (if q < 35527289 then (if q < 35033247 then (if q < 34820905 then (if q < 34677944 then (if q < 34581562 then (q == 34546893) else (q == 34581562)) else (if q < 34753074 then (q == 34677944) else (if q < 34779754 then (q == 34753074) else (q == 34779754)))) else (if q < 34895869 then (if q < 34830483 then (q == 34820905) else (q == 34830483)) else (if q < 34920270 then (q == 34895869) else (if q < 35014406 then (q == 34920270) else (q == 35014406))))) else (if q < 35330820 then (if q < 35085057 then (if q < 35035857 then (q == 35033247) else (q == 35035857)) else (if q < 35185701 then (q == 35085057) else (if q < 35255856 then (q == 35185701) else (q == 35255856)))) else (if q < 35428287 then (if q < 35360093 then (q == 35330820) else (q == 35360093)) else (if q < 35450000 then (q == 35428287) else (if q < 35500609 then (q == 35450000) else (q == 35500609)))))) else (if q < 35792720 then (if q < 35614962 then (if q < 35566818 then (if q < 35559281 then (q == 35527289) else (q == 35559281)) else (if q < 35578018 then (q == 35566818) else (if q < 35593950 then (q == 35578018) else (q == 35593950)))) else (if q < 35690530 then (if q < 35681077 then (q == 35614962) else (q == 35681077)) else (if q < 35710729 then (q == 35690530) else (if q < 35764048 then (q == 35710729) else (q == 35764048))))) else (if q < 36003391 then (if q < 35911159 then (if q < 35860430 then (q == 35792720) else (q == 35860430)) else (if q < 35933236 then (q == 35911159) else (if q < 35986380 then (q == 35933236) else (q == 35986380)))) else (if q < 36078355 then (if q < 36026794 then (q == 36003391) else (q == 36026794)) else (if q < 36196892 then (q == 36078355) else (if q < 36268822 then (q == 36196892) else (q == 36268822)))))))) else (if q < 37993785 then (if q < 37168866 then (if q < 36693465 then (if q < 36438065 then (if q < 36362497 then (if q < 36351323 then (q == 36343786) else (q == 36351323)) else (if q < 36368187 then (q == 36362497) else (if q < 36428612 then (q == 36368187) else (q == 36428612)))) else (if q < 36480265 then (if q < 36440675 then (q == 36438065) else (q == 36440675)) else (if q < 36481164 then (q == 36480265) else (if q < 36613566 then (q == 36481164) else (q == 36613566))))) else (if q < 36975206 then (if q < 36863563 then (if q < 36776436 then (q == 36693465) else (q == 36776436)) else (if q < 36914292 then (q == 36863563) else (if q < 36948526 then (q == 36914292) else (q == 36948526)))) else (if q < 37025935 then (if q < 36998768 then (q == 36975206) else (q == 36998768)) else (if q < 37033472 then (q == 37025935) else (if q < 37115722 then (q == 37033472) else (q == 37115722)))))) else (if q < 37560941 then (if q < 37441000 then (if q < 37227800 then (if q < 37209280 then (q == 37168866) else (q == 37209280)) else (if q < 37361101 then (q == 37227800) else (if q < 37363711 then (q == 37361101) else (q == 37363711)))) else (if q < 37451308 then (if q < 37443902 then (q == 37441000) else (q == 37443902)) else (if q < 37526272 then (q == 37451308) else (if q < 37533809 then (q == 37526272) else (q == 37533809))))) else (if q < 37875951 then (if q < 37661827 then (if q < 37611098 then (q == 37560941) else (q == 37611098)) else (if q < 37662751 then (q == 37661827) else (if q < 37796052 then (q == 37662751) else (q == 37796052)))) else (if q < 37885083 then (if q < 37876529 then (q == 37875951) else (q == 37876529)) else (if q < 37885982 then (q == 37885083) else (if q < 37926680 then (q == 37885982) else (q == 37926680))))))) else (if q < 38965759 then (if q < 38564074 then (if q < 38376391 then (if q < 38110603 then (if q < 38045860 then (q == 37993785) else (q == 38045860)) else (if q < 38181254 then (q == 38110603) else (if q < 38243090 then (q == 38181254) else (q == 38243090)))) else (if q < 38456290 then (if q < 38410286 then (q == 38376391) else (q == 38410286)) else (if q < 38543587 then (q == 38456290) else (if q < 38546197 then (q == 38543587) else (q == 38546197))))) else (if q < 38675717 then (if q < 38632618 then (if q < 38623486 then (q == 38564074) else (q == 38623486)) else (if q < 38660456 then (q == 38632618) else (if q < 38674215 then (q == 38660456) else (q == 38674215)))) else (if q < 38803417 then (if q < 38743427 then (q == 38675717) else (q == 38743427)) else (if q < 38809018 then (q == 38803417) else (if q < 38888917 then (q == 38809018) else (q == 38888917)))))) else (if q < 39576462 then (if q < 39293089 then (if q < 39067569 then (if q < 39059015 then (q == 38965759) else (q == 39059015)) else (if q < 39109744 then (q == 39067569) else (if q < 39176271 then (q == 39109744) else (q == 39176271)))) else (if q < 39342605 then (if q < 39311609 then (q == 39293089) else (q == 39311609)) else (if q < 39407991 then (q == 39342605) else (if q < 39483121 then (q == 39407991) else (q == 39483121))))) else (if q < 39842942 then (if q < 39746560 then (if q < 39647908 then (q == 39576462) else (q == 39647908)) else (if q < 39815104 then (q == 39746560) else (if q < 39818707 then (q == 39815104) else (q == 39818707)))) else (if q < 39968892 then (if q < 39858203 then (q == 39842942) else (if q < 39893671 then (q == 39858203) else (q == 39893671))) else (if q < 39985903 then (q == 39968892) else (if q < 39991504 then (q == 39985903) else (q == 39991504))))))))) else (if q < 43739122 then (if q < 41731717 then (if q < 40759526 then (if q < 40326899 then (if q < 40122132 then (if q < 40077594 then (if q < 40071403 then (q == 40012851) else (q == 40071403)) else (if q < 40080535 then (q == 40077594) else (if q < 40090140 then (q == 40080535) else (q == 40090140)))) else (if q < 40148245 then (if q < 40129669 then (q == 40122132) else (q == 40129669)) else (if q < 40251334 then (q == 40148245) else (if q < 40323997 then (q == 40251334) else (q == 40323997))))) else (if q < 40570944 then (if q < 40451764 then (if q < 40423281 then (q == 40326899) else (q == 40423281)) else (if q < 40494095 then (q == 40451764) else (if q < 40566242 then (q == 40494095) else (q == 40566242)))) else (if q < 40641206 then (if q < 40590477 then (q == 40570944) else (q == 40590477)) else (if q < 40716427 then (q == 40641206) else (if q < 40758948 then (q == 40716427) else (q == 40758948)))))) else (if q < 41263021 then (if q < 40998869 then (if q < 40855908 then (if q < 40759743 then (q == 40759526) else (q == 40759743)) else (if q < 40931038 then (q == 40855908) else (if q < 40981280 then (q == 40931038) else (q == 40981280)))) else (if q < 41151378 then (if q < 41089982 then (q == 40998869) else (q == 41089982)) else (if q < 41199299 then (q == 41151378) else (if q < 41260080 then (q == 41199299) else (q == 41260080))))) else (if q < 41538057 then (if q < 41426414 then (if q < 41339287 then (q == 41263021) else (q == 41339287)) else (if q < 41433820 then (q == 41426414) else (if q < 41506483 then (q == 41433820) else (q == 41506483)))) else (if q < 41634250 then (if q < 41543453 then (q == 41538057) else (q == 41543453)) else (if q < 41678573 then (q == 41634250) else (if q < 41728815 then (q == 41678573) else (q == 41728815))))))) else (if q < 42647216 then (if q < 42163766 then (if q < 41942012 then (if q < 41771914 then (if q < 41753430 then (q == 41731717) else (q == 41753430)) else (if q < 41772131 then (q == 41771914) else (if q < 41898913 then (q == 41772131) else (q == 41898913)))) else (if q < 42038394 then (if q < 42014159 then (q == 41942012) else (q == 42014159)) else (if q < 42089123 then (q == 42038394) else (if q < 42096660 then (q == 42089123) else (q == 42096660))))) else (if q < 42272468 then (if q < 42173949 then (if q < 42164344 then (q == 42163766) else (q == 42164344)) else (if q < 42181355 then (q == 42173949) else (if q < 42225602 then (q == 42181355) else (q == 42225602)))) else (if q < 42358903 then (if q < 42290988 then (q == 42272468) else (q == 42290988)) else (if q < 42381785 then (q == 42358903) else (if q < 42438802 then (q == 42381785) else (q == 42438802)))))) else (if q < 43176732 then (if q < 42948271 then (if q < 42725939 then (if q < 42654753 then (q == 42647216) else (q == 42654753)) else (if q < 42744105 then (q == 42725939) else (if q < 42911301 then (q == 42744105) else (q == 42911301)))) else (if q < 42973137 then (if q < 42954400 then (q == 42948271) else (q == 42954400)) else (if q < 43106438 then (q == 42973137) else (if q < 43109048 then (q == 43106438) else (q == 43109048))))) else (if q < 43621866 then (if q < 43306278 then (if q < 43186337 then (q == 43176732) else (q == 43186337)) else (if q < 43346830 then (q == 43306278) else (if q < 43473474 then (q == 43346830) else (q == 43473474)))) else (if q < 43667141 then (if q < 43630420 then (q == 43621866) else (q == 43630420)) else (if q < 43695806 then (q == 43667141) else (if q < 43738905 then (q == 43695806) else (q == 43738905)))))))) else (if q < 46364297 then (if q < 45056946 then (if q < 44421054 then (if q < 44297215 then (if q < 43837239 then (if q < 43829702 then (q == 43739122) else (q == 43829702)) else (if q < 43855940 then (q == 43837239) else (if q < 44130757 then (q == 43855940) else (q == 44130757)))) else (if q < 44359218 then (if q < 44309411 then (q == 44297215) else (q == 44309411)) else (if q < 44377955 then (q == 44359218) else (if q < 44405793 then (q == 44377955) else (q == 44405793))))) else (if q < 44711096 then (if q < 44553456 then (if q < 44548754 then (q == 44421054) else (q == 44548754)) else (if q < 44554355 then (q == 44553456) else (if q < 44634254 then (q == 44554355) else (q == 44634254)))) else (if q < 44878292 then (if q < 44849627 then (q == 44711096) else (q == 44849627)) else (if q < 44921391 then (q == 44878292) else (if q < 44963886 then (q == 44921391) else (q == 44963886)))))) else (if q < 45735942 then (if q < 45321799 then (if q < 45153328 then (if q < 45143723 then (q == 45056946) else (q == 45143723)) else (if q < 45181811 then (q == 45153328) else (if q < 45300991 then (q == 45181811) else (q == 45300991)))) else (if q < 45634132 then (if q < 45479701 then (q == 45321799) else (q == 45479701)) else (if q < 45711421 then (q == 45634132) else (if q < 45714229 then (q == 45711421) else (q == 45714229))))) else (if q < 46069334 then (if q < 45825872 then (if q < 45822931 then (q == 45735942) else (q == 45822931)) else (if q < 45996671 then (q == 45825872) else (if q < 46050493 then (q == 45996671) else (q == 46050493)))) else (if q < 46197101 then (if q < 46146372 then (q == 46069334) else (q == 46146372)) else (if q < 46316281 then (q == 46197101) else (if q < 46326209 then (q == 46316281) else (q == 46326209))))))) else (if q < 47393412 then (if q < 46748908 then (if q < 46601245 then (if q < 46461764 then (if q < 46381024 then (q == 46364297) else (q == 46381024)) else (if q < 46483477 then (q == 46461764) else (if q < 46504863 then (q == 46483477) else (q == 46504863)))) else (if q < 46637265 then (if q < 46629728 then (q == 46601245) else (q == 46629728)) else (if q < 46726617 then (q == 46637265) else (if q < 46744206 then (q == 46726617) else (q == 46744206))))) else (if q < 47159338 then (if q < 46835319 then (if q < 46816618 then (q == 46748908) else (q == 46816618)) else (if q < 46893907 then (q == 46835319) else (if q < 46944636 then (q == 46893907) else (q == 46944636)))) else (if q < 47288790 then (if q < 47232979 then (q == 47159338) else (q == 47232979)) else (if q < 47377263 then (q == 47288790) else (if q < 47384800 then (q == 47377263) else (q == 47384800)))))) else (if q < 48017484 then (if q < 47812214 then (if q < 47517251 then (if q < 47474152 then (q == 47393412) else (q == 47474152)) else (if q < 47563510 then (q == 47517251) else (if q < 47649653 then (q == 47563510) else (q == 47649653)))) else (if q < 47846883 then (if q < 47819751 then (q == 47812214) else (q == 47819751)) else (if q < 47909681 then (q == 47846883) else (if q < 47931394 then (q == 47909681) else (q == 47931394))))) else (if q < 48397188 then (if q < 48279727 then (if q < 48036325 then (q == 48017484) else (q == 48036325)) else (if q < 48341824 then (q == 48279727) else (if q < 48392553 then (q == 48341824) else (q == 48392553)))) else (if q < 48567286 then (if q < 48400090 then (q == 48397188) else (if q < 48559749 then (q == 48400090) else (q == 48559749))) else (if q < 48575898 then (q == 48567286) else (if q < 48594418 then (q == 48575898) else (q == 48594418)))))))))) else (if q < 61283704 then (if q < 54024847 then (if q < 51141850 then (if q < 50015203 then (if q < 49412478 then (if q < 49029369 then (if q < 48832717 then (if q < 48832139 then (q == 48693608) else (q == 48832139)) else (if q < 48922069 then (q == 48832717) else (if q < 49027262 then (q == 48922069) else (q == 49027262)))) else (if q < 49199970 then (if q < 49029872 then (q == 49029369) else (q == 49029872)) else (if q < 49251701 then (q == 49199970) else (if q < 49360403 then (q == 49251701) else (q == 49360403))))) else (if q < 49616644 then (if q < 49462213 then (if q < 49441143 then (q == 49412478) else (q == 49441143)) else (if q < 49484242 then (q == 49462213) else (if q < 49579674 then (q == 49484242) else (q == 49579674)))) else (if q < 49776904 then (if q < 49693933 then (q == 49616644) else (q == 49693933)) else (if q < 49845105 then (q == 49776904) else (if q < 49999236 then (q == 49845105) else (q == 49999236)))))) else (if q < 50542889 then (if q < 50298793 then (if q < 50042552 then (if q < 50042335 then (q == 50015203) else (q == 50042335)) else (if q < 50209748 then (q == 50042552) else (if q < 50212358 then (q == 50209748) else (q == 50212358)))) else (if q < 50364179 then (if q < 50363536 then (q == 50298793) else (q == 50363536)) else (if q < 50434187 then (q == 50364179) else (if q < 50475179 then (q == 50434187) else (q == 50475179))))) else (if q < 50927148 then (if q < 50799130 then (if q < 50709223 then (q == 50542889) else (q == 50709223)) else (if q < 50876419 then (q == 50799130) else (if q < 50889060 then (q == 50876419) else (q == 50889060)))) else (if q < 51046328 then (if q < 51027591 then (q == 50927148) else (q == 51027591)) else (if q < 51111071 then (q == 51046328) else (if q < 51113681 then (q == 51111071) else (q == 51113681))))))) else (if q < 52494245 then (if q < 51795830 then (if q < 51447153 then (if q < 51224821 then (if q < 51181722 then (q == 51141850) else (q == 51181722)) else (if q < 51375924 then (q == 51224821) else (if q < 51379469 then (q == 51375924) else (q == 51379469)))) else (if q < 51546022 then (if q < 51456758 then (q == 51447153) else (q == 51456758)) else (if q < 51546665 then (q == 51546022) else (if q < 51657665 then (q == 51546665) else (q == 51657665))))) else (if q < 52293557 then (if q < 51889385 then (if q < 51812096 then (q == 51795830) else (q == 51812096)) else (if q < 52123459 then (q == 51889385) else (if q < 52126361 then (q == 52123459) else (q == 52126361)))) else (if q < 52324336 then (if q < 52296167 then (q == 52293557) else (q == 52296167)) else (if q < 52375065 then (q == 52324336) else (if q < 52382602 then (q == 52375065) else (q == 52382602)))))) else (if q < 53138749 then (if q < 52904675 then (if q < 52558988 then (if q < 52558410 then (q == 52494245) else (q == 52558410)) else (if q < 52576930 then (q == 52558988) else (if q < 52629639 then (q == 52576930) else (q == 52629639)))) else (if q < 53071871 then (if q < 52994582 then (q == 52904675) else (q == 52994582)) else (if q < 53122600 then (q == 53071871) else (if q < 53130137 then (q == 53122600) else (q == 53130137))))) else (if q < 53592220 then (if q < 53342915 then (if q < 53305945 then (q == 53138749) else (q == 53305945)) else (if q < 53394990 then (q == 53342915) else (if q < 53571376 then (q == 53394990) else (q == 53571376)))) else (if q < 53759416 then (if q < 53741474 then (q == 53592220) else (q == 53741474)) else (if q < 53762821 then (q == 53759416) else (if q < 53981748 then (q == 53762821) else (q == 53981748)))))))) else (if q < 57121261 then (if q < 55439270 then (if q < 54772599 then (if q < 54339755 then (if q < 54090450 then (if q < 54025064 then (q == 54024847) else (q == 54025064)) else (if q < 54142525 then (q == 54090450) else (if q < 54320914 then (q == 54142525) else (q == 54320914)))) else (if q < 54578054 then (if q < 54525401 then (q == 54339755) else (q == 54525401)) else (if q < 54753862 then (q == 54578054) else (if q < 54772382 then (q == 54753862) else (q == 54772382))))) else (if q < 55207333 then (if q < 54997038 then (if q < 54775209 then (q == 54772599) else (q == 54775209)) else (if q < 55105740 then (q == 54997038) else (if q < 55164234 then (q == 55105740) else (q == 55164234)))) else (if q < 55333302 then (if q < 55272936 then (q == 55207333) else (q == 55272936)) else (if q < 55361981 then (q == 55333302) else (if q < 55429665 then (q == 55361981) else (q == 55429665)))))) else (if q < 56177200 then (if q < 55787672 then (if q < 55538367 then (if q < 55503400 then (q == 55439270) else (q == 55503400)) else (if q < 55590442 then (q == 55538367) else (if q < 55744573 then (q == 55590442) else (q == 55744573)))) else (if q < 55954868 then (if q < 55920074 then (q == 55787672) else (q == 55920074)) else (if q < 56108873 then (q == 55954868) else (if q < 56109516 then (q == 56108873) else (q == 56109516))))) else (if q < 56720853 then (if q < 56515788 then (if q < 56220516 then (q == 56177200) else (q == 56220516)) else (if q < 56612151 then (q == 56515788) else (if q < 56667609 then (q == 56612151) else (q == 56667609)))) else (if q < 56859018 then (if q < 56856408 then (q == 56720853) else (q == 56856408)) else (if q < 56887187 then (q == 56859018) else (if q < 57102560 then (q == 56887187) else (q == 57102560))))))) else (if q < 59384102 then (if q < 58303426 then (if q < 57557433 then (if q < 57300293 then (if q < 57192490 then (q == 57121261) else (q == 57192490)) else (if q < 57359686 then (q == 57300293) else (if q < 57417111 then (q == 57359686) else (q == 57417111)))) else (if q < 57850095 then (if q < 57634722 then (q == 57557433) else (q == 57634722)) else (if q < 57868796 then (q == 57850095) else (if q < 58115526 then (q == 57868796) else (q == 58115526))))) else (if q < 59050961 then (if q < 58322267 then (if q < 58304325 then (q == 58303426) else (q == 58304325)) else (if q < 58482779 then (q == 58322267) else (if q < 58599597 then (q == 58482779) else (q == 58599597)))) else (if q < 59298012 then (if q < 59088252 then (q == 59050961) else (q == 59088252)) else (if q < 59315814 then (q == 59298012) else (if q < 59316713 then (q == 59315814) else (q == 59316713)))))) else (if q < 60396490 then (if q < 59835787 then (if q < 59646345 then (if q < 59485912 then (q == 59384102) else (q == 59485912)) else (if q < 59727085 then (q == 59646345) else (if q < 59770184 then (q == 59727085) else (q == 59770184)))) else (if q < 60066251 then (if q < 60063349 then (q == 59835787) else (q == 60063349)) else (if q < 60233447 then (q == 60066251) else (if q < 60393880 then (q == 60233447) else (q == 60393880))))) else (if q < 60650121 then (if q < 60498878 then (if q < 60498300 then (q == 60396490) else (q == 60498300)) else (if q < 60517719 then (q == 60498878) else (if q < 60566588 then (q == 60517719) else (q == 60566588)))) else (if q < 61175002 then (if q < 60828831 then (q == 60650121) else (if q < 61078639 then (q == 60828831) else (q == 61078639))) else (if q < 61245835 then (q == 61175002) else (if q < 61282805 then (q == 61245835) else (q == 61282805))))))))) else (if q < 70852530 then (if q < 65296635 then (if q < 63162448 then (if q < 62030340 then (if q < 61665411 then (if q < 61511266 then (if q < 61399623 then (q == 61283704) else (q == 61399623)) else (if q < 61576366 then (q == 61511266) else (if q < 61578976 then (q == 61576366) else (q == 61578976)))) else (if q < 61832607 then (if q < 61681364 then (q == 61665411) else (q == 61681364)) else (if q < 61841797 then (q == 61832607) else (if q < 61922537 then (q == 61841797) else (q == 61922537))))) else (if q < 62582109 then (if q < 62147158 then (if q < 62098038 then (q == 62030340) else (q == 62098038)) else (if q < 62412946 then (q == 62147158) else (if q < 62465291 then (q == 62412946) else (q == 62465291)))) else (if q < 62845573 then (if q < 62693752 then (q == 62582109) else (q == 62693752)) else (if q < 63024283 then (q == 62845573) else (if q < 63045630 then (q == 63024283) else (q == 63045630)))))) else (if q < 64114149 then (if q < 63478257 then (if q < 63280524 then (if q < 63212826 then (q == 63162448) else (q == 63212826)) else (if q < 63329644 then (q == 63280524) else (if q < 63366614 then (q == 63329644) else (q == 63366614)))) else (if q < 63860863 then (if q < 63595075 then (q == 63478257) else (q == 63595075)) else (if q < 64028059 then (q == 63860863) else (if q < 64048763 then (q == 64028059) else (q == 64048763))))) else (if q < 64777561 then (if q < 64379002 then (if q < 64376392 then (q == 64114149) else (q == 64376392)) else (if q < 64549100 then (q == 64379002) else (if q < 64660743 then (q == 64549100) else (q == 64660743)))) else (if q < 65061151 then (if q < 64796298 then (q == 64777561) else (q == 64796298)) else (if q < 65126537 then (q == 65061151) else (if q < 65129439 then (q == 65126537) else (q == 65129439))))))) else (if q < 67587134 then (if q < 66309023 then (if q < 65808686 then (if q < 65558878 then (if q < 65391682 then (q == 65296635) else (q == 65391682)) else (if q < 65561488 then (q == 65558878) else (if q < 65562066 then (q == 65561488) else (q == 65562066)))) else (if q < 66139217 then (if q < 65824309 then (q == 65808686) else (q == 65824309)) else (if q < 66141827 then (q == 66139217) else (if q < 66244215 then (q == 66141827) else (q == 66244215))))) else (if q < 67006795 then (if q < 66571844 then (if q < 66395458 then (q == 66309023) else (q == 66395458)) else (if q < 66574454 then (q == 66571844) else (if q < 66744552 then (q == 66574454) else (q == 66744552)))) else (if q < 67144960 then (if q < 67028142 then (q == 67006795) else (q == 67028142)) else (if q < 67256603 then (q == 67144960) else (if q < 67586235 then (q == 67256603) else (q == 67586235)))))) else (if q < 69223594 then (if q < 67892495 then (if q < 67756940 then (if q < 67754330 then (q == 67587134) else (q == 67754330)) else (if q < 67775677 then (q == 67756940) else (if q < 67843375 then (q == 67775677) else (q == 67843375)))) else (if q < 68590910 then (if q < 68333770 then (q == 67892495) else (q == 68333770)) else (if q < 68768721 then (q == 68590910) else (if q < 69111951 then (q == 68768721) else (q == 69111951))))) else (if q < 69859486 then (if q < 69516256 then (if q < 69340412 then (q == 69223594) else (q == 69340412)) else (if q < 69670044 then (q == 69516256) else (if q < 69781687 then (q == 69670044) else (q == 69781687)))) else (if q < 70124339 then (if q < 70121729 then (q == 69859486) else (q == 70121729)) else (if q < 70417579 then (q == 70124339) else (if q < 70682432 then (q == 70417579) else (q == 70682432)))))))) else (if q < 77030494 then (if q < 73831909 then (if q < 72317181 then (if q < 71569646 then (if q < 70964173 then (if q < 70871874 then (q == 70852530) else (q == 70871874)) else (if q < 71307403 then (q == 70964173) else (if q < 71429967 then (q == 71307403) else (q == 71429967)))) else (if q < 71864918 then (if q < 71600065 then (q == 71569646) else (q == 71600065)) else (if q < 71865496 then (q == 71864918) else (if q < 72316282 then (q == 71865496) else (q == 72316282))))) else (if q < 73047982 then (if q < 72612453 then (if q < 72319791 then (q == 72317181) else (q == 72319791)) else (if q < 72649423 then (q == 72612453) else (if q < 72877884 then (q == 72649423) else (q == 72877884)))) else (if q < 73396958 then (if q < 73331572 then (q == 73047982) else (q == 73331572)) else (if q < 73498768 then (q == 73396958) else (if q < 73764199 then (q == 73498768) else (q == 73764199)))))) else (if q < 75527024 then (if q < 74579444 then (if q < 74079107 then (if q < 74060370 then (q == 73831909) else (q == 74060370)) else (if q < 74400091 then (q == 74079107) else (if q < 74511734 then (q == 74400091) else (q == 74511734)))) else (if q < 74946685 then (if q < 74844875 then (q == 74579444) else (q == 74844875)) else (if q < 75412479 then (q == 74946685) else (if q < 75415381 then (q == 75412479) else (q == 75415381))))) else (if q < 76162916 then (if q < 75694220 then (if q < 75582577 then (q == 75527024) else (q == 75582577)) else (if q < 75848008 then (q == 75694220) else (if q < 76027361 then (q == 75848008) else (q == 76027361)))) else (if q < 76594965 then (if q < 76427769 then (q == 76162916) else (q == 76427769)) else (if q < 76595543 then (q == 76594965) else (if q < 76860396 then (q == 76595543) else (q == 76860396))))))) else (if q < 80757408 then (if q < 78623221 then (if q < 77778029 then (if q < 77379470 then (if q < 77175304 then (q == 77030494) else (q == 77175304)) else (if q < 77607931 then (q == 77379470) else (if q < 77610833 then (q == 77607931) else (q == 77610833)))) else (if q < 78061619 then (if q < 78042882 then (q == 77778029) else (q == 78042882)) else (if q < 78394760 then (q == 78061619) else (if q < 78561956 then (q == 78394760) else (q == 78561956))))) else (if q < 79574922 then (if q < 78827387 then (if q < 78790417 then (q == 78623221) else (q == 78790417)) else (if q < 79142295 then (q == 78827387) else (if q < 79509536 then (q == 79142295) else (q == 79509536)))) else (if q < 80145428 then (if q < 80009873 then (q == 79574922) else (q == 80009873)) else (if q < 80257071 then (q == 80145428) else (if q < 80590212 then (q == 80257071) else (q == 80590212)))))) else (if q < 85130817 then (if q < 83124807 then (if q < 81593345 then (if q < 81157816 then (q == 80757408) else (q == 81157816)) else (if q < 82340880 then (q == 81593345) else (if q < 82605733 then (q == 82340880) else (q == 82605733)))) else (if q < 83682900 then (if q < 83353268 then (q == 83124807) else (q == 83353268)) else (if q < 84572724 then (q == 83682900) else (if q < 84865386 then (q == 84572724) else (q == 84865386))))) else (if q < 89428237 then (if q < 85878352 then (if q < 85320259 then (q == 85130817) else (q == 85320259)) else (if q < 86313303 then (q == 85878352) else (if q < 87060838 then (q == 86313303) else (q == 87060838)))) else (if q < 91043350 then (if q < 89860864 then (q == 89428237) else (if q < 90876154 then (q == 89860864) else (q == 90876154))) else (if q < 91623689 then (q == 91043350) else (if q < 95606201 then (q == 91623689) else (q == 95606201))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 241599926 10231519 hit3) (upCost.drop 0) 3 95190038 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan (hit3) (downCost.drop 18) 2 95606201 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan (hit3) (downCost.drop 18) 1 76074248 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan (hit3) (downCost.drop 17) 2 95606201 0 = false := by
  change scan (hit3) (19531953 :: downCost.drop 18) 2 95606201 0 = false
  exact scan_reassemble (hit3) 19531953 (downCost.drop 18) 2 95606201 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan (hit3) (downCost.drop 17) 1 76373767 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan (hit3) (downCost.drop 16) 2 95606201 0 = false := by
  change scan (hit3) (19232434 :: downCost.drop 17) 2 95606201 0 = false
  exact scan_reassemble (hit3) 19232434 (downCost.drop 17) 2 95606201 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan (hit3) (downCost.drop 16) 1 76865220 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan (hit3) (downCost.drop 15) 2 95606201 0 = false := by
  change scan (hit3) (18740981 :: downCost.drop 16) 2 95606201 0 = false
  exact scan_reassemble (hit3) 18740981 (downCost.drop 16) 2 95606201 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan (hit3) (downCost.drop 15) 1 77410556 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan (hit3) (downCost.drop 14) 2 95606201 0 = false := by
  change scan (hit3) (18195645 :: downCost.drop 15) 2 95606201 0 = false
  exact scan_reassemble (hit3) 18195645 (downCost.drop 15) 2 95606201 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan (hit3) (downCost.drop 14) 1 77604962 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan (hit3) (downCost.drop 13) 2 95606201 0 = false := by
  change scan (hit3) (18001239 :: downCost.drop 14) 2 95606201 0 = false
  exact scan_reassemble (hit3) 18001239 (downCost.drop 14) 2 95606201 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan (hit3) (downCost.drop 13) 1 78678213 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan (hit3) (downCost.drop 12) 2 95606201 0 = false := by
  change scan (hit3) (16927988 :: downCost.drop 13) 2 95606201 0 = false
  exact scan_reassemble (hit3) 16927988 (downCost.drop 13) 2 95606201 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan (hit3) (downCost.drop 12) 1 78914149 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan (hit3) (downCost.drop 11) 2 95606201 0 = false := by
  change scan (hit3) (16692052 :: downCost.drop 12) 2 95606201 0 = false
  exact scan_reassemble (hit3) 16692052 (downCost.drop 12) 2 95606201 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan (hit3) (downCost.drop 11) 1 79408526 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan (hit3) (downCost.drop 10) 2 95606201 0 = false := by
  change scan (hit3) (16197675 :: downCost.drop 11) 2 95606201 0 = false
  exact scan_reassemble (hit3) 16197675 (downCost.drop 11) 2 95606201 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan (hit3) (downCost.drop 10) 1 79667279 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan (hit3) (downCost.drop 9) 2 95606201 0 = false := by
  change scan (hit3) (15938922 :: downCost.drop 10) 2 95606201 0 = false
  exact scan_reassemble (hit3) 15938922 (downCost.drop 10) 2 95606201 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan (hit3) (downCost.drop 9) 1 81391780 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan (hit3) (downCost.drop 8) 2 95606201 0 = false := by
  change scan (hit3) (14214421 :: downCost.drop 9) 2 95606201 0 = false
  exact scan_reassemble (hit3) 14214421 (downCost.drop 9) 2 95606201 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan (hit3) (downCost.drop 8) 1 83437005 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan (hit3) (downCost.drop 7) 2 95606201 0 = false := by
  change scan (hit3) (12169196 :: downCost.drop 8) 2 95606201 0 = false
  exact scan_reassemble (hit3) 12169196 (downCost.drop 8) 2 95606201 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan (hit3) (downCost.drop 7) 1 84196440 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan (hit3) (downCost.drop 6) 2 95606201 0 = false := by
  change scan (hit3) (11409761 :: downCost.drop 7) 2 95606201 0 = false
  exact scan_reassemble (hit3) 11409761 (downCost.drop 7) 2 95606201 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan (hit3) (downCost.drop 6) 1 84591526 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk26 : scan (hit3) (downCost.drop 5) 2 95606201 0 = false := by
  change scan (hit3) (11014675 :: downCost.drop 6) 2 95606201 0 = false
  exact scan_reassemble (hit3) 11014675 (downCost.drop 6) 2 95606201 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk27 : scan (hit3) (downCost.drop 5) 1 85413347 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk28 : scan (hit3) (downCost.drop 4) 2 95606201 0 = false := by
  change scan (hit3) (10192854 :: downCost.drop 5) 2 95606201 0 = false
  exact scan_reassemble (hit3) 10192854 (downCost.drop 5) 2 95606201 0
    (by decide) (by decide) down3Chunk26 down3Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk29 : scan (hit3) (downCost.drop 4) 1 86727985 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk30 : scan (hit3) (downCost.drop 3) 2 95606201 0 = false := by
  change scan (hit3) (8878216 :: downCost.drop 4) 2 95606201 0 = false
  exact scan_reassemble (hit3) 8878216 (downCost.drop 4) 2 95606201 0
    (by decide) (by decide) down3Chunk28 down3Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk31 : scan (hit3) (downCost.drop 3) 1 87188793 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk32 : scan (hit3) (downCost.drop 2) 2 95606201 0 = false := by
  change scan (hit3) (8417408 :: downCost.drop 3) 2 95606201 0 = false
  exact scan_reassemble (hit3) 8417408 (downCost.drop 3) 2 95606201 0
    (by decide) (by decide) down3Chunk30 down3Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk33 : scan (hit3) (downCost.drop 2) 1 89670974 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk34 : scan (hit3) (downCost.drop 1) 2 95606201 0 = false := by
  change scan (hit3) (5935227 :: downCost.drop 2) 2 95606201 0 = false
  exact scan_reassemble (hit3) 5935227 (downCost.drop 2) 2 95606201 0
    (by decide) (by decide) down3Chunk32 down3Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk35 : scan (hit3) (downCost.drop 1) 1 91309909 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan (hit3) (downCost.drop 0) 2 95606201 0 = false := by
  change scan (hit3) (4296292 :: downCost.drop 1) 2 95606201 0 = false
  exact scan_reassemble (hit3) 4296292 (downCost.drop 1) 2 95606201 0
    (by decide) (by decide) down3Chunk34 down3Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 241599926 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 241599926 105421557 2 3 10231519 9815356 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([4296292,5935227] : List ℕ).toFinset downCost.toFinset 2 5935227 10231519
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := SparseExchangePoints.answer
