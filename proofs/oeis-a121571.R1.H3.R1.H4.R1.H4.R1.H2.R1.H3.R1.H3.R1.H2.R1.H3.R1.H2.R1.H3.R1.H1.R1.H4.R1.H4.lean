import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 239061468+90686213 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 41958541 then (if q < 36293212 then (if q < 34349004 then (if q < 33620422 then (if q < 33093984 then (if q < 32760843 then (if q < 32706542 then (if q < 32654240 then (if q < 32638844 then (q == 32619805) else (if q < 32648470 then (q == 32638844) else (q == 32648470))) else (if q < 32675732 then (q == 32654240) else (if q < 32677320 then (q == 32675732) else (q == 32677320)))) else (if q < 32738027 then (if q < 32712758 then (q == 32706542) else (if q < 32730700 then (q == 32712758) else (q == 32730700))) else (if q < 32740637 then (q == 32738027) else (if q < 32748549 then (q == 32740637) else (q == 32748549))))) else (if q < 32901301 then (if q < 32870277 then (if q < 32763453 then (q == 32760843) else (if q < 32807705 then (q == 32763453) else (q == 32807705))) else (if q < 32872887 then (q == 32870277) else (if q < 32901087 then (q == 32872887) else (q == 32901087)))) else (if q < 32984771 then (if q < 32903697 then (q == 32901301) else (if q < 32968999 then (q == 32903697) else (q == 32968999))) else (if q < 32985414 then (q == 32984771) else (if q < 33002880 then (q == 32985414) else (q == 33002880)))))) else (if q < 33322445 then (if q < 33163544 then (if q < 33113492 then (if q < 33096414 then (q == 33093984) else (if q < 33112849 then (q == 33096414) else (q == 33112849))) else (if q < 33138236 then (q == 33113492) else (if q < 33138879 then (q == 33138236) else (q == 33138879)))) else (if q < 33234228 then (if q < 33166154 then (q == 33163544) else (if q < 33203418 then (q == 33166154) else (q == 33203418))) else (if q < 33249879 then (q == 33234228) else (if q < 33313833 then (q == 33249879) else (q == 33313833))))) else (if q < 33462689 then (if q < 33423267 then (if q < 33352655 then (q == 33322445) else (if q < 33401775 then (q == 33352655) else (q == 33401775))) else (if q < 33431879 then (q == 33423267) else (if q < 33454077 then (q == 33431879) else (q == 33454077)))) else (if q < 33510988 then (if q < 33496685 then (q == 33462689) else (if q < 33506120 then (q == 33496685) else (q == 33506120))) else (if q < 33555240 then (if q < 33521954 then (q == 33510988) else (q == 33521954)) else (if q < 33578686 then (q == 33555240) else (q == 33578686))))))) else (if q < 33946517 then (if q < 33775916 then (if q < 33732306 then (if q < 33716534 then (if q < 33651232 then (q == 33620422) else (if q < 33688120 then (q == 33651232) else (q == 33688120))) else (if q < 33718930 then (q == 33716534) else (if q < 33725146 then (q == 33718930) else (q == 33725146)))) else (if q < 33750415 then (if q < 33732817 then (q == 33732306) else (if q < 33734916 then (q == 33732817) else (q == 33734916))) else (if q < 33752418 then (q == 33750415) else (if q < 33763085 then (q == 33752418) else (q == 33763085))))) else (if q < 33885350 then (if q < 33860384 then (if q < 33841519 then (q == 33775916) else (if q < 33842251 then (q == 33841519) else (q == 33842251))) else (if q < 33862994 then (q == 33860384) else (if q < 33873061 then (q == 33862994) else (q == 33873061)))) else (if q < 33913689 then (if q < 33885771 then (q == 33885350) else (if q < 33888381 then (q == 33885771) else (q == 33888381))) else (if q < 33916160 then (q == 33913689) else (if q < 33916550 then (q == 33916160) else (q == 33916550)))))) else (if q < 34134475 then (if q < 33997159 then (if q < 33981387 then (if q < 33950953 then (q == 33946517) else (if q < 33981010 then (q == 33950953) else (q == 33981010))) else (if q < 33981763 then (q == 33981387) else (if q < 33988547 then (q == 33981763) else (q == 33988547)))) else (if q < 34097760 then (if q < 34055951 then (q == 33997159) else (if q < 34086761 then (q == 34055951) else (q == 34086761))) else (if q < 34100190 then (q == 34097760) else (if q < 34125237 then (q == 34100190) else (q == 34125237))))) else (if q < 34207194 then (if q < 34150624 then (if q < 34135518 then (q == 34134475) else (if q < 34142012 then (q == 34135518) else (q == 34142012))) else (if q < 34178617 then (q == 34150624) else (if q < 34203886 then (q == 34178617) else (q == 34203886)))) else (if q < 34244220 then (if q < 34208760 then (q == 34207194) else (if q < 34238004 then (q == 34208760) else (q == 34238004))) else (if q < 34318194 then (if q < 34253655 then (q == 34244220) else (q == 34253655)) else (if q < 34326221 then (q == 34318194) else (q == 34326221)))))))) else (if q < 35326243 then (if q < 34874775 then (if q < 34632885 then (if q < 34500461 then (if q < 34435655 then (if q < 34349218 then (q == 34349004) else (if q < 34433331 then (q == 34349218) else (q == 34433331))) else (if q < 34466465 then (q == 34435655) else (if q < 34499953 then (q == 34466465) else (q == 34499953)))) else (if q < 34586796 then (if q < 34510620 then (q == 34500461) else (if q < 34523451 then (q == 34510620) else (q == 34523451))) else (if q < 34611461 then (q == 34586796) else (if q < 34621231 then (q == 34611461) else (q == 34621231))))) else (if q < 34764806 then (if q < 34664085 then (if q < 34644311 then (q == 34632885) else (if q < 34663695 then (q == 34644311) else (q == 34663695))) else (if q < 34728922 then (q == 34664085) else (if q < 34744694 then (q == 34728922) else (q == 34744694)))) else (if q < 34847262 then (if q < 34774696 then (q == 34764806) else (if q < 34844652 then (q == 34774696) else (q == 34844652))) else (if q < 34849692 then (q == 34847262) else (if q < 34872772 then (q == 34849692) else (q == 34872772)))))) else (if q < 35065729 then (if q < 34958905 then (if q < 34954086 then (if q < 34898159 then (q == 34874775) else (if q < 34926152 then (q == 34898159) else (q == 34926152))) else (if q < 34956295 then (q == 34954086) else (if q < 34956696 then (q == 34956295) else (q == 34956696)))) else (if q < 34987506 then (if q < 34969871 then (q == 34958905) else (if q < 34984896 then (q == 34969871) else (q == 34984896))) else (if q < 35000935 then (q == 34987506) else (if q < 35003157 then (q == 35000935) else (q == 35003157))))) else (if q < 35180734 then (if q < 35099149 then (if q < 35068339 then (q == 35065729) else (if q < 35096539 then (q == 35068339) else (q == 35096539))) else (if q < 35154400 then (q == 35099149) else (if q < 35180223 then (q == 35154400) else (q == 35180223)))) else (if q < 35249963 then (if q < 35198165 then (q == 35180734) else (if q < 35247353 then (q == 35198165) else (q == 35247353))) else (if q < 35290168 then (if q < 35289436 then (q == 35249963) else (q == 35289436)) else (if q < 35320978 then (q == 35290168) else (q == 35320978))))))) else (if q < 35717406 then (if q < 35583435 then (if q < 35398870 then (if q < 35358996 then (if q < 35333688 then (q == 35326243) else (if q < 35351630 then (q == 35333688) else (q == 35351630))) else (if q < 35361606 then (q == 35358996) else (if q < 35368766 then (q == 35361606) else (q == 35368766)))) else (if q < 35512341 then (if q < 35429680 then (q == 35398870) else (if q < 35436464 then (q == 35429680) else (q == 35436464))) else (if q < 35522231 then (q == 35512341) else (if q < 35545677 then (q == 35522231) else (q == 35545677))))) else (if q < 35631009 then (if q < 35608704 then (if q < 35589929 then (q == 35583435) else (if q < 35594797 then (q == 35589929) else (q == 35594797))) else (if q < 35622310 then (q == 35608704) else (if q < 35622966 then (q == 35622310) else (q == 35622966)))) else (if q < 35685921 then (if q < 35633619 then (q == 35631009) else (if q < 35655111 then (q == 35633619) else (q == 35655111))) else (if q < 35692137 then (q == 35685921) else (if q < 35704231 then (q == 35692137) else (q == 35704231)))))) else (if q < 35966474 then (if q < 35857040 then (if q < 35763210 then (if q < 35732400 then (q == 35717406) else (if q < 35735041 then (q == 35732400) else (q == 35735041))) else (if q < 35784474 then (q == 35763210) else (if q < 35787084 then (q == 35784474) else (q == 35787084)))) else (if q < 35947870 then (if q < 35887163 then (q == 35857040) else (if q < 35928269 then (q == 35887163) else (q == 35928269))) else (if q < 35948378 then (q == 35947870) else (if q < 35964150 then (q == 35948378) else (q == 35964150))))) else (if q < 36092228 then (if q < 36025667 then (if q < 35997284 then (q == 35966474) else (if q < 35997498 then (q == 35997284) else (q == 35997498))) else (if q < 36037703 then (q == 36025667) else (if q < 36068513 then (q == 36037703) else (q == 36068513)))) else (if q < 36183999 then (if q < 36099113 then (q == 36092228) else (if q < 36117615 then (q == 36099113) else (q == 36117615))) else (if q < 36259741 then (if q < 36192611 then (q == 36183999) else (q == 36192611)) else (if q < 36292569 then (q == 36259741) else (q == 36292569))))))))) else (if q < 38880671 then (if q < 37547030 then (if q < 36848615 then (if q < 36602983 then (if q < 36402646 then (if q < 36346076 then (if q < 36330970 then (q == 36293212) else (if q < 36337464 then (q == 36330970) else (q == 36337464))) else (if q < 36381154 then (q == 36346076) else (if q < 36402003 then (q == 36381154) else (q == 36402003)))) else (if q < 36448852 then (if q < 36432813 then (q == 36402646) else (if q < 36433456 then (q == 36432813) else (q == 36433456))) else (if q < 36534619 then (q == 36448852) else (if q < 36602317 then (q == 36534619) else (q == 36602317))))) else (if q < 36731061 then (if q < 36695270 then (if q < 36634698 then (q == 36602983) else (if q < 36646082 then (q == 36634698) else (q == 36646082))) else (if q < 36695913 then (q == 36695270) else (if q < 36711685 then (q == 36695913) else (q == 36711685)))) else (if q < 36799547 then (if q < 36731797 then (q == 36731061) else (if q < 36756448 then (q == 36731797) else (q == 36756448))) else (if q < 36816683 then (q == 36799547) else (if q < 36839763 then (q == 36816683) else (q == 36839763)))))) else (if q < 37180348 then (if q < 37042714 then (if q < 36967926 then (if q < 36865150 then (q == 36848615) else (if q < 36960258 then (q == 36865150) else (q == 36960258))) else (if q < 36970148 then (q == 36967926) else (if q < 37040104 then (q == 36970148) else (q == 37040104)))) else (if q < 37121391 then (if q < 37070227 then (q == 37042714) else (if q < 37078926 then (q == 37070227) else (q == 37078926))) else (if q < 37149538 then (q == 37121391) else (if q < 37152148 then (q == 37149538) else (q == 37152148))))) else (if q < 37349852 then (if q < 37221470 then (if q < 37182958 then (q == 37180348) else (if q < 37196387 then (q == 37182958) else (q == 37196387))) else (if q < 37232391 then (q == 37221470) else (if q < 37304957 then (q == 37232391) else (q == 37304957)))) else (if q < 37442805 then (if q < 37393617 then (q == 37349852) else (if q < 37414391 then (q == 37393617) else (q == 37414391))) else (if q < 37445415 then (if q < 37445201 then (q == 37442805) else (q == 37445201)) else (if q < 37479332 then (q == 37445415) else (q == 37479332))))))) else (if q < 38192736 then (if q < 37933465 then (if q < 37824031 then (if q < 37707658 then (if q < 37547082 then (q == 37547030) else (if q < 37596150 then (q == 37547082) else (q == 37596150))) else (if q < 37714818 then (q == 37707658) else (if q < 37717428 then (q == 37714818) else (q == 37717428)))) else (if q < 37854154 then (if q < 37826461 then (q == 37824031) else (if q < 37829071 then (q == 37826461) else (q == 37829071))) else (if q < 37868283 then (q == 37854154) else (if q < 37870893 then (q == 37868283) else (q == 37870893))))) else (if q < 38052492 then (if q < 37979926 then (if q < 37964275 then (q == 37933465) else (if q < 37970972 then (q == 37964275) else (q == 37970972))) else (if q < 37982536 then (q == 37979926) else (if q < 38050900 then (q == 37982536) else (q == 38050900)))) else (if q < 38159602 then (if q < 38054495 then (q == 38052492) else (if q < 38082615 then (q == 38054495) else (q == 38082615))) else (if q < 38161926 then (q == 38159602) else (if q < 38163929 then (q == 38161926) else (q == 38163929)))))) else (if q < 38505963 then (if q < 38415843 then (if q < 38226732 then (if q < 38194739 then (q == 38192736) else (if q < 38204365 then (q == 38194739) else (q == 38204365))) else (if q < 38294565 then (q == 38226732) else (if q < 38313067 then (q == 38294565) else (q == 38313067)))) else (if q < 38464963 then (if q < 38455193 then (q == 38415843) else (if q < 38457196 then (q == 38455193) else (q == 38457196))) else (if q < 38482465 then (q == 38464963) else (if q < 38493132 then (q == 38482465) else (q == 38493132))))) else (if q < 38646597 then (if q < 38615397 then (if q < 38569308 then (q == 38505963) else (if q < 38601689 then (q == 38569308) else (q == 38601689))) else (if q < 38618428 then (q == 38615397) else (if q < 38646207 then (q == 38618428) else (q == 38646207)))) else (if q < 38727206 then (if q < 38669387 then (q == 38646597) else (if q < 38718507 then (q == 38669387) else (q == 38718507))) else (if q < 38802030 then (if q < 38798435 then (q == 38727206) else (q == 38798435)) else (if q < 38815606 then (q == 38802030) else (q == 38815606)))))))) else (if q < 40390191 then (if q < 39814418 then (if q < 39207127 then (if q < 39044067 then (if q < 38927249 then (if q < 38908664 then (q == 38880671) else (if q < 38911464 then (q == 38908664) else (q == 38911464))) else (if q < 38942274 then (q == 38927249) else (if q < 38951900 then (q == 38942274) else (q == 38951900)))) else (if q < 39163378 then (if q < 39066883 then (q == 39044067) else (if q < 39162735 then (q == 39066883) else (q == 39162735))) else (if q < 39176317 then (q == 39163378) else (if q < 39204731 then (q == 39176317) else (q == 39204731))))) else (if q < 39416922 then (if q < 39316843 then (if q < 39271948 then (q == 39207127) else (if q < 39316200 then (q == 39271948) else (q == 39316200))) else (if q < 39381382 then (q == 39316843) else (if q < 39412192 then (q == 39381382) else (q == 39412192)))) else (if q < 39563141 then (if q < 39469584 then (q == 39416922) else (if q < 39494853 then (q == 39469584) else (q == 39494853))) else (if q < 39604822 then (q == 39563141) else (if q < 39674649 then (q == 39604822) else (q == 39674649)))))) else (if q < 40049606 then (if q < 39923852 then (if q < 39910270 then (if q < 39825384 then (q == 39814418) else (if q < 39827994 then (q == 39825384) else (q == 39827994))) else (if q < 39910781 then (q == 39910270) else (if q < 39912880 then (q == 39910781) else (q == 39912880)))) else (if q < 39954662 then (if q < 39930382 then (q == 39923852) else (if q < 39937963 then (q == 39930382) else (q == 39937963))) else (if q < 40019483 then (q == 39954662) else (if q < 40020215 then (q == 40019483) else (q == 40020215))))) else (if q < 40166424 then (if q < 40066345 then (if q < 40051025 then (q == 40049606) else (if q < 40063735 then (q == 40051025) else (q == 40063735))) else (if q < 40128917 then (q == 40066345) else (if q < 40159727 then (q == 40128917) else (q == 40159727)))) else (if q < 40249947 then (if q < 40175123 then (q == 40166424) else (if q < 40217119 then (q == 40175123) else (q == 40217119))) else (if q < 40328588 then (if q < 40313482 then (q == 40249947) else (q == 40313482)) else (if q < 40359381 then (q == 40328588) else (q == 40359381))))))) else (if q < 41174118 then (if q < 40847662 then (if q < 40617210 then (if q < 40510624 then (if q < 40401190 then (q == 40390191) else (if q < 40422184 then (q == 40401190) else (q == 40422184))) else (if q < 40541434 then (q == 40510624) else (if q < 40575529 then (q == 40541434) else (q == 40575529)))) else (if q < 40685498 then (if q < 40652648 then (q == 40617210) else (if q < 40677917 then (q == 40652648) else (q == 40677917))) else (if q < 40694197 then (q == 40685498) else (if q < 40803891 then (q == 40694197) else (q == 40803891))))) else (if q < 41011058 then (if q < 40942770 then (if q < 40922658 then (q == 40847662) else (if q < 40924661 then (q == 40922658) else (q == 40924661))) else (if q < 40947741 then (q == 40942770) else (if q < 40950351 then (q == 40947741) else (q == 40950351)))) else (if q < 41076123 then (if q < 41033874 then (q == 41011058) else (if q < 41052739 then (q == 41033874) else (q == 41052739))) else (if q < 41143308 then (if q < 41078126 then (q == 41076123) else (q == 41078126)) else (if q < 41150692 then (q == 41143308) else (q == 41150692)))))) else (if q < 41578662 then (if q < 41376129 then (if q < 41273301 then (if q < 41260126 then (q == 41174118) else (if q < 41262335 then (q == 41260126) else (q == 41262335))) else (if q < 41290936 then (q == 41273301) else (if q < 41371769 then (q == 41290936) else (q == 41371769)))) else (if q < 41461844 then (if q < 41402579 then (q == 41376129) else (if q < 41436575 then (q == 41402579) else (q == 41436575))) else (if q < 41529594 then (q == 41461844) else (if q < 41553393 then (q == 41529594) else (q == 41553393))))) else (if q < 41800274 then (if q < 41690305 then (if q < 41665036 then (q == 41578662) else (if q < 41672196 then (q == 41665036) else (q == 41672196))) else (if q < 41697886 then (q == 41690305) else (if q < 41781409 then (q == 41697886) else (q == 41781409)))) else (if q < 41890843 then (if q < 41825661 then (q == 41800274) else (if q < 41849107 then (q == 41825661) else (q == 41849107))) else (if q < 41921653 then (if q < 41898227 then (q == 41890843) else (q == 41898227)) else (if q < 41937049 then (q == 41921653) else (q == 41937049)))))))))) else (if q < 48362074 then (if q < 44993570 then (if q < 43455578 then (if q < 42812662 then (if q < 42277077 then (if q < 42065127 then (if q < 42020836 then (if q < 41989351 then (q == 41958541) else (if q < 42007661 then (q == 41989351) else (q == 42007661))) else (if q < 42023446 then (q == 42020836) else (if q < 42038471 then (q == 42023446) else (q == 42038471)))) else (if q < 42142114 then (if q < 42090514 then (q == 42065127) else (if q < 42133415 then (q == 42090514) else (q == 42133415))) else (if q < 42184110 then (q == 42142114) else (if q < 42251808 then (q == 42184110) else (q == 42251808))))) else (if q < 42684584 then (if q < 42395658 then (if q < 42295579 then (q == 42277077) else (if q < 42300928 then (q == 42295579) else (q == 42300928))) else (if q < 42584201 then (q == 42395658) else (if q < 42596642 then (q == 42584201) else (q == 42596642)))) else (if q < 42736886 then (if q < 42701019 then (q == 42684584) else (if q < 42706076 then (q == 42701019) else (q == 42706076))) else (if q < 42780947 then (q == 42736886) else (if q < 42784542 then (q == 42780947) else (q == 42784542)))))) else (if q < 43143193 then (if q < 42934412 then (if q < 42893976 then (if q < 42838049 then (q == 42812662) else (if q < 42889649 then (q == 42838049) else (q == 42889649))) else (if q < 42909761 then (q == 42893976) else (if q < 42924786 then (q == 42909761) else (q == 42924786)))) else (if q < 43043114 then (if q < 42999343 then (q == 42934412) else (if q < 43026579 then (q == 42999343) else (q == 43026579))) else (if q < 43117683 then (q == 43043114) else (if q < 43120113 then (q == 43117683) else (q == 43120113))))) else (if q < 43271356 then (if q < 43227117 then (if q < 43145803 then (q == 43143193) else (if q < 43187243 then (q == 43145803) else (q == 43187243))) else (if q < 43229326 then (q == 43227117) else (if q < 43257927 then (q == 43229326) else (q == 43257927)))) else (if q < 43346144 then (if q < 43273578 then (q == 43271356) else (if q < 43338760 then (q == 43273578) else (q == 43338760))) else (if q < 43399434 then (if q < 43369570 then (q == 43346144) else (q == 43369570)) else (if q < 43424821 then (q == 43399434) else (q == 43424821))))))) else (if q < 44232459 then (if q < 43937174 then (if q < 43748845 then (if q < 43545653 then (if q < 43486388 then (q == 43455578) else (if q < 43520384 then (q == 43486388) else (q == 43520384))) else (if q < 43632027 then (q == 43545653) else (if q < 43657296 then (q == 43632027) else (q == 43657296)))) else (if q < 43865218 then (if q < 43774114 then (q == 43748845) else (if q < 43796930 then (q == 43774114) else (q == 43796930))) else (if q < 43904040 then (q == 43865218) else (if q < 43906364 then (q == 43904040) else (q == 43906364))))) else (if q < 44127461 then (if q < 44020858 then (if q < 43974652 then (q == 43937174) else (if q < 44005462 then (q == 43974652) else (q == 44005462))) else (if q < 44032118 then (q == 44020858) else (if q < 44057505 then (q == 44032118) else (q == 44057505)))) else (if q < 44148936 then (if q < 44130071 then (q == 44127461) else (if q < 44132501 then (q == 44130071) else (q == 44132501))) else (if q < 44174323 then (q == 44148936) else (if q < 44199631 then (q == 44174323) else (q == 44199631)))))) else (if q < 44635160 then (if q < 44285966 then (if q < 44267705 then (if q < 44236895 then (q == 44232459) else (if q < 44239505 then (q == 44236895) else (q == 44239505))) else (if q < 44267919 then (q == 44267705) else (if q < 44270315 then (q == 44267919) else (q == 44270315)))) else (if q < 44530162 then (if q < 44341893 then (q == 44285966) else (if q < 44372703 then (q == 44341893) else (q == 44372703))) else (if q < 44532772 then (q == 44530162) else (if q < 44558041 then (q == 44532772) else (q == 44558041))))) else (if q < 44805040 then (if q < 44719273 then (if q < 44651575 then (q == 44635160) else (if q < 44668010 then (q == 44651575) else (q == 44668010))) else (if q < 44768393 then (q == 44719273) else (if q < 44779653 then (q == 44768393) else (q == 44779653)))) else (if q < 44896471 then (if q < 44872738 then (q == 44805040) else (if q < 44877606 then (q == 44872738) else (q == 44877606))) else (if q < 44979994 then (if q < 44921858 then (q == 44896471) else (q == 44921858)) else (if q < 44987040 then (q == 44979994) else (q == 44987040)))))))) else (if q < 46463157 then (if q < 45873355 then (if q < 45466808 then (if q < 45313135 then (if q < 45120238 then (if q < 45017850 then (q == 44993570) else (if q < 45089428 then (q == 45017850) else (q == 45089428))) else (if q < 45244847 then (q == 45120238) else (if q < 45280307 then (q == 45244847) else (q == 45280307)))) else (if q < 45385091 then (if q < 45354281 then (q == 45313135) else (if q < 45382695 then (q == 45354281) else (q == 45382695))) else (if q < 45422569 then (q == 45385091) else (if q < 45453379 then (q == 45422569) else (q == 45453379))))) else (if q < 45684812 then (if q < 45647548 then (if q < 45575378 then (q == 45466808) else (if q < 45620273 then (q == 45575378) else (q == 45620273))) else (if q < 45654708 then (q == 45647548) else (if q < 45680398 then (q == 45654708) else (q == 45680398)))) else (if q < 45741105 then (if q < 45715622 then (q == 45684812) else (if q < 45715836 then (q == 45715622) else (q == 45715836))) else (if q < 45763921 then (q == 45741105) else (if q < 45808173 then (q == 45763921) else (q == 45808173)))))) else (if q < 46115927 then (if q < 45992382 then (if q < 45978079 then (if q < 45880739 then (q == 45873355) else (if q < 45904165 then (q == 45880739) else (q == 45904165))) else (if q < 45987849 then (q == 45978079) else (if q < 45990173 then (q == 45987849) else (q == 45990173)))) else (if q < 46020983 then (if q < 46003348 then (q == 45992382) else (if q < 46005958 then (q == 46003348) else (q == 46005958))) else (if q < 46099492 then (q == 46020983) else (if q < 46101816 then (q == 46099492) else (q == 46101816))))) else (if q < 46283440 then (if q < 46166622 then (if q < 46132626 then (q == 46115927) else (if q < 46141314 then (q == 46132626) else (q == 46141314))) else (if q < 46216310 then (q == 46166622) else (if q < 46252957 then (q == 46216310) else (q == 46252957)))) else (if q < 46369775 then (if q < 46322913 then (q == 46283440) else (if q < 46325523 then (q == 46322913) else (q == 46325523))) else (if q < 46432347 then (if q < 46395083 then (q == 46369775) else (q == 46395083)) else (if q < 46434957 then (q == 46432347) else (q == 46434957))))))) else (if q < 47352082 then (if q < 46888849 then (if q < 46725614 then (if q < 46667096 then (if q < 46465767 then (q == 46463157) else (if q < 46579154 then (q == 46465767) else (q == 46579154))) else (if q < 46688588 then (q == 46667096) else (if q < 46719398 then (q == 46688588) else (q == 46719398)))) else (if q < 46753493 then (if q < 46728224 then (q == 46725614) else (if q < 46735384 then (q == 46728224) else (q == 46735384))) else (if q < 46820561 then (q == 46753493) else (if q < 46863462 then (q == 46820561) else (q == 46863462))))) else (if q < 47128315 then (if q < 47000237 then (if q < 46981855 then (q == 46888849) else (if q < 46997627 then (q == 46981855) else (q == 46997627))) else (if q < 47102625 then (q == 47000237) else (if q < 47125705 then (q == 47102625) else (q == 47125705)))) else (if q < 47211838 then (if q < 47151092 then (q == 47128315) else (if q < 47153702 then (q == 47151092) else (q == 47153702))) else (if q < 47321272 then (if q < 47256090 then (q == 47211838) else (q == 47256090)) else (if q < 47328656 then (q == 47321272) else (q == 47328656)))))) else (if q < 47959373 then (if q < 47765274 then (if q < 47614539 then (if q < 47438090 then (q == 47352082) else (if q < 47468900 then (q == 47438090) else (q == 47468900))) else (if q < 47731357 then (q == 47614539) else (if q < 47747772 then (q == 47731357) else (q == 47747772)))) else (if q < 47875850 then (if q < 47847730 then (q == 47765274) else (if q < 47850160 then (q == 47847730) else (q == 47850160))) else (if q < 47901237 then (q == 47875850) else (if q < 47957164 then (q == 47901237) else (q == 47957164))))) else (if q < 48115013 then (if q < 48068807 then (if q < 47987974 then (q == 47959373) else (if q < 48003625 then (q == 47987974) else (q == 48003625))) else (if q < 48076191 then (q == 48068807) else (if q < 48099617 then (q == 48076191) else (q == 48099617)))) else (if q < 48216435 then (if q < 48183301 then (q == 48115013) else (if q < 48185625 then (q == 48183301) else (q == 48185625))) else (if q < 48268478 then (if q < 48250431 then (q == 48216435) else (q == 48250431)) else (if q < 48336766 then (q == 48268478) else (q == 48336766))))))))) else (if q < 54665504 then (if q < 50946357 then (if q < 49602785 then (if q < 49000362 then (if q < 48787552 then (if q < 48599009 then (if q < 48445544 then (q == 48362074) else (if q < 48478892 then (q == 48445544) else (q == 48478892))) else (if q < 48634087 then (q == 48599009) else (if q < 48750905 then (q == 48634087) else (q == 48750905)))) else (if q < 48887631 then (if q < 48860118 then (q == 48787552) else (if q < 48862548 then (q == 48860118) else (q == 48862548))) else (if q < 48904370 then (q == 48887631) else (if q < 48969552 then (q == 48904370) else (q == 48969552))))) else (if q < 49295647 then (if q < 49195689 then (if q < 49016013 then (q == 49000362) else (if q < 49193079 then (q == 49016013) else (q == 49193079))) else (if q < 49213191 then (q == 49195689) else (if q < 49262819 then (q == 49213191) else (q == 49262819)))) else (if q < 49405081 then (if q < 49346544 then (q == 49295647) else (if q < 49349154 then (q == 49346544) else (q == 49349154))) else (if q < 49435891 then (q == 49405081) else (if q < 49449320 then (q == 49435891) else (q == 49449320)))))) else (if q < 50335548 then (if q < 50152616 then (if q < 49960726 then (if q < 49698348 then (q == 49602785) else (if q < 49849083 then (q == 49698348) else (q == 49849083))) else (if q < 50043182 then (q == 49960726) else (if q < 50082004 then (q == 50043182) else (q == 50082004)))) else (if q < 50235469 then (if q < 50183426 then (q == 50152616) else (if q < 50198822 then (q == 50183426) else (q == 50198822))) else (if q < 50305425 then (q == 50235469) else (if q < 50308035 then (q == 50305425) else (q == 50308035))))) else (if q < 50448279 then (if q < 50417469 then (if q < 50352287 then (q == 50335548) else (if q < 50414859 then (q == 50352287) else (q == 50414859))) else (if q < 50445669 then (q == 50417469) else (if q < 50445883 then (q == 50445669) else (q == 50445883)))) else (if q < 50717896 then (if q < 50708126 then (q == 50448279) else (if q < 50710736 then (q == 50708126) else (q == 50710736))) else (if q < 50861471 then (if q < 50829539 then (q == 50717896) else (q == 50829539)) else (if q < 50871361 then (q == 50861471) else (q == 50871361))))))) else (if q < 53056923 then (if q < 51983828 then (if q < 51165004 then (if q < 51055570 then (if q < 50971440 then (q == 50946357) else (if q < 50983004 then (q == 50971440) else (q == 50983004))) else (if q < 51083083 then (q == 51055570) else (if q < 51099822 then (q == 51083083) else (q == 51099822)))) else (if q < 51458271 then (if q < 51195814 then (q == 51165004) else (if q < 51297000 then (q == 51195814) else (q == 51297000))) else (if q < 51730284 then (q == 51458271) else (if q < 51883749 then (q == 51730284) else (q == 51883749))))) else (if q < 52309388 then (if q < 52165813 then (if q < 52044535 then (q == 51983828) else (if q < 52067351 then (q == 52044535) else (q == 52067351))) else (if q < 52176785 then (q == 52165813) else (if q < 52207595 then (q == 52176785) else (q == 52207595)))) else (if q < 52470052 then (if q < 52319278 then (q == 52309388) else (if q < 52419357 then (q == 52319278) else (q == 52419357))) else (if q < 52828462 then (q == 52470052) else (if q < 52913348 then (q == 52828462) else (q == 52913348)))))) else (if q < 53925736 then (if q < 53331666 then (if q < 53175591 then (if q < 53066813 then (q == 53056923) else (if q < 53166892 then (q == 53066813) else (q == 53166892))) else (if q < 53178201 then (q == 53175591) else (if q < 53329056 then (q == 53178201) else (q == 53329056)))) else (if q < 53624702 then (if q < 53431745 then (q == 53331666) else (if q < 53515268 then (q == 53431745) else (q == 53515268))) else (if q < 53655512 then (q == 53624702) else (if q < 53917969 then (q == 53655512) else (q == 53917969))))) else (if q < 54260594 then (if q < 54079201 then (if q < 53943238 then (q == 53925736) else (if q < 53950819 then (q == 53943238) else (q == 53950819))) else (if q < 54151160 then (q == 54079201) else (if q < 54179280 then (q == 54151160) else (q == 54179280)))) else (if q < 54291404 then (if q < 54262803 then (q == 54260594) else (if q < 54276379 then (q == 54262803) else (q == 54276379))) else (if q < 54403047 then (if q < 54372237 then (q == 54291404) else (q == 54372237)) else (if q < 54553861 then (q == 54403047) else (q == 54553861)))))))) else (if q < 58648016 then (if q < 56751709 then (if q < 55739321 then (if q < 55272982 then (if q < 55065595 then (if q < 54937517 then (q == 54665504) else (if q < 55023914 then (q == 54937517) else (q == 55023914))) else (if q < 55090982 then (q == 55065595) else (if q < 55163548 then (q == 55090982) else (q == 55163548)))) else (if q < 55566249 then (if q < 55303792 then (q == 55272982) else (if q < 55398736 then (q == 55303792) else (q == 55398736))) else (if q < 55599077 then (q == 55566249) else (if q < 55708511 then (q == 55599077) else (q == 55708511))))) else (if q < 56456046 then (if q < 56146271 then (if q < 56001778 then (q == 55739321) else (if q < 56027047 then (q == 56001778) else (q == 56027047))) else (if q < 56346612 then (q == 56146271) else (if q < 56385434 then (q == 56346612) else (q == 56385434)))) else (if q < 56611465 then (if q < 56486856 then (q == 56456046) else (if q < 56538899 then (q == 56486856) else (q == 56538899))) else (if q < 56720899 then (q == 56611465) else (if q < 56749313 then (q == 56720899) else (q == 56749313)))))) else (if q < 57468434 then (if q < 57149404 then (if q < 57039435 then (if q < 57014166 then (q == 56751709) else (if q < 57021326 then (q == 57014166) else (q == 57021326))) else (if q < 57130539 then (q == 57039435) else (if q < 57132969 then (q == 57130539) else (q == 57132969)))) else (if q < 57270783 then (if q < 57174791 then (q == 57149404) else (if q < 57239973 then (q == 57174791) else (q == 57239973))) else (if q < 57286434 then (q == 57270783) else (if q < 57359000 then (q == 57286434) else (q == 57359000))))) else (if q < 58187179 then (if q < 57761701 then (if q < 57499244 then (q == 57468434) else (if q < 57533240 then (q == 57499244) else (q == 57533240))) else (if q < 58033714 then (q == 57761701) else (if q < 58161792 then (q == 58033714) else (q == 58161792)))) else (if q < 58385559 then (if q < 58245315 then (q == 58187179) else (if q < 58354749 then (q == 58245315) else (q == 58354749))) else (if q < 58578456 then (if q < 58469243 then (q == 58385559) else (q == 58469243)) else (if q < 58622708 then (q == 58578456) else (q == 58622708))))))) else (if q < 61448622 then (if q < 59728692 then (if q < 59325991 then (if q < 58981157 then (if q < 58687890 then (q == 58648016) else (if q < 58718700 then (q == 58687890) else (q == 58718700))) else (if q < 59006426 then (q == 58981157) else (if q < 59216778 then (q == 59006426) else (q == 59216778)))) else (if q < 59466235 then (if q < 59370243 then (q == 59325991) else (if q < 59435425 then (q == 59370243) else (q == 59435425))) else (if q < 59481631 then (q == 59466235) else (if q < 59635096 then (q == 59481631) else (q == 59635096))))) else (if q < 60382631 then (if q < 60154170 then (if q < 60000705 then (q == 59728692) else (if q < 60128783 then (q == 60000705) else (q == 60128783))) else (if q < 60229166 then (q == 60154170) else (if q < 60329124 then (q == 60229166) else (q == 60329124)))) else (if q < 60731825 then (if q < 60438558 then (q == 60382631) else (if q < 60469368 then (q == 60438558) else (q == 60469368))) else (if q < 61268946 then (if q < 61115481 then (q == 60731825) else (q == 61115481)) else (if q < 61341512 then (q == 61268946) else (q == 61341512)))))) else (if q < 63711204 then (if q < 62349622 then (if q < 61602087 then (if q < 61450946 then (q == 61448622) else (if q < 61481756 then (q == 61450946) else (q == 61481756))) else (if q < 61744213 then (q == 61602087) else (if q < 62196157 then (q == 61744213) else (q == 62196157)))) else (if q < 63352755 then (if q < 63199290 then (q == 62349622) else (if q < 63308503 then (q == 63199290) else (q == 63308503))) else (if q < 63417937 then (q == 63352755) else (if q < 63448747 then (q == 63417937) else (q == 63448747))))) else (if q < 66432213 then (if q < 65309856 then (if q < 64211678 then (q == 63711204) else (if q < 64365143 then (q == 64211678) else (q == 64365143))) else (if q < 66178669 then (q == 65309856) else (if q < 66332134 then (q == 66178669) else (q == 66332134)))) else (if q < 69752177 then (if q < 69611933 then (q == 66432213) else (if q < 69721367 then (q == 69611933) else (q == 69721367))) else (if q < 72482099 then (if q < 70014634 then (q == 69752177) else (q == 70014634)) else (if q < 72635564 then (q == 72482099) else (q == 72635564)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 239061468 32617290 hit4) (upCost.drop 0) 4 58068923 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 33) 3 72635564 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 33) 2 50246275 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 32) 3 72635564 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 33) 3 72635564 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 33) 3 72635564 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 32) 2 50268194 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 31) 3 72635564 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 32) 3 72635564 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 32) 3 72635564 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 31) 2 50280638 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 30) 3 72635564 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 31) 3 72635564 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 31) 3 72635564 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 30) 2 50324604 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 29) 3 72635564 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 30) 3 72635564 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 30) 3 72635564 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 29) 2 50360055 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 28) 3 72635564 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 29) 3 72635564 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 29) 3 72635564 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 28) 2 50423738 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 27) 3 72635564 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 28) 3 72635564 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 28) 3 72635564 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 27) 2 50531184 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 26) 3 72635564 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 27) 3 72635564 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 27) 3 72635564 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 26) 2 50595897 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 25) 3 72635564 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 26) 3 72635564 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 26) 3 72635564 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 25) 2 50631274 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 24) 3 72635564 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 25) 3 72635564 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 25) 3 72635564 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 24) 2 50708477 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 23) 3 72635564 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 24) 3 72635564 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 24) 3 72635564 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 23) 2 50750471 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 22) 3 72635564 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 23) 3 72635564 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 23) 3 72635564 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 22) 2 50841676 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 21) 3 72635564 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 22) 3 72635564 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 22) 3 72635564 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 21) 2 51246248 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 20) 3 72635564 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 21) 3 72635564 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 21) 3 72635564 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 20) 2 51389395 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 19) 3 72635564 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 20) 3 72635564 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 20) 3 72635564 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 19) 2 51630126 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 18) 3 72635564 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 19) 3 72635564 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 19) 3 72635564 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 18) 2 51717733 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 17) 3 72635564 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 18) 3 72635564 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 18) 3 72635564 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 17) 2 52215997 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 16) 3 72635564 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 17) 3 72635564 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 17) 3 72635564 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 16) 2 52328502 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 15) 3 72635564 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 16) 3 72635564 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 16) 3 72635564 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 15) 2 52693867 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 14) 3 72635564 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 15) 3 72635564 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 15) 3 72635564 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 14) 2 53103611 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 13) 3 72635564 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 3 72635564 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 3 72635564 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 14) 2 53403130 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 14) 1 33871177 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 13) 2 53403130 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 53403130 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 53403130 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 12) 3 72635564 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 3 72635564 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 3 72635564 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 14) 2 53894583 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 14) 1 34362630 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 13) 2 53894583 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 53894583 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 53894583 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 13) 1 34662149 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 12) 2 53894583 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 53894583 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 53894583 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 11) 3 72635564 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 3 72635564 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 3 72635564 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 14) 2 54439919 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 14) 1 34907966 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 13) 2 54439919 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 54439919 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 54439919 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 13) 1 35207485 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 12) 2 54439919 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 54439919 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 54439919 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 12) 1 35698938 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 11) 2 54439919 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 54439919 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 54439919 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 10) 3 72635564 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 3 72635564 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 3 72635564 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 14) 2 54634325 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 14) 1 35102372 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 13) 2 54634325 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 54634325 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 54634325 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 13) 1 35401891 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 12) 2 54634325 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 54634325 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 54634325 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 12) 1 35893344 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 11) 2 54634325 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 54634325 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 54634325 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 11) 1 36438680 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 10) 2 54634325 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 54634325 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 54634325 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 9) 3 72635564 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 3 72635564 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 3 72635564 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 14) 2 55707576 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 14) 1 36175623 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 13) 2 55707576 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 55707576 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 55707576 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 13) 1 36475142 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 12) 2 55707576 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 55707576 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 55707576 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 12) 1 36966595 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 11) 2 55707576 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 55707576 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 55707576 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 11) 1 37511931 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 10) 2 55707576 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 55707576 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 55707576 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 10) 1 37706337 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 9) 2 55707576 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 55707576 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 55707576 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 8) 3 72635564 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 3 72635564 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 3 72635564 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 14) 2 55943512 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 14) 1 36411559 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 13) 2 55943512 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 55943512 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 55943512 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 13) 1 36711078 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 12) 2 55943512 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 55943512 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 55943512 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 12) 1 37202531 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 11) 2 55943512 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 55943512 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 55943512 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 11) 1 37747867 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 10) 2 55943512 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 55943512 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 55943512 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 10) 1 37942273 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 9) 2 55943512 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 55943512 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 55943512 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 9) 1 39015524 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 8) 2 55943512 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 55943512 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 55943512 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 7) 3 72635564 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 3 72635564 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 3 72635564 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 14) 2 56437889 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 14) 1 36905936 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 13) 2 56437889 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 56437889 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 56437889 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 13) 1 37205455 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 12) 2 56437889 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 56437889 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 56437889 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 12) 1 37696908 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 11) 2 56437889 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 56437889 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 56437889 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 11) 1 38242244 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 10) 2 56437889 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 56437889 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 56437889 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 10) 1 38436650 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 9) 2 56437889 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 56437889 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 56437889 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 9) 1 39509901 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 8) 2 56437889 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 56437889 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 56437889 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 8) 1 39745837 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 7) 2 56437889 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 56437889 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 56437889 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 6) 3 72635564 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 3 72635564 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 3 72635564 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 14) 2 56696642 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 14) 1 37164689 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 13) 2 56696642 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 56696642 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 56696642 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 13) 1 37464208 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 12) 2 56696642 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 56696642 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 56696642 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 12) 1 37955661 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 11) 2 56696642 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 56696642 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 56696642 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 11) 1 38500997 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 10) 2 56696642 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 56696642 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 56696642 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 10) 1 38695403 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 9) 2 56696642 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 56696642 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 56696642 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 9) 1 39768654 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 8) 2 56696642 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 56696642 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 56696642 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 8) 1 40004590 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 7) 2 56696642 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 56696642 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 56696642 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 7) 1 40498967 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 6) 2 56696642 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 56696642 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 56696642 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 5) 3 72635564 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 3 72635564 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 3 72635564 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 14) 2 58421143 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 14) 1 38889190 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 13) 2 58421143 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 58421143 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 58421143 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 13) 1 39188709 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 12) 2 58421143 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 58421143 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 58421143 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 12) 1 39680162 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 11) 2 58421143 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 58421143 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 58421143 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 11) 1 40225498 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 10) 2 58421143 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 58421143 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 58421143 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 10) 1 40419904 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 9) 2 58421143 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 58421143 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 58421143 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 9) 1 41493155 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 8) 2 58421143 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 58421143 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 58421143 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 8) 1 41729091 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 7) 2 58421143 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 58421143 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 58421143 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 7) 1 42223468 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 6) 2 58421143 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 58421143 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 58421143 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 6) 1 42482221 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 5) 2 58421143 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 58421143 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 58421143 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 4) 3 72635564 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 3 72635564 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 3 72635564 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 14) 2 60466368 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 14) 1 40934415 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 13) 2 60466368 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 60466368 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 60466368 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 13) 1 41233934 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 12) 2 60466368 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 60466368 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 60466368 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 12) 1 41725387 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 11) 2 60466368 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 60466368 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 60466368 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 11) 1 42270723 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 10) 2 60466368 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 60466368 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 60466368 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 10) 1 42465129 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 9) 2 60466368 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 60466368 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 60466368 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 9) 1 43538380 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 8) 2 60466368 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 60466368 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 60466368 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 8) 1 43774316 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 7) 2 60466368 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 60466368 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 60466368 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 7) 1 44268693 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 6) 2 60466368 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 60466368 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 60466368 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 6) 1 44527446 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 5) 2 60466368 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 60466368 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 60466368 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 5) 1 46251947 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 4) 2 60466368 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 60466368 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 60466368 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 3) 3 72635564 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 3 72635564 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 3 72635564 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 14) 2 61225803 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 14) 1 41693850 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 13) 2 61225803 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 61225803 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 61225803 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 13) 1 41993369 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 12) 2 61225803 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 61225803 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 61225803 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 12) 1 42484822 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 11) 2 61225803 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 61225803 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 61225803 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 11) 1 43030158 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 10) 2 61225803 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 61225803 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 61225803 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 10) 1 43224564 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 9) 2 61225803 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 61225803 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 61225803 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 9) 1 44297815 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 8) 2 61225803 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 61225803 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 61225803 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 8) 1 44533751 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 7) 2 61225803 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 61225803 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 61225803 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 7) 1 45028128 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 6) 2 61225803 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 61225803 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 61225803 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 6) 1 45286881 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 5) 2 61225803 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 61225803 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 61225803 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 5) 1 47011382 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 4) 2 61225803 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 61225803 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 61225803 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 4) 1 49056607 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 3) 2 61225803 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 61225803 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 61225803 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 2) 3 72635564 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 3 72635564 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 3 72635564 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 14) 2 61620889 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 14) 1 42088936 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 13) 2 61620889 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 61620889 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 13) 1 42388455 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 12) 2 61620889 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 61620889 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 12) 1 42879908 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 11) 2 61620889 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 61620889 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 11) 1 43425244 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 10) 2 61620889 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 61620889 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 10) 1 43619650 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 9) 2 61620889 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 61620889 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 9) 1 44692901 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 8) 2 61620889 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 61620889 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 8) 1 44928837 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 7) 2 61620889 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 61620889 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 7) 1 45423214 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 6) 2 61620889 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 61620889 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 6) 1 45681967 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 5) 2 61620889 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 61620889 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 5) 1 47406468 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 4) 2 61620889 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 61620889 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 4) 1 49451693 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 3) 2 61620889 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 61620889 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 3) 1 50211128 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 2) 2 61620889 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 61620889 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 61620889 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 1) 3 72635564 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 3 72635564 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 3 72635564 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 14) 2 62442710 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 14) 1 42910757 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 13) 2 62442710 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 62442710 10192854
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 13) 1 43210276 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 12) 2 62442710 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 62442710 10192854
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 12) 1 43701729 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 11) 2 62442710 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 62442710 10192854
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 11) 1 44247065 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 10) 2 62442710 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 62442710 10192854
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 10) 1 44441471 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 9) 2 62442710 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 62442710 10192854
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 9) 1 45514722 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 8) 2 62442710 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 62442710 10192854
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 8) 1 45750658 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 7) 2 62442710 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 62442710 10192854
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 7) 1 46245035 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 6) 2 62442710 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 62442710 10192854
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 6) 1 46503788 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 5) 2 62442710 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 62442710 10192854
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 5) 1 48228289 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 4) 2 62442710 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 62442710 10192854
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 4) 1 50273514 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 3) 2 62442710 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 62442710 10192854
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 3) 1 51032949 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 2) 2 62442710 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 62442710 10192854
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 2) 1 51428035 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 1) 2 62442710 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 62442710 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 62442710 10192854
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 72635564 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 3 72635564 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 3 72635564 0
    (by decide) (by decide) down4Chunk220 down4Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239061468 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239061468 90686213 3 4 32617290 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 3 11409761 32617290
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := SparseExchangePoints.answer
