import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 249292987+80454694 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 27162098 then (if q < 21752443 then (if q < 19474089 then (if q < 18319439 then (if q < 17707142 then (if q < 17481680 then (if q < 17353763 then (if q < 17338112 then (if q < 17307302 then (if q < 17307051 then (q == 17299514) else (q == 17307051)) else (if q < 17309447 then (q == 17307302) else (q == 17309447))) else (if q < 17350401 then (if q < 17340932 then (q == 17338112) else (q == 17340932)) else (if q < 17350822 then (q == 17350401) else (q == 17350822)))) else (if q < 17426329 then (if q < 17381211 then (if q < 17371097 then (q == 17353763) else (q == 17371097)) else (if q < 17381601 then (q == 17381211) else (q == 17381601))) else (if q < 17450901 then (if q < 17445930 then (q == 17426329) else (q == 17445930)) else (if q < 17453511 then (q == 17450901) else (if q < 17462210 then (q == 17453511) else (q == 17462210)))))) else (if q < 17597173 then (if q < 17537034 then (if q < 17533439 then (if q < 17524562 then (q == 17481680) else (q == 17524562)) else (if q < 17535763 then (q == 17533439) else (q == 17535763))) else (if q < 17571527 then (if q < 17566573 then (q == 17537034) else (q == 17566573)) else (if q < 17571904 then (q == 17571527) else (q == 17571904)))) else (if q < 17646468 then (if q < 17615675 then (if q < 17600569 then (q == 17597173) else (q == 17600569)) else (if q < 17643668 then (q == 17615675) else (q == 17643668))) else (if q < 17686904 then (if q < 17677278 then (q == 17646468) else (q == 17677278)) else (if q < 17690707 then (q == 17686904) else (if q < 17699605 then (q == 17690707) else (q == 17699605))))))) else (if q < 18026172 then (if q < 17844172 then (if q < 17794403 then (if q < 17724992 then (if q < 17715754 then (q == 17707142) else (q == 17715754)) else (if q < 17776461 then (q == 17724992) else (q == 17776461))) else (if q < 17818785 then (if q < 17799277 then (q == 17794403) else (q == 17799277)) else (if q < 17829030 then (q == 17818785) else (q == 17829030)))) else (if q < 17939521 then (if q < 17908711 then (if q < 17879289 then (q == 17844172) else (q == 17879289)) else (if q < 17916738 then (q == 17908711) else (q == 17916738))) else (if q < 17965004 then (if q < 17939735 then (q == 17939521) else (q == 17939735)) else (if q < 17975671 then (q == 17965004) else (if q < 17988502 then (q == 17975671) else (q == 17988502)))))) else (if q < 18144142 then (if q < 18097936 then (if q < 18032754 then (if q < 18032702 then (q == 18026172) else (q == 18032702)) else (if q < 18056982 then (q == 18032754) else (q == 18056982))) else (if q < 18128746 then (if q < 18101043 then (q == 18097936) else (q == 18101043)) else (if q < 18129136 then (q == 18128746) else (q == 18129136)))) else (if q < 18227247 then (if q < 18201978 then (if q < 18151926 then (q == 18144142) else (q == 18151926)) else (if q < 18209745 then (q == 18201978) else (q == 18209745))) else (if q < 18229857 then (if q < 18229215 then (q == 18227247) else (q == 18229215)) else (if q < 18254508 then (q == 18229857) else (if q < 18297607 then (q == 18254508) else (q == 18297607)))))))) else (if q < 18912487 then (if q < 18656246 then (if q < 18492511 then (if q < 18391203 then (if q < 18352267 then (if q < 18339826 then (q == 18319439) else (q == 18339826)) else (if q < 18363210 then (q == 18352267) else (q == 18363210))) else (if q < 18461701 then (if q < 18440209 then (q == 18391203) else (q == 18440209)) else (if q < 18463289 then (q == 18461701) else (q == 18463289)))) else (if q < 18560388 then (if q < 18546812 then (if q < 18536572 then (q == 18492511) else (q == 18536572)) else (if q < 18549422 then (q == 18546812) else (q == 18549422))) else (if q < 18593674 then (if q < 18568287 then (q == 18560388) else (q == 18568287)) else (if q < 18645274 then (q == 18593674) else (if q < 18645785 then (q == 18645274) else (q == 18645785)))))) else (if q < 18755219 then (if q < 18689666 then (if q < 18663216 then (if q < 18658856 then (q == 18656246) else (q == 18658856)) else (if q < 18687056 then (q == 18663216) else (q == 18687056))) else (if q < 18719530 then (if q < 18690037 then (q == 18689666) else (q == 18690037)) else (if q < 18754968 then (q == 18719530) else (q == 18754968)))) else (if q < 18798739 then (if q < 18786029 then (if q < 18780237 then (q == 18755219) else (q == 18780237)) else (if q < 18788849 then (q == 18786029) else (q == 18788849))) else (if q < 18816681 then (if q < 18803053 then (q == 18798739) else (q == 18803053)) else (if q < 18891677 then (q == 18816681) else (if q < 18898818 then (q == 18891677) else (q == 18898818))))))) else (if q < 19199221 then (if q < 19045090 then (if q < 18952123 then (if q < 18943297 then (if q < 18916760 then (q == 18912487) else (q == 18916760)) else (if q < 18949513 then (q == 18943297) else (q == 18949513))) else (if q < 19019444 then (if q < 18977392 then (q == 18952123) else (q == 18977392)) else (if q < 19026981 then (q == 19019444) else (q == 19026981)))) else (if q < 19136194 then (if q < 19048486 then (if q < 19045142 then (q == 19045090) else (q == 19045142)) else (if q < 19087361 then (q == 19048486) else (q == 19087361))) else (if q < 19155059 then (if q < 19138624 then (q == 19136194) else (q == 19138624)) else (if q < 19172909 then (q == 19155059) else (if q < 19180446 then (q == 19172909) else (q == 19180446)))))) else (if q < 19307923 then (if q < 19245628 then (if q < 19213483 then (if q < 19205754 then (q == 19199221) else (q == 19205754)) else (if q < 19242320 then (q == 19213483) else (q == 19242320))) else (if q < 19284107 then (if q < 19276438 then (q == 19245628) else (q == 19276438)) else (if q < 19292089 then (q == 19284107) else (q == 19292089)))) else (if q < 19353727 then (if q < 19349604 then (if q < 19322917 then (q == 19307923) else (q == 19322917)) else (if q < 19352214 then (q == 19349604) else (q == 19352214))) else (if q < 19393320 then (if q < 19364655 then (q == 19353727) else (q == 19364655)) else (if q < 19412921 then (q == 19393320) else (if q < 19437572 then (q == 19412921) else (q == 19437572))))))))) else (if q < 20653671 then (if q < 20039369 then (if q < 19774516 then (if q < 19616184 then (if q < 19538895 then (if q < 19504899 then (if q < 19502754 then (q == 19474089) else (q == 19502754)) else (if q < 19533564 then (q == 19504899) else (q == 19533564))) else (if q < 19552555 then (if q < 19548960 then (q == 19538895) else (q == 19548960)) else (if q < 19564164 then (q == 19552555) else (q == 19564164)))) else (if q < 19682745 then (if q < 19661989 then (if q < 19657662 then (q == 19616184) else (q == 19657662)) else (if q < 19675164 then (q == 19661989) else (q == 19675164))) else (if q < 19702425 then (if q < 19692799 then (q == 19682745) else (q == 19692799)) else (if q < 19766979 then (q == 19702425) else (if q < 19767356 then (q == 19766979) else (q == 19767356)))))) else (if q < 19920444 then (if q < 19883086 then (if q < 19796021 then (if q < 19792625 then (q == 19774516) else (q == 19792625)) else (if q < 19811127 then (q == 19796021) else (q == 19811127))) else (if q < 19902594 then (if q < 19883729 then (q == 19883086) else (q == 19883729)) else (if q < 19911206 then (q == 19902594) else (q == 19911206)))) else (if q < 19992520 then (if q < 19955256 then (if q < 19927981 then (q == 19920444) else (q == 19927981)) else (if q < 19989855 then (q == 19955256) else (q == 19989855))) else (if q < 19994729 then (if q < 19993163 then (q == 19992520) else (q == 19993163)) else (if q < 20023330 then (q == 19994729) else (if q < 20023973 then (q == 20023330) else (q == 20023973))))))) else (if q < 20321578 then (if q < 20221499 then (if q < 20111133 then (if q < 20099749 then (if q < 20068034 then (q == 20039369) else (q == 20068034)) else (if q < 20104163 then (q == 20099749) else (q == 20104163))) else (if q < 20167447 then (if q < 20134973 then (q == 20111133) else (q == 20134973)) else (if q < 20192834 then (q == 20167447) else (q == 20192834)))) else (if q < 20286430 then (if q < 20264598 then (if q < 20250970 then (q == 20221499) else (q == 20250970)) else (if q < 20285787 then (q == 20264598) else (q == 20285787))) else (if q < 20300090 then (if q < 20296495 then (q == 20286430) else (q == 20296495)) else (if q < 20311056 then (q == 20300090) else (if q < 20313666 then (q == 20311056) else (q == 20313666)))))) else (if q < 20425309 then (if q < 20397430 then (if q < 20364677 then (if q < 20360404 then (q == 20321578) else (q == 20360404)) else (if q < 20391214 then (q == 20364677) else (q == 20391214))) else (if q < 20409524 then (if q < 20407200 then (q == 20397430) else (q == 20407200)) else (if q < 20422699 then (q == 20409524) else (q == 20422699)))) else (if q < 20535278 then (if q < 20440334 then (if q < 20430280 then (q == 20425309) else (q == 20430280)) else (if q < 20449960 then (q == 20440334) else (q == 20449960))) else (if q < 20630621 then (if q < 20560665 then (q == 20535278) else (q == 20560665)) else (if q < 20633231 then (q == 20630621) else (if q < 20647138 then (q == 20633231) else (q == 20647138)))))))) else (if q < 21089370 then (if q < 20886862 then (if q < 20770834 then (if q < 20702791 then (if q < 20669443 then (if q < 20661400 then (q == 20653671) else (q == 20661400)) else (if q < 20686521 then (q == 20669443) else (q == 20686521))) else (if q < 20742665 then (if q < 20740055 then (q == 20702791) else (q == 20740055)) else (if q < 20755840 then (q == 20742665) else (q == 20755840)))) else (if q < 20797521 then (if q < 20773475 then (if q < 20770865 then (q == 20770834) else (q == 20770865)) else (if q < 20786904 then (q == 20773475) else (q == 20786904))) else (if q < 20822908 then (if q < 20801644 then (q == 20797521) else (q == 20801644)) else (if q < 20858668 then (q == 20822908) else (if q < 20879325 then (q == 20858668) else (q == 20879325)))))) else (if q < 21012081 then (if q < 20988759 then (if q < 20914982 then (if q < 20895474 then (q == 20886862) else (q == 20895474)) else (if q < 20940369 then (q == 20914982) else (q == 20940369))) else (if q < 20998505 then (if q < 20996296 then (q == 20988759) else (q == 20996296)) else (if q < 21004908 then (q == 20998505) else (q == 21004908)))) else (if q < 21033322 then (if q < 21019569 then (if q < 21012133 then (q == 21012081) else (q == 21012133)) else (if q < 21027106 then (q == 21019569) else (q == 21027106))) else (if q < 21035932 then (if q < 21035718 then (q == 21033322) else (q == 21035718)) else (if q < 21061201 then (q == 21035932) else (if q < 21064101 then (q == 21061201) else (q == 21064101))))))) else (if q < 21436023 then (if q < 21323444 then (if q < 21222433 then (if q < 21112212 then (if q < 21107939 then (q == 21089370) else (q == 21107939)) else (if q < 21138749 then (q == 21112212) else (q == 21138749))) else (if q < 21289563 then (if q < 21282026 then (q == 21222433) else (q == 21282026)) else (if q < 21298175 then (q == 21289563) else (q == 21298175)))) else (if q < 21401206 then (if q < 21375898 then (if q < 21331646 then (q == 21323444) else (q == 21331646)) else (if q < 21394673 then (q == 21375898) else (q == 21394673))) else (if q < 21416978 then (if q < 21408935 then (q == 21401206) else (q == 21408935)) else (if q < 21419588 then (q == 21416978) else (if q < 21433413 then (q == 21419588) else (q == 21433413)))))) else (if q < 21570443 then (if q < 21518369 then (if q < 21471890 then (if q < 21441080 then (q == 21436023) else (q == 21441080)) else (if q < 21515951 then (q == 21471890) else (q == 21515951))) else (if q < 21545056 then (if q < 21519546 then (q == 21518369) else (q == 21519546)) else (if q < 21547666 then (q == 21545056) else (if q < 21549179 then (q == 21547666) else (q == 21549179))))) else (if q < 21659790 then (if q < 21628980 then (if q < 21573053 then (q == 21570443) else (q == 21573053)) else (if q < 21643009 then (q == 21628980) else (q == 21643009))) else (if q < 21673219 then (if q < 21669416 then (q == 21659790) else (q == 21669416)) else (if q < 21734347 then (q == 21673219) else (if q < 21748007 then (q == 21734347) else (q == 21748007)))))))))) else (if q < 24234946 then (if q < 23002709 then (if q < 22376515 then (if q < 22083649 then (if q < 21878197 then (if q < 21783253 then (if q < 21759616 then (if q < 21758973 then (q == 21752443) else (q == 21758973)) else (if q < 21769495 then (q == 21759616) else (q == 21769495))) else (if q < 21826684 then (if q < 21811636 then (q == 21783253) else (q == 21811636)) else (if q < 21857441 then (q == 21826684) else (q == 21857441)))) else (if q < 22006360 then (if q < 21899250 then (if q < 21888251 then (q == 21878197) else (q == 21888251)) else (if q < 21922247 then (q == 21899250) else (q == 21922247))) else (if q < 22039494 then (if q < 22008684 then (q == 22006360) else (q == 22008684)) else (if q < 22045710 then (q == 22039494) else (if q < 22078538 then (q == 22045710) else (q == 22078538)))))) else (if q < 22211727 then (if q < 22159825 then (if q < 22134438 then (if q < 22096480 then (q == 22083649) else (q == 22096480)) else (if q < 22150708 then (q == 22134438) else (q == 22150708))) else (if q < 22187972 then (if q < 22183558 then (q == 22159825) else (q == 22183558)) else (if q < 22205914 then (q == 22187972) else (q == 22205914)))) else (if q < 22237114 then (if q < 22234821 then (if q < 22218782 then (q == 22211727) else (q == 22218782)) else (if q < 22236724 then (q == 22234821) else (q == 22236724))) else (if q < 22267081 then (if q < 22263486 then (q == 22237114) else (q == 22263486)) else (if q < 22301951 then (q == 22267081) else (if q < 22334779 then (q == 22301951) else (q == 22334779))))))) else (if q < 22641368 then (if q < 22481239 then (if q < 22422721 then (if q < 22407325 then (if q < 22388286 then (q == 22376515) else (q == 22388286)) else (if q < 22416951 then (q == 22407325) else (q == 22416951))) else (if q < 22445801 then (if q < 22444213 then (q == 22422721) else (q == 22444213)) else (if q < 22475023 then (q == 22445801) else (q == 22475023)))) else (if q < 22517030 then (if q < 22506508 then (if q < 22499181 then (q == 22481239) else (q == 22499181)) else (if q < 22509118 then (q == 22506508) else (q == 22509118))) else (if q < 22531934 then (if q < 22529324 then (q == 22517030) else (q == 22529324)) else (if q < 22576186 then (q == 22531934) else (if q < 22638758 then (q == 22576186) else (q == 22638758)))))) else (if q < 22862465 then (if q < 22737480 then (if q < 22669782 then (if q < 22669568 then (q == 22641368) else (q == 22669568)) else (if q < 22672178 then (q == 22669782) else (q == 22672178))) else (if q < 22753895 then (if q < 22753252 then (q == 22737480) else (q == 22753252)) else (if q < 22771361 then (q == 22753895) else (q == 22771361)))) else (if q < 22906717 then (if q < 22881330 then (if q < 22864895 then (q == 22862465) else (q == 22864895)) else (if q < 22881973 then (q == 22881330) else (q == 22881973))) else (if q < 22932025 then (if q < 22907360 then (q == 22906717) else (q == 22907360)) else (if q < 22934635 then (q == 22932025) else (if q < 22971899 then (q == 22934635) else (q == 22971899)))))))) else (if q < 23653831 then (if q < 23419713 then (if q < 23222558 then (if q < 23121136 then (if q < 23082314 then (if q < 23018360 then (q == 23002709) else (q == 23018360)) else (if q < 23090926 then (q == 23082314) else (q == 23090926))) else (if q < 23191748 then (if q < 23170256 then (q == 23121136) else (q == 23170256)) else (if q < 23200360 then (q == 23191748) else (q == 23200360)))) else (if q < 23279469 then (if q < 23265166 then (if q < 23231170 then (q == 23222558) else (q == 23231170)) else (if q < 23274601 then (q == 23265166) else (q == 23274601))) else (if q < 23323721 then (if q < 23290435 then (q == 23279469) else (q == 23290435)) else (if q < 23347167 then (q == 23323721) else (if q < 23388903 then (q == 23347167) else (q == 23388903)))))) else (if q < 23518896 then (if q < 23493627 then (if q < 23485015 then (if q < 23456601 then (q == 23419713) else (q == 23456601)) else (if q < 23487411 then (q == 23485015) else (q == 23487411))) else (if q < 23501298 then (if q < 23500787 then (q == 23493627) else (q == 23500787)) else (if q < 23503397 then (q == 23501298) else (q == 23503397)))) else (if q < 23610000 then (if q < 23531566 then (if q < 23520899 then (q == 23518896) else (q == 23520899)) else (if q < 23544397 then (q == 23531566) else (q == 23544397))) else (if q < 23628865 then (if q < 23610732 then (q == 23610000) else (q == 23610732)) else (if q < 23631475 then (q == 23628865) else (if q < 23641542 then (q == 23631475) else (q == 23641542))))))) else (if q < 23893718 then (if q < 23749491 then (if q < 23684641 then (if q < 23656862 then (if q < 23654252 then (q == 23653831) else (q == 23654252)) else (if q < 23682170 then (q == 23656862) else (q == 23682170))) else (if q < 23714998 then (if q < 23685031 then (q == 23684641) else (q == 23685031)) else (if q < 23719434 then (q == 23714998) else (q == 23719434)))) else (if q < 23765640 then (if q < 23750244 then (if q < 23749868 then (q == 23749491) else (q == 23749868)) else (if q < 23757028 then (q == 23750244) else (q == 23757028))) else (if q < 23855242 then (if q < 23824432 then (q == 23765640) else (q == 23824432)) else (if q < 23866241 then (q == 23855242) else (if q < 23868671 then (q == 23866241) else (q == 23868671)))))) else (if q < 24006485 then (if q < 23919105 then (if q < 23903999 then (if q < 23902956 then (q == 23893718) else (q == 23902956)) else (if q < 23910493 then (q == 23903999) else (q == 23910493))) else (if q < 23972367 then (if q < 23947098 then (q == 23919105) else (q == 23947098)) else (if q < 23975675 then (q == 23972367) else (if q < 23977241 then (q == 23975675) else (q == 23977241))))) else (if q < 24094702 then (if q < 24022136 then (if q < 24012701 then (q == 24006485) else (q == 24012701)) else (if q < 24086675 then (q == 24022136) else (q == 24086675))) else (if q < 24117699 then (if q < 24117485 then (q == 24094702) else (q == 24117485)) else (if q < 24201812 then (q == 24117699) else (if q < 24204136 then (q == 24201812) else (q == 24204136))))))))) else (if q < 25472712 then (if q < 24865020 then (if q < 24615743 then (if q < 24401366 then (if q < 24291932 then (if q < 24268942 then (if q < 24268434 then (q == 24234946) else (q == 24268434)) else (if q < 24279101 then (q == 24268942) else (q == 24279101))) else (if q < 24379942 then (if q < 24355277 then (q == 24291932) else (q == 24355277)) else (if q < 24389712 then (q == 24379942) else (q == 24389712)))) else (if q < 24497403 then (if q < 24432176 then (if q < 24412792 then (q == 24401366) else (q == 24412792)) else (if q < 24432566 then (q == 24432176) else (q == 24432566))) else (if q < 24533287 then (if q < 24513175 then (q == 24497403) else (q == 24513175)) else (if q < 24543177 then (q == 24533287) else (if q < 24613133 then (q == 24543177) else (q == 24613133)))))) else (if q < 24725177 then (if q < 24666640 then (if q < 24641253 then (if q < 24618173 then (q == 24615743) else (q == 24618173)) else (if q < 24643256 then (q == 24641253) else (q == 24643256))) else (if q < 24722567 then (if q < 24694633 then (q == 24666640) else (q == 24694633)) else (if q < 24724776 then (q == 24722567) else (q == 24724776)))) else (if q < 24755987 then (if q < 24738352 then (if q < 24727386 then (q == 24725177) else (q == 24727386)) else (if q < 24753377 then (q == 24738352) else (q == 24753377))) else (if q < 24771638 then (if q < 24769416 then (q == 24755987) else (q == 24769416)) else (if q < 24834210 then (q == 24771638) else (if q < 24836820 then (q == 24834210) else (q == 24836820))))))) else (if q < 25167351 then (if q < 25057917 then (if q < 24949215 then (if q < 24922881 then (if q < 24867630 then (q == 24865020) else (q == 24867630)) else (if q < 24948704 then (q == 24922881) else (q == 24948704))) else (if q < 25015834 then (if q < 24966646 then (q == 24949215) else (q == 24966646)) else (if q < 25018444 then (q == 25015834) else (q == 25018444)))) else (if q < 25102169 then (if q < 25089459 then (if q < 25058649 then (q == 25057917) else (q == 25058649)) else (if q < 25094724 then (q == 25089459) else (q == 25094724))) else (if q < 25127477 then (if q < 25120111 then (q == 25102169) else (q == 25120111)) else (if q < 25130087 then (q == 25127477) else (if q < 25137247 then (q == 25130087) else (q == 25137247)))))) else (if q < 25363278 then (if q < 25290712 then (if q < 25204945 then (if q < 25198161 then (q == 25167351) else (q == 25198161)) else (if q < 25280822 then (q == 25204945) else (q == 25280822))) else (if q < 25351916 then (if q < 25314158 then (q == 25290712) else (q == 25314158)) else (if q < 25358410 then (q == 25351916) else (q == 25358410)))) else (if q < 25399490 then (if q < 25390791 then (if q < 25377185 then (q == 25363278) else (q == 25377185)) else (if q < 25391447 then (q == 25390791) else (q == 25391447))) else (if q < 25423592 then (if q < 25402100 then (q == 25399490) else (q == 25402100)) else (if q < 25454402 then (q == 25423592) else (if q < 25460618 then (q == 25454402) else (q == 25460618)))))))) else (if q < 26201937 then (if q < 25806184 then (if q < 25655644 then (if q < 25531691 then (if q < 25500881 then (if q < 25485887 then (q == 25472712) else (q == 25485887)) else (if q < 25503522 then (q == 25500881) else (q == 25503522))) else (if q < 25555565 then (if q < 25552955 then (q == 25531691) else (q == 25552955)) else (if q < 25625521 then (q == 25555565) else (q == 25625521)))) else (if q < 25732631 then (if q < 25716351 then (if q < 25696750 then (q == 25655644) else (q == 25696750)) else (if q < 25716859 then (q == 25716351) else (q == 25716859))) else (if q < 25765765 then (if q < 25734955 then (q == 25732631) else (q == 25734955)) else (if q < 25765979 then (q == 25765765) else (if q < 25794148 then (q == 25765979) else (q == 25794148)))))) else (if q < 26061050 then (if q < 25886096 then (if q < 25860709 then (if q < 25836994 then (q == 25806184) else (q == 25836994)) else (if q < 25867594 then (q == 25860709) else (q == 25867594))) else (if q < 25961092 then (if q < 25952480 then (q == 25886096) else (q == 25952480)) else (if q < 26028222 then (q == 25961092) else (q == 26028222)))) else (if q < 26114557 then (if q < 26099451 then (if q < 26061693 then (q == 26061050) else (q == 26061693)) else (if q < 26105945 then (q == 26099451) else (q == 26105945))) else (if q < 26170484 then (if q < 26149635 then (q == 26114557) else (q == 26149635)) else (if q < 26171127 then (q == 26170484) else (if q < 26201294 then (q == 26171127) else (q == 26201294))))))) else (if q < 26633631 then (if q < 26464394 then (if q < 26371464 then (if q < 26303100 then (if q < 26217333 then (q == 26201937) else (q == 26217333)) else (if q < 26370798 then (q == 26303100) else (q == 26370798))) else (if q < 26414563 then (if q < 26403179 then (q == 26371464) else (q == 26403179)) else (if q < 26463751 then (q == 26414563) else (q == 26463751)))) else (if q < 26524929 then (if q < 26499542 then (if q < 26480166 then (q == 26464394) else (q == 26480166)) else (if q < 26500278 then (q == 26499542) else (q == 26500278))) else (if q < 26585164 then (if q < 26568028 then (q == 26524929) else (q == 26568028)) else (if q < 26608244 then (q == 26585164) else (if q < 26617096 then (q == 26608244) else (q == 26617096)))))) else (if q < 26918019 then (if q < 26808585 then (if q < 26736407 then (if q < 26728739 then (q == 26633631) else (q == 26728739)) else (if q < 26738629 then (q == 26736407) else (q == 26738629))) else (if q < 26838708 then (if q < 26811195 then (q == 26808585) else (q == 26811195)) else (if q < 26847407 then (q == 26838708) else (if q < 26889872 then (q == 26847407) else (q == 26889872))))) else (if q < 26964868 then (if q < 26948829 then (if q < 26920629 then (q == 26918019) else (q == 26920629)) else (if q < 26951439 then (q == 26948829) else (q == 26951439))) else (if q < 27000872 then (if q < 26989951 then (q == 26964868) else (q == 26989951)) else (if q < 27073438 then (q == 27000872) else (if q < 27118333 then (q == 27073438) else (q == 27118333))))))))))) else (if q < 35532402 then (if q < 31205056 then (if q < 29040429 then (if q < 28063046 then (if q < 27639374 then (if q < 27364631 then (if q < 27213896 then (if q < 27211286 then (if q < 27182872 then (q == 27162098) else (q == 27182872)) else (if q < 27213682 then (q == 27211286) else (q == 27213682))) else (if q < 27315511 then (if q < 27247813 then (q == 27213896) else (q == 27247813)) else (if q < 27315563 then (q == 27315511) else (q == 27315563)))) else (if q < 27592512 then (if q < 27483299 then (if q < 27476139 then (q == 27364631) else (q == 27476139)) else (if q < 27485909 then (q == 27483299) else (q == 27485909))) else (if q < 27597552 then (if q < 27594942 then (q == 27592512) else (q == 27594942)) else (if q < 27622635 then (q == 27597552) else (if q < 27636764 then (q == 27622635) else (q == 27636764)))))) else (if q < 27822976 then (if q < 27748407 then (if q < 27732756 then (if q < 27701946 then (q == 27639374) else (q == 27701946)) else (if q < 27739453 then (q == 27732756) else (q == 27739453))) else (if q < 27819381 then (if q < 27751017 then (q == 27748407) else (q == 27751017)) else (if q < 27820973 then (q == 27819381) else (q == 27820973)))) else (if q < 27932410 then (if q < 27928083 then (if q < 27851096 then (q == 27822976) else (q == 27851096)) else (if q < 27930407 then (q == 27928083) else (q == 27930407))) else (if q < 27963220 then (if q < 27961217 then (q == 27932410) else (q == 27961217)) else (if q < 27972846 then (q == 27963220) else (if q < 27995213 then (q == 27972846) else (q == 27995213))))))) else (if q < 28495687 then (if q < 28274444 then (if q < 28225677 then (if q < 28184324 then (if q < 28081548 then (q == 28063046) else (q == 28081548)) else (if q < 28223674 then (q == 28184324) else (q == 28223674))) else (if q < 28250946 then (if q < 28233444 then (q == 28225677) else (q == 28233444)) else (if q < 28261613 then (q == 28250946) else (q == 28261613)))) else (if q < 28386909 then (if q < 28370170 then (if q < 28337789 then (q == 28274444) else (q == 28337789)) else (if q < 28383878 then (q == 28370170) else (q == 28383878))) else (if q < 28415078 then (if q < 28414688 then (q == 28386909) else (q == 28414688)) else (if q < 28437868 then (q == 28415078) else (if q < 28486988 then (q == 28437868) else (q == 28486988)))))) else (if q < 28710755 then (if q < 28649152 then (if q < 28570511 then (if q < 28566916 then (q == 28495687) else (q == 28566916)) else (if q < 28584087 then (q == 28570511) else (q == 28584087))) else (if q < 28679945 then (if q < 28677145 then (q == 28649152) else (q == 28677145)) else (if q < 28695730 then (q == 28679945) else (q == 28695730)))) else (if q < 28931216 then (if q < 28812548 then (if q < 28720381 then (q == 28710755) else (q == 28720381)) else (if q < 28835364 then (q == 28812548) else (q == 28835364))) else (if q < 28944798 then (if q < 28931859 then (q == 28931216) else (q == 28931859)) else (if q < 28973212 then (q == 28944798) else (if q < 28975608 then (q == 28973212) else (q == 28975608)))))))) else (if q < 30097069 then (if q < 29692333 then (if q < 29331622 then (if q < 29180673 then (if q < 29085324 then (if q < 29084681 then (q == 29040429) else (q == 29084681)) else (if q < 29149863 then (q == 29085324) else (q == 29149863))) else (if q < 29238065 then (if q < 29185403 then (q == 29180673) else (q == 29185403)) else (if q < 29263334 then (q == 29238065) else (q == 29263334)))) else (if q < 29593865 then (if q < 29443130 then (if q < 29373303 then (q == 29331622) else (q == 29373303)) else (if q < 29582899 then (q == 29443130) else (q == 29582899))) else (if q < 29678751 then (if q < 29596475 then (q == 29593865) else (q == 29596475)) else (if q < 29679262 then (q == 29678751) else (if q < 29681361 then (q == 29679262) else (q == 29681361)))))) else (if q < 29832216 then (if q < 29787964 then (if q < 29706444 then (if q < 29698863 then (q == 29692333) else (q == 29698863)) else (if q < 29723143 then (q == 29706444) else (q == 29723143))) else (if q < 29818087 then (if q < 29788696 then (q == 29787964) else (q == 29788696)) else (if q < 29819506 then (q == 29818087) else (q == 29819506)))) else (if q < 29934905 then (if q < 29897398 then (if q < 29834826 then (q == 29832216) else (q == 29834826)) else (if q < 29928208 then (q == 29897398) else (q == 29928208))) else (if q < 29985600 then (if q < 29943604 then (q == 29934905) else (q == 29943604)) else (if q < 30018428 then (q == 29985600) else (if q < 30081963 then (q == 30018428) else (q == 30081963))))))) else (if q < 30711251 then (if q < 30385691 then (if q < 30190665 then (if q < 30158672 then (if q < 30127862 then (q == 30097069) else (q == 30127862)) else (if q < 30169671 then (q == 30158672) else (q == 30169671))) else (if q < 30309915 then (if q < 30279105 then (q == 30190665) else (q == 30279105)) else (if q < 30344010 then (q == 30309915) else (q == 30344010)))) else (if q < 30462678 then (if q < 30446398 then (if q < 30421129 then (q == 30385691) else (q == 30421129)) else (if q < 30453979 then (q == 30446398) else (q == 30453979))) else (if q < 30616143 then (if q < 30572372 then (q == 30462678) else (q == 30572372)) else (if q < 30691139 then (q == 30616143) else (if q < 30693142 then (q == 30691139) else (q == 30693142)))))) else (if q < 30919173 then (if q < 30802355 then (if q < 30718832 then (if q < 30716222 then (q == 30711251) else (q == 30716222)) else (if q < 30779539 then (q == 30718832) else (q == 30779539))) else (if q < 30844604 then (if q < 30821220 then (q == 30802355) else (q == 30821220)) else (if q < 30846607 then (q == 30844604) else (if q < 30911789 then (q == 30846607) else (q == 30911789))))) else (if q < 31041782 then (if q < 31028607 then (if q < 30942599 then (q == 30919173) else (q == 30942599)) else (if q < 31030816 then (q == 31028607) else (q == 31030816))) else (if q < 31140250 then (if q < 31059417 then (q == 31041782) else (q == 31059417)) else (if q < 31144610 then (q == 31140250) else (if q < 31171060 then (q == 31144610) else (q == 31171060))))))))) else (if q < 33288865 then (if q < 32365123 then (if q < 31727022 then (if q < 31466367 then (if q < 31347143 then (if q < 31298075 then (if q < 31230325 then (q == 31205056) else (q == 31230325)) else (if q < 31321874 then (q == 31298075) else (q == 31321874))) else (if q < 31440677 then (if q < 31433517 then (q == 31347143) else (q == 31433517)) else (if q < 31458786 then (q == 31440677) else (q == 31458786)))) else (if q < 31617588 then (if q < 31568755 then (if q < 31549890 then (q == 31466367) else (q == 31549890)) else (if q < 31594142 then (q == 31568755) else (q == 31594142))) else (if q < 31666708 then (if q < 31659324 then (q == 31617588) else (q == 31659324)) else (if q < 31690134 then (q == 31666708) else (if q < 31705530 then (q == 31690134) else (q == 31705530)))))) else (if q < 31901896 then (if q < 31791927 then (if q < 31776142 then (if q < 31757832 then (q == 31727022) else (q == 31757832)) else (if q < 31789317 then (q == 31776142) else (q == 31789317))) else (if q < 31833608 then (if q < 31806952 then (q == 31791927) else (q == 31806952)) else (if q < 31858995 then (q == 31833608) else (q == 31858995)))) else (if q < 32045558 then (if q < 31952591 then (if q < 31910595 then (q == 31901896) else (q == 31910595)) else (if q < 32020289 then (q == 31952591) else (q == 32020289))) else (if q < 32069409 then (if q < 32064060 then (q == 32045558) else (q == 32064060)) else (if q < 32164139 then (q == 32069409) else (if q < 32352682 then (q == 32164139) else (q == 32352682))))))) else (if q < 32886164 then (if q < 32606530 then (if q < 32505367 then (if q < 32469500 then (if q < 32453065 then (q == 32365123) else (q == 32453065)) else (if q < 32474557 then (q == 32469500) else (q == 32474557))) else (if q < 32553023 then (if q < 32549428 then (q == 32505367) else (q == 32549428)) else (if q < 32581143 then (q == 32553023) else (q == 32581143)))) else (if q < 32693267 then (if q < 32662457 then (if q < 32658130 then (q == 32606530) else (q == 32658130)) else (if q < 32678242 then (q == 32662457) else (q == 32678242))) else (if q < 32767824 then (if q < 32702893 then (q == 32693267) else (q == 32702893)) else (if q < 32795060 then (q == 32767824) else (if q < 32811595 then (q == 32795060) else (q == 32811595)))))) else (if q < 33039837 then (if q < 32955724 then (if q < 32911674 then (if q < 32888594 then (q == 32886164) else (q == 32888594)) else (if q < 32914284 then (q == 32911674) else (q == 32914284))) else (if q < 32997807 then (if q < 32995598 then (q == 32955724) else (q == 32995598)) else (if q < 33026408 then (q == 32997807) else (q == 33026408)))) else (if q < 33138051 then (if q < 33107241 then (if q < 33042059 then (q == 33039837) else (q == 33042059)) else (if q < 33114625 then (q == 33107241) else (q == 33114625))) else (if q < 33193302 then (if q < 33167915 then (q == 33138051) else (q == 33167915)) else (if q < 33224059 then (q == 33193302) else (if q < 33254869 then (q == 33224059) else (q == 33254869)))))))) else (if q < 34403641 then (if q < 33898552 then (if q < 33672521 then (if q < 33517326 then (if q < 33400508 then (if q < 33314134 then (q == 33288865) else (q == 33314134)) else (if q < 33425777 then (q == 33400508) else (q == 33425777))) else (if q < 33565411 then (if q < 33542595 then (q == 33517326) else (q == 33542595)) else (if q < 33633699 then (q == 33565411) else (q == 33633699)))) else (if q < 33773943 then (if q < 33705655 then (if q < 33674845 then (q == 33672521) else (q == 33674845)) else (if q < 33743133 then (q == 33705655) else (q == 33743133))) else (if q < 33800599 then (if q < 33789339 then (q == 33773943) else (q == 33789339)) else (if q < 33825986 then (q == 33800599) else (if q < 33895942 then (q == 33825986) else (q == 33895942)))))) else (if q < 34036186 then (if q < 33968112 then (if q < 33917417 then (if q < 33900982 then (q == 33898552) else (q == 33900982)) else (if q < 33942804 then (q == 33917417) else (q == 33942804))) else (if q < 34005376 then (if q < 34000940 then (q == 33968112) else (q == 34000940)) else (if q < 34007986 then (q == 34005376) else (q == 34007986)))) else (if q < 34110374 then (if q < 34038796 then (if q < 34036400 then (q == 34036186) else (q == 34036400)) else (if q < 34054447 then (q == 34038796) else (q == 34054447))) else (if q < 34298643 then (if q < 34141184 then (q == 34110374) else (q == 34141184)) else (if q < 34301253 then (q == 34298643) else (if q < 34326522 then (q == 34301253) else (q == 34326522))))))) else (if q < 35013328 then (if q < 34646087 then (if q < 34536874 then (if q < 34436491 then (if q < 34420056 then (q == 34403641) else (q == 34420056)) else (if q < 34487754 then (q == 34436491) else (q == 34487754))) else (if q < 34573521 then (if q < 34548134 then (q == 34536874) else (q == 34548134)) else (if q < 34641219 then (q == 34573521) else (q == 34641219)))) else (if q < 34755521 then (if q < 34690339 then (if q < 34664952 then (q == 34646087) else (q == 34664952)) else (if q < 34748475 then (q == 34690339) else (q == 34748475))) else (if q < 34786331 then (if q < 34762051 then (q == 34755521) else (q == 34762051)) else (if q < 34857909 then (q == 34786331) else (if q < 34888719 then (q == 34857909) else (q == 34888719)))))) else (if q < 35343859 then (if q < 35151176 then (if q < 35081616 then (if q < 35048788 then (q == 35013328) else (q == 35048788)) else (if q < 35122762 then (q == 35081616) else (q == 35122762))) else (if q < 35191050 then (if q < 35153572 then (q == 35151176) else (q == 35153572)) else (if q < 35221860 then (q == 35191050) else (if q < 35235289 then (q == 35221860) else (q == 35235289))))) else (if q < 35448879 then (if q < 35416029 then (if q < 35388754 then (q == 35343859) else (q == 35388754)) else (if q < 35423189 then (q == 35416029) else (q == 35423189))) else (if q < 35484103 then (if q < 35453293 then (q == 35448879) else (q == 35453293)) else (if q < 35484317 then (q == 35484103) else (if q < 35509586 then (q == 35484317) else (q == 35509586)))))))))) else (if q < 41652230 then (if q < 37844672 then (if q < 36496705 then (if q < 35935103 then (if q < 35760863 then (if q < 35672646 then (if q < 35641836 then (if q < 35576654 then (q == 35532402) else (q == 35576654)) else (if q < 35649220 then (q == 35641836) else (q == 35649220))) else (if q < 35756330 then (if q < 35746560 then (q == 35672646) else (q == 35746560)) else (if q < 35758654 then (q == 35756330) else (q == 35758654)))) else (if q < 35867973 then (if q < 35774439 then (if q < 35771829 then (q == 35760863) else (q == 35771829)) else (if q < 35789464 then (q == 35774439) else (q == 35789464))) else (if q < 35884408 then (if q < 35870297 then (q == 35867973) else (q == 35870297)) else (if q < 35901107 then (q == 35884408) else (if q < 35909795 then (q == 35901107) else (q == 35909795)))))) else (if q < 36200828 then (if q < 36091394 then (if q < 36021438 then (if q < 35984791 then (q == 35935103) else (q == 35984791)) else (if q < 36051921 then (q == 36021438) else (q == 36051921))) else (if q < 36138256 then (if q < 36094004 then (q == 36091394) else (q == 36094004)) else (if q < 36163564 then (q == 36138256) else (q == 36163564)))) else (if q < 36347635 then (if q < 36231638 then (if q < 36203438 then (q == 36200828) else (q == 36203438)) else (if q < 36234248 then (q == 36231638) else (q == 36234248))) else (if q < 36457069 then (if q < 36435577 then (q == 36347635) else (q == 36435577)) else (if q < 36487879 then (q == 36457069) else (if q < 36494095 then (q == 36487879) else (q == 36494095))))))) else (if q < 37097137 then (if q < 36768718 then (if q < 36631943 then (if q < 36521974 then (if q < 36503865 then (q == 36496705) else (q == 36503865)) else (if q < 36589042 then (q == 36521974) else (q == 36589042))) else (if q < 36750336 then (if q < 36657330 then (q == 36631943) else (q == 36657330)) else (if q < 36766108 then (q == 36750336) else (q == 36766108)))) else (if q < 36919573 then (if q < 36894186 then (if q < 36871106 then (q == 36768718) else (q == 36871106)) else (if q < 36896796 then (q == 36894186) else (q == 36896796))) else (if q < 36980319 then (if q < 36922183 then (q == 36919573) else (q == 36922183)) else (if q < 37024571 then (q == 36980319) else (if q < 37089753 then (q == 37024571) else (q == 37089753)))))) else (if q < 37616211 then (if q < 37383020 then (if q < 37206571 then (if q < 37120563 then (q == 37097137) else (q == 37120563)) else (if q < 37237381 then (q == 37206571) else (q == 37237381))) else (if q < 37516253 then (if q < 37499838 then (q == 37383020) else (q == 37499838)) else (if q < 37533755 then (q == 37516253) else (q == 37533755)))) else (if q < 37725645 then (if q < 37644331 then (if q < 37618641 then (q == 37616211) else (q == 37618641)) else (if q < 37669718 then (q == 37644331) else (q == 37669718))) else (if q < 37756455 then (if q < 37727854 then (q == 37725645) else (q == 37727854)) else (if q < 37772106 then (q == 37756455) else (if q < 37837288 then (q == 37772106) else (q == 37837288)))))))) else (if q < 39466829 then (if q < 38631029 then (if q < 38105247 then (if q < 37954106 then (if q < 37883494 then (if q < 37868098 then (q == 37844672) else (q == 37868098)) else (if q < 37951782 then (q == 37883494) else (q == 37951782))) else (if q < 38018912 then (if q < 37984916 then (q == 37954106) else (q == 37984916)) else (if q < 38036959 then (q == 38018912) else (q == 38036959)))) else (if q < 38367490 then (if q < 38214025 then (if q < 38130555 then (q == 38105247) else (q == 38130555)) else (if q < 38247373 then (q == 38214025) else (q == 38247373))) else (if q < 38519386 then (if q < 38402568 then (q == 38367490) else (q == 38402568)) else (if q < 38556033 then (q == 38519386) else (if q < 38628599 then (q == 38556033) else (q == 38628599)))))) else (if q < 38981672 then (if q < 38768843 then (if q < 38672851 then (if q < 38656112 then (q == 38631029) else (q == 38656112)) else (if q < 38738033 then (q == 38672851) else (q == 38738033))) else (if q < 38961560 then (if q < 38784494 then (q == 38768843) else (q == 38784494)) else (if q < 38964170 then (q == 38961560) else (q == 38964170)))) else (if q < 39117635 then (if q < 39064128 then (if q < 39031300 then (q == 38981672) else (q == 39031300)) else (if q < 39115025 then (q == 39064128) else (q == 39115025))) else (if q < 39204372 then (if q < 39173562 then (q == 39117635) else (q == 39173562)) else (if q < 39217801 then (q == 39204372) else (if q < 39371266 then (q == 39217801) else (q == 39371266))))))) else (if q < 40216760 then (if q < 40003950 then (if q < 39850485 then (if q < 39729207 then (if q < 39617564 then (q == 39466829) else (q == 39617564)) else (if q < 39811663 then (q == 39729207) else (q == 39811663))) else (if q < 39951907 then (if q < 39921097 then (q == 39850485) else (q == 39921097)) else (if q < 39967303 then (q == 39951907) else (q == 39967303)))) else (if q < 40120768 then (if q < 40076516 then (if q < 40073906 then (q == 40003950) else (q == 40073906)) else (if q < 40104029 then (q == 40076516) else (q == 40104029))) else (if q < 40185950 then (if q < 40183340 then (q == 40120768) else (q == 40183340)) else (if q < 40214150 then (q == 40185950) else (if q < 40214364 then (q == 40214150) else (q == 40214364)))))) else (if q < 40751485 then (if q < 40598020 then (if q < 40479217 then (if q < 40476607 then (q == 40216760) else (q == 40476607)) else (if q < 40486377 then (q == 40479217) else (q == 40486377))) else (if q < 40639842 then (if q < 40629952 then (q == 40598020) else (q == 40629952)) else (if q < 40714838 then (q == 40639842) else (if q < 40739921 then (q == 40714838) else (q == 40739921))))) else (if q < 40933485 then (if q < 40851564 then (if q < 40824051 then (q == 40751485) else (q == 40824051)) else (if q < 40868303 then (q == 40851564) else (q == 40868303))) else (if q < 41065481 then (if q < 40964295 then (q == 40933485) else (q == 40964295)) else (if q < 41226752 then (q == 41065481) else (if q < 41498765 then (q == 41226752) else (q == 41498765))))))))) else (if q < 46917885 then (if q < 44059885 then (if q < 42946682 then (if q < 42087759 then (if q < 41934294 then (if q < 41813016 then (if q < 41752309 then (q == 41652230) else (q == 41752309)) else (if q < 41835832 then (q == 41813016) else (q == 41835832))) else (if q < 41976076 then (if q < 41945266 then (q == 41934294) else (q == 41945266)) else (if q < 42077869 then (q == 41976076) else (q == 42077869)))) else (if q < 42681829 then (if q < 42238533 then (if q < 42187838 then (q == 42087759) else (q == 42187838)) else (if q < 42596943 then (q == 42238533) else (q == 42596943))) else (if q < 42835294 then (if q < 42825404 then (q == 42681829) else (q == 42825404)) else (if q < 42935373 then (q == 42835294) else (if q < 42944072 then (q == 42935373) else (q == 42944072)))))) else (if q < 43694217 then (if q < 43283749 then (if q < 43100147 then (if q < 43097537 then (q == 42946682) else (q == 43097537)) else (if q < 43200226 then (q == 43100147) else (q == 43200226))) else (if q < 43423993 then (if q < 43393183 then (q == 43283749) else (q == 43393183)) else (if q < 43686450 then (q == 43423993) else (q == 43686450)))) else (if q < 43919641 then (if q < 43719300 then (if q < 43711719 then (q == 43694217) else (q == 43711719)) else (if q < 43847682 then (q == 43719300) else (q == 43847682))) else (if q < 44029075 then (if q < 43947761 then (q == 43919641) else (q == 43947761)) else (if q < 44031284 then (q == 44029075) else (if q < 44044860 then (q == 44031284) else (q == 44044860))))))) else (if q < 45770259 then (if q < 44859463 then (if q < 44433985 then (if q < 44171528 then (if q < 44140718 then (q == 44059885) else (q == 44140718)) else (if q < 44322342 then (q == 44171528) else (q == 44322342))) else (if q < 44792395 then (if q < 44705998 then (q == 44433985) else (q == 44705998)) else (if q < 44834076 then (q == 44792395) else (q == 44834076)))) else (if q < 45167217 then (if q < 45041463 then (if q < 44932029 then (q == 44859463) else (q == 44932029)) else (if q < 45072273 then (q == 45041463) else (q == 45072273))) else (if q < 45367558 then (if q < 45334730 then (q == 45167217) else (q == 45334730)) else (if q < 45476992 then (q == 45367558) else (if q < 45507802 then (q == 45476992) else (q == 45507802)))))) else (if q < 46379946 then (if q < 46153915 then (if q < 45914752 then (if q < 45795528 then (q == 45770259) else (q == 45795528)) else (if q < 46115093 then (q == 45914752) else (q == 46115093))) else (if q < 46255337 then (if q < 46224527 then (q == 46153915) else (q == 46224527)) else (if q < 46307380 then (q == 46255337) else (q == 46307380)))) else (if q < 46782647 then (if q < 46517794 then (if q < 46489380 then (q == 46379946) else (q == 46489380)) else (if q < 46520190 then (q == 46517794) else (q == 46520190))) else (if q < 46807916 then (if q < 46789807 then (q == 46782647) else (q == 46789807)) else (if q < 46899020 then (q == 46807916) else (if q < 46901450 then (q == 46899020) else (q == 46901450)))))))) else (if q < 49922651 then (if q < 48346937 then (if q < 47301721 then (if q < 47054915 then (if q < 47008454 then (if q < 46943272 then (q == 46917885) else (q == 46943272)) else (if q < 47039264 then (q == 47008454) else (q == 47039264))) else (if q < 47236915 then (if q < 47127481 then (q == 47054915) else (q == 47127481)) else (if q < 47267725 then (q == 47236915) else (q == 47267725)))) else (if q < 47955660 then (if q < 47802195 then (if q < 47530182 then (q == 47301721) else (q == 47530182)) else (if q < 47930273 then (q == 47802195) else (q == 47930273))) else (if q < 48123230 then (if q < 48013796 then (q == 47955660) else (q == 48013796)) else (if q < 48154040 then (q == 48123230) else (if q < 48237724 then (q == 48154040) else (q == 48237724)))))) else (if q < 49094472 then (if q < 48487181 then (if q < 48416497 then (if q < 48391189 then (q == 48346937) else (q == 48391189)) else (if q < 48456371 then (q == 48416497) else (q == 48456371))) else (if q < 48774907 then (if q < 48749638 then (q == 48487181) else (q == 48749638)) else (if q < 48985259 then (q == 48774907) else (q == 48985259)))) else (if q < 49250112 then (if q < 49203906 then (if q < 49138724 then (q == 49094472) else (q == 49138724)) else (if q < 49234716 then (q == 49203906) else (q == 49234716))) else (if q < 49497173 then (if q < 49403577 then (q == 49250112) else (q == 49403577)) else (if q < 49769186 then (q == 49497173) else (if q < 49897264 then (q == 49769186) else (q == 49897264))))))) else (if q < 52967771 then (if q < 51037427 then (if q < 50207039 then (if q < 50097605 then (if q < 49997647 then (q == 49922651) else (q == 49997647)) else (if q < 50151112 then (q == 50097605) else (q == 50151112))) else (if q < 50500306 then (if q < 50237849 then (q == 50207039) else (q == 50237849)) else (if q < 50883962 then (q == 50500306) else (q == 50883962)))) else (if q < 51250237 then (if q < 51217103 then (if q < 51109993 then (q == 51037427) else (q == 51109993)) else (if q < 51219427 then (q == 51217103) else (q == 51219427))) else (if q < 51512694 then (if q < 51370568 then (q == 51250237) else (q == 51370568)) else (if q < 51964638 then (q == 51512694) else (if q < 52118103 then (q == 51964638) else (q == 52118103)))))) else (if q < 55947150 then (if q < 53217228 then (if q < 53121236 then (if q < 53076984 then (q == 52967771) else (q == 53076984)) else (if q < 53186418 then (q == 53121236) else (q == 53186418))) else (if q < 53980159 then (if q < 53479685 then (q == 53217228) else (q == 53479685)) else (if q < 54133624 then (q == 53980159) else (if q < 55078337 then (q == 54133624) else (q == 55078337))))) else (if q < 59489848 then (if q < 56200694 then (if q < 56100615 then (q == 55947150) else (q == 56100615)) else (if q < 59380414 then (q == 56200694) else (q == 59380414))) else (if q < 59783115 then (if q < 59520658 then (q == 59489848) else (q == 59520658)) else (if q < 62250580 then (q == 59783115) else (if q < 62404045 then (q == 62250580) else (q == 62404045))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 249292987 17295624 hit4) (upCost.drop 0) 4 63159070 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 16) 2 62404045 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 16) 1 42872092 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 15) 2 62404045 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 62404045 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 62404045 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 15) 1 43171611 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 14) 2 62404045 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 62404045 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 62404045 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 14) 1 43663064 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 13) 2 62404045 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 62404045 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 62404045 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 13) 1 44208400 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 12) 2 62404045 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 62404045 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 62404045 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 12) 1 44402806 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 11) 2 62404045 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 62404045 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 62404045 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 11) 1 45476057 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 10) 2 62404045 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 62404045 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 62404045 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 10) 1 45711993 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 9) 2 62404045 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 62404045 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 62404045 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 9) 1 46206370 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 8) 2 62404045 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 62404045 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 62404045 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 8) 1 46465123 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 7) 2 62404045 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 62404045 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 62404045 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 7) 1 48189624 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 6) 2 62404045 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 62404045 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 62404045 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 6) 1 50234849 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 5) 2 62404045 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 62404045 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 62404045 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 5) 1 50994284 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 4) 2 62404045 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 62404045 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 62404045 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 4) 1 51389370 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 3) 2 62404045 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 62404045 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 62404045 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 3) 1 52211191 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 2) 2 62404045 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 2 62404045 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 2 62404045 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 2) 1 53525829 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 1) 2 62404045 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 2) 2 62404045 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 2) 2 62404045 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 1) 1 53986637 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 62404045 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 1) 2 62404045 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 1) 2 62404045 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249292987 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249292987 80454694 2 4 17295624 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := SparseExchangePoints.answer
