import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 248134985+98886498 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 31866913 then (if q < 25215551 then (if q < 21923954 then (if q < 20589647 then (if q < 19859701 then (if q < 19497162 then (if q < 19253117 then (if q < 19140582 then (if q < 19123571 then (q == 19084056) else (if q < 19133176 then (q == 19123571) else (q == 19133176))) else (if q < 19184829 then (if q < 19177552 then (q == 19140582) else (q == 19177552)) else (if q < 19250215 then (q == 19184829) else (q == 19250215)))) else (if q < 19389359 then (if q < 19341012 then (if q < 19318130 then (q == 19253117) else (q == 19318130)) else (if q < 19377982 then (q == 19341012) else (q == 19377982))) else (if q < 19420313 then (if q < 19396693 then (q == 19389359) else (q == 19396693)) else (if q < 19492460 then (q == 19420313) else (q == 19492460))))) else (if q < 19682556 then (if q < 19577259 then (if q < 19556555 then (if q < 19515360 then (q == 19497162) else (q == 19515360)) else (if q < 19574451 then (q == 19556555) else (q == 19574451))) else (if q < 19613980 then (if q < 19606443 then (q == 19577259) else (q == 19606443)) else (if q < 19642645 then (q == 19613980) else (q == 19642645)))) else (if q < 19776541 then (if q < 19685744 then (if q < 19685166 then (q == 19682556) else (q == 19685166)) else (if q < 19685961 then (q == 19685744) else (q == 19685961))) else (if q < 19831591 then (if q < 19829320 then (q == 19776541) else (q == 19829320)) else (if q < 19857256 then (q == 19831591) else (q == 19857256)))))) else (if q < 20265505 then (if q < 20065665 then (if q < 19932364 then (if q < 19907498 then (if q < 19904888 then (q == 19859701) else (q == 19904888)) else (if q < 19925087 then (q == 19907498) else (q == 19925087))) else (if q < 20009402 then (if q < 19947987 then (q == 19932364) else (q == 19947987)) else (if q < 20060131 then (q == 20009402) else (q == 20060131)))) else (if q < 20189239 then (if q < 20125517 then (if q < 20077596 then (q == 20065665) else (q == 20077596)) else (if q < 20149918 then (q == 20125517) else (q == 20149918))) else (if q < 20244054 then (if q < 20227327 then (q == 20189239) else (q == 20227327)) else (if q < 20262895 then (q == 20244054) else (q == 20262895))))) else (if q < 20464275 then (if q < 20360038 then (if q < 20324794 then (if q < 20306057 then (q == 20265505) else (q == 20306057)) else (if q < 20352632 then (q == 20324794) else (q == 20352632))) else (if q < 20415349 then (if q < 20367893 then (q == 20360038) else (q == 20367893)) else (if q < 20432701 then (q == 20415349) else (q == 20432701)))) else (if q < 20501194 then (if q < 20495593 then (if q < 20492758 then (q == 20464275) else (q == 20492758)) else (if q < 20500295 then (q == 20495593) else (q == 20500295))) else (if q < 20560468 then (if q < 20519136 then (q == 20501194) else (q == 20519136)) else (if q < 20581093 then (q == 20560468) else (q == 20581093))))))) else (if q < 21256442 then (if q < 20910725 then (if q < 20698349 then (if q < 20657935 then (if q < 20607236 then (if q < 20604791 then (q == 20589647) else (q == 20604791)) else (if q < 20655033 then (q == 20607236) else (q == 20655033))) else (if q < 20695522 then (if q < 20679648 then (q == 20657935) else (q == 20679648)) else (if q < 20698132 then (q == 20695522) else (q == 20698132)))) else (if q < 20807666 then (if q < 20788929 then (if q < 20756937 then (q == 20698349) else (q == 20756937)) else (if q < 20796466 then (q == 20788929) else (q == 20796466))) else (if q < 20844610 then (if q < 20825131 then (q == 20807666) else (q == 20825131)) else (if q < 20868230 then (q == 20844610) else (q == 20868230))))) else (if q < 21100167 then (if q < 21022368 then (if q < 20940377 then (if q < 20920178 then (q == 20910725) else (q == 20920178)) else (if q < 21011806 then (q == 20940377) else (q == 21011806))) else (if q < 21089984 then (if q < 21087374 then (q == 21022368) else (q == 21087374)) else (if q < 21090562 then (q == 21089984) else (q == 21090562)))) else (if q < 21151820 then (if q < 21128650 then (if q < 21107573 then (q == 21100167) else (q == 21107573)) else (if q < 21130473 then (q == 21128650) else (q == 21130473))) else (if q < 21240293 then (if q < 21162884 then (q == 21151820) else (q == 21162884)) else (if q < 21247830 then (q == 21240293) else (q == 21247830)))))) else (if q < 21597835 then (if q < 21380281 then (if q < 21337182 then (if q < 21285121 then (if q < 21268638 then (q == 21256442) else (q == 21268638)) else (if q < 21308003 then (q == 21285121) else (q == 21308003))) else (if q < 21362410 then (if q < 21352805 then (q == 21337182) else (q == 21352805)) else (if q < 21365020 then (q == 21362410) else (q == 21365020)))) else (if q < 21513582 then (if q < 21507981 then (if q < 21426540 then (q == 21380281) else (q == 21426540)) else (if q < 21512683 then (q == 21507981) else (q == 21512683))) else (if q < 21580971 then (if q < 21573434 then (q == 21513582) else (q == 21573434)) else (if q < 21592145 then (q == 21580971) else (q == 21592145))))) else (if q < 21772711 then (if q < 21675244 then (if q < 21667713 then (if q < 21658260 then (q == 21597835) else (q == 21658260)) else (if q < 21670323 then (q == 21667713) else (q == 21670323))) else (if q < 21709913 then (if q < 21682781 then (q == 21675244) else (q == 21682781)) else (if q < 21710812 then (q == 21709913) else (q == 21710812)))) else (if q < 21880618 then (if q < 21843214 then (if q < 21837519 then (q == 21772711) else (q == 21837519)) else (if q < 21878008 then (q == 21843214) else (q == 21878008))) else (if q < 21899355 then (if q < 21887466 then (q == 21880618) else (q == 21887466)) else (if q < 21923113 then (q == 21899355) else (q == 21923113)))))))) else (if q < 23479674 then (if q < 22695747 then (if q < 22311136 then (if q < 22112555 then (if q < 22032656 then (if q < 21967053 then (if q < 21943510 then (q == 21923954) else (q == 21943510)) else (if q < 22016173 then (q == 21967053) else (q == 22016173))) else (if q < 22100340 then (if q < 22093211 then (q == 22032656) else (q == 22093211)) else (if q < 22102950 then (q == 22100340) else (q == 22102950)))) else (if q < 22255583 then (if q < 22143940 then (if q < 22141038 then (q == 22112555) else (q == 22141038)) else (if q < 22204854 then (q == 22143940) else (q == 22204854))) else (if q < 22263120 then (if q < 22260218 then (q == 22255583) else (q == 22260218)) else (if q < 22273048 then (q == 22263120) else (q == 22273048))))) else (if q < 22556638 then (if q < 22438928 then (if q < 22422779 then (if q < 22345370 then (q == 22311136) else (q == 22345370)) else (if q < 22430316 then (q == 22422779) else (q == 22430316))) else (if q < 22535291 then (if q < 22457448 then (q == 22438928) else (q == 22457448)) else (if q < 22548084 then (q == 22535291) else (q == 22548084)))) else (if q < 22670648 then (if q < 22590749 then (if q < 22576567 then (q == 22556638) else (q == 22576567)) else (if q < 22593359 then (q == 22590749) else (q == 22593359))) else (if q < 22691045 then (if q < 22673456 then (q == 22670648) else (q == 22673456)) else (if q < 22695169 then (q == 22691045) else (q == 22695169)))))) else (if q < 23156328 then (if q < 22891475 then (if q < 22782158 then (if q < 22755920 then (if q < 22714588 then (q == 22695747) else (q == 22714588)) else (if q < 22763457 then (q == 22755920) else (q == 22763457))) else (if q < 22810327 then (if q < 22785099 then (q == 22782158) else (q == 22785099)) else (if q < 22840746 then (q == 22810327) else (q == 22840746)))) else (if q < 23105599 then (if q < 22955898 then (if q < 22892399 then (q == 22891475) else (q == 22892399)) else (if q < 23025700 then (q == 22955898) else (q == 23025700))) else (if q < 23114731 then (if q < 23106177 then (q == 23105599) else (q == 23106177)) else (if q < 23115630 then (q == 23114731) else (q == 23115630))))) else (if q < 23324102 then (if q < 23282826 then (if q < 23235629 then (if q < 23223433 then (q == 23156328) else (q == 23223433)) else (if q < 23275508 then (q == 23235629) else (q == 23275508))) else (if q < 23304173 then (if q < 23285436 then (q == 23282826) else (q == 23285436)) else (if q < 23323524 then (q == 23304173) else (q == 23323524)))) else (if q < 23420991 then (if q < 23347272 then (if q < 23340251 then (q == 23324102) else (q == 23340251)) else (if q < 23371871 then (q == 23347272) else (q == 23371871))) else (if q < 23464090 then (if q < 23442704 then (q == 23420991) else (q == 23442704)) else (if q < 23474972 then (q == 23464090) else (q == 23474972))))))) else (if q < 24336490 then (if q < 23878233 then (if q < 23703433 then (if q < 23560472 then (if q < 23556963 then (if q < 23480573 then (q == 23479674) else (q == 23480573)) else (if q < 23557862 then (q == 23556963) else (q == 23557862))) else (if q < 23596492 then (if q < 23588955 then (q == 23560472) else (q == 23588955)) else (if q < 23639934 then (q == 23596492) else (q == 23639934)))) else (if q < 23775845 then (if q < 23759053 then (if q < 23708135 then (q == 23703433) else (q == 23708135)) else (if q < 23773235 then (q == 23759053) else (q == 23773235))) else (if q < 23853134 then (if q < 23793722 then (q == 23775845) else (q == 23793722)) else (if q < 23862266 then (q == 23853134) else (q == 23862266))))) else (if q < 24118565 then (if q < 23983164 then (if q < 23903863 then (if q < 23890104 then (q == 23878233) else (q == 23890104)) else (if q < 23905365 then (q == 23903863) else (q == 23905365))) else (if q < 24038666 then (if q < 24033065 then (q == 23983164) else (q == 24033065)) else (if q < 24108029 then (q == 24038666) else (q == 24108029)))) else (if q < 24245407 then (if q < 24226566 then (if q < 24119406 then (q == 24118565) else (q == 24119406)) else (if q < 24227209 then (q == 24226566) else (q == 24227209))) else (if q < 24288663 then (if q < 24248017 then (q == 24245407) else (q == 24248017)) else (if q < 24297217 then (q == 24288663) else (q == 24297217)))))) else (if q < 24790178 then (if q < 24637639 then (if q < 24506588 then (if q < 24344027 then (if q < 24339392 then (q == 24336490) else (q == 24339392)) else (if q < 24405919 then (q == 24344027) else (q == 24405919))) else (if q < 24541257 then (if q < 24522737 then (q == 24506588) else (q == 24522737)) else (if q < 24572253 then (q == 24541257) else (q == 24572253)))) else (if q < 24739449 then (if q < 24662160 then (if q < 24640447 then (q == 24637639) else (q == 24640447)) else (if q < 24712769 then (q == 24662160) else (q == 24712769))) else (if q < 24771441 then (if q < 24752090 then (q == 24739449) else (q == 24752090)) else (if q < 24778978 then (q == 24771441) else (q == 24778978))))) else (if q < 24995552 then (if q < 24922889 then (if q < 24868908 then (if q < 24806110 then (q == 24790178) else (q == 24806110)) else (if q < 24890621 then (q == 24868908) else (q == 24890621))) else (if q < 24976208 then (if q < 24974101 then (q == 24922889) else (q == 24974101)) else (if q < 24976711 then (q == 24976208) else (q == 24976711)))) else (if q < 25087851 then (if q < 25044752 then (if q < 25004880 then (q == 24995552) else (q == 25004880)) else (if q < 25072590 then (q == 25044752) else (q == 25072590))) else (if q < 25145396 then (if q < 25123319 then (q == 25087851) else (q == 25123319)) else (if q < 25198540 then (q == 25145396) else (q == 25198540))))))))) else (if q < 28202785 then (if q < 26656062 then (if q < 25820125 then (if q < 25480982 then (if q < 25310183 then (if q < 25242499 then (if q < 25221152 then (q == 25215551) else (if q < 25238954 then (q == 25221152) else (q == 25238954))) else (if q < 25301051 then (if q < 25290515 then (q == 25242499) else (q == 25290515)) else (if q < 25307242 then (q == 25301051) else (q == 25307242)))) else (if q < 25387982 then (if q < 25351780 then (if q < 25319788 then (q == 25310183) else (q == 25319788)) else (if q < 25359317 then (q == 25351780) else (q == 25359317))) else (if q < 25409695 then (if q < 25409052 then (q == 25387982) else (q == 25409052)) else (if q < 25431081 then (q == 25409695) else (q == 25431081))))) else (if q < 25650225 then (if q < 25555946 then (if q < 25526513 then (if q < 25518976 then (q == 25480982) else (q == 25518976)) else (if q < 25553645 then (q == 25526513) else (q == 25553645))) else (if q < 25574657 then (if q < 25563483 then (q == 25555946) else (q == 25563483)) else (if q < 25640772 then (q == 25574657) else (q == 25640772)))) else (if q < 25693324 then (if q < 25670424 then (if q < 25652835 then (q == 25650225) else (q == 25652835)) else (if q < 25675126 then (q == 25670424) else (q == 25675126))) else (if q < 25752415 then (if q < 25723743 then (q == 25693324) else (q == 25723743)) else (if q < 25791944 then (q == 25752415) else (q == 25791944)))))) else (if q < 26303481 then (if q < 26156587 then (if q < 25988596 then (if q < 25946075 then (if q < 25870854 then (q == 25820125) else (q == 25870854)) else (if q < 25986489 then (q == 25946075) else (q == 25986489))) else (if q < 25989391 then (if q < 25989174 then (q == 25988596) else (q == 25989174)) else (if q < 26085556 then (q == 25989391) else (q == 26085556)))) else (if q < 26210928 then (if q < 26160686 then (if q < 26159197 then (q == 26156587) else (q == 26159197)) else (if q < 26187366 then (q == 26160686) else (q == 26187366))) else (if q < 26238095 then (if q < 26228517 then (q == 26210928) else (q == 26228517)) else (if q < 26245632 then (q == 26238095) else (q == 26245632))))) else (if q < 26439960 then (if q < 26381026 then (if q < 26319630 then (if q < 26311018 then (q == 26303481) else (q == 26311018)) else (if q < 26327882 then (q == 26319630) else (q == 26327882))) else (if q < 26421440 then (if q < 26400370 then (q == 26381026) else (q == 26400370)) else (if q < 26422018 then (q == 26421440) else (q == 26422018)))) else (if q < 26492669 then (if q < 26443469 then (if q < 26440859 then (q == 26439960) else (q == 26440859)) else (if q < 26489728 then (q == 26443469) else (q == 26489728))) else (if q < 26575871 then (if q < 26573261 then (q == 26492669) else (q == 26573261)) else (if q < 26653160 then (q == 26575871) else (q == 26653160))))))) else (if q < 27393992 then (if q < 26993167 then (if q < 26835899 then (if q < 26745969 then (if q < 26736131 then (if q < 26663468 then (q == 26656062) else (q == 26663468)) else (if q < 26738432 then (q == 26736131) else (q == 26738432))) else (if q < 26773101 then (if q < 26767705 then (q == 26745969) else (q == 26767705)) else (if q < 26823258 then (q == 26773101) else (q == 26823258)))) else (if q < 26934901 then (if q < 26873987 then (if q < 26857612 then (q == 26835899) else (q == 26857612)) else (if q < 26908221 then (q == 26873987) else (q == 26908221))) else (if q < 26974430 then (if q < 26958463 then (q == 26934901) else (q == 26958463)) else (if q < 26985630 then (q == 26974430) else (q == 26985630))))) else (if q < 27205945 then (if q < 27098142 then (if q < 27001779 then (if q < 27001562 then (q == 26993167) else (q == 27001562)) else (if q < 27088689 then (q == 27001779) else (q == 27088689))) else (if q < 27168975 then (if q < 27128561 then (q == 27098142) else (q == 27128561)) else (if q < 27171660 then (q == 27168975) else (q == 27171660)))) else (if q < 27322763 then (if q < 27268042 then (if q < 27258020 then (q == 27205945) else (q == 27258020)) else (if q < 27318771 then (q == 27268042) else (q == 27318771))) else (if q < 27326308 then (if q < 27323406 then (q == 27322763) else (q == 27323406)) else (if q < 27393414 then (q == 27326308) else (q == 27393414)))))) else (if q < 27835646 then (if q < 27520636 then (if q < 27455250 then (if q < 27411003 then (if q < 27403597 then (q == 27393992) else (q == 27403597)) else (if q < 27434406 then (q == 27411003) else (q == 27434406))) else (if q < 27493504 then (if q < 27485967 then (q == 27455250) else (q == 27485967)) else (if q < 27502116 then (q == 27493504) else (q == 27502116)))) else (if q < 27668450 then (if q < 27604504 then (if q < 27588551 then (q == 27520636) else (q == 27588551)) else (if q < 27622446 then (q == 27604504) else (q == 27622446))) else (if q < 27758357 then (if q < 27755747 then (q == 27668450) else (q == 27755747)) else (if q < 27758935 then (q == 27758357) else (q == 27758935))))) else (if q < 27955587 then (if q < 27848287 then (if q < 27844778 then (if q < 27836224 then (q == 27835646) else (q == 27836224)) else (if q < 27845677 then (q == 27844778) else (q == 27845677))) else (if q < 27887877 then (if q < 27886375 then (q == 27848287) else (q == 27886375)) else (if q < 27953480 then (q == 27887877) else (q == 27953480)))) else (if q < 28101077 then (if q < 28021178 then (if q < 28005555 then (q == 27955587) else (q == 28005555)) else (if q < 28070298 then (q == 28021178) else (q == 28070298))) else (if q < 28177919 then (if q < 28140949 then (q == 28101077) else (q == 28140949)) else (if q < 28184048 then (q == 28177919) else (q == 28184048)))))))) else (if q < 29972546 then (if q < 29203664 then (if q < 28703122 then (if q < 28441084 then (if q < 28338696 then (if q < 28321904 then (if q < 28271175 then (q == 28202785) else (q == 28271175)) else (if q < 28336086 then (q == 28321904) else (q == 28336086))) else (if q < 28406380 then (if q < 28388431 then (q == 28338696) else (q == 28388431)) else (if q < 28415985 then (q == 28406380) else (q == 28415985)))) else (if q < 28576478 then (if q < 28505892 then (if q < 28505249 then (q == 28441084) else (q == 28505249)) else (if q < 28523769 then (q == 28505892) else (q == 28523769))) else (if q < 28620151 then (if q < 28616892 then (q == 28576478) else (q == 28616892)) else (if q < 28635412 then (q == 28620151) else (q == 28635412))))) else (if q < 28968553 then (if q < 28851514 then (if q < 28771323 then (if q < 28768713 then (q == 28703122) else (q == 28768713)) else (if q < 28848612 then (q == 28771323) else (q == 28848612))) else (if q < 28925454 then (if q < 28860068 then (q == 28851514) else (q == 28860068)) else (if q < 28941421 then (q == 28925454) else (q == 28941421)))) else (if q < 29069439 then (if q < 29018710 then (if q < 28968770 then (q == 28968553) else (q == 28968770)) else (if q < 29027264 then (q == 29018710) else (q == 29027264))) else (if q < 29085588 then (if q < 29070363 then (q == 29069439) else (q == 29070363)) else (if q < 29135966 then (q == 29085588) else (q == 29135966)))))) else (if q < 29607603 then (if q < 29341829 then (if q < 29289754 then (if q < 29252784 then (if q < 29225011 then (q == 29203664) else (q == 29225011)) else (if q < 29283563 then (q == 29252784) else (q == 29283563))) else (if q < 29302300 then (if q < 29292695 then (q == 29289754) else (q == 29292695)) else (if q < 29334292 then (q == 29302300) else (q == 29334292)))) else (if q < 29518215 then (if q < 29401397 then (if q < 29360405 then (q == 29341829) else (q == 29360405)) else (if q < 29453472 then (q == 29401397) else (q == 29453472))) else (if q < 29539059 then (if q < 29536157 then (q == 29518215) else (q == 29536157)) else (if q < 29588866 then (q == 29539059) else (q == 29588866))))) else (if q < 29817898 then (if q < 29778402 then (if q < 29650702 then (if q < 29635441 then (q == 29607603) else (q == 29635441)) else (if q < 29706255 then (q == 29650702) else (q == 29706255))) else (if q < 29784003 then (if q < 29783104 then (q == 29778402) else (q == 29783104)) else (if q < 29802637 then (q == 29784003) else (q == 29802637)))) else (if q < 29951199 then (if q < 29863902 then (if q < 29853366 then (q == 29817898) else (q == 29853366)) else (if q < 29928587 then (q == 29863902) else (q == 29928587))) else (if q < 29971686 then (if q < 29953809 then (q == 29951199) else (q == 29953809)) else (if q < 29971903 then (q == 29971686) else (q == 29971903))))))) else (if q < 30984291 then (if q < 30475181 then (if q < 30151039 then (if q < 30068068 then (if q < 30037289 then (if q < 30031098 then (q == 29972546) else (q == 30031098)) else (if q < 30040230 then (q == 30037289) else (q == 30040230))) else (if q < 30089364 then (if q < 30081827 then (q == 30068068) else (q == 30081827)) else (if q < 30107940 then (q == 30089364) else (q == 30107940)))) else (if q < 30373371 then (if q < 30286594 then (if q < 30211029 then (q == 30151039) else (q == 30211029)) else (if q < 30302142 then (q == 30286594) else (q == 30302142))) else (if q < 30411459 then (if q < 30382976 then (q == 30373371) else (q == 30382976)) else (if q < 30472240 then (q == 30411459) else (q == 30472240))))) else (if q < 30722048 then (if q < 30700701 then (if q < 30551447 then (if q < 30530639 then (q == 30475181) else (q == 30530639)) else (if q < 30583883 then (q == 30551447) else (q == 30583883))) else (if q < 30719221 then (if q < 30718643 then (q == 30700701) else (q == 30718643)) else (if q < 30719438 then (q == 30719221) else (q == 30719438)))) else (if q < 30940975 then (if q < 30815603 then (if q < 30750217 then (q == 30722048) else (q == 30750217)) else (if q < 30890733 then (q == 30815603) else (q == 30890733))) else (if q < 30965590 then (if q < 30943877 then (q == 30940975) else (q == 30943877)) else (if q < 30984074 then (q == 30965590) else (q == 30984074)))))) else (if q < 31393515 then (if q < 31226319 then (if q < 31111073 then (if q < 31052579 then (if q < 31049677 then (q == 30984291) else (q == 31049677)) else (if q < 31055520 then (q == 31052579) else (q == 31055520))) else (if q < 31219775 then (if q < 31154172 then (q == 31111073) else (q == 31154172)) else (if q < 31222716 then (q == 31219775) else (q == 31222716)))) else (if q < 31301283 then (if q < 31280141 then (if q < 31250554 then (q == 31226319) else (q == 31250554)) else (if q < 31298982 then (q == 31280141) else (q == 31298982))) else (if q < 31376504 then (if q < 31308820 then (q == 31301283) else (q == 31308820)) else (if q < 31386109 then (q == 31376504) else (q == 31386109))))) else (if q < 31593945 then (if q < 31497752 then (if q < 31484628 then (if q < 31420463 then (q == 31393515) else (q == 31420463)) else (if q < 31485206 then (q == 31484628) else (q == 31485206))) else (if q < 31537281 then (if q < 31503148 then (q == 31497752) else (q == 31503148)) else (if q < 31555857 then (q == 31537281) else (q == 31555857)))) else (if q < 31731826 then (if q < 31713125 then (if q < 31691412 then (q == 31593945) else (q == 31691412)) else (if q < 31731609 then (q == 31713125) else (q == 31731609))) else (if q < 31830893 then (if q < 31734511 then (q == 31731826) else (q == 31734511)) else (if q < 31859376 then (q == 31830893) else (q == 31859376)))))))))) else (if q < 42334760 then (if q < 36605572 then (if q < 34062365 then (if q < 32907966 then (if q < 32318598 then (if q < 32056355 then (if q < 31973854 then (if q < 31901707 then (q == 31866913) else (if q < 31956265 then (q == 31901707) else (q == 31956265))) else (if q < 31998089 then (if q < 31978556 then (q == 31973854) else (q == 31978556)) else (if q < 32048818 then (q == 31998089) else (q == 32048818)))) else (if q < 32166560 then (if q < 32123461 then (if q < 32064967 then (q == 32056355) else (q == 32064967)) else (if q < 32124039 then (q == 32123461) else (q == 32124039))) else (if q < 32185297 then (if q < 32167355 then (q == 32166560) else (q == 32167355)) else (if q < 32232163 then (q == 32185297) else (q == 32232163))))) else (if q < 32606911 then (if q < 32462627 then (if q < 32388892 then (if q < 32321208 then (q == 32318598) else (q == 32321208)) else (if q < 32398497 then (q == 32388892) else (q == 32398497))) else (if q < 32518438 then (if q < 32497594 then (q == 32462627) else (q == 32497594)) else (if q < 32558990 then (q == 32518438) else (q == 32558990)))) else (if q < 32703800 then (if q < 32667692 then (if q < 32614448 then (q == 32606911) else (q == 32614448)) else (if q < 32685634 then (q == 32667692) else (q == 32685634))) else (if q < 32834026 then (if q < 32746899 then (q == 32703800) else (q == 32746899)) else (if q < 32879301 then (q == 32834026) else (q == 32879301)))))) else (if q < 33509375 then (if q < 33136427 then (if q < 33041862 then (if q < 32951065 then (if q < 32914095 then (q == 32907966) else (q == 32914095)) else (if q < 32951282 then (q == 32951065) else (q == 32951282))) else (if q < 33068100 then (if q < 33049399 then (q == 33041862) else (q == 33049399)) else (if q < 33068743 then (q == 33068100) else (q == 33068743)))) else (if q < 33247132 then (if q < 33161042 then (if q < 33139329 then (q == 33136427) else (q == 33139329)) else (if q < 33179743 then (q == 33161042) else (q == 33179743))) else (if q < 33306525 then (if q < 33265973 then (q == 33247132) else (q == 33265973)) else (if q < 33504272 then (q == 33306525) else (q == 33504272))))) else (if q < 33698817 then (if q < 33626836 then (if q < 33581561 then (if q < 33571378 then (q == 33509375) else (q == 33571378)) else (if q < 33590115 then (q == 33581561) else (q == 33590115))) else (if q < 33680080 then (if q < 33633214 then (q == 33626836) else (q == 33633214)) else (if q < 33698600 then (q == 33680080) else (q == 33698600)))) else (if q < 33815635 then (if q < 33789397 then (if q < 33766515 then (q == 33698817) else (q == 33766515)) else (if q < 33796934 then (q == 33789397) else (q == 33796934))) else (if q < 33923256 then (if q < 33846414 then (q == 33815635) else (q == 33846414)) else (if q < 34061787 then (q == 33923256) else (q == 34061787))))))) else (if q < 35439396 then (if q < 34670791 then (if q < 34355883 then (if q < 34256910 then (if q < 34133551 then (if q < 34090452 then (q == 34062365) else (q == 34090452)) else (if q < 34151717 then (q == 34133551) else (q == 34151717))) else (if q < 34269106 then (if q < 34259520 then (q == 34256910) else (q == 34259520)) else (if q < 34318913 then (q == 34269106) else (q == 34318913)))) else (if q < 34513151 then (if q < 34380749 then (if q < 34365488 then (q == 34355883) else (q == 34365488)) else (if q < 34429618 then (q == 34380749) else (q == 34429618))) else (if q < 34516660 then (if q < 34514050 then (q == 34513151) else (q == 34514050)) else (if q < 34593949 then (q == 34516660) else (q == 34593949))))) else (if q < 35038032 then (if q < 34846292 then (if q < 34713890 then (if q < 34691861 then (q == 34670791) else (q == 34691861)) else (if q < 34809322 then (q == 34713890) else (q == 34809322))) else (if q < 34923581 then (if q < 34881086 then (q == 34846292) else (q == 34881086)) else (if q < 35035091 then (q == 34923581) else (q == 35035091)))) else (if q < 35244851 then (if q < 35103418 then (if q < 35074753 then (q == 35038032) else (q == 35074753)) else (if q < 35146734 then (q == 35103418) else (q == 35146734))) else (if q < 35263552 then (if q < 35262653 then (q == 35244851) else (q == 35262653)) else (if q < 35281494 then (q == 35263552) else (q == 35281494)))))) else (if q < 36028778 then (if q < 35704827 then (if q < 35593184 then (if q < 35528441 then (if q < 35442006 then (q == 35439396) else (q == 35442006)) else (if q < 35538369 then (q == 35528441) else (q == 35538369))) else (if q < 35673924 then (if q < 35593827 then (q == 35593184) else (q == 35593827)) else (if q < 35695637 then (q == 35673924) else (q == 35695637)))) else (if q < 35813405 then (if q < 35782626 then (if q < 35717023 then (q == 35704827) else (q == 35717023)) else (if q < 35785567 then (q == 35782626) else (q == 35785567))) else (if q < 35961068 then (if q < 35956366 then (q == 35813405) else (q == 35956366)) else (if q < 36010188 then (q == 35961068) else (q == 36010188))))) else (if q < 36340719 then (if q < 36156796 then (if q < 36106067 then (if q < 36047479 then (q == 36028778) else (q == 36047479)) else (if q < 36118708 then (q == 36106067) else (q == 36118708))) else (if q < 36275976 then (if q < 36257239 then (q == 36156796) else (q == 36257239)) else (if q < 36285904 then (q == 36275976) else (q == 36285904)))) else (if q < 36464558 then (if q < 36371498 then (if q < 36343329 then (q == 36340719) else (q == 36343329)) else (if q < 36445139 then (q == 36371498) else (q == 36445139))) else (if q < 36589423 then (if q < 36560940 then (q == 36464558) else (q == 36560940)) else (if q < 36596960 then (q == 36589423) else (q == 36596960)))))))) else (if q < 39254712 then (if q < 37869376 then (if q < 37248485 then (if q < 37025478 then (if q < 36775670 then (if q < 36708603 then (if q < 36686312 then (q == 36605572) else (q == 36686312)) else (if q < 36729411 then (q == 36708603) else (q == 36729411))) else (if q < 36795014 then (if q < 36776313 then (q == 36775670) else (q == 36776313)) else (if q < 36887313 then (q == 36795014) else (q == 36887313)))) else (if q < 37143554 then (if q < 37119033 then (if q < 37041744 then (q == 37025478) else (q == 37041744)) else (if q < 37121841 then (q == 37119033) else (q == 37121841))) else (if q < 37229644 then (if q < 37192674 then (q == 37143554) else (q == 37192674)) else (if q < 37230543 then (q == 37229644) else (q == 37230543))))) else (if q < 37609348 then (if q < 37523205 then (if q < 37458105 then (if q < 37353107 then (q == 37248485) else (q == 37353107)) else (if q < 37476946 then (q == 37458105) else (q == 37476946))) else (if q < 37553984 then (if q < 37525815 then (q == 37523205) else (q == 37525815)) else (if q < 37604713 then (q == 37553984) else (q == 37604713)))) else (if q < 37779446 then (if q < 37723893 then (if q < 37612250 then (q == 37609348) else (q == 37612250)) else (if q < 37771909 then (q == 37723893) else (q == 37771909))) else (if q < 37788636 then (if q < 37788058 then (q == 37779446) else (q == 37788058)) else (if q < 37806578 then (q == 37788636) else (q == 37806578)))))) else (if q < 38640591 then (if q < 38242931 then (if q < 38134229 then (if q < 37977179 then (if q < 37891089 then (q == 37869376) else (q == 37891089)) else (if q < 38044877 then (q == 37977179) else (q == 38044877))) else (if q < 38239422 then (if q < 38224230 then (q == 38134229) else (q == 38224230)) else (if q < 38242032 then (q == 38239422) else (q == 38242032)))) else (if q < 38412130 then (if q < 38352248 then (if q < 38301519 then (q == 38242931) else (q == 38301519)) else (if q < 38359785 then (q == 38352248) else (q == 38359785))) else (if q < 38572563 then (if q < 38535593 then (q == 38412130) else (q == 38535593)) else (if q < 38624638 then (q == 38572563) else (q == 38624638))))) else (if q < 38989064 then (if q < 38792412 then (if q < 38696402 then (if q < 38653303 then (q == 38640591) else (q == 38653303)) else (if q < 38791834 then (q == 38696402) else (q == 38791834))) else (if q < 38881764 then (if q < 38801024 then (q == 38792412) else (q == 38801024)) else (if q < 38971122 then (q == 38881764) else (q == 38971122)))) else (if q < 39159665 then (if q < 38992469 then (if q < 38989567 then (q == 38989064) else (q == 38989567)) else (if q < 39057265 then (q == 38992469) else (q == 39057265))) else (if q < 39227363 then (if q < 39211396 then (q == 39159665) else (q == 39211396)) else (if q < 39254495 then (q == 39227363) else (q == 39254495))))))) else (if q < 40758825 then (if q < 40004857 then (if q < 39687339 then (if q < 39424518 then (if q < 39372173 then (if q < 39320098 then (q == 39254712) else (q == 39320098)) else (if q < 39421908 then (q == 39372173) else (q == 39421908))) else (if q < 39443937 then (if q < 39425096 then (q == 39424518) else (q == 39425096)) else (if q < 39576339 then (q == 39443937) else (q == 39576339)))) else (if q < 39974898 then (if q < 39804800 then (if q < 39755049 then (q == 39687339) else (q == 39755049)) else (if q < 39807702 then (q == 39804800) else (q == 39807702))) else (if q < 40002030 then (if q < 39983510 then (q == 39974898) else (q == 39983510)) else (if q < 40002247 then (q == 40002030) else (q == 40002247))))) else (if q < 40434874 then (if q < 40258488 then (if q < 40172053 then (if q < 40101220 then (q == 40004857) else (q == 40101220)) else (if q < 40239751 then (q == 40172053) else (q == 40239751))) else (if q < 40325841 then (if q < 40323231 then (q == 40258488) else (q == 40323231)) else (if q < 40393882 then (q == 40325841) else (q == 40393882)))) else (if q < 40591629 then (if q < 40437484 then (if q < 40436981 then (q == 40434874) else (q == 40436981)) else (if q < 40502584 then (q == 40437484) else (q == 40502584))) else (if q < 40659313 then (if q < 40607582 then (q == 40591629) else (q == 40607582)) else (if q < 40668918 then (q == 40659313) else (q == 40668918)))))) else (if q < 41505717 then (if q < 41073376 then (if q < 40869825 then (if q < 40820090 then (if q < 40768015 then (q == 40758825) else (q == 40768015)) else (if q < 40848755 then (q == 40820090) else (q == 40848755))) else (if q < 41007990 then (if q < 40987286 then (q == 40869825) else (q == 40987286)) else (if q < 41024256 then (q == 41007990) else (q == 41024256)))) else (if q < 41338521 then (if q < 41184516 then (if q < 41101545 then (q == 41073376) else (q == 41101545)) else (if q < 41335619 then (q == 41184516) else (q == 41335619))) else (if q < 41406848 then (if q < 41339164 then (q == 41338521) else (q == 41339164)) else (if q < 41450164 then (q == 41406848) else (q == 41450164))))) else (if q < 41841799 then (if q < 41706405 then (if q < 41617360 then (if q < 41508327 then (q == 41505717) else (q == 41508327)) else (if q < 41619970 then (q == 41617360) else (q == 41619970))) else (if q < 41771148 then (if q < 41755525 then (q == 41706405) else (q == 41755525)) else (if q < 41771791 then (q == 41771148) else (q == 41771791)))) else (if q < 42116835 then (if q < 42086056 then (if q < 41950501 then (q == 41841799) else (q == 41950501)) else (if q < 42088666 then (q == 42086056) else (q == 42088666))) else (if q < 42255862 then (if q < 42206742 then (q == 42116835) else (q == 42206742)) else (if q < 42284031 then (q == 42255862) else (q == 42284031))))))))) else (if q < 51470961 then (if q < 46512453 then (if q < 44485096 then (if q < 43302610 then (if q < 42783536 then (if q < 42518105 then (if q < 42350909 then (if q < 42342297 then (q == 42334760) else (q == 42342297)) else (if q < 42453940 then (q == 42350909) else (q == 42453940))) else (if q < 42521293 then (if q < 42518683 then (q == 42518105) else (q == 42518683)) else (if q < 42589334 then (q == 42521293) else (q == 42589334)))) else (if q < 42954277 then (if q < 42864370 then (if q < 42787081 then (q == 42783536) else (q == 42787081)) else (if q < 42953634 then (q == 42864370) else (q == 42953634))) else (if q < 43098444 then (if q < 42974981 then (q == 42954277) else (q == 42974981)) else (if q < 43203442 then (q == 43098444) else (q == 43203442))))) else (if q < 43722516 then (if q < 43533973 then (if q < 43531071 then (if q < 43354685 then (q == 43302610) else (q == 43354685)) else (if q < 43533074 then (q == 43531071) else (q == 43533074))) else (if q < 43701169 then (if q < 43551915 then (q == 43533973) else (q == 43551915)) else (if q < 43703779 then (q == 43701169) else (q == 43703779)))) else (if q < 43984759 then (if q < 43966022 then (if q < 43790214 then (q == 43722516) else (q == 43790214)) else (if q < 43984542 then (q == 43966022) else (q == 43984542))) else (if q < 44280609 then (if q < 43987369 then (q == 43984759) else (q == 43987369)) else (if q < 44317900 then (q == 44280609) else (q == 44317900)))))) else (if q < 45389360 then (if q < 44802602 then (if q < 44713557 then (if q < 44545462 then (if q < 44537749 then (q == 44485096) else (q == 44537749)) else (if q < 44546361 then (q == 44545462) else (q == 44546361))) else (if q < 44734904 then (if q < 44715560 then (q == 44713557) else (q == 44715560)) else (if q < 44750527 then (q == 44734904) else (q == 44750527)))) else (if q < 45167028 then (if q < 44999832 then (if q < 44956733 then (q == 44802602) else (q == 44956733)) else (if q < 45065435 then (q == 44999832) else (q == 45065435))) else (if q < 45292997 then (if q < 45170433 then (q == 45167028) else (q == 45170433)) else (if q < 45321676 then (q == 45292997) else (q == 45321676))))) else (if q < 45879769 then (if q < 45550137 then (if q < 45463095 then (if q < 45432676 then (q == 45389360) else (q == 45432676)) else (if q < 45498062 then (q == 45463095) else (q == 45498062))) else (if q < 45728526 then (if q < 45727948 then (q == 45550137) else (q == 45727948)) else (if q < 45747367 then (q == 45728526) else (q == 45747367)))) else (if q < 46180211 then (if q < 46068568 then (if q < 45933013 then (q == 45879769) else (q == 45933013)) else (if q < 46071178 then (q == 46068568) else (q == 46071178))) else (if q < 46404650 then (if q < 46182821 then (q == 46180211) else (q == 46182821)) else (if q < 46475483 then (q == 46404650) else (q == 46475483))))))) else (if q < 49047947 then (if q < 47516485 then (if q < 46846882 then (if q < 46680548 then (if q < 46571846 then (if q < 46513352 then (q == 46512453) else (q == 46513352)) else (if q < 46629271 then (q == 46571846) else (q == 46629271))) else (if q < 46769593 then (if q < 46740914 then (q == 46680548) else (q == 46740914)) else (if q < 46818713 then (q == 46769593) else (q == 46818713)))) else (if q < 47152185 then (if q < 47062255 then (if q < 46911012 then (q == 46846882) else (q == 46911012)) else (if q < 47080956 then (q == 47062255) else (q == 47080956))) else (if q < 47327686 then (if q < 47259988 then (q == 47152185) else (q == 47259988)) else (if q < 47376806 then (q == 47327686) else (q == 47376806))))) else (if q < 48266630 then (if q < 47923400 then (if q < 47694939 then (if q < 47517128 then (q == 47516485) else (q == 47517128)) else (if q < 47811757 then (q == 47694939) else (q == 47811757))) else (if q < 48263121 then (if q < 48075221 then (q == 47923400) else (q == 48075221)) else (if q < 48264020 then (q == 48263121) else (q == 48264020)))) else (if q < 48559292 then (if q < 48510172 then (if q < 48442474 then (q == 48266630) else (q == 48442474)) else (if q < 48528873 then (q == 48510172) else (q == 48528873))) else (if q < 48707905 then (if q < 48596262 then (q == 48559292) else (q == 48596262)) else (if q < 48824723 then (q == 48707905) else (q == 48824723)))))) else (if q < 50356185 then (if q < 49608650 then (if q < 49278411 then (if q < 49275509 then (if q < 49257707 then (q == 49047947) else (q == 49257707)) else (if q < 49276408 then (q == 49275509) else (q == 49276408))) else (if q < 49445607 then (if q < 49343797 then (q == 49278411) else (q == 49343797)) else (if q < 49606040 then (q == 49445607) else (q == 49606040)))) else (if q < 49890391 then (if q < 49729879 then (if q < 49711038 then (q == 49608650) else (q == 49711038)) else (if q < 49778748 then (q == 49729879) else (q == 49778748))) else (if q < 50025946 then (if q < 50007209 then (q == 49890391) else (q == 50007209)) else (if q < 50290799 then (q == 50025946) else (q == 50290799))))) else (if q < 50791714 then (if q < 50526283 then (if q < 50458573 then (if q < 50457995 then (q == 50356185) else (q == 50457995)) else (if q < 50495864 then (q == 50458573) else (q == 50495864))) else (if q < 50788526 then (if q < 50723426 then (q == 50526283) else (q == 50723426)) else (if q < 50791136 then (q == 50788526) else (q == 50791136)))) else (if q < 51134697 then (if q < 51038334 then (if q < 50893524 then (q == 50791714) else (q == 50893524)) else (if q < 51053957 then (q == 51038334) else (q == 51053957))) else (if q < 51243399 then (if q < 51242500 then (q == 51134697) else (q == 51242500)) else (if q < 51359318 then (q == 51243399) else (q == 51359318)))))))) else (if q < 57549439 then (if q < 54338697 then (if q < 52653447 then (if q < 51974200 then (if q < 51641059 then (if q < 51538671 then (if q < 51473863 then (q == 51470961) else (q == 51473863)) else (if q < 51625106 then (q == 51538671) else (q == 51625106))) else (if q < 51804102 then (if q < 51801492 then (q == 51641059) else (q == 51801492)) else (if q < 51905912 then (q == 51804102) else (q == 51905912)))) else (if q < 52374608 then (if q < 52236443 then (if q < 52057733 then (q == 51974200) else (q == 52057733)) else (if q < 52257790 then (q == 52236443) else (q == 52257790))) else (if q < 52486251 then (if q < 52424986 then (q == 52374608) else (q == 52424986)) else (if q < 52541804 then (q == 52486251) else (q == 52541804))))) else (if q < 53240219 then (if q < 52986588 then (if q < 52807235 then (if q < 52690417 then (q == 52653447) else (q == 52690417)) else (if q < 52983978 then (q == 52807235) else (q == 52983978))) else (if q < 53073023 then (if q < 53005325 then (q == 52986588) else (q == 53005325)) else (if q < 53122143 then (q == 53073023) else (q == 53122143)))) else (if q < 53820558 then (if q < 53437952 then (if q < 53326309 then (q == 53240219) else (q == 53326309)) else (if q < 53554770 then (q == 53437952) else (q == 53554770))) else (if q < 53989721 then (if q < 53872903 then (q == 53820558) else (q == 53872903)) else (if q < 54008458 then (q == 53989721) else (q == 54008458)))))) else (if q < 55786614 then (if q < 55020846 then (if q < 54570060 then (if q < 54453242 then (if q < 54341599 then (q == 54338697) else (q == 54341599)) else (if q < 54508795 then (q == 54453242) else (q == 54508795))) else (if q < 54737256 then (if q < 54620438 then (q == 54570060) else (q == 54620438)) else (if q < 54774226 then (q == 54737256) else (q == 54774226)))) else (if q < 55456375 then (if q < 55351377 then (if q < 55089134 then (q == 55020846) else (q == 55089134)) else (if q < 55353987 then (q == 55351377) else (q == 55353987))) else (if q < 55521761 then (if q < 55521183 then (q == 55456375) else (q == 55521183)) else (if q < 55784004 then (q == 55521761) else (q == 55784004))))) else (if q < 56799294 then (if q < 56468763 then (if q < 56101522 then (if q < 55956712 then (q == 55786614) else (q == 55956712)) else (if q < 56203910 then (q == 56101522) else (q == 56203910))) else (if q < 56537051 then (if q < 56534149 then (q == 56468763) else (q == 56534149)) else (if q < 56704247 then (q == 56537051) else (q == 56704247)))) else (if q < 57104655 then (if q < 56969100 then (if q < 56966490 then (q == 56799294) else (q == 56966490)) else (if q < 56987837 then (q == 56969100) else (q == 56987837))) else (if q < 57545930 then (if q < 57216298 then (q == 57104655) else (q == 57216298)) else (if q < 57546829 then (q == 57545930) else (q == 57546829))))))) else (if q < 63723894 then (if q < 60812225 then (if q < 59183289 then (if q < 58552572 then (if q < 57803070 then (if q < 57716635 then (q == 57549439) else (q == 57716635)) else (if q < 58435754 then (q == 57803070) else (q == 58435754))) else (if q < 58993847 then (if q < 58728416 then (q == 58552572) else (q == 58728416)) else (if q < 59071646 then (q == 58993847) else (q == 59071646)))) else (if q < 60084034 then (if q < 59629739 then (if q < 59300107 then (q == 59183289) else (q == 59300107)) else (if q < 59741382 then (q == 59629739) else (q == 59741382))) else (if q < 60519563 then (if q < 60176333 then (q == 60084034) else (q == 60176333)) else (if q < 60642127 then (q == 60519563) else (q == 60642127))))) else (if q < 62090044 then (if q < 61529341 then (if q < 61077656 then (if q < 60923868 then (q == 60812225) else (q == 60923868)) else (if q < 61267098 then (q == 61077656) else (q == 61267098))) else (if q < 61824613 then (if q < 61531951 then (q == 61529341) else (q == 61531951)) else (if q < 61825191 then (q == 61824613) else (q == 61825191)))) else (if q < 62837579 then (if q < 62279486 then (if q < 62260142 then (q == 62090044) else (q == 62260142)) else (if q < 62609118 then (q == 62279486) else (q == 62609118))) else (if q < 63272530 then (if q < 63007677 then (q == 62837579) else (q == 63007677)) else (if q < 63291267 then (q == 63272530) else (q == 63291267)))))) else (if q < 67570528 then (if q < 65375076 then (if q < 64739184 then (if q < 64020065 then (if q < 63791604 then (q == 63723894) else (q == 63791604)) else (if q < 64057035 then (q == 64020065) else (q == 64057035))) else (if q < 64906380 then (if q < 64804570 then (q == 64739184) else (q == 64804570)) else (if q < 65239521 then (q == 64906380) else (q == 65239521)))) else (if q < 66387464 then (if q < 65807703 then (if q < 65486719 then (q == 65375076) else (q == 65486719)) else (if q < 65987056 then (q == 65807703) else (q == 65987056))) else (if q < 66822993 then (if q < 66820091 then (q == 66387464) else (q == 66820091)) else (if q < 66990189 then (q == 66822993) else (q == 66990189))))) else (if q < 69969568 then (if q < 68582916 then (if q < 68002577 then (if q < 67835381 then (q == 67570528) else (q == 67835381)) else (if q < 68354455 then (q == 68002577) else (q == 68354455))) else (if q < 69469231 then (if q < 68787082 then (q == 68582916) else (q == 68787082)) else (if q < 69802372 then (q == 69469231) else (q == 69802372)))) else (if q < 74532419 then (if q < 71553040 then (if q < 70549907 then (q == 69969568) else (q == 70549907)) else (if q < 72565428 then (q == 71553040) else (q == 72565428))) else (if q < 76272998 then (if q < 75090512 then (q == 74532419) else (q == 75090512)) else (if q < 80835849 then (q == 76272998) else (q == 80835849)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 248134985 19071070 hit4) (upCost.drop 0) 4 79815428 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 15) 2 80835849 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 15) 1 61303896 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 14) 2 80835849 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 80835849 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 80835849 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 14) 1 61603415 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 13) 2 80835849 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 80835849 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 80835849 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 1 62094868 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 12) 2 80835849 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 80835849 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 80835849 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 1 62640204 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 2 80835849 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 80835849 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 80835849 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 11) 1 62834610 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 10) 2 80835849 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 80835849 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 80835849 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 10) 1 63907861 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 9) 2 80835849 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 80835849 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 80835849 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 9) 1 64143797 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 8) 2 80835849 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 80835849 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 80835849 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 8) 1 64638174 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 7) 2 80835849 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 80835849 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 80835849 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 7) 1 64896927 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 6) 2 80835849 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 80835849 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 80835849 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 6) 1 66621428 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 5) 2 80835849 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 80835849 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 80835849 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 5) 1 68666653 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 4) 2 80835849 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 80835849 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 80835849 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 4) 1 69426088 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 3) 2 80835849 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 80835849 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 80835849 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 3) 1 69821174 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 2) 2 80835849 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 80835849 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 80835849 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 2) 1 70642995 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 1) 2 80835849 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 80835849 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 80835849 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 1) 1 71957633 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 80835849 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 2 80835849 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 2 80835849 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 248134985 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 248134985 98886498 2 4 19071070 18050649 downCost upCost queries hit4 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := SparseExchangePoints.answer
