import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 250076143+79671538 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 44076307 then (if q < 40085147 then (if q < 39137941 then (if q < 38280972 then (if q < 37985687 then (if q < 37872956 then (if q < 37847873 then (q == 37845443) else (q == 37847873)) else (if q < 37889695 then (q == 37872956) else (if q < 37954877 then (q == 37889695) else (q == 37954877)))) else (if q < 38181014 then (if q < 38001338 then (q == 37985687) else (if q < 38178404 then (q == 38001338) else (q == 38178404))) else (if q < 38198516 then (q == 38181014) else (if q < 38248144 then (q == 38198516) else (q == 38248144))))) else (if q < 38588110 then (if q < 38390406 then (if q < 38331869 then (q == 38280972) else (if q < 38334479 then (q == 38331869) else (q == 38334479))) else (if q < 38421216 then (q == 38390406) else (if q < 38434645 then (q == 38421216) else (q == 38434645)))) else (if q < 38946051 then (if q < 38683673 then (q == 38588110) else (if q < 38834408 then (q == 38683673) else (q == 38834408))) else (if q < 39028507 then (q == 38946051) else (if q < 39067329 then (q == 39028507) else (q == 39067329)))))) else (if q < 39433604 then (if q < 39320873 then (if q < 39220794 then (if q < 39168751 then (q == 39137941) else (if q < 39184147 then (q == 39168751) else (q == 39184147))) else (if q < 39290750 then (q == 39220794) else (if q < 39293360 then (q == 39290750) else (q == 39293360)))) else (if q < 39402794 then (if q < 39337612 then (q == 39320873) else (if q < 39400184 then (q == 39337612) else (q == 39400184))) else (if q < 39430994 then (q == 39402794) else (if q < 39431208 then (q == 39430994) else (q == 39431208))))) else (if q < 39856686 then (if q < 39703221 then (if q < 39693451 then (q == 39433604) else (if q < 39696061 then (q == 39693451) else (q == 39696061))) else (if q < 39814864 then (q == 39703221) else (if q < 39846796 then (q == 39814864) else (q == 39846796)))) else (if q < 39968329 then (if q < 39931682 then (q == 39856686) else (if q < 39956765 then (q == 39931682) else (q == 39956765))) else (if q < 40040895 then (q == 39968329) else (if q < 40068408 then (q == 40040895) else (q == 40068408))))))) else (if q < 42314381 then (if q < 41192920 then (if q < 40869074 then (if q < 40282325 then (if q < 40150329 then (q == 40085147) else (if q < 40181139 then (q == 40150329) else (q == 40181139))) else (if q < 40443596 then (q == 40282325) else (if q < 40715609 then (q == 40443596) else (q == 40715609)))) else (if q < 41052676 then (if q < 40969153 then (q == 40869074) else (if q < 41029860 then (q == 40969153) else (q == 41029860))) else (if q < 41151138 then (q == 41052676) else (if q < 41162110 then (q == 41151138) else (q == 41162110))))) else (if q < 41898673 then (if q < 41404682 then (if q < 41294713 then (q == 41192920) else (if q < 41304603 then (q == 41294713) else (q == 41304603))) else (if q < 41455377 then (q == 41404682) else (if q < 41813787 then (q == 41455377) else (q == 41813787)))) else (if q < 42152217 then (if q < 42042248 then (q == 41898673) else (if q < 42052138 then (q == 42042248) else (q == 42052138))) else (if q < 42160916 then (q == 42152217) else (if q < 42163526 then (q == 42160916) else (q == 42163526)))))) else (if q < 43164605 then (if q < 42903294 then (if q < 42500593 then (if q < 42316991 then (q == 42314381) else (if q < 42417070 then (q == 42316991) else (q == 42417070))) else (if q < 42610027 then (q == 42500593) else (if q < 42640837 then (q == 42610027) else (q == 42640837)))) else (if q < 42936144 then (if q < 42911061 then (q == 42903294) else (if q < 42928563 then (q == 42911061) else (q == 42928563))) else (if q < 43064526 then (q == 42936144) else (if q < 43136485 then (q == 43064526) else (q == 43136485))))) else (if q < 43388372 then (if q < 43261704 then (if q < 43245919 then (q == 43164605) else (if q < 43248128 then (q == 43245919) else (q == 43248128))) else (if q < 43276729 then (q == 43261704) else (if q < 43357562 then (q == 43276729) else (q == 43357562)))) else (if q < 43922842 then (if q < 43539186 then (q == 43388372) else (if q < 43650829 then (q == 43539186) else (q == 43650829))) else (if q < 44009239 then (q == 43922842) else (if q < 44050920 then (q == 44009239) else (q == 44050920)))))))) else (if q < 47704025 then (if q < 46024760 then (if q < 45131596 then (if q < 44551574 then (if q < 44258307 then (if q < 44148873 then (q == 44076307) else (q == 44148873)) else (if q < 44289117 then (q == 44258307) else (if q < 44384061 then (q == 44289117) else (q == 44384061)))) else (if q < 44724646 then (if q < 44584402 then (q == 44551574) else (if q < 44693836 then (q == 44584402) else (q == 44693836))) else (if q < 44987103 then (q == 44724646) else (if q < 45012372 then (q == 44987103) else (q == 45012372))))) else (if q < 45596790 then (if q < 45441371 then (if q < 45331937 then (q == 45131596) else (if q < 45370759 then (q == 45331937) else (q == 45370759))) else (if q < 45472181 then (q == 45441371) else (if q < 45524224 then (q == 45472181) else (q == 45524224)))) else (if q < 45737034 then (if q < 45706224 then (q == 45596790) else (if q < 45734638 then (q == 45706224) else (q == 45734638))) else (if q < 45999491 then (q == 45737034) else (if q < 46006651 then (q == 45999491) else (q == 46006651)))))) else (if q < 46747026 then (if q < 46256108 then (if q < 46134729 then (if q < 46115864 then (q == 46024760) else (if q < 46118294 then (q == 46115864) else (q == 46118294))) else (if q < 46160116 then (q == 46134729) else (if q < 46225298 then (q == 46160116) else (q == 46225298)))) else (if q < 46453759 then (if q < 46271759 then (q == 46256108) else (if q < 46344325 then (q == 46271759) else (q == 46344325))) else (if q < 46484569 then (q == 46453759) else (if q < 46518565 then (q == 46484569) else (q == 46518565))))) else (if q < 47370884 then (if q < 47172504 then (if q < 47019039 then (q == 46747026) else (if q < 47147117 then (q == 47019039) else (q == 47147117))) else (if q < 47230640 then (q == 47172504) else (if q < 47340074 then (q == 47230640) else (q == 47340074)))) else (if q < 47608033 then (if q < 47454568 then (q == 47370884) else (if q < 47563781 then (q == 47454568) else (q == 47563781))) else (if q < 47633341 then (q == 47608033) else (if q < 47673215 then (q == 47633341) else (q == 47673215))))))) else (if q < 50436271 then (if q < 49114108 then (if q < 48420750 then (if q < 48202103 then (if q < 47966482 then (q == 47704025) else (if q < 47991751 then (q == 47966482) else (q == 47991751))) else (if q < 48311316 then (q == 48202103) else (if q < 48355568 then (q == 48311316) else (q == 48355568)))) else (if q < 48620421 then (if q < 48451560 then (q == 48420750) else (if q < 48466956 then (q == 48451560) else (q == 48466956))) else (if q < 48714017 then (q == 48620421) else (if q < 48986030 then (q == 48714017) else (q == 48986030))))) else (if q < 49454693 then (if q < 49314449 then (if q < 49139495 then (q == 49114108) else (if q < 49214491 then (q == 49139495) else (q == 49214491))) else (if q < 49367956 then (q == 49314449) else (if q < 49423883 then (q == 49367956) else (q == 49423883)))) else (if q < 50254271 then (if q < 49717150 then (q == 49454693) else (if q < 50100806 then (q == 49717150) else (q == 50100806))) else (if q < 50326837 then (q == 50254271) else (if q < 50433947 then (q == 50326837) else (q == 50433947)))))) else (if q < 53197003 then (if q < 52184615 then (if q < 50729538 then (if q < 50467081 then (q == 50436271) else (if q < 50587412 then (q == 50467081) else (q == 50587412))) else (if q < 51181482 then (q == 50729538) else (if q < 51334947 then (q == 51181482) else (q == 51334947)))) else (if q < 52403262 then (if q < 52293828 then (q == 52184615) else (if q < 52338080 then (q == 52293828) else (q == 52338080))) else (if q < 52434072 then (q == 52403262) else (if q < 52696529 then (q == 52434072) else (q == 52696529))))) else (if q < 58597258 then (if q < 55163994 then (if q < 53350468 then (q == 53197003) else (if q < 54295181 then (q == 53350468) else (q == 54295181))) else (if q < 55317459 then (q == 55163994) else (if q < 55417538 then (q == 55317459) else (q == 55417538)))) else (if q < 58999959 then (if q < 58706692 then (q == 58597258) else (if q < 58737502 then (q == 58706692) else (q == 58737502))) else (if q < 61467424 then (q == 58999959) else (if q < 61620889 then (q == 61467424) else (q == 61620889)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 250076143 37793378 hit4) (upCost.drop 0) 4 41878160 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 8) 3 61620889 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 8) 2 43619650 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 7) 3 61620889 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 3 61620889 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 3 61620889 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 7) 2 44692901 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 6) 3 61620889 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 3 61620889 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 3 61620889 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 10) 2 44928837 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 10) 1 26187856 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 9) 2 44928837 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 44928837 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 44928837 16692052
    (by decide) (by decide) down4Chunk5 down4Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 9) 1 26733192 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 8) 2 44928837 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 44928837 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 44928837 16692052
    (by decide) (by decide) down4Chunk7 down4Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 8) 1 26927598 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 7) 2 44928837 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 44928837 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 44928837 16692052
    (by decide) (by decide) down4Chunk9 down4Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 7) 1 28000849 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 6) 2 44928837 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 44928837 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 44928837 16692052
    (by decide) (by decide) down4Chunk11 down4Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 5) 3 61620889 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 3 61620889 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 3 61620889 0
    (by decide) (by decide) down4Chunk4 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 12) 2 45423214 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 12) 1 25891261 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 11) 2 45423214 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 45423214 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 45423214 16197675
    (by decide) (by decide) down4Chunk15 down4Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 11) 1 26190780 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 10) 2 45423214 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 45423214 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 45423214 16197675
    (by decide) (by decide) down4Chunk17 down4Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 10) 1 26682233 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 9) 2 45423214 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 45423214 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 45423214 16197675
    (by decide) (by decide) down4Chunk19 down4Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 9) 1 27227569 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 8) 2 45423214 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 45423214 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 45423214 16197675
    (by decide) (by decide) down4Chunk21 down4Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 8) 1 27421975 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 7) 2 45423214 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 45423214 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 45423214 16197675
    (by decide) (by decide) down4Chunk23 down4Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 7) 1 28495226 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 6) 2 45423214 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 45423214 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 45423214 16197675
    (by decide) (by decide) down4Chunk25 down4Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 6) 1 28731162 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 5) 2 45423214 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 45423214 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 45423214 16197675
    (by decide) (by decide) down4Chunk27 down4Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 4) 3 61620889 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 3 61620889 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 3 61620889 0
    (by decide) (by decide) down4Chunk14 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 12) 2 45681967 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 12) 1 26150014 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 11) 2 45681967 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 45681967 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 45681967 15938922
    (by decide) (by decide) down4Chunk31 down4Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 11) 1 26449533 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 10) 2 45681967 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 45681967 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 45681967 15938922
    (by decide) (by decide) down4Chunk33 down4Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 10) 1 26940986 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 9) 2 45681967 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 45681967 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 45681967 15938922
    (by decide) (by decide) down4Chunk35 down4Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 9) 1 27486322 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 8) 2 45681967 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 45681967 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 45681967 15938922
    (by decide) (by decide) down4Chunk37 down4Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 8) 1 27680728 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 7) 2 45681967 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 45681967 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 45681967 15938922
    (by decide) (by decide) down4Chunk39 down4Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 7) 1 28753979 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 6) 2 45681967 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 45681967 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 45681967 15938922
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 6) 1 28989915 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 5) 2 45681967 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 45681967 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 45681967 15938922
    (by decide) (by decide) down4Chunk43 down4Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 5) 1 29484292 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 4) 2 45681967 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 45681967 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 45681967 15938922
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 3) 3 61620889 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 3 61620889 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 3 61620889 0
    (by decide) (by decide) down4Chunk30 down4Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 12) 2 47406468 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 12) 1 27874515 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 11) 2 47406468 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 47406468 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 47406468 14214421
    (by decide) (by decide) down4Chunk49 down4Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 11) 1 28174034 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 10) 2 47406468 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 47406468 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 47406468 14214421
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 10) 1 28665487 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 9) 2 47406468 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 47406468 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 47406468 14214421
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 9) 1 29210823 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 8) 2 47406468 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 47406468 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 47406468 14214421
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 8) 1 29405229 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 7) 2 47406468 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 47406468 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 47406468 14214421
    (by decide) (by decide) down4Chunk57 down4Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 7) 1 30478480 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 6) 2 47406468 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 47406468 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 47406468 14214421
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 6) 1 30714416 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 5) 2 47406468 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 47406468 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 47406468 14214421
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 5) 1 31208793 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 4) 2 47406468 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 47406468 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 47406468 14214421
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 4) 1 31467546 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 3) 2 47406468 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 2 47406468 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 2 47406468 14214421
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 2) 3 61620889 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 3) 3 61620889 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 3) 3 61620889 0
    (by decide) (by decide) down4Chunk48 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 12) 2 49451693 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 12) 1 29919740 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 11) 2 49451693 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 49451693 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 49451693 12169196
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 11) 1 30219259 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 10) 2 49451693 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 49451693 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 49451693 12169196
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 10) 1 30710712 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 9) 2 49451693 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 49451693 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 49451693 12169196
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 9) 1 31256048 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 8) 2 49451693 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 49451693 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 49451693 12169196
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 8) 1 31450454 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 7) 2 49451693 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 49451693 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 49451693 12169196
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 7) 1 32523705 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 6) 2 49451693 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 49451693 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 49451693 12169196
    (by decide) (by decide) down4Chunk79 down4Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 6) 1 32759641 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 5) 2 49451693 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 49451693 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 49451693 12169196
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 5) 1 33254018 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 4) 2 49451693 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 49451693 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 49451693 12169196
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 4) 1 33512771 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 3) 2 49451693 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 2 49451693 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 2 49451693 12169196
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 3) 1 35237272 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 2) 2 49451693 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 3) 2 49451693 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 3) 2 49451693 12169196
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 1) 3 61620889 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 2) 3 61620889 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 2) 3 61620889 0
    (by decide) (by decide) down4Chunk68 down4Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 12) 2 50211128 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 12) 1 30679175 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 11) 2 50211128 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 12) 2 50211128 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 12) 2 50211128 11409761
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 11) 1 30978694 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 10) 2 50211128 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 11) 2 50211128 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 11) 2 50211128 11409761
    (by decide) (by decide) down4Chunk93 down4Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 10) 1 31470147 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 9) 2 50211128 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 10) 2 50211128 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 10) 2 50211128 11409761
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 9) 1 32015483 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 8) 2 50211128 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 9) 2 50211128 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 9) 2 50211128 11409761
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 8) 1 32209889 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 7) 2 50211128 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 8) 2 50211128 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 8) 2 50211128 11409761
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 7) 1 33283140 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 6) 2 50211128 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 7) 2 50211128 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 7) 2 50211128 11409761
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 6) 1 33519076 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 5) 2 50211128 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 6) 2 50211128 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 6) 2 50211128 11409761
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 5) 1 34013453 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 4) 2 50211128 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 5) 2 50211128 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 5) 2 50211128 11409761
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 4) 1 34272206 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 3) 2 50211128 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 4) 2 50211128 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 4) 2 50211128 11409761
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 3) 1 35996707 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 2) 2 50211128 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 3) 2 50211128 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 3) 2 50211128 11409761
    (by decide) (by decide) down4Chunk109 down4Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 2) 1 38041932 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 1) 2 50211128 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 2) 2 50211128 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 2) 2 50211128 11409761
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 61620889 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 1) 3 61620889 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 1) 3 61620889 0
    (by decide) (by decide) down4Chunk90 down4Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 250076143 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 250076143 79671538 3 4 37793378 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([11409761,12169196,14214421] : List ℕ).toFinset downCost.toFinset 3 14214421 37793378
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := SparseExchangePoints.answer
