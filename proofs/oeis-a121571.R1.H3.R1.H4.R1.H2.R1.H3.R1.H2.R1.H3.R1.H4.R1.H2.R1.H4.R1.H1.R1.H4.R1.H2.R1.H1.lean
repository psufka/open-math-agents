import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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



private def downCost : List ℕ := [5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893,75601084,81352677,89446643,93681496,102539710,114367759,116837373,129723944,132411344,140699922,146417781,155289836,167685426,174132387,177419440,184122539,205290708,220315550,228111025,244283731,252667298,265623175,292945058,297686297,342869855,358969263,387004331,404566435,422699094,428872213,447784652,480643305,501181736,522353146,529553166,551588596,574287245,589794634,597662289,646494914,689374140,698194471,716083718,743546803,771777435,781360657,840713652,861216957,892660769,935894595,992089751,1038811605,1099480304,1149872922,1188775279,1228644767,1255769566,1311348856,1354215641,1383365542]
private def queries : List ℕ := [216570283,220883324]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 146865435+74017889 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 26781646 then (if q < 23603419 then (if q < 22277587 then (if q < 21824742 then (if q < 21458732 then (if q < 21327548 then (if q < 21253275 then (if q < 21159237 then (q == 21139020) else (q == 21159237)) else (if q < 21313535 then (q == 21253275) else (q == 21313535))) else (if q < 21403873 then (if q < 21377739 then (q == 21327548) else (q == 21377739)) else (if q < 21441983 then (q == 21403873) else (q == 21441983)))) else (if q < 21596281 then (if q < 21546090 then (if q < 21485212 then (q == 21458732) else (q == 21485212)) else (if q < 21593669 then (q == 21546090) else (q == 21593669))) else (if q < 21681738 then (if q < 21613030 then (q == 21596281) else (q == 21613030)) else (if q < 21721070 then (q == 21681738) else (if q < 21795129 then (q == 21721070) else (q == 21795129)))))) else (if q < 21964484 then (if q < 21903606 then (if q < 21856007 then (if q < 21841491 then (q == 21824742) else (q == 21841491)) else (if q < 21872756 then (q == 21856007) else (q == 21872756))) else (if q < 21926133 then (if q < 21909384 then (q == 21903606) else (q == 21909384)) else (if q < 21926810 then (q == 21926133) else (q == 21926810)))) else (if q < 22098744 then (if q < 22059982 then (if q < 21999722 then (q == 21964484) else (q == 21999722)) else (if q < 22061070 then (q == 22059982) else (q == 22061070))) else (if q < 22169547 then (if q < 22151408 then (q == 22098744) else (q == 22151408)) else (if q < 22208879 then (q == 22169547) else (if q < 22269139 then (q == 22208879) else (q == 22269139))))))) else (if q < 22825656 then (if q < 22528865 then (if q < 22360565 then (if q < 22337847 then (if q < 22293625 then (q == 22277587) else (q == 22293625)) else (if q < 22343816 then (q == 22337847) else (q == 22343816))) else (if q < 22468605 then (if q < 22429273 then (q == 22360565) else (q == 22429273)) else (if q < 22497600 then (q == 22468605) else (q == 22497600)))) else (if q < 22712019 then (if q < 22620593 then (if q < 22586937 then (q == 22528865) else (q == 22586937)) else (if q < 22637342 then (q == 22620593) else (q == 22637342))) else (if q < 22771602 then (if q < 22754853 then (q == 22712019) else (q == 22754853)) else (if q < 22772279 then (q == 22771602) else (if q < 22807517 then (q == 22772279) else (q == 22807517)))))) else (if q < 23243046 then (if q < 23016674 then (if q < 22915994 then (if q < 22869683 then (q == 22825656) else (q == 22869683)) else (if q < 22929943 then (q == 22915994) else (q == 22929943))) else (if q < 23054348 then (if q < 23041586 then (q == 23016674) else (q == 23041586)) else (if q < 23085382 then (q == 23054348) else (if q < 23216566 then (q == 23085382) else (q == 23216566))))) else (if q < 23370864 then (if q < 23320673 then (if q < 23303924 then (q == 23243046) else (q == 23303924)) else (if q < 23368128 then (q == 23320673) else (q == 23368128))) else (if q < 23525792 then (if q < 23384877 then (q == 23370864) else (q == 23384877)) else (if q < 23542541 then (q == 23525792) else (if q < 23599325 then (q == 23542541) else (q == 23599325)))))))) else (if q < 24967731 then (if q < 24259528 then (if q < 23966713 then (if q < 23808482 then (if q < 23737679 then (if q < 23677478 then (q == 23603419) else (q == 23677478)) else (if q < 23791733 then (q == 23737679) else (q == 23791733))) else (if q < 23916522 then (if q < 23882071 then (q == 23808482) else (q == 23882071)) else (if q < 23942331 then (q == 23916522) else (q == 23942331)))) else (if q < 24068208 then (if q < 24026973 then (if q < 23976782 then (q == 23966713) else (q == 23976782)) else (if q < 24051459 then (q == 24026973) else (q == 24051459))) else (if q < 24159936 then (if q < 24118399 then (q == 24068208) else (q == 24118399)) else (if q < 24220196 then (q == 24159936) else (if q < 24255434 then (q == 24220196) else (q == 24255434)))))) else (if q < 24637202 then (if q < 24411214 then (if q < 24393788 then (if q < 24350954 then (q == 24259528) else (q == 24350954)) else (if q < 24395176 then (q == 24393788) else (q == 24395176))) else (if q < 24502265 then (if q < 24464591 then (q == 24411214) else (q == 24464591)) else (if q < 24538180 then (q == 24502265) else (if q < 24554929 then (q == 24538180) else (q == 24554929))))) else (if q < 24774508 then (if q < 24689866 then (if q < 24653951 then (q == 24637202) else (q == 24653951)) else (if q < 24724317 then (q == 24689866) else (q == 24724317))) else (if q < 24816045 then (if q < 24812182 then (q == 24774508) else (q == 24812182)) else (if q < 24832794 then (q == 24816045) else (if q < 24882985 then (q == 24832794) else (q == 24882985))))))) else (if q < 26108788 then (if q < 25361253 then (if q < 25142711 then (if q < 25098915 then (if q < 25007063 then (q == 24967731) else (q == 25007063)) else (if q < 25125395 then (q == 25098915) else (q == 25125395))) else (if q < 25300375 then (if q < 25249800 then (q == 25142711) else (q == 25249800)) else (if q < 25310060 then (q == 25300375) else (q == 25310060)))) else (if q < 25849062 then (if q < 25755024 then (if q < 25566316 then (q == 25361253) else (q == 25566316)) else (if q < 25798871 then (q == 25755024) else (q == 25798871))) else (if q < 25909322 then (if q < 25859131 then (q == 25849062) else (q == 25859131)) else (if q < 26017362 then (q == 25909322) else (if q < 26034111 then (q == 26017362) else (q == 26034111)))))) else (if q < 26451117 then (if q < 26260099 then (if q < 26169048 then (if q < 26137783 then (q == 26108788) else (q == 26137783)) else (if q < 26222425 then (q == 26169048) else (q == 26222425))) else (if q < 26277525 then (if q < 26276137 then (q == 26260099) else (q == 26276137)) else (if q < 26312763 then (q == 26277525) else (if q < 26411785 then (q == 26312763) else (q == 26411785))))) else (if q < 26590628 then (if q < 26505171 then (if q < 26454980 then (q == 26451117) else (q == 26454980)) else (if q < 26521920 then (q == 26505171) else (q == 26521920))) else (if q < 26656857 then (if q < 26606666 then (q == 26590628) else (q == 26606666)) else (if q < 26694531 then (q == 26656857) else (if q < 26764897 then (q == 26694531) else (q == 26764897))))))))) else (if q < 31663681 then (if q < 28815306 then (if q < 28050720 then (if q < 27367389 then (if q < 27025060 then (if q < 26933634 then (if q < 26873374 then (q == 26781646) else (q == 26873374)) else (if q < 27007634 then (q == 26933634) else (q == 27007634))) else (if q < 27182724 then (if q < 27067894 then (q == 27025060) else (q == 27067894)) else (if q < 27350640 then (q == 27182724) else (q == 27350640)))) else (if q < 27838833 then (if q < 27616965 then (if q < 27556705 then (q == 27367389) else (q == 27556705)) else (if q < 27681169 then (q == 27616965) else (q == 27681169))) else (if q < 27899711 then (if q < 27899034 then (q == 27838833) else (q == 27899034)) else (if q < 27916460 then (q == 27899711) else (if q < 28033971 then (q == 27916460) else (q == 28033971)))))) else (if q < 28364500 then (if q < 28212814 then (if q < 28142448 then (if q < 28104774 then (q == 28050720) else (q == 28104774)) else (if q < 28195112 then (q == 28142448) else (q == 28195112))) else (if q < 28279754 then (if q < 28229563 then (q == 28212814) else (q == 28229563)) else (if q < 28333466 then (q == 28279754) else (q == 28333466)))) else (if q < 28646569 then (if q < 28512309 then (if q < 28472977 then (q == 28364500) else (q == 28472977)) else (if q < 28572569 then (q == 28512309) else (q == 28572569))) else (if q < 28663995 then (if q < 28647246 then (q == 28646569) else (q == 28647246)) else (if q < 28706829 then (q == 28663995) else (if q < 28798557 then (q == 28706829) else (q == 28798557))))))) else (if q < 30330403 then (if q < 29546092 then (if q < 28989575 then (if q < 28889983 then (if q < 28851221 then (q == 28815306) else (q == 28851221)) else (if q < 28950243 then (q == 28889983) else (q == 28950243))) else (if q < 29129086 then (if q < 29125223 then (q == 28989575) else (q == 29125223)) else (if q < 29320104 then (q == 29129086) else (q == 29320104)))) else (if q < 30091300 then (if q < 29674294 then (if q < 29562841 then (q == 29546092) else (q == 29562841)) else (if q < 29781383 then (q == 29674294) else (q == 29781383))) else (if q < 30111912 then (if q < 30095163 then (q == 30091300) else (q == 30095163)) else (if q < 30162103 then (q == 30111912) else (if q < 30270143 then (q == 30162103) else (q == 30270143)))))) else (if q < 30818212 then (if q < 30573140 then (if q < 30437492 then (if q < 30421829 then (q == 30330403) else (q == 30421829)) else (if q < 30528918 then (q == 30437492) else (q == 30528918))) else (if q < 30747409 then (if q < 30589178 then (q == 30573140) else (q == 30589178)) else (if q < 30764158 then (q == 30747409) else (if q < 30768021 then (q == 30764158) else (q == 30768021))))) else (if q < 31185027 then (if q < 31007572 then (if q < 30855886 then (q == 30818212) else (q == 30855886)) else (if q < 31077938 then (q == 31007572) else (q == 31077938))) else (if q < 31320675 then (if q < 31186415 then (q == 31185027) else (q == 31186415)) else (if q < 31539217 then (q == 31320675) else (if q < 31603421 then (q == 31539217) else (q == 31603421)))))))) else (if q < 35060450 then (if q < 32960287 then (if q < 32455489 then (if q < 32212075 then (if q < 32152492 then (if q < 31869746 then (q == 31663681) else (q == 31869746)) else (if q < 32195326 then (q == 32152492) else (q == 32195326))) else (if q < 32286752 then (if q < 32212752 then (q == 32212075) else (q == 32212752)) else (if q < 32347012 then (q == 32286752) else (q == 32347012)))) else (if q < 32646507 then (if q < 32525855 then (if q < 32494821 then (q == 32455489) else (q == 32494821)) else (if q < 32629758 then (q == 32525855) else (q == 32629758))) else (if q < 32825350 then (if q < 32808601 then (q == 32646507) else (q == 32808601)) else (if q < 32942861 then (q == 32825350) else (if q < 32959610 then (q == 32942861) else (q == 32959610)))))) else (if q < 34252655 then (if q < 33242356 then (if q < 33111598 then (if q < 33051338 then (q == 32960287) else (q == 33051338)) else (if q < 33203024 then (q == 33111598) else (q == 33203024))) else (if q < 33859133 then (if q < 33302616 then (q == 33242356) else (q == 33302616)) else (if q < 34077675 then (q == 33859133) else (if q < 34094424 then (q == 34077675) else (q == 34094424))))) else (if q < 34690273 then (if q < 34408204 then (if q < 34404341 then (q == 34252655) else (q == 34404341)) else (if q < 34583184 then (q == 34408204) else (q == 34583184))) else (if q < 34825210 then (if q < 34750533 then (q == 34690273) else (q == 34750533)) else (if q < 34841959 then (q == 34825210) else (if q < 35000190 then (q == 34841959) else (q == 35000190))))))) else (if q < 37538648 then (if q < 36508367 then (if q < 35916462 then (if q < 35498068 then (if q < 35168927 then (q == 35060450) else (q == 35168927)) else (if q < 35852258 then (q == 35498068) else (q == 35852258))) else (if q < 36448107 then (if q < 36135004 then (q == 35916462) else (q == 36135004)) else (if q < 36465533 then (q == 36448107) else (q == 36465533)))) else (if q < 36882539 then (if q < 36791113 then (if q < 36599793 then (q == 36508367) else (q == 36599793)) else (if q < 36807862 then (q == 36791113) else (q == 36807862))) else (if q < 37121642 then (if q < 36942799 then (q == 36882539) else (q == 36942799)) else (if q < 37255902 then (q == 37121642) else (if q < 37364379 then (q == 37255902) else (q == 37364379)))))) else (if q < 40448045 then (if q < 38565696 then (if q < 38330456 then (if q < 37555397 then (q == 37538648) else (q == 37555397)) else (if q < 38390716 then (q == 38330456) else (q == 38390716))) else (if q < 39003314 then (if q < 38986565 then (q == 38565696) else (q == 38986565)) else (if q < 39138251 then (q == 39003314) else (if q < 39313231 then (q == 39138251) else (q == 39313231))))) else (if q < 41195580 then (if q < 41043894 then (if q < 40761148 then (q == 40448045) else (q == 40761148)) else (if q < 41104154 then (q == 41043894) else (q == 41104154))) else (if q < 42643497 then (if q < 41851689 then (q == 41195580) else (q == 41851689)) else (if q < 43299606 then (q == 42643497) else (if q < 45356935 then (q == 43299606) else (q == 45356935))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 146865435 21098794 hit5) (upCost.drop 0) 5 52919095 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 29) 3 45356935 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 29) 2 31385054 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 28) 3 45356935 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 29) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 29) 3 45356935 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 28) 2 31406973 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 27) 3 45356935 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 28) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 28) 3 45356935 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 27) 2 31419417 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 26) 3 45356935 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 27) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 27) 3 45356935 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 26) 2 31463383 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 25) 3 45356935 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 26) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 26) 3 45356935 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 25) 2 31498834 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 24) 3 45356935 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 25) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 25) 3 45356935 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 24) 2 31562517 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 23) 3 45356935 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 24) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 24) 3 45356935 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 23) 2 31669963 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 22) 3 45356935 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 23) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 23) 3 45356935 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 22) 2 31734676 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 21) 3 45356935 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 22) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 22) 3 45356935 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 21) 2 31770053 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 20) 3 45356935 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 21) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 21) 3 45356935 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 20) 2 31847256 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 19) 3 45356935 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 20) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 20) 3 45356935 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 19) 2 31889250 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 18) 3 45356935 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 19) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 19) 3 45356935 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 18) 2 31980455 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 17) 3 45356935 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 18) 3 45356935 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 18) 3 45356935 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 17) 2 32385027 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 16) 3 45356935 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 17) 3 45356935 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 17) 3 45356935 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 16) 2 32528174 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 15) 3 45356935 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 16) 3 45356935 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 16) 3 45356935 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 15) 2 32768905 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 14) 3 45356935 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 15) 3 45356935 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 15) 3 45356935 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 14) 2 32856512 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 13) 3 45356935 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 14) 3 45356935 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 14) 3 45356935 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 13) 2 33354776 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 12) 3 45356935 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 13) 3 45356935 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 13) 3 45356935 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 12) 2 33467281 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 11) 3 45356935 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 12) 3 45356935 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 12) 3 45356935 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 11) 2 33832646 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 10) 3 45356935 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 11) 3 45356935 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 11) 3 45356935 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 10) 2 34242390 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 9) 3 45356935 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 3 45356935 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 3 45356935 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 10) 2 34541909 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 10) 1 23427364 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 9) 2 34541909 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 34541909 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 34541909 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 8) 3 45356935 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 3 45356935 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 3 45356935 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 10) 2 35033362 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 10) 1 23918817 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 9) 2 35033362 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 35033362 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 35033362 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 9) 1 24218336 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 8) 2 35033362 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 35033362 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 35033362 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 3 45356935 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 3 45356935 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 3 45356935 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 10) 2 35578698 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 10) 1 24464153 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 9) 2 35578698 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 35578698 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 35578698 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 9) 1 24763672 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 8) 2 35578698 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 35578698 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 35578698 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 8) 1 25255125 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 7) 2 35578698 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 35578698 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 35578698 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 6) 3 45356935 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 3 45356935 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 3 45356935 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 10) 2 35773104 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 10) 1 24658559 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 9) 2 35773104 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 35773104 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 35773104 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 9) 1 24958078 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 8) 2 35773104 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 35773104 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 35773104 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 8) 1 25449531 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 7) 2 35773104 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 35773104 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 35773104 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 7) 1 25994867 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 6) 2 35773104 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 35773104 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 35773104 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 5) 3 45356935 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 3 45356935 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 3 45356935 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 10) 2 36846355 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 10) 1 25731810 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 9) 2 36846355 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 36846355 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 36846355 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 9) 1 26031329 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 8) 2 36846355 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 36846355 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 36846355 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 8) 1 26522782 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 7) 2 36846355 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 36846355 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 36846355 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 7) 1 27068118 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 6) 2 36846355 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 36846355 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 36846355 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 6) 1 27262524 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 5) 2 36846355 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 36846355 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 36846355 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 4) 3 45356935 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 3 45356935 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 3 45356935 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 10) 2 37082291 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 10) 1 25967746 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 9) 2 37082291 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 37082291 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 37082291 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 9) 1 26267265 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 8) 2 37082291 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 37082291 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 37082291 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 8) 1 26758718 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 7) 2 37082291 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 37082291 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 37082291 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 7) 1 27304054 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 6) 2 37082291 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 37082291 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 37082291 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 6) 1 27498460 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 5) 2 37082291 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 37082291 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 37082291 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 5) 1 28571711 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 4) 2 37082291 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 37082291 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 37082291 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 3) 3 45356935 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 3 45356935 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 3 45356935 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 10) 2 37576668 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 10) 1 26462123 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 9) 2 37576668 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 37576668 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 37576668 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 9) 1 26761642 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 8) 2 37576668 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 37576668 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 37576668 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 8) 1 27253095 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 7) 2 37576668 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 37576668 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 37576668 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 7) 1 27798431 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 6) 2 37576668 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 37576668 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 37576668 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 6) 1 27992837 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 5) 2 37576668 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 37576668 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 37576668 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 5) 1 29066088 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 4) 2 37576668 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 37576668 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 37576668 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 4) 1 29302024 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 3) 2 37576668 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 37576668 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 37576668 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 2) 3 45356935 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 3 45356935 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 3 45356935 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 10) 2 37835421 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 10) 1 26720876 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 9) 2 37835421 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 37835421 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 37835421 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 9) 1 27020395 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 8) 2 37835421 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 37835421 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 37835421 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 8) 1 27511848 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 7) 2 37835421 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 37835421 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 37835421 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 7) 1 28057184 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 6) 2 37835421 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 37835421 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 37835421 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 6) 1 28251590 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 5) 2 37835421 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 37835421 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 37835421 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 5) 1 29324841 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 4) 2 37835421 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 37835421 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 37835421 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 4) 1 29560777 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 3) 2 37835421 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 37835421 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 37835421 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 3) 1 30055154 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 2) 2 37835421 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 2 37835421 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 2 37835421 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 1) 3 45356935 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 2) 3 45356935 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 2) 3 45356935 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 10) 2 39559922 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 10) 1 28445377 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 9) 2 39559922 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 39559922 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 39559922 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 9) 1 28744896 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 8) 2 39559922 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 39559922 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 39559922 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 8) 1 29236349 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 7) 2 39559922 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 39559922 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 39559922 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 7) 1 29781685 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 6) 2 39559922 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 39559922 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 39559922 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 6) 1 29976091 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 5) 2 39559922 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 39559922 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 39559922 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 5) 1 31049342 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 4) 2 39559922 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 39559922 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 39559922 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 4) 1 31285278 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 3) 2 39559922 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 39559922 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 39559922 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 3) 1 31779655 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 2) 2 39559922 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 2 39559922 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 2 39559922 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 2) 1 32038408 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 1) 2 39559922 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 2) 2 39559922 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 2) 2 39559922 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 45356935 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 1) 3 45356935 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 1) 3 45356935 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 146865435 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 146865435 74017889 3 5 21098794 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([5797013,7521514,7780267] : List ℕ).toFinset downCost.toFinset 3 7780267 21098794
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408] : List ℕ).toFinset upCost.toFinset 5 8417408 28660954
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := SparseExchangePoints.answer
