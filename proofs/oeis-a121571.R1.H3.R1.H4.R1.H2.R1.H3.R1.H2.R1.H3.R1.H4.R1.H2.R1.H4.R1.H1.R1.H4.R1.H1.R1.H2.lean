import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 146470349+74412975 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 26917006 then (if q < 23638132 then (if q < 22321896 then (if q < 21798959 then (if q < 21392105 then (if q < 21224756 then (if q < 21207440 then (if q < 21180960 then (q == 21116716) else (q == 21180960)) else (if q < 21224189 then (q == 21207440) else (q == 21224189))) else (if q < 21253751 then (if q < 21241220 then (q == 21224756) else (q == 21241220)) else (if q < 21285016 then (q == 21253751) else (if q < 21382420 then (q == 21285016) else (q == 21382420))))) else (if q < 21554323 then (if q < 21444769 then (if q < 21442680 then (q == 21392105) else (q == 21442680)) else (if q < 21534106 then (q == 21444769) else (q == 21534106))) else (if q < 21708621 then (if q < 21648361 then (q == 21554323) else (q == 21648361)) else (if q < 21722634 then (q == 21708621) else (if q < 21772825 then (q == 21722634) else (q == 21772825)))))) else (if q < 22116156 then (if q < 21941176 then (if q < 21853818 then (if q < 21837069 then (q == 21798959) else (q == 21837069)) else (if q < 21880298 then (q == 21853818) else (q == 21880298))) else (if q < 21991367 then (if q < 21988755 then (q == 21941176) else (q == 21988755)) else (if q < 22008116 then (q == 21991367) else (if q < 22076824 then (q == 22008116) else (q == 22076824))))) else (if q < 22251093 then (if q < 22219828 then (if q < 22190215 then (q == 22116156) else (q == 22190215)) else (if q < 22236577 then (q == 22219828) else (q == 22236577))) else (if q < 22298692 then (if q < 22267842 then (q == 22251093) else (q == 22267842)) else (if q < 22304470 then (q == 22298692) else (if q < 22321219 then (q == 22304470) else (q == 22321219))))))) else (if q < 22923951 then (if q < 22664225 then (if q < 22456156 then (if q < 22394808 then (if q < 22359570 then (q == 22321896) else (q == 22359570)) else (if q < 22455068 then (q == 22394808) else (q == 22455068))) else (if q < 22546494 then (if q < 22493830 then (q == 22456156) else (q == 22493830)) else (if q < 22564633 then (q == 22546494) else (if q < 22603965 then (q == 22564633) else (q == 22603965))))) else (if q < 22738902 then (if q < 22688711 then (if q < 22672673 then (q == 22664225) else (q == 22672673)) else (if q < 22732933 then (q == 22688711) else (q == 22732933))) else (if q < 22824359 then (if q < 22755651 then (q == 22738902) else (q == 22755651)) else (if q < 22863691 then (q == 22824359) else (if q < 22892686 then (q == 22863691) else (q == 22892686)))))) else (if q < 23220742 then (if q < 23107105 then (if q < 23015679 then (if q < 22982023 then (q == 22923951) else (q == 22982023)) else (if q < 23032428 then (q == 23015679) else (q == 23032428))) else (if q < 23166688 then (if q < 23149939 then (q == 23107105) else (q == 23149939)) else (if q < 23167365 then (q == 23166688) else (if q < 23202603 then (q == 23167365) else (q == 23202603))))) else (if q < 23411760 then (if q < 23311080 then (if q < 23264769 then (q == 23220742) else (q == 23264769)) else (if q < 23325029 then (q == 23311080) else (q == 23325029))) else (if q < 23449434 then (if q < 23436672 then (q == 23411760) else (q == 23436672)) else (if q < 23480468 then (q == 23449434) else (if q < 23611652 then (q == 23480468) else (q == 23611652)))))))) else (if q < 25049037 then (if q < 24371868 then (if q < 23998505 then (if q < 23765950 then (if q < 23715759 then (if q < 23699010 then (q == 23638132) else (q == 23699010)) else (if q < 23763214 then (q == 23715759) else (q == 23763214))) else (if q < 23920878 then (if q < 23779963 then (q == 23765950) else (q == 23779963)) else (if q < 23937627 then (q == 23920878) else (if q < 23994411 then (q == 23937627) else (q == 23994411))))) else (if q < 24203568 then (if q < 24132765 then (if q < 24072564 then (q == 23998505) else (q == 24072564)) else (if q < 24186819 then (q == 24132765) else (q == 24186819))) else (if q < 24311608 then (if q < 24277157 then (q == 24203568) else (q == 24277157)) else (if q < 24337417 then (q == 24311608) else (if q < 24361799 then (q == 24337417) else (q == 24361799)))))) else (if q < 24746040 then (if q < 24513485 then (if q < 24446545 then (if q < 24422059 then (q == 24371868) else (q == 24422059)) else (if q < 24463294 then (q == 24446545) else (q == 24463294))) else (if q < 24615282 then (if q < 24555022 then (q == 24513485) else (q == 24555022)) else (if q < 24650520 then (q == 24615282) else (if q < 24654614 then (q == 24650520) else (q == 24654614))))) else (if q < 24859677 then (if q < 24790262 then (if q < 24788874 then (q == 24746040) else (q == 24788874)) else (if q < 24806300 then (q == 24790262) else (q == 24806300))) else (if q < 24933266 then (if q < 24897351 then (q == 24859677) else (q == 24897351)) else (if q < 24950015 then (q == 24933266) else (if q < 25032288 then (q == 24950015) else (q == 25032288))))))) else (if q < 26150110 then (if q < 25402149 then (if q < 25207268 then (if q < 25119403 then (if q < 25084952 then (q == 25049037) else (q == 25084952)) else (if q < 25169594 then (q == 25119403) else (q == 25169594))) else (if q < 25227880 then (if q < 25211131 then (q == 25207268) else (q == 25211131)) else (if q < 25278071 then (q == 25227880) else (if q < 25362817 then (q == 25278071) else (q == 25362817))))) else (if q < 25644886 then (if q < 25520481 then (if q < 25494001 then (q == 25402149) else (q == 25494001)) else (if q < 25537797 then (q == 25520481) else (q == 25537797))) else (if q < 25705146 then (if q < 25695461 then (q == 25644886) else (q == 25695461)) else (if q < 25756339 then (q == 25705146) else (if q < 25961402 then (q == 25756339) else (q == 25961402)))))) else (if q < 26564134 then (if q < 26304408 then (if q < 26244148 then (if q < 26193957 then (q == 26150110) else (q == 26193957)) else (if q < 26254217 then (q == 26244148) else (q == 26254217))) else (if q < 26429197 then (if q < 26412448 then (q == 26304408) else (q == 26412448)) else (if q < 26503874 then (q == 26429197) else (if q < 26532869 then (q == 26503874) else (q == 26532869))))) else (if q < 26707849 then (if q < 26655185 then (if q < 26617511 then (q == 26564134) else (q == 26617511)) else (if q < 26671223 then (q == 26655185) else (if q < 26672611 then (q == 26671223) else (q == 26672611)))) else (if q < 26846203 then (if q < 26806871 then (q == 26707849) else (q == 26806871)) else (if q < 26850066 then (q == 26846203) else (if q < 26900257 then (q == 26850066) else (q == 26900257))))))))) else (if q < 31715761 then (if q < 29042332 then (if q < 28233919 then (if q < 27402720 then (if q < 27089617 then (if q < 27001752 then (if q < 26985714 then (q == 26917006) else (q == 26985714)) else (if q < 27051943 then (q == 27001752) else (q == 27051943))) else (if q < 27176732 then (if q < 27159983 then (q == 27089617) else (q == 27159983)) else (if q < 27268460 then (q == 27176732) else (if q < 27328720 then (q == 27268460) else (q == 27328720))))) else (if q < 27745726 then (if q < 27462980 then (if q < 27420146 then (q == 27402720) else (q == 27420146)) else (if q < 27577810 then (q == 27462980) else (q == 27577810))) else (if q < 27951791 then (if q < 27762475 then (q == 27745726) else (q == 27762475)) else (if q < 28012051 then (q == 27951791) else (if q < 28076255 then (q == 28012051) else (q == 28076255)))))) else (if q < 28607900 then (if q < 28429057 then (if q < 28294797 then (if q < 28294120 then (q == 28233919) else (q == 28294120)) else (if q < 28311546 then (q == 28294797) else (q == 28311546))) else (if q < 28499860 then (if q < 28445806 then (q == 28429057) else (q == 28445806)) else (if q < 28537534 then (q == 28499860) else (if q < 28590198 then (q == 28537534) else (q == 28590198))))) else (if q < 28759586 then (if q < 28674840 then (if q < 28624649 then (q == 28607900) else (q == 28624649)) else (if q < 28728552 then (q == 28674840) else (q == 28728552))) else (if q < 28907395 then (if q < 28868063 then (q == 28759586) else (q == 28868063)) else (if q < 28967655 then (q == 28907395) else (if q < 29041655 then (q == 28967655) else (q == 29041655))))))) else (if q < 30506998 then (if q < 29520309 then (if q < 29210392 then (if q < 29101915 then (if q < 29059081 then (q == 29042332) else (q == 29059081)) else (if q < 29193643 then (q == 29101915) else (q == 29193643))) else (if q < 29285069 then (if q < 29246307 then (q == 29210392) else (q == 29246307)) else (if q < 29345329 then (q == 29285069) else (if q < 29384661 then (q == 29345329) else (q == 29384661))))) else (if q < 29957927 then (if q < 29715190 then (if q < 29524172 then (q == 29520309) else (q == 29524172)) else (if q < 29941178 then (q == 29715190) else (q == 29941178))) else (if q < 30176469 then (if q < 30069380 then (q == 29957927) else (q == 30069380)) else (if q < 30486386 then (q == 30176469) else (if q < 30490249 then (q == 30486386) else (q == 30490249)))))) else (if q < 31142495 then (if q < 30816915 then (if q < 30665229 then (if q < 30557189 then (q == 30506998) else (q == 30557189)) else (if q < 30725489 then (q == 30665229) else (q == 30725489))) else (if q < 30924004 then (if q < 30832578 then (q == 30816915) else (q == 30832578)) else (if q < 30968226 then (q == 30924004) else (if q < 30984264 then (q == 30968226) else (q == 30984264))))) else (if q < 31250972 then (if q < 31163107 then (if q < 31159244 then (q == 31142495) else (q == 31159244)) else (if q < 31213298 then (q == 31163107) else (q == 31213298))) else (if q < 31473024 then (if q < 31402658 then (q == 31250972) else (q == 31402658)) else (if q < 31580113 then (q == 31473024) else (if q < 31581501 then (q == 31580113) else (q == 31581501)))))))) else (if q < 35237045 then (if q < 33337947 then (if q < 32681838 then (if q < 32264832 then (if q < 31998507 then (if q < 31934303 then (q == 31715761) else (q == 31934303)) else (if q < 32058767 then (q == 31998507) else (q == 32058767))) else (if q < 32590412 then (if q < 32547578 then (q == 32264832) else (q == 32547578)) else (if q < 32607161 then (q == 32590412) else (if q < 32607838 then (q == 32607161) else (q == 32607838))))) else (if q < 32920941 then (if q < 32850575 then (if q < 32742098 then (q == 32681838) else (q == 32742098)) else (if q < 32889907 then (q == 32850575) else (q == 32889907))) else (if q < 33041593 then (if q < 33024844 then (q == 32920941) else (q == 33024844)) else (if q < 33203687 then (q == 33041593) else (if q < 33220436 then (q == 33203687) else (q == 33220436)))))) else (if q < 34472761 then (if q < 33506684 then (if q < 33355373 then (if q < 33354696 then (q == 33337947) else (q == 33354696)) else (if q < 33446424 then (q == 33355373) else (q == 33446424))) else (if q < 33637442 then (if q < 33598110 then (q == 33506684) else (q == 33598110)) else (if q < 33697702 then (q == 33637442) else (if q < 34254219 then (q == 33697702) else (q == 34254219))))) else (if q < 34803290 then (if q < 34647741 then (if q < 34489510 then (q == 34472761) else (q == 34489510)) else (if q < 34799427 then (q == 34647741) else (q == 34799427))) else (if q < 35085359 then (if q < 34978270 then (q == 34803290) else (q == 34978270)) else (if q < 35145619 then (q == 35085359) else (if q < 35220296 then (q == 35145619) else (q == 35220296))))))) else (if q < 37759465 then (if q < 36860619 then (if q < 35893154 then (if q < 35455536 then (if q < 35395276 then (q == 35237045) else (q == 35395276)) else (if q < 35564013 then (q == 35455536) else (q == 35564013))) else (if q < 36311548 then (if q < 36247344 then (q == 35893154) else (q == 36247344)) else (if q < 36530090 then (q == 36311548) else (if q < 36843193 then (q == 36530090) else (q == 36843193))))) else (if q < 37202948 then (if q < 36994879 then (if q < 36903453 then (q == 36860619) else (q == 36903453)) else (if q < 37186199 then (q == 36994879) else (q == 37186199))) else (if q < 37337885 then (if q < 37277625 then (q == 37202948) else (q == 37277625)) else (if q < 37516728 then (q == 37337885) else (if q < 37650988 then (q == 37516728) else (q == 37650988)))))) else (if q < 39708317 then (if q < 38785802 then (if q < 37950483 then (if q < 37933734 then (q == 37759465) else (q == 37933734)) else (if q < 38725542 then (q == 37950483) else (q == 38725542))) else (if q < 39381651 then (if q < 38960782 then (q == 38785802) else (q == 38960782)) else (if q < 39398400 then (q == 39381651) else (if q < 39533337 then (q == 39398400) else (q == 39533337))))) else (if q < 41590666 then (if q < 41156234 then (if q < 40843131 then (q == 39708317) else (q == 40843131)) else (if q < 41438980 then (q == 41156234) else (if q < 41499240 then (q == 41438980) else (q == 41499240)))) else (if q < 43038583 then (if q < 42246775 then (q == 41590666) else (q == 42246775)) else (if q < 43694692 then (q == 43038583) else (if q < 45752021 then (q == 43694692) else (q == 45752021))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 146470349 21098794 hit5) (upCost.drop 0) 5 53314181 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 29) 3 45752021 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 29) 2 31780140 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 28) 3 45752021 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 29) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 29) 3 45752021 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 28) 2 31802059 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 27) 3 45752021 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 28) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 28) 3 45752021 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 27) 2 31814503 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 26) 3 45752021 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 27) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 27) 3 45752021 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 26) 2 31858469 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 25) 3 45752021 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 26) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 26) 3 45752021 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 25) 2 31893920 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 24) 3 45752021 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 25) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 25) 3 45752021 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 24) 2 31957603 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 23) 3 45752021 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 24) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 24) 3 45752021 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 23) 2 32065049 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 22) 3 45752021 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 23) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 23) 3 45752021 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 22) 2 32129762 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 21) 3 45752021 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 22) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 22) 3 45752021 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 21) 2 32165139 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 20) 3 45752021 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 21) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 21) 3 45752021 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 20) 2 32242342 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 19) 3 45752021 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 20) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 20) 3 45752021 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 19) 2 32284336 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 18) 3 45752021 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 19) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 19) 3 45752021 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 18) 2 32375541 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 17) 3 45752021 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 18) 3 45752021 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 18) 3 45752021 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 17) 2 32780113 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 16) 3 45752021 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 17) 3 45752021 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 17) 3 45752021 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 16) 2 32923260 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 15) 3 45752021 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 16) 3 45752021 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 16) 3 45752021 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 15) 2 33163991 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 14) 3 45752021 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 15) 3 45752021 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 15) 3 45752021 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 14) 2 33251598 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 13) 3 45752021 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 14) 3 45752021 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 14) 3 45752021 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 13) 2 33749862 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 12) 3 45752021 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 13) 3 45752021 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 13) 3 45752021 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 12) 2 33862367 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 11) 3 45752021 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 12) 3 45752021 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 12) 3 45752021 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 11) 2 34227732 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 10) 3 45752021 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 11) 3 45752021 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 11) 3 45752021 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 10) 2 34637476 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 9) 3 45752021 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 3 45752021 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 3 45752021 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 10) 2 34936995 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 10) 1 23822450 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 9) 2 34936995 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 34936995 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 34936995 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 8) 3 45752021 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 3 45752021 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 3 45752021 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 10) 2 35428448 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 10) 1 24313903 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 9) 2 35428448 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 35428448 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 35428448 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 9) 1 24613422 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 8) 2 35428448 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 35428448 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 35428448 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 3 45752021 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 3 45752021 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 3 45752021 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 10) 2 35973784 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 10) 1 24859239 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 9) 2 35973784 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 35973784 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 35973784 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 9) 1 25158758 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 8) 2 35973784 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 35973784 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 35973784 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 8) 1 25650211 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 7) 2 35973784 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 35973784 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 35973784 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 6) 3 45752021 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 3 45752021 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 3 45752021 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 10) 2 36168190 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 10) 1 25053645 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 9) 2 36168190 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 36168190 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 36168190 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 9) 1 25353164 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 8) 2 36168190 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 36168190 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 36168190 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 8) 1 25844617 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 7) 2 36168190 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 36168190 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 36168190 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 7) 1 26389953 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 6) 2 36168190 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 36168190 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 36168190 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 5) 3 45752021 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 3 45752021 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 3 45752021 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 10) 2 37241441 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 10) 1 26126896 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 9) 2 37241441 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 37241441 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 37241441 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 9) 1 26426415 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 8) 2 37241441 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 37241441 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 37241441 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 8) 1 26917868 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 7) 2 37241441 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 37241441 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 37241441 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 7) 1 27463204 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 6) 2 37241441 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 37241441 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 37241441 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 6) 1 27657610 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 5) 2 37241441 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 37241441 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 37241441 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 4) 3 45752021 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 3 45752021 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 3 45752021 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 10) 2 37477377 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 10) 1 26362832 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 9) 2 37477377 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 37477377 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 37477377 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 9) 1 26662351 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 8) 2 37477377 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 37477377 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 37477377 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 8) 1 27153804 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 7) 2 37477377 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 37477377 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 37477377 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 7) 1 27699140 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 6) 2 37477377 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 37477377 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 37477377 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 6) 1 27893546 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 5) 2 37477377 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 37477377 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 37477377 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 5) 1 28966797 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 4) 2 37477377 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 37477377 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 37477377 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 3) 3 45752021 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 3 45752021 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 3 45752021 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 10) 2 37971754 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 10) 1 26857209 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 9) 2 37971754 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 37971754 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 37971754 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 9) 1 27156728 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 8) 2 37971754 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 37971754 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 37971754 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 8) 1 27648181 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 7) 2 37971754 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 37971754 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 37971754 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 7) 1 28193517 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 6) 2 37971754 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 37971754 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 37971754 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 6) 1 28387923 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 5) 2 37971754 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 37971754 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 37971754 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 5) 1 29461174 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 4) 2 37971754 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 37971754 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 37971754 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 4) 1 29697110 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 3) 2 37971754 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 37971754 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 37971754 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 2) 3 45752021 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 3 45752021 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 3 45752021 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 10) 2 38230507 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 10) 1 27115962 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 9) 2 38230507 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 38230507 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 38230507 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 9) 1 27415481 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 8) 2 38230507 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 38230507 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 38230507 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 8) 1 27906934 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 7) 2 38230507 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 38230507 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 38230507 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 7) 1 28452270 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 6) 2 38230507 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 38230507 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 38230507 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 6) 1 28646676 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 5) 2 38230507 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 38230507 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 38230507 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 5) 1 29719927 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 4) 2 38230507 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 38230507 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 38230507 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 4) 1 29955863 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 3) 2 38230507 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 38230507 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 38230507 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 3) 1 30450240 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 2) 2 38230507 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 2 38230507 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 2 38230507 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 1) 3 45752021 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 2) 3 45752021 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 2) 3 45752021 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 10) 2 39955008 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 10) 1 28840463 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 9) 2 39955008 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 10) 2 39955008 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 10) 2 39955008 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 9) 1 29139982 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 8) 2 39955008 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 9) 2 39955008 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 9) 2 39955008 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 8) 1 29631435 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 7) 2 39955008 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 8) 2 39955008 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 8) 2 39955008 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 7) 1 30176771 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 6) 2 39955008 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 7) 2 39955008 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 7) 2 39955008 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 6) 1 30371177 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 5) 2 39955008 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 6) 2 39955008 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 6) 2 39955008 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 5) 1 31444428 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 4) 2 39955008 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 5) 2 39955008 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 5) 2 39955008 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 4) 1 31680364 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 3) 2 39955008 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 4) 2 39955008 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 4) 2 39955008 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 3) 1 32174741 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 2) 2 39955008 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 3) 2 39955008 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 3) 2 39955008 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 2) 1 32433494 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 1) 2 39955008 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 2) 2 39955008 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 2) 2 39955008 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 45752021 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 1) 3 45752021 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 1) 3 45752021 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 146470349 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 146470349 74412975 3 5 21098794 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := SparseExchangePoints.answer
