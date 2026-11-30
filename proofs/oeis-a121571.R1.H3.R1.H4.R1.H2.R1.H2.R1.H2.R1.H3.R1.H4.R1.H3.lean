import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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


private theorem scan_reassemble (hit : ℕ → Bool) (x : ℕ) (xs : List ℕ) (k cap acc : ℕ)
    (notZero : k ≠ 0) (enough : ¬ cap < k*x)
    (skipNoHit : scan hit xs k cap acc = false)
    (takeNoHit : scan hit xs (k-1) (cap-x) (acc+x) = false) :
    scan hit (x::xs) k cap acc = false := by
  rw [scan,if_neg notZero,if_neg enough,skipNoHit,takeNoHit] <;> rfl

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

end SparseExchangePoints

namespace SparseExchangePoints
open Finset
private def downCost : List ℕ := [2136459,2531545,3290980,5336205,7060706,7319459,7813836,8049772,9123023,9317429,9862765,10354218,10653737,11063481,11428846,11541351,12039615,12127222,12367953,12511100,12915672,13006877,13048871,13126074,13161451,13226164,13333610,13397293,13432744,13476710,13489154,13511073,13537345,13544547,13562159,13574704,13580791,13583262,13587227,13591188,13592089,13593870,13594493,13594688,13594917,13594975,13595026]
private def upCost : List ℕ := [460808,2942989,4581924,6339758,8222107,8878216,10935545,12383462,13130997,17113509,23416939,25383930,26396318,28480127,36420017,40146288,46814661,48219479,51102476,55614598,61992992,67058625,72374701,76061892,81813485,89907451,94142304,103000518,114828567,117298181,130184752,132872152,141160730,146878589,155750644,168146234,174593195,177880248,184583347,205751516,220776358,228571833,244744539,253128106,266083983,293405866,298147105,343330663,359430071,387465139,405027243,423159902,429333021,448245460,481104113,501642544,522813954,530013974,552049404,574748053,590255442,598123097,646955722,689834948,698655279,716544526,744007611,772238243,781821465,841174460,861677765,893121577,936355403,992550559,1039272413,1099941112,1150333730,1189236087,1229105575,1256230374,1311809664,1354676449,1383826350]
private def queries : List ℕ := [128423605,130893219,143779790,146467190,154755768,160473627,169345682,181741272,188188233]

set_option maxRecDepth 30000 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
private theorem qBound : ∀ q ∈ queries, q ≤ 126065450+62122783 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩))
    (by omega)


private def hit5 (q : ℕ) : Bool := (if q < 18912452 then (if q < 15930498 then (if q < 14464849 then (if q < 13948943 then (if q < 13705820 then (if q < 13482023 then (if q < 13417819 then (if q < 13381950 then (q == 13337617) else (if q < 13408430 then (q == 13381950) else (q == 13408430))) else (if q < 13427955 then (q == 13417819) else (if q < 13448317 then (q == 13427955) else (q == 13448317)))) else (if q < 13599448 then (if q < 13521295 then (q == 13482023) else (if q < 13583410 then (q == 13521295) else (q == 13583410))) else (if q < 13637112 then (if q < 13606614 then (q == 13599448) else (q == 13606614)) else (if q < 13639687 then (q == 13637112) else (q == 13639687))))) else (if q < 13849351 then (if q < 13758234 then (if q < 13717314 then (q == 13705820) else (if q < 13722916 then (q == 13717314) else (q == 13722916))) else (if q < 13762097 then (q == 13758234) else (if q < 13805412 then (q == 13762097) else (q == 13805412)))) else (if q < 13896838 then (if q < 13851574 then (q == 13849351) else (if q < 13864301 then (q == 13851574) else (q == 13864301))) else (if q < 13937077 then (if q < 13905628 then (q == 13896838) else (q == 13905628)) else (if q < 13941407 then (q == 13937077) else (q == 13941407)))))) else (if q < 14177404 then (if q < 14048149 then (if q < 14032833 then (if q < 13995966 then (q == 13948943) else (if q < 14030417 then (q == 13995966) else (q == 14030417))) else (if q < 14038059 then (q == 14032833) else (if q < 14040369 then (q == 14038059) else (q == 14040369)))) else (if q < 14084064 then (if q < 14048826 then (q == 14048149) else (if q < 14080608 then (q == 14048826) else (q == 14080608))) else (if q < 14142166 then (if q < 14104426 then (q == 14084064) else (q == 14104426)) else (if q < 14165354 then (q == 14142166) else (q == 14165354))))) else (if q < 14317146 then (if q < 14195852 then (if q < 14183086 then (q == 14177404) else (if q < 14192357 then (q == 14183086) else (q == 14192357))) else (if q < 14273831 then (q == 14195852) else (if q < 14293221 then (q == 14273831) else (q == 14293221)))) else (if q < 14379025 then (if q < 14361929 then (q == 14317146) else (if q < 14373423 then (q == 14361929) else (q == 14373423))) else (if q < 14420818 then (if q < 14414343 then (q == 14379025) else (q == 14414343)) else (if q < 14452083 then (q == 14420818) else (q == 14452083))))))) else (if q < 15020885 then (if q < 14696478 then (if q < 14595798 then (if q < 14507683 then (if q < 14482581 then (q == 14464849) else (if q < 14505460 then (q == 14482581) else (q == 14505460))) else (if q < 14522820 then (q == 14507683) else (if q < 14552947 then (q == 14522820) else (q == 14552947)))) else (if q < 14616160 then (if q < 14609747 then (q == 14595798) else (if q < 14611836 then (q == 14609747) else (q == 14611836))) else (if q < 14661424 then (if q < 14652075 then (q == 14616160) else (q == 14652075)) else (if q < 14688942 then (q == 14661424) else (q == 14688942))))) else (if q < 14804955 then (if q < 14795684 then (if q < 14721390 then (q == 14696478) else (if q < 14751097 then (q == 14721390) else (q == 14751097))) else (if q < 14796361 then (q == 14795684) else (if q < 14797419 then (q == 14796361) else (q == 14797419)))) else (if q < 14926077 then (if q < 14851961 then (q == 14804955) else (if q < 14889701 then (q == 14851961) else (q == 14889701))) else (if q < 14939892 then (if q < 14929940 then (q == 14926077) else (q == 14929940)) else (if q < 14954025 then (q == 14939892) else (q == 14954025)))))) else (if q < 15475148 then (if q < 15222345 then (if q < 15120958 then (if q < 15047365 then (q == 15020885) else (if q < 15064681 then (q == 15047365) else (q == 15064681))) else (if q < 15138690 then (q == 15120958) else (if q < 15206151 then (q == 15138690) else (q == 15206151)))) else (if q < 15357282 then (if q < 15270355 then (q == 15222345) else (if q < 15344755 then (q == 15270355) else (q == 15344755))) else (if q < 15394946 then (if q < 15363695 then (q == 15357282) else (q == 15363695)) else (if q < 15465759 then (q == 15394946) else (q == 15465759))))) else (if q < 15819426 then (if q < 15622135 then (if q < 15480750 then (q == 15475148) else (if q < 15488286 then (q == 15480750) else (q == 15488286))) else (if q < 15676994 then (q == 15622135) else (if q < 15687761 then (q == 15676994) else (q == 15687761)))) else (if q < 15831292 then (if q < 15822021 then (q == 15819426) else (if q < 15823756 then (q == 15822021) else (q == 15823756))) else (if q < 15900000 then (if q < 15862260 then (q == 15831292) else (q == 15862260)) else (if q < 15912766 then (q == 15900000) else (q == 15912766)))))))) else (if q < 17121529 then (if q < 16436354 then (if q < 16199495 then (if q < 16059753 then (if q < 15966413 then (if q < 15953686 then (q == 15930498) else (if q < 15962957 then (q == 15953686) else (q == 15962957))) else (if q < 16000864 then (q == 15966413) else (if q < 16051055 then (q == 16000864) else (q == 16051055)))) else (if q < 16131257 then (if q < 16091018 then (q == 16059753) else (if q < 16121868 then (q == 16091018) else (q == 16121868))) else (if q < 16144395 then (if q < 16136859 then (q == 16131257) else (q == 16136859)) else (if q < 16161755 then (q == 16144395) else (q == 16161755))))) else (if q < 16333755 then (if q < 16240415 then (if q < 16222683 then (q == 16199495) else (if q < 16234733 then (q == 16222683) else (q == 16234733))) else (if q < 16244278 then (q == 16240415) else (if q < 16296692 then (q == 16244278) else (q == 16296692)))) else (if q < 16387809 then (if q < 16369670 then (q == 16333755) else (if q < 16373994 then (q == 16369670) else (q == 16373994))) else (if q < 16419258 then (if q < 16390032 then (q == 16387809) else (q == 16390032)) else (if q < 16435296 then (q == 16419258) else (q == 16435296)))))) else (if q < 16678033 then (if q < 16568875 then (if q < 16512598 then (if q < 16475535 then (q == 16436354) else (if q < 16478147 then (q == 16475535) else (q == 16478147))) else (if q < 16562789 then (q == 16512598) else (if q < 16565012 then (q == 16562789) else (q == 16565012)))) else (if q < 16586607 then (if q < 16571291 then (q == 16568875) else (if q < 16578827 then (q == 16571291) else (q == 16578827))) else (if q < 16619066 then (if q < 16609795 then (q == 16586607) else (q == 16609795)) else (if q < 16647535 then (q == 16619066) else (q == 16647535))))) else (if q < 16878792 then (if q < 16805199 then (if q < 16718272 then (q == 16678033) else (if q < 16778719 then (q == 16718272) else (q == 16778719))) else (if q < 16808426 then (q == 16805199) else (if q < 16855604 then (q == 16808426) else (q == 16855604)))) else (if q < 16947030 then (if q < 16896524 then (q == 16878792) else (if q < 16909290 then (q == 16896524) else (q == 16909290))) else (if q < 16989864 then (if q < 16987269 then (q == 16947030) else (q == 16987269)) else (if q < 17104694 then (q == 16989864) else (q == 17104694))))))) else (if q < 18193130 then (if q < 17817587 then (if q < 17538935 then (if q < 17434828 then (if q < 17134256 then (q == 17121529) else (if q < 17334142 then (q == 17134256) else (q == 17334142))) else (if q < 17445595 then (q == 17434828) else (if q < 17464535 then (q == 17445595) else (q == 17464535)))) else (if q < 17670600 then (if q < 17589126 then (q == 17538935) else (if q < 17603139 then (q == 17589126) else (q == 17603139))) else (if q < 17744609 then (if q < 17688332 then (q == 17670600) else (q == 17688332)) else (if q < 17760803 then (q == 17744609) else (q == 17760803))))) else (if q < 18012929 then (if q < 17919589 then (if q < 17879350 then (q == 17817587) else (if q < 17883213 then (q == 17879350) else (q == 17883213))) else (if q < 17933404 then (q == 17919589) else (if q < 17957329 then (q == 17933404) else (q == 17957329)))) else (if q < 18026744 then (if q < 18013606 then (q == 18012929) else (if q < 18019208 then (q == 18013606) else (q == 18019208))) else (if q < 18117082 then (if q < 18058193 then (q == 18026744) else (q == 18058193)) else (if q < 18147866 then (q == 18117082) else (q == 18147866)))))) else (if q < 18447361 then (if q < 18326709 then (if q < 18256343 then (if q < 18194188 then (q == 18193130) else (if q < 18201724 then (q == 18194188) else (q == 18201724))) else (if q < 18286470 then (q == 18256343) else (if q < 18301607 then (q == 18286470) else (q == 18301607)))) else (if q < 18357207 then (if q < 18336661 then (q == 18326709) else (if q < 18344441 then (q == 18336661) else (q == 18344441))) else (if q < 18435867 then (if q < 18394947 then (q == 18357207) else (q == 18394947)) else (if q < 18445138 then (q == 18435867) else (q == 18445138))))) else (if q < 18704864 then (if q < 18613438 then (if q < 18492144 then (q == 18447361) else (if q < 18535459 then (q == 18492144) else (q == 18535459))) else (if q < 18643936 then (if q < 18626204 then (q == 18613438) else (q == 18626204)) else (if q < 18667124 then (q == 18643936) else (q == 18667124)))) else (if q < 18773191 then (if q < 18760464 then (q == 18704864) else (if q < 18761141 then (q == 18760464) else (q == 18761141))) else (if q < 18862528 then (if q < 18778873 then (q == 18773191) else (q == 18778873)) else (if q < 18872213 then (q == 18862528) else (q == 18872213))))))))) else (if q < 23923054 then (if q < 20974325 then (if q < 20152781 then (if q < 19596264 then (if q < 19101247 then (if q < 19047193 then (if q < 18957716 then (q == 18912452) else (if q < 19003878 then (q == 18957716) else (q == 19003878))) else (if q < 19051056 then (q == 19047193) else (if q < 19091976 then (q == 19051056) else (q == 19091976)))) else (if q < 19327267 then (if q < 19103470 then (q == 19101247) else (if q < 19317177 then (q == 19103470) else (q == 19317177))) else (if q < 19391471 then (if q < 19360973 then (q == 19327267) else (q == 19360973)) else (if q < 19518637 then (q == 19391471) else (q == 19518637))))) else (if q < 19895278 then (if q < 19784578 then (if q < 19641047 then (q == 19596264) else (if q < 19659987 then (q == 19641047) else (q == 19659987))) else (if q < 19801938 then (q == 19784578) else (if q < 19874916 then (q == 19801938) else (q == 19874916)))) else (if q < 20074802 then (if q < 19940542 then (q == 19895278) else (if q < 19983376 then (q == 19940542) else (q == 19983376))) else (if q < 20084073 then (if q < 20076537 then (q == 20074802) else (q == 20076537)) else (if q < 20115041 then (q == 20084073) else (q == 20115041)))))) else (if q < 20549473 then (if q < 20384038 then (if q < 20226790 then (if q < 20205195 then (q == 20152781) else (if q < 20209058 then (q == 20205195) else (q == 20209058))) else (if q < 20252373 then (q == 20226790) else (if q < 20343799 then (q == 20252373) else (q == 20343799)))) else (if q < 20458047 then (if q < 20401770 then (q == 20384038) else (if q < 20417808 then (q == 20401770) else (q == 20417808))) else (if q < 20495787 then (if q < 20495110 then (q == 20458047) else (q == 20495110)) else (if q < 20531025 then (q == 20495787) else (q == 20531025))))) else (if q < 20732646 then (if q < 20630047 then (if q < 20551387 then (q == 20549473) else (if q < 20596651 then (q == 20551387) else (q == 20596651))) else (if q < 20642813 then (q == 20630047) else (if q < 20730911 then (q == 20642813) else (q == 20730911)))) else (if q < 20839388 then (if q < 20740182 then (q == 20732646) else (if q < 20808890 then (q == 20740182) else (q == 20808890))) else (if q < 20929542 then (if q < 20861304 then (q == 20839388) else (q == 20861304)) else (if q < 20969781 then (q == 20929542) else (q == 20969781))))))) else (if q < 22400647 then (if q < 21791716 then (if q < 21243322 then (if q < 21149305 then (if q < 20999908 then (q == 20974325) else (if q < 21108385 then (q == 20999908) else (q == 21108385))) else (if q < 21205582 then (q == 21149305) else (if q < 21242645 then (q == 21205582) else (q == 21242645)))) else (if q < 21585651 then (if q < 21298922 then (q == 21243322) else (if q < 21400986 then (q == 21298922) else (q == 21400986))) else (if q < 21698376 then (if q < 21653112 then (q == 21585651) else (q == 21653112)) else (if q < 21717316 then (q == 21698376) else (q == 21717316))))) else (if q < 22175642 then (if q < 21997390 then (if q < 21841907 then (q == 21791716) else (if q < 21865725 then (q == 21841907) else (q == 21865725))) else (if q < 22040705 then (q == 21997390) else (if q < 22134722 then (q == 22040705) else (q == 22134722)))) else (if q < 22284119 then (if q < 22266387 then (q == 22175642) else (if q < 22268982 then (q == 22266387) else (q == 22268982))) else (if q < 22354485 then (if q < 22309221 then (q == 22284119) else (q == 22309221)) else (if q < 22377459 then (q == 22354485) else (q == 22377459)))))) else (if q < 22882257 then (if q < 22613260 then (if q < 22498016 then (if q < 22413374 then (q == 22400647) else (if q < 22447825 then (q == 22413374) else (q == 22447825))) else (if q < 22597222 then (q == 22498016) else (if q < 22608716 then (q == 22597222) else (q == 22608716)))) else (if q < 22691239 then (if q < 22653499 then (q == 22613260) else (if q < 22687376 then (q == 22653499) else (q == 22687376))) else (if q < 22788240 then (if q < 22743653 then (q == 22691239) else (q == 22743653)) else (if q < 22866219 then (q == 22788240) else (q == 22866219))))) else (if q < 23165233 then (if q < 23031654 then (if q < 22922496 then (q == 22882257) else (if q < 22940228 then (q == 22922496) else (q == 22940228))) else (if q < 23056756 then (if q < 23033568 then (q == 23031654) else (q == 23033568)) else (if q < 23124994 then (q == 23056756) else (q == 23124994)))) else (if q < 23623559 then (if q < 23343485 then (q == 23165233) else (if q < 23356251 then (q == 23343485) else (q == 23356251))) else (if q < 23781103 then (if q < 23687763 then (q == 23623559) else (q == 23687763)) else (if q < 23892556 then (q == 23781103) else (q == 23892556)))))))) else (if q < 27421286 then (if q < 25326698 then (if q < 24640091 then (if q < 24330174 then (if q < 24236157 then (if q < 24135293 then (q == 23923054) else (if q < 24191570 then (q == 24135293) else (q == 24191570))) else (if q < 24236834 then (q == 24236157) else (if q < 24326311 then (q == 24236834) else (q == 24326311)))) else (if q < 24380365 then (if q < 24366550 then (q == 24330174) else (if q < 24371094 then (q == 24366550) else (q == 24371094))) else (if q < 24505154 then (if q < 24479571 then (q == 24380365) else (q == 24479571)) else (if q < 24579163 then (q == 24505154) else (q == 24579163))))) else (if q < 24882828 then (if q < 24748568 then (if q < 24670589 then (q == 24640091) else (if q < 24710828 then (q == 24670589) else (q == 24710828))) else (if q < 24791402 then (q == 24748568) else (if q < 24804168 then (q == 24791402) else (q == 24804168)))) else (if q < 25090897 then (if q < 24939105 then (q == 24882828) else (if q < 24982420 then (q == 24939105) else (q == 24982420))) else (if q < 25135680 then (if q < 25114085 then (q == 25090897) else (q == 25114085)) else (if q < 25225834 then (q == 25135680) else (q == 25225834)))))) else (if q < 26521763 then (if q < 26088008 then (if q < 25680888 then (if q < 25404677 then (q == 25326698) else (if q < 25538937 then (q == 25404677) else (q == 25538937))) else (if q < 25774228 then (q == 25680888) else (if q < 25838432 then (q == 25774228) else (q == 25838432)))) else (if q < 26336997 then (if q < 26118506 then (q == 26088008) else (if q < 26248899 then (q == 26118506) else (q == 26248899))) else (if q < 26428423 then (if q < 26387503 then (q == 26336997) else (q == 26387503)) else (if q < 26430337 then (q == 26428423) else (q == 26430337))))) else (if q < 26905008 then (if q < 26774615 then (if q < 26562002 then (q == 26521763) else (if q < 26673751 then (q == 26562002) else (q == 26673751))) else (if q < 26848731 then (q == 26774615) else (if q < 26864769 then (q == 26848731) else (q == 26864769)))) else (if q < 27084532 then (if q < 26996434 then (q == 26905008) else (if q < 27043612 then (q == 26996434) else (q == 27043612))) else (if q < 27193009 then (if q < 27177872 then (q == 27084532) else (q == 27177872)) else (if q < 27286349 then (q == 27193009) else (q == 27286349))))))) else (if q < 30683118 then (if q < 28831944 then (if q < 28312686 then (if q < 27876340 then (if q < 27596266 then (q == 27421286) else (if q < 27652543 then (q == 27596266) else (q == 27652543))) else (if q < 28145337 then (q == 27876340) else (if q < 28219346 then (q == 28145337) else (q == 28219346)))) else (if q < 28532449 then (if q < 28444351 then (q == 28312686) else (if q < 28487666 then (q == 28444351) else (q == 28487666))) else (if q < 28731080 then (if q < 28622603 then (q == 28532449) else (q == 28622603)) else (if q < 28801446 then (q == 28731080) else (q == 28801446))))) else (if q < 29387189 then (if q < 29060221 then (if q < 28966881 then (q == 28831944) else (if q < 29044183 then (q == 28966881) else (q == 29044183))) else (if q < 29100460 then (q == 29060221) else (if q < 29235201 then (q == 29100460) else (q == 29235201)))) else (if q < 30134724 then (if q < 29478615 then (q == 29387189) else (if q < 30070520 then (q == 29478615) else (q == 30070520))) else (if q < 30414798 then (if q < 30370015 then (q == 30134724) else (q == 30370015)) else (if q < 30589778 then (q == 30414798) else (q == 30589778)))))) else (if q < 32875384 then (if q < 31157789 then (if q < 30926532 then (if q < 30683795 then (q == 30683118) else (if q < 30818055 then (q == 30683795) else (q == 30818055))) else (if q < 31026124 then (q == 30926532) else (if q < 31117550 then (q == 31026124) else (q == 31117550)))) else (if q < 32127849 then (if q < 31582641 then (q == 31157789) else (if q < 31773659 then (q == 31582641) else (q == 31773659))) else (if q < 32565467 then (if q < 32472127 then (q == 32127849) else (q == 32472127)) else (if q < 32783958 then (q == 32565467) else (q == 32783958))))) else (if q < 34979410 then (if q < 33531493 then (if q < 33128236 then (q == 32875384) else (if q < 33221576 then (q == 33128236) else (q == 33221576))) else (if q < 34323301 then (if q < 33639970 then (q == 33531493) else (q == 33639970)) else (if q < 34666307 then (q == 34323301) else (q == 34666307)))) else (if q < 36861759 then (if q < 35278905 then (q == 34979410) else (if q < 35413842 then (q == 35278905) else (q == 35413842))) else (if q < 38919088 then (if q < 37036739 then (q == 36861759) else (q == 37036739)) else (if q < 39575197 then (q == 38919088) else (q == 39575197))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkUp5 : scan (rejectedDemand queries 126065450 13295189 hit5) upCost 5 48827594 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part0 : scan hit5 (downCost.drop 6) 4 39575197 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part1 : scan hit5 (downCost.drop 6) 3 32255738 7319459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part2 : scan hit5 (downCost.drop 5) 4 39575197 0 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 4 39575197 0 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 4 39575197 0
    (by decide) (by decide) checkDown5Part0 checkDown5Part1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part3 : scan hit5 (downCost.drop 7) 3 32514491 7060706 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part4 : scan hit5 (downCost.drop 7) 2 24700655 14874542 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part5 : scan hit5 (downCost.drop 6) 3 32514491 7060706 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 32514491 7060706 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 32514491 7060706
    (by decide) (by decide) checkDown5Part3 checkDown5Part4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part6 : scan hit5 (downCost.drop 6) 2 25195032 14380165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part7 : scan hit5 (downCost.drop 5) 3 32514491 7060706 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 32514491 7060706 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 32514491 7060706
    (by decide) (by decide) checkDown5Part5 checkDown5Part6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part8 : scan hit5 (downCost.drop 4) 4 39575197 0 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 4 39575197 0 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 4 39575197 0
    (by decide) (by decide) checkDown5Part2 checkDown5Part7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part9 : scan hit5 (downCost.drop 8) 3 34238992 5336205 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part10 : scan hit5 (downCost.drop 8) 2 26189220 13385977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part11 : scan hit5 (downCost.drop 7) 3 34238992 5336205 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 3 34238992 5336205 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 3 34238992 5336205
    (by decide) (by decide) checkDown5Part9 checkDown5Part10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part12 : scan hit5 (downCost.drop 7) 2 26425156 13150041 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part13 : scan hit5 (downCost.drop 6) 3 34238992 5336205 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 34238992 5336205 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 34238992 5336205
    (by decide) (by decide) checkDown5Part11 checkDown5Part12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part14 : scan hit5 (downCost.drop 7) 2 26919533 12655664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part15 : scan hit5 (downCost.drop 7) 1 19105697 20469500 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part16 : scan hit5 (downCost.drop 6) 2 26919533 12655664 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 26919533 12655664 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 26919533 12655664
    (by decide) (by decide) checkDown5Part14 checkDown5Part15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part17 : scan hit5 (downCost.drop 5) 3 34238992 5336205 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 34238992 5336205 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 34238992 5336205
    (by decide) (by decide) checkDown5Part13 checkDown5Part16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part18 : scan hit5 (downCost.drop 11) 2 27178286 12396911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part19 : scan hit5 (downCost.drop 11) 1 17315521 22259676 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part20 : scan hit5 (downCost.drop 10) 2 27178286 12396911 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 27178286 12396911 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 27178286 12396911
    (by decide) (by decide) checkDown5Part18 checkDown5Part19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part21 : scan hit5 (downCost.drop 10) 1 17860857 21714340 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part22 : scan hit5 (downCost.drop 9) 2 27178286 12396911 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 27178286 12396911 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 27178286 12396911
    (by decide) (by decide) checkDown5Part20 checkDown5Part21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part23 : scan hit5 (downCost.drop 9) 1 18055263 21519934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part24 : scan hit5 (downCost.drop 8) 2 27178286 12396911 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 27178286 12396911 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 27178286 12396911
    (by decide) (by decide) checkDown5Part22 checkDown5Part23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part25 : scan hit5 (downCost.drop 8) 1 19128514 20446683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part26 : scan hit5 (downCost.drop 7) 2 27178286 12396911 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 27178286 12396911 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 27178286 12396911
    (by decide) (by decide) checkDown5Part24 checkDown5Part25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part27 : scan hit5 (downCost.drop 7) 1 19364450 20210747 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part28 : scan hit5 (downCost.drop 6) 2 27178286 12396911 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 27178286 12396911 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 27178286 12396911
    (by decide) (by decide) checkDown5Part26 checkDown5Part27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part29 : scan hit5 (downCost.drop 6) 1 19858827 19716370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part30 : scan hit5 (downCost.drop 5) 2 27178286 12396911 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 27178286 12396911 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 27178286 12396911
    (by decide) (by decide) checkDown5Part28 checkDown5Part29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part31 : scan hit5 (downCost.drop 4) 3 34238992 5336205 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 34238992 5336205 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 34238992 5336205
    (by decide) (by decide) checkDown5Part17 checkDown5Part30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part32 : scan hit5 (downCost.drop 3) 4 39575197 0 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 4 39575197 0 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 4 39575197 0
    (by decide) (by decide) checkDown5Part8 checkDown5Part31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part33 : scan hit5 (downCost.drop 11) 3 36284217 3290980 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part34 : scan hit5 (downCost.drop 11) 2 26421452 13153745 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part35 : scan hit5 (downCost.drop 10) 3 36284217 3290980 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 3 36284217 3290980 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 3 36284217 3290980
    (by decide) (by decide) checkDown5Part33 checkDown5Part34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part36 : scan hit5 (downCost.drop 10) 2 26966788 12608409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part37 : scan hit5 (downCost.drop 9) 3 36284217 3290980 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 3 36284217 3290980 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 3 36284217 3290980
    (by decide) (by decide) checkDown5Part35 checkDown5Part36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part38 : scan hit5 (downCost.drop 11) 2 27161194 12414003 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part39 : scan hit5 (downCost.drop 11) 1 17298429 22276768 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part40 : scan hit5 (downCost.drop 10) 2 27161194 12414003 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 27161194 12414003 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 27161194 12414003
    (by decide) (by decide) checkDown5Part38 checkDown5Part39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part41 : scan hit5 (downCost.drop 10) 1 17843765 21731432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part42 : scan hit5 (downCost.drop 9) 2 27161194 12414003 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 27161194 12414003 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 27161194 12414003
    (by decide) (by decide) checkDown5Part40 checkDown5Part41

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part43 : scan hit5 (downCost.drop 8) 3 36284217 3290980 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 3 36284217 3290980 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 3 36284217 3290980
    (by decide) (by decide) checkDown5Part37 checkDown5Part42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part44 : scan hit5 (downCost.drop 13) 2 28234445 11340752 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part45 : scan hit5 (downCost.drop 13) 1 17580708 21994489 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part46 : scan hit5 (downCost.drop 12) 2 28234445 11340752 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28234445 11340752 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28234445 11340752
    (by decide) (by decide) checkDown5Part44 checkDown5Part45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part47 : scan hit5 (downCost.drop 12) 1 17880227 21694970 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part48 : scan hit5 (downCost.drop 11) 2 28234445 11340752 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28234445 11340752 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28234445 11340752
    (by decide) (by decide) checkDown5Part46 checkDown5Part47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part49 : scan hit5 (downCost.drop 11) 1 18371680 21203517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part50 : scan hit5 (downCost.drop 10) 2 28234445 11340752 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28234445 11340752 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28234445 11340752
    (by decide) (by decide) checkDown5Part48 checkDown5Part49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part51 : scan hit5 (downCost.drop 10) 1 18917016 20658181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part52 : scan hit5 (downCost.drop 9) 2 28234445 11340752 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28234445 11340752 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28234445 11340752
    (by decide) (by decide) checkDown5Part50 checkDown5Part51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part53 : scan hit5 (downCost.drop 9) 1 19111422 20463775 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part54 : scan hit5 (downCost.drop 8) 2 28234445 11340752 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 28234445 11340752 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 28234445 11340752
    (by decide) (by decide) checkDown5Part52 checkDown5Part53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part55 : scan hit5 (downCost.drop 7) 3 36284217 3290980 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 3 36284217 3290980 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 3 36284217 3290980
    (by decide) (by decide) checkDown5Part43 checkDown5Part54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part56 : scan hit5 (downCost.drop 13) 2 28470381 11104816 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part57 : scan hit5 (downCost.drop 13) 1 17816644 21758553 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part58 : scan hit5 (downCost.drop 12) 2 28470381 11104816 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28470381 11104816 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28470381 11104816
    (by decide) (by decide) checkDown5Part56 checkDown5Part57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part59 : scan hit5 (downCost.drop 12) 1 18116163 21459034 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part60 : scan hit5 (downCost.drop 11) 2 28470381 11104816 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28470381 11104816 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28470381 11104816
    (by decide) (by decide) checkDown5Part58 checkDown5Part59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part61 : scan hit5 (downCost.drop 11) 1 18607616 20967581 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part62 : scan hit5 (downCost.drop 10) 2 28470381 11104816 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28470381 11104816 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28470381 11104816
    (by decide) (by decide) checkDown5Part60 checkDown5Part61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part63 : scan hit5 (downCost.drop 10) 1 19152952 20422245 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part64 : scan hit5 (downCost.drop 9) 2 28470381 11104816 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28470381 11104816 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28470381 11104816
    (by decide) (by decide) checkDown5Part62 checkDown5Part63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part65 : scan hit5 (downCost.drop 9) 1 19347358 20227839 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part66 : scan hit5 (downCost.drop 8) 2 28470381 11104816 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 28470381 11104816 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 28470381 11104816
    (by decide) (by decide) checkDown5Part64 checkDown5Part65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part67 : scan hit5 (downCost.drop 8) 1 20420609 19154588 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part68 : scan hit5 (downCost.drop 7) 2 28470381 11104816 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 28470381 11104816 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 28470381 11104816
    (by decide) (by decide) checkDown5Part66 checkDown5Part67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part69 : scan hit5 (downCost.drop 6) 3 36284217 3290980 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 36284217 3290980 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 36284217 3290980
    (by decide) (by decide) checkDown5Part55 checkDown5Part68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part70 : scan hit5 (downCost.drop 13) 2 28964758 10610439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part71 : scan hit5 (downCost.drop 13) 1 18311021 21264176 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part72 : scan hit5 (downCost.drop 12) 2 28964758 10610439 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28964758 10610439 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28964758 10610439
    (by decide) (by decide) checkDown5Part70 checkDown5Part71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part73 : scan hit5 (downCost.drop 12) 1 18610540 20964657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part74 : scan hit5 (downCost.drop 11) 2 28964758 10610439 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28964758 10610439 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28964758 10610439
    (by decide) (by decide) checkDown5Part72 checkDown5Part73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part75 : scan hit5 (downCost.drop 11) 1 19101993 20473204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part76 : scan hit5 (downCost.drop 10) 2 28964758 10610439 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28964758 10610439 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28964758 10610439
    (by decide) (by decide) checkDown5Part74 checkDown5Part75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part77 : scan hit5 (downCost.drop 10) 1 19647329 19927868 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part78 : scan hit5 (downCost.drop 9) 2 28964758 10610439 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28964758 10610439 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28964758 10610439
    (by decide) (by decide) checkDown5Part76 checkDown5Part77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part79 : scan hit5 (downCost.drop 9) 1 19841735 19733462 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part80 : scan hit5 (downCost.drop 8) 2 28964758 10610439 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 28964758 10610439 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 28964758 10610439
    (by decide) (by decide) checkDown5Part78 checkDown5Part79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part81 : scan hit5 (downCost.drop 8) 1 20914986 18660211 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part82 : scan hit5 (downCost.drop 7) 2 28964758 10610439 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 28964758 10610439 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 28964758 10610439
    (by decide) (by decide) checkDown5Part80 checkDown5Part81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part83 : scan hit5 (downCost.drop 7) 1 21150922 18424275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part84 : scan hit5 (downCost.drop 6) 2 28964758 10610439 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 28964758 10610439 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 28964758 10610439
    (by decide) (by decide) checkDown5Part82 checkDown5Part83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part85 : scan hit5 (downCost.drop 5) 3 36284217 3290980 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 36284217 3290980 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 36284217 3290980
    (by decide) (by decide) checkDown5Part69 checkDown5Part84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part86 : scan hit5 (downCost.drop 13) 2 29223511 10351686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part87 : scan hit5 (downCost.drop 13) 1 18569774 21005423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part88 : scan hit5 (downCost.drop 12) 2 29223511 10351686 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 29223511 10351686 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 29223511 10351686
    (by decide) (by decide) checkDown5Part86 checkDown5Part87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part89 : scan hit5 (downCost.drop 12) 1 18869293 20705904 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part90 : scan hit5 (downCost.drop 11) 2 29223511 10351686 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 29223511 10351686 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 29223511 10351686
    (by decide) (by decide) checkDown5Part88 checkDown5Part89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part91 : scan hit5 (downCost.drop 11) 1 19360746 20214451 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part92 : scan hit5 (downCost.drop 10) 2 29223511 10351686 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 29223511 10351686 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 29223511 10351686
    (by decide) (by decide) checkDown5Part90 checkDown5Part91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part93 : scan hit5 (downCost.drop 10) 1 19906082 19669115 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part94 : scan hit5 (downCost.drop 9) 2 29223511 10351686 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 29223511 10351686 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 29223511 10351686
    (by decide) (by decide) checkDown5Part92 checkDown5Part93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part95 : scan hit5 (downCost.drop 9) 1 20100488 19474709 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part96 : scan hit5 (downCost.drop 8) 2 29223511 10351686 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 29223511 10351686 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 29223511 10351686
    (by decide) (by decide) checkDown5Part94 checkDown5Part95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part97 : scan hit5 (downCost.drop 8) 1 21173739 18401458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part98 : scan hit5 (downCost.drop 7) 2 29223511 10351686 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 29223511 10351686 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 29223511 10351686
    (by decide) (by decide) checkDown5Part96 checkDown5Part97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part99 : scan hit5 (downCost.drop 7) 1 21409675 18165522 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part100 : scan hit5 (downCost.drop 6) 2 29223511 10351686 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 29223511 10351686 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 29223511 10351686
    (by decide) (by decide) checkDown5Part98 checkDown5Part99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part101 : scan hit5 (downCost.drop 6) 1 21904052 17671145 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part102 : scan hit5 (downCost.drop 5) 2 29223511 10351686 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 29223511 10351686 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 29223511 10351686
    (by decide) (by decide) checkDown5Part100 checkDown5Part101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part103 : scan hit5 (downCost.drop 4) 3 36284217 3290980 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 36284217 3290980 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 36284217 3290980
    (by decide) (by decide) checkDown5Part85 checkDown5Part102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part104 : scan hit5 (downCost.drop 13) 2 30948012 8627185 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part105 : scan hit5 (downCost.drop 13) 1 20294275 19280922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part106 : scan hit5 (downCost.drop 12) 2 30948012 8627185 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 30948012 8627185 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 30948012 8627185
    (by decide) (by decide) checkDown5Part104 checkDown5Part105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part107 : scan hit5 (downCost.drop 12) 1 20593794 18981403 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part108 : scan hit5 (downCost.drop 11) 2 30948012 8627185 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 30948012 8627185 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 30948012 8627185
    (by decide) (by decide) checkDown5Part106 checkDown5Part107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part109 : scan hit5 (downCost.drop 11) 1 21085247 18489950 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part110 : scan hit5 (downCost.drop 10) 2 30948012 8627185 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 30948012 8627185 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 30948012 8627185
    (by decide) (by decide) checkDown5Part108 checkDown5Part109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part111 : scan hit5 (downCost.drop 10) 1 21630583 17944614 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part112 : scan hit5 (downCost.drop 9) 2 30948012 8627185 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 30948012 8627185 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 30948012 8627185
    (by decide) (by decide) checkDown5Part110 checkDown5Part111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part113 : scan hit5 (downCost.drop 9) 1 21824989 17750208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part114 : scan hit5 (downCost.drop 8) 2 30948012 8627185 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 30948012 8627185 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 30948012 8627185
    (by decide) (by decide) checkDown5Part112 checkDown5Part113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part115 : scan hit5 (downCost.drop 8) 1 22898240 16676957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part116 : scan hit5 (downCost.drop 7) 2 30948012 8627185 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 30948012 8627185 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 30948012 8627185
    (by decide) (by decide) checkDown5Part114 checkDown5Part115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part117 : scan hit5 (downCost.drop 7) 1 23134176 16441021 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part118 : scan hit5 (downCost.drop 6) 2 30948012 8627185 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 30948012 8627185 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 30948012 8627185
    (by decide) (by decide) checkDown5Part116 checkDown5Part117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part119 : scan hit5 (downCost.drop 6) 1 23628553 15946644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part120 : scan hit5 (downCost.drop 5) 2 30948012 8627185 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 30948012 8627185 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 30948012 8627185
    (by decide) (by decide) checkDown5Part118 checkDown5Part119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part121 : scan hit5 (downCost.drop 5) 1 23887306 15687891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part122 : scan hit5 (downCost.drop 4) 2 30948012 8627185 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 30948012 8627185 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 30948012 8627185
    (by decide) (by decide) checkDown5Part120 checkDown5Part121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part123 : scan hit5 (downCost.drop 3) 3 36284217 3290980 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 3 36284217 3290980 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 3 36284217 3290980
    (by decide) (by decide) checkDown5Part103 checkDown5Part122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part124 : scan hit5 (downCost.drop 2) 4 39575197 0 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 4 39575197 0 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 4 39575197 0
    (by decide) (by decide) checkDown5Part32 checkDown5Part123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part125 : scan hit5 (downCost.drop 12) 3 37043652 2531545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part126 : scan hit5 (downCost.drop 12) 2 26689434 12885763 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part127 : scan hit5 (downCost.drop 11) 3 37043652 2531545 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 3 37043652 2531545 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 3 37043652 2531545
    (by decide) (by decide) checkDown5Part125 checkDown5Part126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part128 : scan hit5 (downCost.drop 11) 2 27180887 12394310 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part129 : scan hit5 (downCost.drop 10) 3 37043652 2531545 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 3 37043652 2531545 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 3 37043652 2531545
    (by decide) (by decide) checkDown5Part127 checkDown5Part128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part130 : scan hit5 (downCost.drop 13) 2 27726223 11848974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part131 : scan hit5 (downCost.drop 13) 1 17072486 22502711 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part132 : scan hit5 (downCost.drop 12) 2 27726223 11848974 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 27726223 11848974 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 27726223 11848974
    (by decide) (by decide) checkDown5Part130 checkDown5Part131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part133 : scan hit5 (downCost.drop 12) 1 17372005 22203192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part134 : scan hit5 (downCost.drop 11) 2 27726223 11848974 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 27726223 11848974 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 27726223 11848974
    (by decide) (by decide) checkDown5Part132 checkDown5Part133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part135 : scan hit5 (downCost.drop 11) 1 17863458 21711739 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part136 : scan hit5 (downCost.drop 10) 2 27726223 11848974 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 27726223 11848974 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 27726223 11848974
    (by decide) (by decide) checkDown5Part134 checkDown5Part135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part137 : scan hit5 (downCost.drop 9) 3 37043652 2531545 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 3 37043652 2531545 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 3 37043652 2531545
    (by decide) (by decide) checkDown5Part129 checkDown5Part136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part138 : scan hit5 (downCost.drop 13) 2 27920629 11654568 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part139 : scan hit5 (downCost.drop 13) 1 17266892 22308305 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part140 : scan hit5 (downCost.drop 12) 2 27920629 11654568 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 27920629 11654568 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 27920629 11654568
    (by decide) (by decide) checkDown5Part138 checkDown5Part139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part141 : scan hit5 (downCost.drop 12) 1 17566411 22008786 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part142 : scan hit5 (downCost.drop 11) 2 27920629 11654568 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 27920629 11654568 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 27920629 11654568
    (by decide) (by decide) checkDown5Part140 checkDown5Part141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part143 : scan hit5 (downCost.drop 11) 1 18057864 21517333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part144 : scan hit5 (downCost.drop 10) 2 27920629 11654568 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 27920629 11654568 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 27920629 11654568
    (by decide) (by decide) checkDown5Part142 checkDown5Part143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part145 : scan hit5 (downCost.drop 10) 1 18603200 20971997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part146 : scan hit5 (downCost.drop 9) 2 27920629 11654568 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 27920629 11654568 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 27920629 11654568
    (by decide) (by decide) checkDown5Part144 checkDown5Part145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part147 : scan hit5 (downCost.drop 8) 3 37043652 2531545 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 3 37043652 2531545 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 3 37043652 2531545
    (by decide) (by decide) checkDown5Part137 checkDown5Part146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part148 : scan hit5 (downCost.drop 13) 2 28993880 10581317 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part149 : scan hit5 (downCost.drop 13) 1 18340143 21235054 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part150 : scan hit5 (downCost.drop 12) 2 28993880 10581317 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28993880 10581317 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28993880 10581317
    (by decide) (by decide) checkDown5Part148 checkDown5Part149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part151 : scan hit5 (downCost.drop 12) 1 18639662 20935535 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part152 : scan hit5 (downCost.drop 11) 2 28993880 10581317 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28993880 10581317 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28993880 10581317
    (by decide) (by decide) checkDown5Part150 checkDown5Part151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part153 : scan hit5 (downCost.drop 11) 1 19131115 20444082 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part154 : scan hit5 (downCost.drop 10) 2 28993880 10581317 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28993880 10581317 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28993880 10581317
    (by decide) (by decide) checkDown5Part152 checkDown5Part153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part155 : scan hit5 (downCost.drop 10) 1 19676451 19898746 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part156 : scan hit5 (downCost.drop 9) 2 28993880 10581317 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28993880 10581317 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28993880 10581317
    (by decide) (by decide) checkDown5Part154 checkDown5Part155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part157 : scan hit5 (downCost.drop 9) 1 19870857 19704340 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part158 : scan hit5 (downCost.drop 8) 2 28993880 10581317 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 28993880 10581317 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 28993880 10581317
    (by decide) (by decide) checkDown5Part156 checkDown5Part157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part159 : scan hit5 (downCost.drop 7) 3 37043652 2531545 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 3 37043652 2531545 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 3 37043652 2531545
    (by decide) (by decide) checkDown5Part147 checkDown5Part158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part160 : scan hit5 (downCost.drop 13) 2 29229816 10345381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part161 : scan hit5 (downCost.drop 13) 1 18576079 20999118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part162 : scan hit5 (downCost.drop 12) 2 29229816 10345381 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 29229816 10345381 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 29229816 10345381
    (by decide) (by decide) checkDown5Part160 checkDown5Part161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part163 : scan hit5 (downCost.drop 12) 1 18875598 20699599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part164 : scan hit5 (downCost.drop 11) 2 29229816 10345381 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 29229816 10345381 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 29229816 10345381
    (by decide) (by decide) checkDown5Part162 checkDown5Part163

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part165 : scan hit5 (downCost.drop 11) 1 19367051 20208146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part166 : scan hit5 (downCost.drop 10) 2 29229816 10345381 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 29229816 10345381 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 29229816 10345381
    (by decide) (by decide) checkDown5Part164 checkDown5Part165

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part167 : scan hit5 (downCost.drop 10) 1 19912387 19662810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part168 : scan hit5 (downCost.drop 9) 2 29229816 10345381 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 29229816 10345381 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 29229816 10345381
    (by decide) (by decide) checkDown5Part166 checkDown5Part167

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part169 : scan hit5 (downCost.drop 9) 1 20106793 19468404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part170 : scan hit5 (downCost.drop 8) 2 29229816 10345381 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 29229816 10345381 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 29229816 10345381
    (by decide) (by decide) checkDown5Part168 checkDown5Part169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part171 : scan hit5 (downCost.drop 8) 1 21180044 18395153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part172 : scan hit5 (downCost.drop 7) 2 29229816 10345381 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 29229816 10345381 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 29229816 10345381
    (by decide) (by decide) checkDown5Part170 checkDown5Part171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part173 : scan hit5 (downCost.drop 6) 3 37043652 2531545 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 37043652 2531545 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 37043652 2531545
    (by decide) (by decide) checkDown5Part159 checkDown5Part172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part174 : scan hit5 (downCost.drop 13) 2 29724193 9851004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part175 : scan hit5 (downCost.drop 13) 1 19070456 20504741 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part176 : scan hit5 (downCost.drop 12) 2 29724193 9851004 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 29724193 9851004 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 29724193 9851004
    (by decide) (by decide) checkDown5Part174 checkDown5Part175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part177 : scan hit5 (downCost.drop 12) 1 19369975 20205222 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part178 : scan hit5 (downCost.drop 11) 2 29724193 9851004 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 29724193 9851004 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 29724193 9851004
    (by decide) (by decide) checkDown5Part176 checkDown5Part177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part179 : scan hit5 (downCost.drop 11) 1 19861428 19713769 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part180 : scan hit5 (downCost.drop 10) 2 29724193 9851004 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 29724193 9851004 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 29724193 9851004
    (by decide) (by decide) checkDown5Part178 checkDown5Part179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part181 : scan hit5 (downCost.drop 10) 1 20406764 19168433 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part182 : scan hit5 (downCost.drop 9) 2 29724193 9851004 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 29724193 9851004 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 29724193 9851004
    (by decide) (by decide) checkDown5Part180 checkDown5Part181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part183 : scan hit5 (downCost.drop 9) 1 20601170 18974027 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part184 : scan hit5 (downCost.drop 8) 2 29724193 9851004 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 29724193 9851004 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 29724193 9851004
    (by decide) (by decide) checkDown5Part182 checkDown5Part183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part185 : scan hit5 (downCost.drop 8) 1 21674421 17900776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part186 : scan hit5 (downCost.drop 7) 2 29724193 9851004 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 29724193 9851004 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 29724193 9851004
    (by decide) (by decide) checkDown5Part184 checkDown5Part185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part187 : scan hit5 (downCost.drop 7) 1 21910357 17664840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part188 : scan hit5 (downCost.drop 6) 2 29724193 9851004 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 29724193 9851004 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 29724193 9851004
    (by decide) (by decide) checkDown5Part186 checkDown5Part187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part189 : scan hit5 (downCost.drop 5) 3 37043652 2531545 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 37043652 2531545 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 37043652 2531545
    (by decide) (by decide) checkDown5Part173 checkDown5Part188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part190 : scan hit5 (downCost.drop 13) 2 29982946 9592251 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part191 : scan hit5 (downCost.drop 13) 1 19329209 20245988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part192 : scan hit5 (downCost.drop 12) 2 29982946 9592251 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 29982946 9592251 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 29982946 9592251
    (by decide) (by decide) checkDown5Part190 checkDown5Part191

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part193 : scan hit5 (downCost.drop 12) 1 19628728 19946469 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part194 : scan hit5 (downCost.drop 11) 2 29982946 9592251 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 29982946 9592251 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 29982946 9592251
    (by decide) (by decide) checkDown5Part192 checkDown5Part193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part195 : scan hit5 (downCost.drop 11) 1 20120181 19455016 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part196 : scan hit5 (downCost.drop 10) 2 29982946 9592251 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 29982946 9592251 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 29982946 9592251
    (by decide) (by decide) checkDown5Part194 checkDown5Part195

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part197 : scan hit5 (downCost.drop 10) 1 20665517 18909680 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part198 : scan hit5 (downCost.drop 9) 2 29982946 9592251 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 29982946 9592251 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 29982946 9592251
    (by decide) (by decide) checkDown5Part196 checkDown5Part197

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part199 : scan hit5 (downCost.drop 9) 1 20859923 18715274 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part200 : scan hit5 (downCost.drop 8) 2 29982946 9592251 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 29982946 9592251 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 29982946 9592251
    (by decide) (by decide) checkDown5Part198 checkDown5Part199

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part201 : scan hit5 (downCost.drop 8) 1 21933174 17642023 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part202 : scan hit5 (downCost.drop 7) 2 29982946 9592251 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 29982946 9592251 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 29982946 9592251
    (by decide) (by decide) checkDown5Part200 checkDown5Part201

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part203 : scan hit5 (downCost.drop 7) 1 22169110 17406087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part204 : scan hit5 (downCost.drop 6) 2 29982946 9592251 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 29982946 9592251 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 29982946 9592251
    (by decide) (by decide) checkDown5Part202 checkDown5Part203

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part205 : scan hit5 (downCost.drop 6) 1 22663487 16911710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part206 : scan hit5 (downCost.drop 5) 2 29982946 9592251 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 29982946 9592251 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 29982946 9592251
    (by decide) (by decide) checkDown5Part204 checkDown5Part205

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part207 : scan hit5 (downCost.drop 4) 3 37043652 2531545 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 37043652 2531545 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 37043652 2531545
    (by decide) (by decide) checkDown5Part189 checkDown5Part206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part208 : scan hit5 (downCost.drop 13) 2 31707447 7867750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part209 : scan hit5 (downCost.drop 13) 1 21053710 18521487 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part210 : scan hit5 (downCost.drop 12) 2 31707447 7867750 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 31707447 7867750 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 31707447 7867750
    (by decide) (by decide) checkDown5Part208 checkDown5Part209

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part211 : scan hit5 (downCost.drop 12) 1 21353229 18221968 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part212 : scan hit5 (downCost.drop 11) 2 31707447 7867750 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 31707447 7867750 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 31707447 7867750
    (by decide) (by decide) checkDown5Part210 checkDown5Part211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part213 : scan hit5 (downCost.drop 11) 1 21844682 17730515 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part214 : scan hit5 (downCost.drop 10) 2 31707447 7867750 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 31707447 7867750 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 31707447 7867750
    (by decide) (by decide) checkDown5Part212 checkDown5Part213

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part215 : scan hit5 (downCost.drop 10) 1 22390018 17185179 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part216 : scan hit5 (downCost.drop 9) 2 31707447 7867750 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 31707447 7867750 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 31707447 7867750
    (by decide) (by decide) checkDown5Part214 checkDown5Part215

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part217 : scan hit5 (downCost.drop 9) 1 22584424 16990773 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part218 : scan hit5 (downCost.drop 8) 2 31707447 7867750 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 31707447 7867750 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 31707447 7867750
    (by decide) (by decide) checkDown5Part216 checkDown5Part217

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part219 : scan hit5 (downCost.drop 8) 1 23657675 15917522 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part220 : scan hit5 (downCost.drop 7) 2 31707447 7867750 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 31707447 7867750 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 31707447 7867750
    (by decide) (by decide) checkDown5Part218 checkDown5Part219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part221 : scan hit5 (downCost.drop 7) 1 23893611 15681586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part222 : scan hit5 (downCost.drop 6) 2 31707447 7867750 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 31707447 7867750 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 31707447 7867750
    (by decide) (by decide) checkDown5Part220 checkDown5Part221

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part223 : scan hit5 (downCost.drop 6) 1 24387988 15187209 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part224 : scan hit5 (downCost.drop 5) 2 31707447 7867750 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 31707447 7867750 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 31707447 7867750
    (by decide) (by decide) checkDown5Part222 checkDown5Part223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part225 : scan hit5 (downCost.drop 5) 1 24646741 14928456 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part226 : scan hit5 (downCost.drop 4) 2 31707447 7867750 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 31707447 7867750 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 31707447 7867750
    (by decide) (by decide) checkDown5Part224 checkDown5Part225

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part227 : scan hit5 (downCost.drop 3) 3 37043652 2531545 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 3 37043652 2531545 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 3 37043652 2531545
    (by decide) (by decide) checkDown5Part207 checkDown5Part226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part228 : scan hit5 (downCost.drop 13) 2 33752672 5822525 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part229 : scan hit5 (downCost.drop 13) 1 23098935 16476262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part230 : scan hit5 (downCost.drop 12) 2 33752672 5822525 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 33752672 5822525 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 33752672 5822525
    (by decide) (by decide) checkDown5Part228 checkDown5Part229

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part231 : scan hit5 (downCost.drop 12) 1 23398454 16176743 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part232 : scan hit5 (downCost.drop 11) 2 33752672 5822525 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 33752672 5822525 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 33752672 5822525
    (by decide) (by decide) checkDown5Part230 checkDown5Part231

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part233 : scan hit5 (downCost.drop 11) 1 23889907 15685290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part234 : scan hit5 (downCost.drop 10) 2 33752672 5822525 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 33752672 5822525 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 33752672 5822525
    (by decide) (by decide) checkDown5Part232 checkDown5Part233

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part235 : scan hit5 (downCost.drop 10) 1 24435243 15139954 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part236 : scan hit5 (downCost.drop 9) 2 33752672 5822525 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 33752672 5822525 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 33752672 5822525
    (by decide) (by decide) checkDown5Part234 checkDown5Part235

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part237 : scan hit5 (downCost.drop 9) 1 24629649 14945548 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part238 : scan hit5 (downCost.drop 8) 2 33752672 5822525 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 33752672 5822525 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 33752672 5822525
    (by decide) (by decide) checkDown5Part236 checkDown5Part237

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part239 : scan hit5 (downCost.drop 8) 1 25702900 13872297 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part240 : scan hit5 (downCost.drop 7) 2 33752672 5822525 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 33752672 5822525 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 33752672 5822525
    (by decide) (by decide) checkDown5Part238 checkDown5Part239

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part241 : scan hit5 (downCost.drop 7) 1 25938836 13636361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part242 : scan hit5 (downCost.drop 6) 2 33752672 5822525 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 33752672 5822525 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 33752672 5822525
    (by decide) (by decide) checkDown5Part240 checkDown5Part241

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part243 : scan hit5 (downCost.drop 6) 1 26433213 13141984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part244 : scan hit5 (downCost.drop 5) 2 33752672 5822525 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 33752672 5822525 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 33752672 5822525
    (by decide) (by decide) checkDown5Part242 checkDown5Part243

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part245 : scan hit5 (downCost.drop 5) 1 26691966 12883231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part246 : scan hit5 (downCost.drop 4) 2 33752672 5822525 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 33752672 5822525 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 33752672 5822525
    (by decide) (by decide) checkDown5Part244 checkDown5Part245

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part247 : scan hit5 (downCost.drop 4) 1 28416467 11158730 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part248 : scan hit5 (downCost.drop 3) 2 33752672 5822525 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 2 33752672 5822525 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 2 33752672 5822525
    (by decide) (by decide) checkDown5Part246 checkDown5Part247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part249 : scan hit5 (downCost.drop 2) 3 37043652 2531545 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 3 37043652 2531545 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 3 37043652 2531545
    (by decide) (by decide) checkDown5Part227 checkDown5Part248

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part250 : scan hit5 (downCost.drop 1) 4 39575197 0 = false := by
  change scan hit5 (2531545 :: downCost.drop 2) 4 39575197 0 = false
  exact scan_reassemble hit5 2531545 (downCost.drop 2) 4 39575197 0
    (by decide) (by decide) checkDown5Part124 checkDown5Part249

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part251 : scan hit5 (downCost.drop 13) 3 37438738 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part252 : scan hit5 (downCost.drop 13) 2 26785001 12790196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part253 : scan hit5 (downCost.drop 12) 3 37438738 2136459 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 3 37438738 2136459 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part251 checkDown5Part252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part254 : scan hit5 (downCost.drop 12) 2 27084520 12490677 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part255 : scan hit5 (downCost.drop 11) 3 37438738 2136459 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 3 37438738 2136459 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part253 checkDown5Part254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part256 : scan hit5 (downCost.drop 13) 2 27575973 11999224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part257 : scan hit5 (downCost.drop 13) 1 16922236 22652961 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part258 : scan hit5 (downCost.drop 12) 2 27575973 11999224 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 27575973 11999224 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 27575973 11999224
    (by decide) (by decide) checkDown5Part256 checkDown5Part257

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part259 : scan hit5 (downCost.drop 12) 1 17221755 22353442 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part260 : scan hit5 (downCost.drop 11) 2 27575973 11999224 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 27575973 11999224 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 27575973 11999224
    (by decide) (by decide) checkDown5Part258 checkDown5Part259

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part261 : scan hit5 (downCost.drop 10) 3 37438738 2136459 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 3 37438738 2136459 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part255 checkDown5Part260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part262 : scan hit5 (downCost.drop 13) 2 28121309 11453888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part263 : scan hit5 (downCost.drop 13) 1 17467572 22107625 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part264 : scan hit5 (downCost.drop 12) 2 28121309 11453888 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28121309 11453888 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28121309 11453888
    (by decide) (by decide) checkDown5Part262 checkDown5Part263

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part265 : scan hit5 (downCost.drop 12) 1 17767091 21808106 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part266 : scan hit5 (downCost.drop 11) 2 28121309 11453888 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28121309 11453888 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28121309 11453888
    (by decide) (by decide) checkDown5Part264 checkDown5Part265

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part267 : scan hit5 (downCost.drop 11) 1 18258544 21316653 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part268 : scan hit5 (downCost.drop 10) 2 28121309 11453888 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28121309 11453888 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28121309 11453888
    (by decide) (by decide) checkDown5Part266 checkDown5Part267

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part269 : scan hit5 (downCost.drop 9) 3 37438738 2136459 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 3 37438738 2136459 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part261 checkDown5Part268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part270 : scan hit5 (downCost.drop 13) 2 28315715 11259482 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part271 : scan hit5 (downCost.drop 13) 1 17661978 21913219 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part272 : scan hit5 (downCost.drop 12) 2 28315715 11259482 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28315715 11259482 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28315715 11259482
    (by decide) (by decide) checkDown5Part270 checkDown5Part271

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part273 : scan hit5 (downCost.drop 12) 1 17961497 21613700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part274 : scan hit5 (downCost.drop 11) 2 28315715 11259482 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28315715 11259482 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28315715 11259482
    (by decide) (by decide) checkDown5Part272 checkDown5Part273

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part275 : scan hit5 (downCost.drop 11) 1 18452950 21122247 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part276 : scan hit5 (downCost.drop 10) 2 28315715 11259482 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28315715 11259482 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28315715 11259482
    (by decide) (by decide) checkDown5Part274 checkDown5Part275

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part277 : scan hit5 (downCost.drop 10) 1 18998286 20576911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part278 : scan hit5 (downCost.drop 9) 2 28315715 11259482 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 28315715 11259482 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 28315715 11259482
    (by decide) (by decide) checkDown5Part276 checkDown5Part277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part279 : scan hit5 (downCost.drop 8) 3 37438738 2136459 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 3 37438738 2136459 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part269 checkDown5Part278

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part280 : scan hit5 (downCost.drop 13) 2 29388966 10186231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part281 : scan hit5 (downCost.drop 13) 1 18735229 20839968 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part282 : scan hit5 (downCost.drop 12) 2 29388966 10186231 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 29388966 10186231 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 29388966 10186231
    (by decide) (by decide) checkDown5Part280 checkDown5Part281

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part283 : scan hit5 (downCost.drop 12) 1 19034748 20540449 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part284 : scan hit5 (downCost.drop 11) 2 29388966 10186231 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 29388966 10186231 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 29388966 10186231
    (by decide) (by decide) checkDown5Part282 checkDown5Part283

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part285 : scan hit5 (downCost.drop 11) 1 19526201 20048996 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part286 : scan hit5 (downCost.drop 10) 2 29388966 10186231 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 29388966 10186231 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 29388966 10186231
    (by decide) (by decide) checkDown5Part284 checkDown5Part285

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part287 : scan hit5 (downCost.drop 10) 1 20071537 19503660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part288 : scan hit5 (downCost.drop 9) 2 29388966 10186231 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 29388966 10186231 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 29388966 10186231
    (by decide) (by decide) checkDown5Part286 checkDown5Part287

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part289 : scan hit5 (downCost.drop 9) 1 20265943 19309254 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part290 : scan hit5 (downCost.drop 8) 2 29388966 10186231 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 29388966 10186231 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 29388966 10186231
    (by decide) (by decide) checkDown5Part288 checkDown5Part289

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part291 : scan hit5 (downCost.drop 7) 3 37438738 2136459 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 3 37438738 2136459 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part279 checkDown5Part290

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part292 : scan hit5 (downCost.drop 13) 2 29624902 9950295 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part293 : scan hit5 (downCost.drop 13) 1 18971165 20604032 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part294 : scan hit5 (downCost.drop 12) 2 29624902 9950295 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 29624902 9950295 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 29624902 9950295
    (by decide) (by decide) checkDown5Part292 checkDown5Part293

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part295 : scan hit5 (downCost.drop 12) 1 19270684 20304513 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part296 : scan hit5 (downCost.drop 11) 2 29624902 9950295 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 29624902 9950295 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 29624902 9950295
    (by decide) (by decide) checkDown5Part294 checkDown5Part295

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part297 : scan hit5 (downCost.drop 11) 1 19762137 19813060 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part298 : scan hit5 (downCost.drop 10) 2 29624902 9950295 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 29624902 9950295 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 29624902 9950295
    (by decide) (by decide) checkDown5Part296 checkDown5Part297

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part299 : scan hit5 (downCost.drop 10) 1 20307473 19267724 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part300 : scan hit5 (downCost.drop 9) 2 29624902 9950295 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 29624902 9950295 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 29624902 9950295
    (by decide) (by decide) checkDown5Part298 checkDown5Part299

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part301 : scan hit5 (downCost.drop 9) 1 20501879 19073318 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part302 : scan hit5 (downCost.drop 8) 2 29624902 9950295 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 29624902 9950295 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 29624902 9950295
    (by decide) (by decide) checkDown5Part300 checkDown5Part301

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part303 : scan hit5 (downCost.drop 8) 1 21575130 18000067 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part304 : scan hit5 (downCost.drop 7) 2 29624902 9950295 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 29624902 9950295 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 29624902 9950295
    (by decide) (by decide) checkDown5Part302 checkDown5Part303

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part305 : scan hit5 (downCost.drop 6) 3 37438738 2136459 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 37438738 2136459 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part291 checkDown5Part304

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part306 : scan hit5 (downCost.drop 13) 2 30119279 9455918 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part307 : scan hit5 (downCost.drop 13) 1 19465542 20109655 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part308 : scan hit5 (downCost.drop 12) 2 30119279 9455918 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 30119279 9455918 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 30119279 9455918
    (by decide) (by decide) checkDown5Part306 checkDown5Part307

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part309 : scan hit5 (downCost.drop 12) 1 19765061 19810136 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part310 : scan hit5 (downCost.drop 11) 2 30119279 9455918 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 30119279 9455918 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 30119279 9455918
    (by decide) (by decide) checkDown5Part308 checkDown5Part309

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part311 : scan hit5 (downCost.drop 11) 1 20256514 19318683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part312 : scan hit5 (downCost.drop 10) 2 30119279 9455918 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 30119279 9455918 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 30119279 9455918
    (by decide) (by decide) checkDown5Part310 checkDown5Part311

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part313 : scan hit5 (downCost.drop 10) 1 20801850 18773347 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part314 : scan hit5 (downCost.drop 9) 2 30119279 9455918 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 30119279 9455918 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 30119279 9455918
    (by decide) (by decide) checkDown5Part312 checkDown5Part313

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part315 : scan hit5 (downCost.drop 9) 1 20996256 18578941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part316 : scan hit5 (downCost.drop 8) 2 30119279 9455918 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 30119279 9455918 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 30119279 9455918
    (by decide) (by decide) checkDown5Part314 checkDown5Part315

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part317 : scan hit5 (downCost.drop 8) 1 22069507 17505690 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part318 : scan hit5 (downCost.drop 7) 2 30119279 9455918 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 30119279 9455918 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 30119279 9455918
    (by decide) (by decide) checkDown5Part316 checkDown5Part317

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part319 : scan hit5 (downCost.drop 7) 1 22305443 17269754 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part320 : scan hit5 (downCost.drop 6) 2 30119279 9455918 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 30119279 9455918 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 30119279 9455918
    (by decide) (by decide) checkDown5Part318 checkDown5Part319

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part321 : scan hit5 (downCost.drop 5) 3 37438738 2136459 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 37438738 2136459 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part305 checkDown5Part320

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part322 : scan hit5 (downCost.drop 13) 2 30378032 9197165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part323 : scan hit5 (downCost.drop 13) 1 19724295 19850902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part324 : scan hit5 (downCost.drop 12) 2 30378032 9197165 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 30378032 9197165 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 30378032 9197165
    (by decide) (by decide) checkDown5Part322 checkDown5Part323

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part325 : scan hit5 (downCost.drop 12) 1 20023814 19551383 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part326 : scan hit5 (downCost.drop 11) 2 30378032 9197165 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 30378032 9197165 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 30378032 9197165
    (by decide) (by decide) checkDown5Part324 checkDown5Part325

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part327 : scan hit5 (downCost.drop 11) 1 20515267 19059930 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part328 : scan hit5 (downCost.drop 10) 2 30378032 9197165 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 30378032 9197165 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 30378032 9197165
    (by decide) (by decide) checkDown5Part326 checkDown5Part327

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part329 : scan hit5 (downCost.drop 10) 1 21060603 18514594 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part330 : scan hit5 (downCost.drop 9) 2 30378032 9197165 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 30378032 9197165 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 30378032 9197165
    (by decide) (by decide) checkDown5Part328 checkDown5Part329

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part331 : scan hit5 (downCost.drop 9) 1 21255009 18320188 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part332 : scan hit5 (downCost.drop 8) 2 30378032 9197165 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 30378032 9197165 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 30378032 9197165
    (by decide) (by decide) checkDown5Part330 checkDown5Part331

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part333 : scan hit5 (downCost.drop 8) 1 22328260 17246937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part334 : scan hit5 (downCost.drop 7) 2 30378032 9197165 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 30378032 9197165 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 30378032 9197165
    (by decide) (by decide) checkDown5Part332 checkDown5Part333

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part335 : scan hit5 (downCost.drop 7) 1 22564196 17011001 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part336 : scan hit5 (downCost.drop 6) 2 30378032 9197165 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 30378032 9197165 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 30378032 9197165
    (by decide) (by decide) checkDown5Part334 checkDown5Part335

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part337 : scan hit5 (downCost.drop 6) 1 23058573 16516624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part338 : scan hit5 (downCost.drop 5) 2 30378032 9197165 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 30378032 9197165 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 30378032 9197165
    (by decide) (by decide) checkDown5Part336 checkDown5Part337

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part339 : scan hit5 (downCost.drop 4) 3 37438738 2136459 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 37438738 2136459 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part321 checkDown5Part338

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part340 : scan hit5 (downCost.drop 13) 2 32102533 7472664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part341 : scan hit5 (downCost.drop 13) 1 21448796 18126401 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part342 : scan hit5 (downCost.drop 12) 2 32102533 7472664 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 32102533 7472664 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 32102533 7472664
    (by decide) (by decide) checkDown5Part340 checkDown5Part341

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part343 : scan hit5 (downCost.drop 12) 1 21748315 17826882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part344 : scan hit5 (downCost.drop 11) 2 32102533 7472664 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 32102533 7472664 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 32102533 7472664
    (by decide) (by decide) checkDown5Part342 checkDown5Part343

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part345 : scan hit5 (downCost.drop 11) 1 22239768 17335429 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part346 : scan hit5 (downCost.drop 10) 2 32102533 7472664 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 32102533 7472664 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 32102533 7472664
    (by decide) (by decide) checkDown5Part344 checkDown5Part345

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part347 : scan hit5 (downCost.drop 10) 1 22785104 16790093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part348 : scan hit5 (downCost.drop 9) 2 32102533 7472664 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 32102533 7472664 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 32102533 7472664
    (by decide) (by decide) checkDown5Part346 checkDown5Part347

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part349 : scan hit5 (downCost.drop 9) 1 22979510 16595687 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part350 : scan hit5 (downCost.drop 8) 2 32102533 7472664 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 32102533 7472664 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 32102533 7472664
    (by decide) (by decide) checkDown5Part348 checkDown5Part349

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part351 : scan hit5 (downCost.drop 8) 1 24052761 15522436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part352 : scan hit5 (downCost.drop 7) 2 32102533 7472664 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 32102533 7472664 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 32102533 7472664
    (by decide) (by decide) checkDown5Part350 checkDown5Part351

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part353 : scan hit5 (downCost.drop 7) 1 24288697 15286500 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part354 : scan hit5 (downCost.drop 6) 2 32102533 7472664 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 32102533 7472664 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 32102533 7472664
    (by decide) (by decide) checkDown5Part352 checkDown5Part353

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part355 : scan hit5 (downCost.drop 6) 1 24783074 14792123 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part356 : scan hit5 (downCost.drop 5) 2 32102533 7472664 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 32102533 7472664 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 32102533 7472664
    (by decide) (by decide) checkDown5Part354 checkDown5Part355

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part357 : scan hit5 (downCost.drop 5) 1 25041827 14533370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part358 : scan hit5 (downCost.drop 4) 2 32102533 7472664 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 32102533 7472664 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 32102533 7472664
    (by decide) (by decide) checkDown5Part356 checkDown5Part357

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part359 : scan hit5 (downCost.drop 3) 3 37438738 2136459 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 3 37438738 2136459 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part339 checkDown5Part358

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part360 : scan hit5 (downCost.drop 13) 2 34147758 5427439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part361 : scan hit5 (downCost.drop 13) 1 23494021 16081176 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part362 : scan hit5 (downCost.drop 12) 2 34147758 5427439 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 34147758 5427439 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 34147758 5427439
    (by decide) (by decide) checkDown5Part360 checkDown5Part361

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part363 : scan hit5 (downCost.drop 12) 1 23793540 15781657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part364 : scan hit5 (downCost.drop 11) 2 34147758 5427439 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 34147758 5427439 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 34147758 5427439
    (by decide) (by decide) checkDown5Part362 checkDown5Part363

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part365 : scan hit5 (downCost.drop 11) 1 24284993 15290204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part366 : scan hit5 (downCost.drop 10) 2 34147758 5427439 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 34147758 5427439 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 34147758 5427439
    (by decide) (by decide) checkDown5Part364 checkDown5Part365

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part367 : scan hit5 (downCost.drop 10) 1 24830329 14744868 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part368 : scan hit5 (downCost.drop 9) 2 34147758 5427439 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 34147758 5427439 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 34147758 5427439
    (by decide) (by decide) checkDown5Part366 checkDown5Part367

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part369 : scan hit5 (downCost.drop 9) 1 25024735 14550462 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part370 : scan hit5 (downCost.drop 8) 2 34147758 5427439 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 34147758 5427439 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 34147758 5427439
    (by decide) (by decide) checkDown5Part368 checkDown5Part369

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part371 : scan hit5 (downCost.drop 8) 1 26097986 13477211 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part372 : scan hit5 (downCost.drop 7) 2 34147758 5427439 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 34147758 5427439 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 34147758 5427439
    (by decide) (by decide) checkDown5Part370 checkDown5Part371

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part373 : scan hit5 (downCost.drop 7) 1 26333922 13241275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part374 : scan hit5 (downCost.drop 6) 2 34147758 5427439 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 34147758 5427439 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 34147758 5427439
    (by decide) (by decide) checkDown5Part372 checkDown5Part373

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part375 : scan hit5 (downCost.drop 6) 1 26828299 12746898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part376 : scan hit5 (downCost.drop 5) 2 34147758 5427439 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 34147758 5427439 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 34147758 5427439
    (by decide) (by decide) checkDown5Part374 checkDown5Part375

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part377 : scan hit5 (downCost.drop 5) 1 27087052 12488145 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part378 : scan hit5 (downCost.drop 4) 2 34147758 5427439 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 34147758 5427439 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 34147758 5427439
    (by decide) (by decide) checkDown5Part376 checkDown5Part377

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part379 : scan hit5 (downCost.drop 4) 1 28811553 10763644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part380 : scan hit5 (downCost.drop 3) 2 34147758 5427439 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 2 34147758 5427439 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 2 34147758 5427439
    (by decide) (by decide) checkDown5Part378 checkDown5Part379

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part381 : scan hit5 (downCost.drop 2) 3 37438738 2136459 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 3 37438738 2136459 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part359 checkDown5Part380

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part382 : scan hit5 (downCost.drop 13) 2 34907193 4668004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part383 : scan hit5 (downCost.drop 13) 1 24253456 15321741 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part384 : scan hit5 (downCost.drop 12) 2 34907193 4668004 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 34907193 4668004 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 34907193 4668004
    (by decide) (by decide) checkDown5Part382 checkDown5Part383

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part385 : scan hit5 (downCost.drop 12) 1 24552975 15022222 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part386 : scan hit5 (downCost.drop 11) 2 34907193 4668004 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 34907193 4668004 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 34907193 4668004
    (by decide) (by decide) checkDown5Part384 checkDown5Part385

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part387 : scan hit5 (downCost.drop 11) 1 25044428 14530769 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part388 : scan hit5 (downCost.drop 10) 2 34907193 4668004 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 34907193 4668004 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 34907193 4668004
    (by decide) (by decide) checkDown5Part386 checkDown5Part387

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part389 : scan hit5 (downCost.drop 10) 1 25589764 13985433 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part390 : scan hit5 (downCost.drop 9) 2 34907193 4668004 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 34907193 4668004 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 34907193 4668004
    (by decide) (by decide) checkDown5Part388 checkDown5Part389

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part391 : scan hit5 (downCost.drop 9) 1 25784170 13791027 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part392 : scan hit5 (downCost.drop 8) 2 34907193 4668004 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 34907193 4668004 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 34907193 4668004
    (by decide) (by decide) checkDown5Part390 checkDown5Part391

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part393 : scan hit5 (downCost.drop 8) 1 26857421 12717776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part394 : scan hit5 (downCost.drop 7) 2 34907193 4668004 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 34907193 4668004 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 34907193 4668004
    (by decide) (by decide) checkDown5Part392 checkDown5Part393

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part395 : scan hit5 (downCost.drop 7) 1 27093357 12481840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part396 : scan hit5 (downCost.drop 6) 2 34907193 4668004 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 34907193 4668004 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 34907193 4668004
    (by decide) (by decide) checkDown5Part394 checkDown5Part395

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part397 : scan hit5 (downCost.drop 6) 1 27587734 11987463 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part398 : scan hit5 (downCost.drop 5) 2 34907193 4668004 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 34907193 4668004 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 34907193 4668004
    (by decide) (by decide) checkDown5Part396 checkDown5Part397

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part399 : scan hit5 (downCost.drop 5) 1 27846487 11728710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part400 : scan hit5 (downCost.drop 4) 2 34907193 4668004 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 34907193 4668004 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 34907193 4668004
    (by decide) (by decide) checkDown5Part398 checkDown5Part399

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part401 : scan hit5 (downCost.drop 4) 1 29570988 10004209 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part402 : scan hit5 (downCost.drop 3) 2 34907193 4668004 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 2 34907193 4668004 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 2 34907193 4668004
    (by decide) (by decide) checkDown5Part400 checkDown5Part401

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part403 : scan hit5 (downCost.drop 3) 1 31616213 7958984 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part404 : scan hit5 (downCost.drop 2) 2 34907193 4668004 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 2 34907193 4668004 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 2 34907193 4668004
    (by decide) (by decide) checkDown5Part402 checkDown5Part403

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part405 : scan hit5 (downCost.drop 1) 3 37438738 2136459 = false := by
  change scan hit5 (2531545 :: downCost.drop 2) 3 37438738 2136459 = false
  exact scan_reassemble hit5 2531545 (downCost.drop 2) 3 37438738 2136459
    (by decide) (by decide) checkDown5Part381 checkDown5Part404

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5 : scan hit5 (downCost.drop 0) 4 39575197 0 = false := by
  change scan hit5 (2136459 :: downCost.drop 1) 4 39575197 0 = false
  exact scan_reassemble hit5 2136459 (downCost.drop 1) 4 39575197 0
    (by decide) (by decide) checkDown5Part250 checkDown5Part405

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 4 5 13295189 22547586
      downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2136459,2531545,3290980,5336205] : List ℕ).toFinset downCost.toFinset 4 5336205 13295189
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758,8222107] : List ℕ).toFinset upCost.toFinset 5 8222107 22547586
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp5
  · simpa only [List.drop_zero] using checkDown5
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

private def hit6 (q : ℕ) : Bool := (if q < 22704425 then (if q < 21805579 then (if q < 20838114 then (if q < 20508973 then (q == 20400496) else (if q < 20744774 then (q == 20508973) else (q == 20744774))) else (if q < 21256508 then (if q < 21192304 then (q == 20838114) else (q == 21192304)) else (if q < 21536582 then (q == 21256508) else (q == 21536582)))) else (if q < 22192691 then (if q < 21939839 then (if q < 21848413 then (q == 21805579) else (q == 21848413)) else (if q < 22147908 then (q == 21939839) else (q == 22147908))) else (if q < 22461688 then (if q < 22282845 then (q == 22192691) else (q == 22282845)) else (if q < 22595948 then (q == 22461688) else (q == 22595948))))) else (if q < 25788091 then (if q < 24250020 then (if q < 23730762 then (if q < 22895443 then (q == 22704425) else (q == 22895443)) else (if q < 23905742 then (q == 23730762) else (q == 23905742))) else (if q < 24478297 then (if q < 24343360 then (q == 24250020) else (q == 24343360)) else (if q < 24653277 then (q == 24478297) else (q == 24653277)))) else (if q < 27191735 then (if q < 26444200 then (if q < 26101194 then (q == 25788091) else (q == 26101194)) else (if q < 26535626 then (q == 26444200) else (q == 26535626))) else (if q < 28639652 then (if q < 27983543 then (q == 27191735) else (q == 27983543)) else (if q < 30696981 then (q == 28639652) else (q == 30696981))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkUp6 : scan (rejectedDemand queries 126065450 20355895 hit6) upCost 6 41766888 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6Part0 : scan hit6 (downCost.drop 1) 5 30696981 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6Part1 : scan hit6 (downCost.drop 1) 4 28560522 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6 : scan hit6 (downCost.drop 0) 5 30696981 0 = false := by
  change scan hit6 (2136459 :: downCost.drop 1) 5 30696981 0 = false
  exact scan_reassemble hit6 2136459 (downCost.drop 1) 5 30696981 0
    (by decide) (by decide) checkDown6Part0 checkDown6Part1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    q ≠ 126065450 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 126065450 62122783 5 6 20355895 31425802
      downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([2136459,2531545,3290980,5336205,7060706] : List ℕ).toFinset downCost.toFinset 5 7060706 20355895
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([460808,2942989,4581924,6339758,8222107,8878216] : List ℕ).toFinset upCost.toFinset 6 8878216 31425802
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact checkUp6
  · simpa only [List.drop_zero] using checkDown6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro q hq x y hx hy same part
  have cases : y.card=5 ∨ y.card=6 := by omega
  rcases cases with c5 | c6
  · exact row5 x y hx hy (by omega) c5 hq
  · exact row6 x y hx hy (by omega) c6 hq
end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := SparseExchangePoints.answer
