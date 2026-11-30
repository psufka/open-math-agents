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


private def hit5 (q : ℕ) : Bool := (if q < 14166112 then (if q < 10633348 then (if q < 9110460 then (if q < 8572156 then (if q < 8318652 then (if q < 8138401 then (if q < 8028757 then (if q < 8007495 then (if q < 7995684 then (q == 7988148) else (q == 7995684)) else (if q < 8015991 then (q == 8007495) else (if q < 8018080 then (q == 8015991) else (q == 8018080)))) else (if q < 8085541 then (if q < 8069693 then (q == 8028757) else (q == 8069693)) else (if q < 8107417 then (q == 8085541) else (if q < 8127634 then (q == 8107417) else (q == 8127634))))) else (if q < 8201358 then (if q < 8155497 then (if q < 8151167 then (q == 8138401) else (q == 8151167)) else (if q < 8163694 then (q == 8155497) else (if q < 8180300 then (q == 8163694) else (q == 8180300)))) else (if q < 8287162 then (if q < 8281932 then (q == 8201358) else (q == 8281932)) else (if q < 8294698 then (q == 8287162) else (if q < 8298154 then (q == 8294698) else (q == 8298154)))))) else (if q < 8453609 then (if q < 8372270 then (if q < 8330477 then (if q < 8329419 then (q == 8318652) else (q == 8329419)) else (if q < 8360269 then (q == 8330477) else (if q < 8369658 then (q == 8360269) else (q == 8369658)))) else (if q < 8427129 then (if q < 8382796 then (q == 8372270) else (q == 8382796)) else (if q < 8428547 then (q == 8427129) else (if q < 8437896 then (q == 8428547) else (q == 8437896))))) else (if q < 8473134 then (if q < 8462998 then (if q < 8461084 then (q == 8453609) else (q == 8461084)) else (if q < 8465414 then (q == 8462998) else (if q < 8472950 then (q == 8465414) else (q == 8472950)))) else (if q < 8554424 then (if q < 8513189 then (q == 8473134) else (q == 8513189)) else (if q < 8562066 then (q == 8554424) else (if q < 8567151 then (q == 8562066) else (q == 8567151))))))) else (if q < 8817228 then (if q < 8701411 then (if q < 8612395 then (if q < 8581427 then (if q < 8573891 then (q == 8572156) else (q == 8573891)) else (if q < 8604615 then (q == 8581427) else (if q < 8608071 then (q == 8604615) else (q == 8608071)))) else (if q < 8628433 then (if q < 8626210 then (q == 8612395) else (q == 8626210)) else (if q < 8644257 then (q == 8628433) else (if q < 8651793 then (q == 8644257) else (q == 8651793))))) else (if q < 8763526 then (if q < 8716548 then (if q < 8706412 then (q == 8701411) else (q == 8706412)) else (if q < 8741650 then (q == 8716548) else (if q < 8750999 then (q == 8741650) else (q == 8750999)))) else (if q < 8803413 then (if q < 8801190 then (q == 8763526) else (q == 8801190)) else (if q < 8807276 then (q == 8803413) else (if q < 8809888 then (q == 8807276) else (q == 8809888)))))) else (if q < 8943271 then (if q < 8886994 then (if q < 8857467 then (if q < 8841153 then (q == 8817228) else (q == 8841153)) else (if q < 8881392 then (q == 8857467) else (if q < 8885936 then (q == 8881392) else (q == 8885936)))) else (if q < 8895207 then (if q < 8894530 then (q == 8886994) else (q == 8894530)) else (if q < 8897430 then (q == 8895207) else (if q < 8903032 then (q == 8897430) else (q == 8903032))))) else (if q < 9029467 then (if q < 8998817 then (if q < 8950807 then (q == 8943271) else (q == 8950807)) else (if q < 9017120 then (q == 8998817) else (if q < 9028379 then (q == 9017120) else (q == 9028379)))) else (if q < 9046827 then (if q < 9041145 then (q == 9029467) else (if q < 9043600 then (q == 9041145) else (q == 9043600))) else (if q < 9078012 then (q == 9046827) else (if q < 9094005 then (q == 9078012) else (q == 9094005)))))))) else (if q < 9909001 then (if q < 9453466 then (if q < 9237536 then (if q < 9185431 then (if q < 9119805 then (if q < 9117193 then (q == 9110460) else (q == 9117193)) else (if q < 9140167 then (q == 9119805) else (if q < 9176082 then (q == 9140167) else (q == 9176082)))) else (if q < 9225670 then (if q < 9210533 then (q == 9185431) else (q == 9210533)) else (if q < 9228265 then (q == 9225670) else (if q < 9230000 then (q == 9228265) else (q == 9230000))))) else (if q < 9328962 then (if q < 9312597 then (if q < 9260724 then (q == 9237536) else (q == 9260724)) else (if q < 9319010 then (q == 9312597) else (if q < 9321426 then (q == 9319010) else (q == 9321426)))) else (if q < 9359930 then (if q < 9343095 then (q == 9328962) else (q == 9343095)) else (if q < 9369201 then (q == 9359930) else (if q < 9372657 then (q == 9369201) else (q == 9372657)))))) else (if q < 9702936 then (if q < 9585131 then (if q < 9465997 then (if q < 9453947 then (q == 9453466) else (q == 9453947)) else (if q < 9497262 then (q == 9465997) else (if q < 9555334 then (q == 9497262) else (q == 9555334)))) else (if q < 9628927 then (if q < 9611611 then (q == 9585131) else (q == 9611611)) else (if q < 9654926 then (q == 9628927) else (if q < 9673229 then (q == 9654926) else (q == 9673229))))) else (if q < 9786591 then (if q < 9766569 then (if q < 9746352 then (q == 9702936) else (q == 9746352)) else (if q < 9775914 then (q == 9766569) else (if q < 9777336 then (q == 9775914) else (q == 9777336)))) else (if q < 9841540 then (if q < 9796276 then (q == 9786591) else (if q < 9827527 then (q == 9796276) else (q == 9827527))) else (if q < 9889844 then (q == 9841540) else (if q < 9898340 then (q == 9889844) else (q == 9898340))))))) else (if q < 10289070 then (if q < 10062649 then (if q < 9999204 then (if q < 9920867 then (if q < 9913331 then (q == 9909001) else (q == 9913331)) else (if q < 9977535 then (q == 9920867) else (if q < 9985071 then (q == 9977535) else (q == 9985071)))) else (if q < 10011205 then (if q < 10009983 then (q == 9999204) else (q == 10009983)) else (if q < 10052532 then (q == 10011205) else (if q < 10055988 then (q == 10052532) else (q == 10055988))))) else (if q < 10212826 then (if q < 10195730 then (if q < 10184963 then (q == 10062649) else (q == 10184963)) else (if q < 10201001 then (q == 10195730) else (if q < 10211443 then (q == 10201001) else (q == 10211443)))) else (if q < 10251330 then (if q < 10241240 then (q == 10212826) else (q == 10241240)) else (if q < 10252007 then (q == 10251330) else (if q < 10265145 then (q == 10252007) else (q == 10265145)))))) else (if q < 10510938 then (if q < 10386267 then (if q < 10339261 then (if q < 10324985 then (q == 10289070) else (q == 10324985)) else (if q < 10345347 then (q == 10339261) else (if q < 10355483 then (q == 10345347) else (q == 10355483)))) else (if q < 10402461 then (if q < 10395538 then (q == 10386267) else (q == 10395538)) else (if q < 10440125 then (q == 10402461) else (if q < 10494744 then (q == 10440125) else (q == 10494744))))) else (if q < 10534142 then (if q < 10524871 then (if q < 10520327 then (q == 10510938) else (q == 10520327)) else (if q < 10525929 then (q == 10524871) else (if q < 10526606 then (q == 10525929) else (q == 10526606)))) else (if q < 10567722 then (if q < 10545953 then (q == 10534142) else (if q < 10565110 then (q == 10545953) else (q == 10565110))) else (if q < 10575062 then (q == 10567722) else (if q < 10623999 then (q == 10575062) else (q == 10623999))))))))) else (if q < 12291976 then (if q < 11267862 then (if q < 10945179 then (if q < 10763741 then (if q < 10668402 then (if q < 10655264 then (if q < 10645875 then (q == 10633348) else (q == 10645875)) else (if q < 10660866 then (q == 10655264) else (if q < 10667314 then (q == 10660866) else (q == 10667314)))) else (if q < 10685762 then (if q < 10683539 then (q == 10668402) else (q == 10683539)) else (if q < 10708641 then (q == 10685762) else (if q < 10758740 then (q == 10708641) else (q == 10758740))))) else (if q < 10864605 then (if q < 10776879 then (if q < 10769343 then (q == 10763741) else (q == 10769343)) else (if q < 10798979 then (q == 10776879) else (if q < 10851839 then (q == 10798979) else (q == 10851839)))) else (if q < 10898001 then (if q < 10868935 then (q == 10864605) else (q == 10868935)) else (if q < 10910728 then (q == 10898001) else (if q < 10943265 then (q == 10910728) else (q == 10943265)))))) else (if q < 11086796 then (if q < 11000600 then (if q < 10995370 then (if q < 10960361 then (q == 10945179) else (q == 10960361)) else (if q < 10998865 then (q == 10995370) else (if q < 10999542 then (q == 10998865) else (q == 10999542)))) else (if q < 11011592 then (if q < 11008136 then (q == 11000600) else (q == 11008136)) else (if q < 11036605 then (q == 11011592) else (if q < 11076844 then (q == 11036605) else (q == 11076844))))) else (if q < 11150853 then (if q < 11100929 then (if q < 11092882 then (q == 11086796) else (q == 11092882)) else (if q < 11110614 then (q == 11100929) else (if q < 11143073 then (q == 11110614) else (q == 11143073)))) else (if q < 11211300 then (if q < 11194269 then (q == 11150853) else (q == 11194269)) else (if q < 11223831 then (q == 11211300) else (if q < 11242279 then (q == 11223831) else (q == 11242279))))))) else (if q < 11692714 then (if q < 11511276 then (if q < 11379611 then (if q < 11289457 then (if q < 11285594 then (q == 11267862) else (q == 11285594)) else (if q < 11339648 then (q == 11289457) else (if q < 11341871 then (q == 11339648) else (q == 11341871)))) else (if q < 11419850 then (if q < 11414849 then (q == 11379611) else (q == 11414849)) else (if q < 11425452 then (q == 11419850) else (if q < 11432988 then (q == 11425452) else (q == 11432988))))) else (if q < 11599374 then (if q < 11537275 then (if q < 11523326 then (q == 11511276) else (q == 11523326)) else (if q < 11554110 then (q == 11537275) else (if q < 11555578 then (q == 11554110) else (q == 11555578)))) else (if q < 11648918 then (if q < 11616470 then (q == 11599374) else (q == 11616470)) else (if q < 11658263 then (q == 11648918) else (if q < 11668940 then (q == 11658263) else (q == 11668940)))))) else (if q < 11978196 then (if q < 11850378 then (if q < 11757038 then (if q < 11742905 then (q == 11692714) else (q == 11742905)) else (if q < 11823898 then (q == 11757038) else (if q < 11834665 then (q == 11823898) else (q == 11834665)))) else (if q < 11898388 then (if q < 11853605 then (q == 11850378) else (q == 11853605)) else (if q < 11958835 then (q == 11898388) else (if q < 11970660 then (q == 11958835) else (q == 11970660))))) else (if q < 12113317 then (if q < 12067312 then (if q < 12022979 then (q == 11978196) else (q == 12022979)) else (if q < 12093792 then (q == 12067312) else (if q < 12103181 then (q == 12093792) else (q == 12103181)))) else (if q < 12206657 then (if q < 12133679 then (q == 12113317) else (if q < 12167385 then (q == 12133679) else (q == 12167385))) else (if q < 12268772 then (q == 12206657) else (if q < 12284810 then (q == 12268772) else (q == 12284810)))))))) else (if q < 13137445 then (if q < 12723421 then (if q < 12536936 then (if q < 12408278 then (if q < 12325049 then (if q < 12322474 then (q == 12291976) else (q == 12322474)) else (if q < 12391182 then (q == 12325049) else (if q < 12402676 then (q == 12391182) else (q == 12402676)))) else (if q < 12447459 then (if q < 12443596 then (q == 12408278) else (q == 12443596)) else (if q < 12490774 then (q == 12447459) else (if q < 12534713 then (q == 12490774) else (q == 12534713))))) else (if q < 12626769 then (if q < 12582200 then (if q < 12549663 then (q == 12536936) else (q == 12549663)) else (if q < 12590990 then (q == 12582200) else (if q < 12622439 then (q == 12590990) else (q == 12622439)))) else (if q < 12681328 then (if q < 12634305 then (q == 12626769) else (q == 12634305)) else (if q < 12715779 then (q == 12681328) else (if q < 12718195 then (q == 12715779) else (q == 12718195)))))) else (if q < 12868448 then (if q < 12769426 then (if q < 12733511 then (if q < 12725731 then (q == 12723421) else (q == 12725731)) else (if q < 12734188 then (q == 12733511) else (if q < 12765970 then (q == 12734188) else (q == 12765970)))) else (if q < 12827528 then (if q < 12789788 then (q == 12769426) else (q == 12789788)) else (if q < 12850716 then (q == 12827528) else (if q < 12862766 then (q == 12850716) else (q == 12862766))))) else (if q < 13002508 then (if q < 12881214 then (if q < 12877719 then (q == 12868448) else (q == 12877719)) else (if q < 12959193 then (q == 12881214) else (if q < 12978583 then (q == 12959193) else (q == 12978583)))) else (if q < 13064387 then (if q < 13047291 then (q == 13002508) else (if q < 13058785 then (q == 13047291) else (q == 13058785))) else (if q < 13099705 then (q == 13064387) else (if q < 13106180 then (q == 13099705) else (q == 13106180))))))) else (if q < 13490317 then (if q < 13301522 then (if q < 13208182 then (if q < 13167943 then (if q < 13150211 then (q == 13137445) else (q == 13150211)) else (if q < 13190822 then (q == 13167943) else (if q < 13193045 then (q == 13190822) else (q == 13193045)))) else (if q < 13281160 then (if q < 13238309 then (q == 13208182) else (q == 13238309)) else (if q < 13295109 then (q == 13281160) else (if q < 13297198 then (q == 13295109) else (q == 13297198))))) else (if q < 13406752 then (if q < 13346786 then (if q < 13337437 then (q == 13301522) else (q == 13337437)) else (if q < 13374304 then (q == 13346786) else (if q < 13381840 then (q == 13374304) else (q == 13381840)))) else (if q < 13481046 then (if q < 13436459 then (q == 13406752) else (q == 13436459)) else (if q < 13481723 then (q == 13481046) else (if q < 13482781 then (q == 13481723) else (q == 13482781)))))) else (if q < 13806320 then (if q < 13625254 then (if q < 13575063 then (if q < 13537323 then (q == 13490317) else (q == 13537323)) else (if q < 13611439 then (q == 13575063) else (if q < 13615302 then (q == 13611439) else (q == 13615302)))) else (if q < 13706247 then (if q < 13639387 then (q == 13625254) else (q == 13639387)) else (if q < 13732727 then (q == 13706247) else (if q < 13750043 then (q == 13732727) else (q == 13750043))))) else (if q < 14030117 then (if q < 13891513 then (if q < 13824052 then (q == 13806320) else (q == 13824052)) else (if q < 13907707 then (q == 13891513) else (if q < 13955717 then (q == 13907707) else (q == 13955717)))) else (if q < 14080308 then (if q < 14042644 then (q == 14030117) else (if q < 14049057 then (q == 14042644) else (q == 14049057))) else (if q < 14151121 then (q == 14080308) else (if q < 14160510 then (q == 14151121) else (q == 14160510)))))))))) else (if q < 19425544 then (if q < 16618766 then (if q < 15163509 then (if q < 14807230 then (if q < 14585362 then (if q < 14504788 then (if q < 14307497 then (if q < 14173648 then (q == 14166112) else (q == 14173648)) else (if q < 14362356 then (q == 14307497) else (if q < 14373123 then (q == 14362356) else (q == 14373123)))) else (if q < 14509118 then (if q < 14507383 then (q == 14504788) else (q == 14507383)) else (if q < 14516654 then (q == 14509118) else (if q < 14547622 then (q == 14516654) else (q == 14547622))))) else (if q < 14651775 then (if q < 14615860 then (if q < 14598128 then (q == 14585362) else (q == 14598128)) else (if q < 14639048 then (q == 14615860) else (if q < 14648319 then (q == 14639048) else (q == 14648319)))) else (if q < 14736417 then (if q < 14686226 then (q == 14651775) else (q == 14686226)) else (if q < 14745115 then (q == 14736417) else (if q < 14776380 then (q == 14745115) else (q == 14776380)))))) else (if q < 14982054 then (if q < 14884857 then (if q < 14822221 then (if q < 14816619 then (q == 14807230) else (q == 14816619)) else (if q < 14829757 then (q == 14822221) else (if q < 14847117 then (q == 14829757) else (q == 14847117)))) else (if q < 14920095 then (if q < 14908045 then (q == 14884857) else (q == 14908045)) else (if q < 14925777 then (q == 14920095) else (if q < 14929640 then (q == 14925777) else (q == 14929640))))) else (if q < 15075394 then (if q < 15055032 then (if q < 15019117 then (q == 14982054) else (q == 15019117)) else (if q < 15059356 then (q == 15055032) else (if q < 15073171 then (q == 15059356) else (q == 15073171)))) else (if q < 15120658 then (if q < 15104620 then (q == 15075394) else (q == 15104620)) else (if q < 15121716 then (q == 15120658) else (if q < 15160897 then (q == 15121716) else (q == 15160897))))))) else (if q < 15632392 then (if q < 15332897 then (if q < 15256653 then (if q < 15248151 then (if q < 15197960 then (q == 15163509) else (q == 15197960)) else (if q < 15250374 then (q == 15248151) else (if q < 15254237 then (q == 15250374) else (q == 15254237)))) else (if q < 15271969 then (if q < 15264189 then (q == 15256653) else (q == 15264189)) else (if q < 15295157 then (q == 15271969) else (if q < 15304428 then (q == 15295157) else (q == 15304428))))) else (if q < 15493788 then (if q < 15403634 then (if q < 15363395 then (q == 15332897) else (q == 15363395)) else (if q < 15464081 then (q == 15403634) else (if q < 15490561 then (q == 15464081) else (q == 15490561)))) else (if q < 15564154 then (if q < 15540966 then (q == 15493788) else (q == 15540966)) else (if q < 15581886 then (q == 15564154) else (if q < 15594652 then (q == 15581886) else (q == 15594652)))))) else (if q < 16224297 then (if q < 15819618 then (if q < 15675226 then (if q < 15672631 then (q == 15632392) else (q == 15672631)) else (if q < 15790056 then (q == 15675226) else (if q < 15806891 then (q == 15790056) else (q == 15806891)))) else (if q < 16120190 then (if q < 16019504 then (q == 15819618) else (q == 16019504)) else (if q < 16130957 then (q == 16120190) else (if q < 16149897 then (q == 16130957) else (q == 16149897))))) else (if q < 16429971 then (if q < 16288501 then (if q < 16274488 then (q == 16224297) else (q == 16274488)) else (if q < 16355962 then (q == 16288501) else (if q < 16373694 then (q == 16355962) else (q == 16373694)))) else (if q < 16564712 then (if q < 16446165 then (q == 16429971) else (if q < 16502949 then (q == 16446165) else (q == 16502949))) else (if q < 16568575 then (q == 16564712) else (if q < 16604951 then (q == 16568575) else (q == 16604951)))))))) else (if q < 17777338 then (if q < 17121229 then (if q < 16879550 then (if q < 16712106 then (if q < 16698291 then (if q < 16642691 then (q == 16618766) else (q == 16642691)) else (if q < 16698968 then (q == 16698291) else (if q < 16704570 then (q == 16698968) else (q == 16704570)))) else (if q < 16802444 then (if q < 16743555 then (q == 16712106) else (q == 16743555)) else (if q < 16833228 then (q == 16802444) else (if q < 16878492 then (q == 16833228) else (q == 16878492))))) else (if q < 17012071 then (if q < 16941705 then (if q < 16887086 then (q == 16879550) else (q == 16887086)) else (if q < 16971832 then (q == 16941705) else (if q < 16986969 then (q == 16971832) else (q == 16986969)))) else (if q < 17029803 then (if q < 17022023 then (q == 17012071) else (q == 17022023)) else (if q < 17042569 then (q == 17029803) else (if q < 17080309 then (q == 17042569) else (q == 17080309)))))) else (if q < 17445826 then (if q < 17298800 then (if q < 17132723 then (if q < 17130500 then (q == 17121229) else (q == 17130500)) else (if q < 17177506 then (q == 17132723) else (if q < 17220821 then (q == 17177506) else (q == 17220821)))) else (if q < 17329298 then (if q < 17311566 then (q == 17298800) else (q == 17311566)) else (if q < 17352486 then (q == 17329298) else (if q < 17390226 then (q == 17352486) else (q == 17390226))))) else (if q < 17557575 then (if q < 17458553 then (if q < 17446503 then (q == 17445826) else (q == 17446503)) else (if q < 17464235 then (q == 17458553) else (if q < 17547890 then (q == 17464235) else (q == 17547890)))) else (if q < 17689240 then (if q < 17597814 then (q == 17557575) else (if q < 17643078 then (q == 17597814) else (q == 17643078))) else (if q < 17732555 then (q == 17689240) else (if q < 17736418 then (q == 17732555) else (q == 17736418))))))) else (if q < 18800403 then (if q < 18345349 then (if q < 18046335 then (if q < 17788832 then (if q < 17786609 then (q == 17777338) else (q == 17786609)) else (if q < 18002539 then (q == 17788832) else (if q < 18012629 then (q == 18002539) else (q == 18012629)))) else (if q < 18203999 then (if q < 18076833 then (q == 18046335) else (q == 18076833)) else (if q < 18281626 then (q == 18203999) else (if q < 18326409 then (q == 18281626) else (q == 18326409))))) else (if q < 18625904 then (if q < 18487300 then (if q < 18469940 then (q == 18345349) else (q == 18469940)) else (if q < 18560278 then (q == 18487300) else (if q < 18580640 then (q == 18560278) else (q == 18580640)))) else (if q < 18760164 then (if q < 18668738 then (q == 18625904) else (q == 18668738)) else (if q < 18761899 then (q == 18760164) else (if q < 18769435 then (q == 18761899) else (q == 18769435)))))) else (if q < 19143409 then (if q < 18937735 then (if q < 18890557 then (if q < 18838143 then (q == 18800403) else (q == 18838143)) else (if q < 18894420 then (q == 18890557) else (if q < 18912152 then (q == 18894420) else (q == 18912152)))) else (if q < 19069400 then (if q < 19029161 then (q == 18937735) else (q == 19029161)) else (if q < 19087132 then (q == 19069400) else (if q < 19103170 then (q == 19087132) else (q == 19103170))))) else (if q < 19236749 then (if q < 19181149 then (if q < 19180472 then (q == 19143409) else (q == 19180472)) else (if q < 19216387 then (q == 19181149) else (if q < 19234835 then (q == 19216387) else (q == 19234835)))) else (if q < 19328175 then (if q < 19282013 then (q == 19236749) else (if q < 19315409 then (q == 19282013) else (q == 19315409))) else (if q < 19416273 then (q == 19328175) else (if q < 19418008 then (q == 19416273) else (q == 19418008))))))))) else (if q < 23799447 then (if q < 21376601 then (if q < 20527269 then (if q < 19890944 then (if q < 19655143 then (if q < 19524750 then (if q < 19494252 then (q == 19425544) else (q == 19494252)) else (if q < 19546666 then (q == 19524750) else (if q < 19614904 then (q == 19546666) else (q == 19614904)))) else (if q < 19685270 then (if q < 19659687 then (q == 19655143) else (q == 19659687)) else (if q < 19793747 then (q == 19685270) else (if q < 19834667 then (q == 19793747) else (q == 19834667))))) else (if q < 20271013 then (if q < 19928684 then (if q < 19928007 then (q == 19890944) else (q == 19928007)) else (if q < 19984284 then (q == 19928684) else (if q < 20086348 then (q == 19984284) else (q == 20086348)))) else (if q < 20383738 then (if q < 20338474 then (q == 20271013) else (q == 20338474)) else (if q < 20402678 then (q == 20383738) else (if q < 20477078 then (q == 20402678) else (q == 20477078)))))) else (if q < 21039847 then (if q < 20861004 then (if q < 20682752 then (if q < 20551087 then (q == 20527269) else (q == 20551087)) else (if q < 20726067 then (q == 20682752) else (if q < 20820084 then (q == 20726067) else (q == 20820084)))) else (if q < 20954344 then (if q < 20951749 then (q == 20861004) else (q == 20951749)) else (if q < 20969481 then (q == 20954344) else (if q < 20994583 then (q == 20969481) else (q == 20994583))))) else (if q < 21183378 then (if q < 21086009 then (if q < 21062821 then (q == 21039847) else (q == 21062821)) else (if q < 21098736 then (q == 21086009) else (if q < 21133187 then (q == 21098736) else (q == 21133187)))) else (if q < 21298622 then (if q < 21282584 then (q == 21183378) else (if q < 21294078 then (q == 21282584) else (q == 21294078))) else (if q < 21338861 then (q == 21298622) else (if q < 21372738 then (q == 21338861) else (q == 21372738))))))) else (if q < 22876932 then (if q < 21810356 then (if q < 21607858 then (if q < 21473602 then (if q < 21429015 then (q == 21376601) else (q == 21429015)) else (if q < 21551581 then (q == 21473602) else (if q < 21567619 then (q == 21551581) else (q == 21567619)))) else (if q < 21717016 then (if q < 21625590 then (q == 21607858) else (q == 21625590)) else (if q < 21718930 then (q == 21717016) else (if q < 21742118 then (q == 21718930) else (q == 21742118))))) else (if q < 22373125 then (if q < 22028847 then (if q < 21850595 then (q == 21810356) else (q == 21850595)) else (if q < 22041613 then (q == 22028847) else (if q < 22308921 then (q == 22041613) else (q == 22308921)))) else (if q < 22577918 then (if q < 22466465 then (q == 22373125) else (q == 22466465)) else (if q < 22608416 then (q == 22577918) else (if q < 22820655 then (q == 22608416) else (q == 22820655)))))) else (if q < 23264525 then (if q < 23051912 then (if q < 22922196 then (if q < 22921519 then (q == 22876932) else (q == 22921519)) else (if q < 23011673 then (q == 22922196) else (if q < 23015536 then (q == 23011673) else (q == 23015536)))) else (if q < 23065727 then (if q < 23056456 then (q == 23051912) else (q == 23056456)) else (if q < 23164933 then (q == 23065727) else (if q < 23190516 then (q == 23164933) else (q == 23190516))))) else (if q < 23476764 then (if q < 23355951 then (if q < 23325453 then (q == 23264525) else (q == 23325453)) else (if q < 23396190 then (q == 23355951) else (if q < 23433930 then (q == 23396190) else (q == 23433930)))) else (if q < 23624467 then (if q < 23489530 then (q == 23476764) else (if q < 23568190 then (q == 23489530) else (q == 23568190))) else (if q < 23667782 then (q == 23624467) else (if q < 23776259 then (q == 23667782) else (q == 23776259)))))))) else (if q < 27486808 then (if q < 25534093 then (if q < 24803868 then (if q < 24224299 then (if q < 23911196 then (if q < 23821042 then (q == 23799447) else (q == 23821042)) else (if q < 24012060 then (q == 23911196) else (if q < 24090039 then (q == 24012060) else (q == 24090039)))) else (if q < 24459590 then (if q < 24366250 then (q == 24224299) else (q == 24366250)) else (if q < 24523794 then (q == 24459590) else (if q < 24773370 then (q == 24523794) else (q == 24773370))))) else (if q < 25115699 then (if q < 25022359 then (if q < 24934261 then (q == 24803868) else (q == 24934261)) else (if q < 25072865 then (q == 25022359) else (if q < 25113785 then (q == 25072865) else (q == 25113785)))) else (if q < 25247364 then (if q < 25207125 then (q == 25115699) else (q == 25207125)) else (if q < 25359113 then (q == 25247364) else (if q < 25459977 then (q == 25359113) else (q == 25459977)))))) else (if q < 26281628 then (if q < 25769894 then (if q < 25590370 then (if q < 25550131 then (q == 25534093) else (q == 25550131)) else (if q < 25681796 then (q == 25590370) else (if q < 25728974 then (q == 25681796) else (q == 25728974)))) else (if q < 25878371 then (if q < 25863234 then (q == 25769894) else (q == 25863234)) else (if q < 25971711 then (q == 25878371) else (if q < 26106648 then (q == 25971711) else (q == 26106648))))) else (if q < 26998048 then (if q < 26561702 then (if q < 26337905 then (q == 26281628) else (q == 26337905)) else (if q < 26830699 then (q == 26561702) else (if q < 26904708 then (q == 26830699) else (q == 26904708)))) else (if q < 27217811 then (if q < 27129713 then (q == 26998048) else (if q < 27173028 then (q == 27129713) else (q == 27173028))) else (if q < 27307965 then (q == 27217811) else (if q < 27416442 then (q == 27307965) else (q == 27416442))))))) else (if q < 29843151 then (if q < 28820086 then (if q < 27785822 then (if q < 27652243 then (if q < 27517306 then (q == 27486808) else (q == 27517306)) else (if q < 27729545 then (q == 27652243) else (if q < 27745583 then (q == 27729545) else (q == 27745583)))) else (if q < 28072551 then (if q < 27920563 then (q == 27785822) else (q == 27920563)) else (if q < 28163977 then (q == 28072551) else (if q < 28755882 then (q == 28163977) else (q == 28755882))))) else (if q < 29369157 then (if q < 29100160 then (if q < 29055377 then (q == 28820086) else (q == 29055377)) else (if q < 29275140 then (q == 29100160) else (if q < 29368480 then (q == 29275140) else (q == 29368480)))) else (if q < 29611894 then (if q < 29503417 then (q == 29369157) else (q == 29503417)) else (if q < 29711486 then (q == 29611894) else (if q < 29802912 then (q == 29711486) else (q == 29802912)))))) else (if q < 32216855 then (if q < 31250829 then (if q < 30459021 then (if q < 30268003 then (q == 29843151) else (q == 30268003)) else (if q < 30813211 then (q == 30459021) else (if q < 31157489 then (q == 30813211) else (q == 31157489)))) else (if q < 31560746 then (if q < 31469320 then (q == 31250829) else (q == 31469320)) else (if q < 31813598 then (q == 31560746) else (if q < 31906938 then (q == 31813598) else (q == 31906938))))) else (if q < 33964267 then (if q < 33008663 then (if q < 32325332 then (q == 32216855) else (q == 32325332)) else (if q < 33351669 then (q == 33008663) else (if q < 33664772 then (q == 33351669) else (q == 33664772)))) else (if q < 35722101 then (if q < 34099204 then (q == 33964267) else (if q < 35547121 then (q == 34099204) else (q == 35547121))) else (if q < 37604450 then (q == 35722101) else (if q < 38260559 then (q == 37604450) else (q == 38260559)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkUp5 : scan (rejectedDemand queries 127380088 7958984 hit5) upCost 5 52849161 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part0 : scan hit5 (downCost.drop 15) 3 38260559 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part1 : scan hit5 (downCost.drop 15) 2 26831713 11428846 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part2 : scan hit5 (downCost.drop 14) 3 38260559 0 = false := by
  change scan hit5 (11428846 :: downCost.drop 15) 3 38260559 0 = false
  exact scan_reassemble hit5 11428846 (downCost.drop 15) 3 38260559 0
    (by decide) (by decide) checkDown5Part0 checkDown5Part1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part3 : scan hit5 (downCost.drop 14) 2 27197078 11063481 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part4 : scan hit5 (downCost.drop 13) 3 38260559 0 = false := by
  change scan hit5 (11063481 :: downCost.drop 14) 3 38260559 0 = false
  exact scan_reassemble hit5 11063481 (downCost.drop 14) 3 38260559 0
    (by decide) (by decide) checkDown5Part2 checkDown5Part3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part5 : scan hit5 (downCost.drop 13) 2 27606822 10653737 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part6 : scan hit5 (downCost.drop 12) 3 38260559 0 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 3 38260559 0 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 3 38260559 0
    (by decide) (by decide) checkDown5Part4 checkDown5Part5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part7 : scan hit5 (downCost.drop 13) 2 27906341 10354218 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part8 : scan hit5 (downCost.drop 13) 1 17252604 21007955 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part9 : scan hit5 (downCost.drop 12) 2 27906341 10354218 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 27906341 10354218 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 27906341 10354218
    (by decide) (by decide) checkDown5Part7 checkDown5Part8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part10 : scan hit5 (downCost.drop 11) 3 38260559 0 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 3 38260559 0 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 3 38260559 0
    (by decide) (by decide) checkDown5Part6 checkDown5Part9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part11 : scan hit5 (downCost.drop 13) 2 28397794 9862765 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part12 : scan hit5 (downCost.drop 13) 1 17744057 20516502 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part13 : scan hit5 (downCost.drop 12) 2 28397794 9862765 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28397794 9862765 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28397794 9862765
    (by decide) (by decide) checkDown5Part11 checkDown5Part12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part14 : scan hit5 (downCost.drop 12) 1 18043576 20216983 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part15 : scan hit5 (downCost.drop 11) 2 28397794 9862765 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28397794 9862765 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28397794 9862765
    (by decide) (by decide) checkDown5Part13 checkDown5Part14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part16 : scan hit5 (downCost.drop 10) 3 38260559 0 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 3 38260559 0 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 3 38260559 0
    (by decide) (by decide) checkDown5Part10 checkDown5Part15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part17 : scan hit5 (downCost.drop 13) 2 28943130 9317429 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part18 : scan hit5 (downCost.drop 13) 1 18289393 19971166 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part19 : scan hit5 (downCost.drop 12) 2 28943130 9317429 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 28943130 9317429 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 28943130 9317429
    (by decide) (by decide) checkDown5Part17 checkDown5Part18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part20 : scan hit5 (downCost.drop 12) 1 18588912 19671647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part21 : scan hit5 (downCost.drop 11) 2 28943130 9317429 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 28943130 9317429 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 28943130 9317429
    (by decide) (by decide) checkDown5Part19 checkDown5Part20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part22 : scan hit5 (downCost.drop 11) 1 19080365 19180194 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part23 : scan hit5 (downCost.drop 10) 2 28943130 9317429 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 28943130 9317429 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 28943130 9317429
    (by decide) (by decide) checkDown5Part21 checkDown5Part22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part24 : scan hit5 (downCost.drop 9) 3 38260559 0 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 3 38260559 0 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 3 38260559 0
    (by decide) (by decide) checkDown5Part16 checkDown5Part23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part25 : scan hit5 (downCost.drop 13) 2 29137536 9123023 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part26 : scan hit5 (downCost.drop 13) 1 18483799 19776760 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part27 : scan hit5 (downCost.drop 12) 2 29137536 9123023 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 29137536 9123023 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 29137536 9123023
    (by decide) (by decide) checkDown5Part25 checkDown5Part26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part28 : scan hit5 (downCost.drop 12) 1 18783318 19477241 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part29 : scan hit5 (downCost.drop 11) 2 29137536 9123023 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 29137536 9123023 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 29137536 9123023
    (by decide) (by decide) checkDown5Part27 checkDown5Part28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part30 : scan hit5 (downCost.drop 11) 1 19274771 18985788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part31 : scan hit5 (downCost.drop 10) 2 29137536 9123023 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 29137536 9123023 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 29137536 9123023
    (by decide) (by decide) checkDown5Part29 checkDown5Part30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part32 : scan hit5 (downCost.drop 10) 1 19820107 18440452 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part33 : scan hit5 (downCost.drop 9) 2 29137536 9123023 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 29137536 9123023 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 29137536 9123023
    (by decide) (by decide) checkDown5Part31 checkDown5Part32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part34 : scan hit5 (downCost.drop 8) 3 38260559 0 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 3 38260559 0 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 3 38260559 0
    (by decide) (by decide) checkDown5Part24 checkDown5Part33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part35 : scan hit5 (downCost.drop 13) 2 30210787 8049772 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part36 : scan hit5 (downCost.drop 13) 1 19557050 18703509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part37 : scan hit5 (downCost.drop 12) 2 30210787 8049772 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 30210787 8049772 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 30210787 8049772
    (by decide) (by decide) checkDown5Part35 checkDown5Part36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part38 : scan hit5 (downCost.drop 12) 1 19856569 18403990 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part39 : scan hit5 (downCost.drop 11) 2 30210787 8049772 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 30210787 8049772 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 30210787 8049772
    (by decide) (by decide) checkDown5Part37 checkDown5Part38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part40 : scan hit5 (downCost.drop 11) 1 20348022 17912537 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part41 : scan hit5 (downCost.drop 10) 2 30210787 8049772 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 30210787 8049772 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 30210787 8049772
    (by decide) (by decide) checkDown5Part39 checkDown5Part40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part42 : scan hit5 (downCost.drop 10) 1 20893358 17367201 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part43 : scan hit5 (downCost.drop 9) 2 30210787 8049772 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 30210787 8049772 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 30210787 8049772
    (by decide) (by decide) checkDown5Part41 checkDown5Part42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part44 : scan hit5 (downCost.drop 9) 1 21087764 17172795 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part45 : scan hit5 (downCost.drop 8) 2 30210787 8049772 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 30210787 8049772 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 30210787 8049772
    (by decide) (by decide) checkDown5Part43 checkDown5Part44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part46 : scan hit5 (downCost.drop 7) 3 38260559 0 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 3 38260559 0 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 3 38260559 0
    (by decide) (by decide) checkDown5Part34 checkDown5Part45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part47 : scan hit5 (downCost.drop 13) 2 30446723 7813836 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part48 : scan hit5 (downCost.drop 13) 1 19792986 18467573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part49 : scan hit5 (downCost.drop 12) 2 30446723 7813836 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 30446723 7813836 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 30446723 7813836
    (by decide) (by decide) checkDown5Part47 checkDown5Part48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part50 : scan hit5 (downCost.drop 12) 1 20092505 18168054 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part51 : scan hit5 (downCost.drop 11) 2 30446723 7813836 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 30446723 7813836 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 30446723 7813836
    (by decide) (by decide) checkDown5Part49 checkDown5Part50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part52 : scan hit5 (downCost.drop 11) 1 20583958 17676601 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part53 : scan hit5 (downCost.drop 10) 2 30446723 7813836 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 30446723 7813836 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 30446723 7813836
    (by decide) (by decide) checkDown5Part51 checkDown5Part52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part54 : scan hit5 (downCost.drop 10) 1 21129294 17131265 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part55 : scan hit5 (downCost.drop 9) 2 30446723 7813836 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 30446723 7813836 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 30446723 7813836
    (by decide) (by decide) checkDown5Part53 checkDown5Part54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part56 : scan hit5 (downCost.drop 9) 1 21323700 16936859 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part57 : scan hit5 (downCost.drop 8) 2 30446723 7813836 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 30446723 7813836 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 30446723 7813836
    (by decide) (by decide) checkDown5Part55 checkDown5Part56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part58 : scan hit5 (downCost.drop 8) 1 22396951 15863608 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part59 : scan hit5 (downCost.drop 7) 2 30446723 7813836 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 30446723 7813836 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 30446723 7813836
    (by decide) (by decide) checkDown5Part57 checkDown5Part58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part60 : scan hit5 (downCost.drop 6) 3 38260559 0 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 3 38260559 0 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 3 38260559 0
    (by decide) (by decide) checkDown5Part46 checkDown5Part59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part61 : scan hit5 (downCost.drop 13) 2 30941100 7319459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part62 : scan hit5 (downCost.drop 13) 1 20287363 17973196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part63 : scan hit5 (downCost.drop 12) 2 30941100 7319459 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 30941100 7319459 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 30941100 7319459
    (by decide) (by decide) checkDown5Part61 checkDown5Part62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part64 : scan hit5 (downCost.drop 12) 1 20586882 17673677 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part65 : scan hit5 (downCost.drop 11) 2 30941100 7319459 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 30941100 7319459 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 30941100 7319459
    (by decide) (by decide) checkDown5Part63 checkDown5Part64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part66 : scan hit5 (downCost.drop 11) 1 21078335 17182224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part67 : scan hit5 (downCost.drop 10) 2 30941100 7319459 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 30941100 7319459 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 30941100 7319459
    (by decide) (by decide) checkDown5Part65 checkDown5Part66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part68 : scan hit5 (downCost.drop 10) 1 21623671 16636888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part69 : scan hit5 (downCost.drop 9) 2 30941100 7319459 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 30941100 7319459 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 30941100 7319459
    (by decide) (by decide) checkDown5Part67 checkDown5Part68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part70 : scan hit5 (downCost.drop 9) 1 21818077 16442482 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part71 : scan hit5 (downCost.drop 8) 2 30941100 7319459 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 30941100 7319459 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 30941100 7319459
    (by decide) (by decide) checkDown5Part69 checkDown5Part70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part72 : scan hit5 (downCost.drop 8) 1 22891328 15369231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part73 : scan hit5 (downCost.drop 7) 2 30941100 7319459 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 30941100 7319459 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 30941100 7319459
    (by decide) (by decide) checkDown5Part71 checkDown5Part72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part74 : scan hit5 (downCost.drop 7) 1 23127264 15133295 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part75 : scan hit5 (downCost.drop 6) 2 30941100 7319459 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 30941100 7319459 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 30941100 7319459
    (by decide) (by decide) checkDown5Part73 checkDown5Part74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part76 : scan hit5 (downCost.drop 5) 3 38260559 0 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 3 38260559 0 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 3 38260559 0
    (by decide) (by decide) checkDown5Part60 checkDown5Part75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part77 : scan hit5 (downCost.drop 13) 2 31199853 7060706 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part78 : scan hit5 (downCost.drop 13) 1 20546116 17714443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part79 : scan hit5 (downCost.drop 12) 2 31199853 7060706 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 31199853 7060706 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 31199853 7060706
    (by decide) (by decide) checkDown5Part77 checkDown5Part78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part80 : scan hit5 (downCost.drop 12) 1 20845635 17414924 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part81 : scan hit5 (downCost.drop 11) 2 31199853 7060706 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 31199853 7060706 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 31199853 7060706
    (by decide) (by decide) checkDown5Part79 checkDown5Part80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part82 : scan hit5 (downCost.drop 11) 1 21337088 16923471 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part83 : scan hit5 (downCost.drop 10) 2 31199853 7060706 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 31199853 7060706 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 31199853 7060706
    (by decide) (by decide) checkDown5Part81 checkDown5Part82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part84 : scan hit5 (downCost.drop 10) 1 21882424 16378135 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part85 : scan hit5 (downCost.drop 9) 2 31199853 7060706 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 31199853 7060706 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 31199853 7060706
    (by decide) (by decide) checkDown5Part83 checkDown5Part84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part86 : scan hit5 (downCost.drop 9) 1 22076830 16183729 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part87 : scan hit5 (downCost.drop 8) 2 31199853 7060706 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 31199853 7060706 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 31199853 7060706
    (by decide) (by decide) checkDown5Part85 checkDown5Part86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part88 : scan hit5 (downCost.drop 8) 1 23150081 15110478 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part89 : scan hit5 (downCost.drop 7) 2 31199853 7060706 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 31199853 7060706 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 31199853 7060706
    (by decide) (by decide) checkDown5Part87 checkDown5Part88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part90 : scan hit5 (downCost.drop 7) 1 23386017 14874542 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part91 : scan hit5 (downCost.drop 6) 2 31199853 7060706 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 31199853 7060706 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 31199853 7060706
    (by decide) (by decide) checkDown5Part89 checkDown5Part90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part92 : scan hit5 (downCost.drop 6) 1 23880394 14380165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part93 : scan hit5 (downCost.drop 5) 2 31199853 7060706 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 31199853 7060706 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 31199853 7060706
    (by decide) (by decide) checkDown5Part91 checkDown5Part92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part94 : scan hit5 (downCost.drop 4) 3 38260559 0 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 3 38260559 0 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 3 38260559 0
    (by decide) (by decide) checkDown5Part76 checkDown5Part93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part95 : scan hit5 (downCost.drop 13) 2 32924354 5336205 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part96 : scan hit5 (downCost.drop 13) 1 22270617 15989942 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part97 : scan hit5 (downCost.drop 12) 2 32924354 5336205 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 32924354 5336205 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 32924354 5336205
    (by decide) (by decide) checkDown5Part95 checkDown5Part96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part98 : scan hit5 (downCost.drop 12) 1 22570136 15690423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part99 : scan hit5 (downCost.drop 11) 2 32924354 5336205 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 32924354 5336205 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 32924354 5336205
    (by decide) (by decide) checkDown5Part97 checkDown5Part98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part100 : scan hit5 (downCost.drop 11) 1 23061589 15198970 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part101 : scan hit5 (downCost.drop 10) 2 32924354 5336205 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 32924354 5336205 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 32924354 5336205
    (by decide) (by decide) checkDown5Part99 checkDown5Part100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part102 : scan hit5 (downCost.drop 10) 1 23606925 14653634 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part103 : scan hit5 (downCost.drop 9) 2 32924354 5336205 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 32924354 5336205 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 32924354 5336205
    (by decide) (by decide) checkDown5Part101 checkDown5Part102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part104 : scan hit5 (downCost.drop 9) 1 23801331 14459228 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part105 : scan hit5 (downCost.drop 8) 2 32924354 5336205 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 32924354 5336205 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 32924354 5336205
    (by decide) (by decide) checkDown5Part103 checkDown5Part104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part106 : scan hit5 (downCost.drop 8) 1 24874582 13385977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part107 : scan hit5 (downCost.drop 7) 2 32924354 5336205 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 32924354 5336205 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 32924354 5336205
    (by decide) (by decide) checkDown5Part105 checkDown5Part106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part108 : scan hit5 (downCost.drop 7) 1 25110518 13150041 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part109 : scan hit5 (downCost.drop 6) 2 32924354 5336205 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 32924354 5336205 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 32924354 5336205
    (by decide) (by decide) checkDown5Part107 checkDown5Part108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part110 : scan hit5 (downCost.drop 6) 1 25604895 12655664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part111 : scan hit5 (downCost.drop 5) 2 32924354 5336205 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 32924354 5336205 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 32924354 5336205
    (by decide) (by decide) checkDown5Part109 checkDown5Part110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part112 : scan hit5 (downCost.drop 5) 1 25863648 12396911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part113 : scan hit5 (downCost.drop 4) 2 32924354 5336205 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 32924354 5336205 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 32924354 5336205
    (by decide) (by decide) checkDown5Part111 checkDown5Part112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part114 : scan hit5 (downCost.drop 3) 3 38260559 0 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 3 38260559 0 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 3 38260559 0
    (by decide) (by decide) checkDown5Part94 checkDown5Part113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part115 : scan hit5 (downCost.drop 13) 2 34969579 3290980 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part116 : scan hit5 (downCost.drop 13) 1 24315842 13944717 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part117 : scan hit5 (downCost.drop 12) 2 34969579 3290980 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 34969579 3290980 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 34969579 3290980
    (by decide) (by decide) checkDown5Part115 checkDown5Part116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part118 : scan hit5 (downCost.drop 12) 1 24615361 13645198 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part119 : scan hit5 (downCost.drop 11) 2 34969579 3290980 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 34969579 3290980 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 34969579 3290980
    (by decide) (by decide) checkDown5Part117 checkDown5Part118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part120 : scan hit5 (downCost.drop 11) 1 25106814 13153745 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part121 : scan hit5 (downCost.drop 10) 2 34969579 3290980 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 34969579 3290980 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 34969579 3290980
    (by decide) (by decide) checkDown5Part119 checkDown5Part120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part122 : scan hit5 (downCost.drop 10) 1 25652150 12608409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part123 : scan hit5 (downCost.drop 9) 2 34969579 3290980 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 34969579 3290980 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 34969579 3290980
    (by decide) (by decide) checkDown5Part121 checkDown5Part122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part124 : scan hit5 (downCost.drop 9) 1 25846556 12414003 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part125 : scan hit5 (downCost.drop 8) 2 34969579 3290980 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 34969579 3290980 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 34969579 3290980
    (by decide) (by decide) checkDown5Part123 checkDown5Part124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part126 : scan hit5 (downCost.drop 8) 1 26919807 11340752 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part127 : scan hit5 (downCost.drop 7) 2 34969579 3290980 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 34969579 3290980 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 34969579 3290980
    (by decide) (by decide) checkDown5Part125 checkDown5Part126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part128 : scan hit5 (downCost.drop 7) 1 27155743 11104816 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part129 : scan hit5 (downCost.drop 6) 2 34969579 3290980 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 34969579 3290980 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 34969579 3290980
    (by decide) (by decide) checkDown5Part127 checkDown5Part128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part130 : scan hit5 (downCost.drop 6) 1 27650120 10610439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part131 : scan hit5 (downCost.drop 5) 2 34969579 3290980 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 34969579 3290980 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 34969579 3290980
    (by decide) (by decide) checkDown5Part129 checkDown5Part130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part132 : scan hit5 (downCost.drop 5) 1 27908873 10351686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part133 : scan hit5 (downCost.drop 4) 2 34969579 3290980 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 34969579 3290980 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 34969579 3290980
    (by decide) (by decide) checkDown5Part131 checkDown5Part132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part134 : scan hit5 (downCost.drop 4) 1 29633374 8627185 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part135 : scan hit5 (downCost.drop 3) 2 34969579 3290980 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 2 34969579 3290980 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 2 34969579 3290980
    (by decide) (by decide) checkDown5Part133 checkDown5Part134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part136 : scan hit5 (downCost.drop 2) 3 38260559 0 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 3 38260559 0 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 3 38260559 0
    (by decide) (by decide) checkDown5Part114 checkDown5Part135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part137 : scan hit5 (downCost.drop 13) 2 35729014 2531545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part138 : scan hit5 (downCost.drop 13) 1 25075277 13185282 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part139 : scan hit5 (downCost.drop 12) 2 35729014 2531545 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 35729014 2531545 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 35729014 2531545
    (by decide) (by decide) checkDown5Part137 checkDown5Part138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part140 : scan hit5 (downCost.drop 12) 1 25374796 12885763 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part141 : scan hit5 (downCost.drop 11) 2 35729014 2531545 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 35729014 2531545 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 35729014 2531545
    (by decide) (by decide) checkDown5Part139 checkDown5Part140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part142 : scan hit5 (downCost.drop 11) 1 25866249 12394310 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part143 : scan hit5 (downCost.drop 10) 2 35729014 2531545 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 35729014 2531545 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 35729014 2531545
    (by decide) (by decide) checkDown5Part141 checkDown5Part142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part144 : scan hit5 (downCost.drop 10) 1 26411585 11848974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part145 : scan hit5 (downCost.drop 9) 2 35729014 2531545 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 35729014 2531545 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 35729014 2531545
    (by decide) (by decide) checkDown5Part143 checkDown5Part144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part146 : scan hit5 (downCost.drop 9) 1 26605991 11654568 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part147 : scan hit5 (downCost.drop 8) 2 35729014 2531545 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 35729014 2531545 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 35729014 2531545
    (by decide) (by decide) checkDown5Part145 checkDown5Part146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part148 : scan hit5 (downCost.drop 8) 1 27679242 10581317 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part149 : scan hit5 (downCost.drop 7) 2 35729014 2531545 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 35729014 2531545 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 35729014 2531545
    (by decide) (by decide) checkDown5Part147 checkDown5Part148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part150 : scan hit5 (downCost.drop 7) 1 27915178 10345381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part151 : scan hit5 (downCost.drop 6) 2 35729014 2531545 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 35729014 2531545 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 35729014 2531545
    (by decide) (by decide) checkDown5Part149 checkDown5Part150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part152 : scan hit5 (downCost.drop 6) 1 28409555 9851004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part153 : scan hit5 (downCost.drop 5) 2 35729014 2531545 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 35729014 2531545 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 35729014 2531545
    (by decide) (by decide) checkDown5Part151 checkDown5Part152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part154 : scan hit5 (downCost.drop 5) 1 28668308 9592251 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part155 : scan hit5 (downCost.drop 4) 2 35729014 2531545 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 35729014 2531545 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 35729014 2531545
    (by decide) (by decide) checkDown5Part153 checkDown5Part154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part156 : scan hit5 (downCost.drop 4) 1 30392809 7867750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part157 : scan hit5 (downCost.drop 3) 2 35729014 2531545 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 2 35729014 2531545 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 2 35729014 2531545
    (by decide) (by decide) checkDown5Part155 checkDown5Part156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part158 : scan hit5 (downCost.drop 3) 1 32438034 5822525 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part159 : scan hit5 (downCost.drop 2) 2 35729014 2531545 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 2 35729014 2531545 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 2 35729014 2531545
    (by decide) (by decide) checkDown5Part157 checkDown5Part158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part160 : scan hit5 (downCost.drop 1) 3 38260559 0 = false := by
  change scan hit5 (2531545 :: downCost.drop 2) 3 38260559 0 = false
  exact scan_reassemble hit5 2531545 (downCost.drop 2) 3 38260559 0
    (by decide) (by decide) checkDown5Part136 checkDown5Part159

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part161 : scan hit5 (downCost.drop 13) 2 36124100 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part162 : scan hit5 (downCost.drop 13) 1 25470363 12790196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part163 : scan hit5 (downCost.drop 12) 2 36124100 2136459 = false := by
  change scan hit5 (10653737 :: downCost.drop 13) 2 36124100 2136459 = false
  exact scan_reassemble hit5 10653737 (downCost.drop 13) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part161 checkDown5Part162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part164 : scan hit5 (downCost.drop 12) 1 25769882 12490677 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part165 : scan hit5 (downCost.drop 11) 2 36124100 2136459 = false := by
  change scan hit5 (10354218 :: downCost.drop 12) 2 36124100 2136459 = false
  exact scan_reassemble hit5 10354218 (downCost.drop 12) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part163 checkDown5Part164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part166 : scan hit5 (downCost.drop 11) 1 26261335 11999224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part167 : scan hit5 (downCost.drop 10) 2 36124100 2136459 = false := by
  change scan hit5 (9862765 :: downCost.drop 11) 2 36124100 2136459 = false
  exact scan_reassemble hit5 9862765 (downCost.drop 11) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part165 checkDown5Part166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part168 : scan hit5 (downCost.drop 10) 1 26806671 11453888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part169 : scan hit5 (downCost.drop 9) 2 36124100 2136459 = false := by
  change scan hit5 (9317429 :: downCost.drop 10) 2 36124100 2136459 = false
  exact scan_reassemble hit5 9317429 (downCost.drop 10) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part167 checkDown5Part168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part170 : scan hit5 (downCost.drop 9) 1 27001077 11259482 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part171 : scan hit5 (downCost.drop 8) 2 36124100 2136459 = false := by
  change scan hit5 (9123023 :: downCost.drop 9) 2 36124100 2136459 = false
  exact scan_reassemble hit5 9123023 (downCost.drop 9) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part169 checkDown5Part170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part172 : scan hit5 (downCost.drop 8) 1 28074328 10186231 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part173 : scan hit5 (downCost.drop 7) 2 36124100 2136459 = false := by
  change scan hit5 (8049772 :: downCost.drop 8) 2 36124100 2136459 = false
  exact scan_reassemble hit5 8049772 (downCost.drop 8) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part171 checkDown5Part172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part174 : scan hit5 (downCost.drop 7) 1 28310264 9950295 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part175 : scan hit5 (downCost.drop 6) 2 36124100 2136459 = false := by
  change scan hit5 (7813836 :: downCost.drop 7) 2 36124100 2136459 = false
  exact scan_reassemble hit5 7813836 (downCost.drop 7) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part173 checkDown5Part174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part176 : scan hit5 (downCost.drop 6) 1 28804641 9455918 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part177 : scan hit5 (downCost.drop 5) 2 36124100 2136459 = false := by
  change scan hit5 (7319459 :: downCost.drop 6) 2 36124100 2136459 = false
  exact scan_reassemble hit5 7319459 (downCost.drop 6) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part175 checkDown5Part176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part178 : scan hit5 (downCost.drop 5) 1 29063394 9197165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part179 : scan hit5 (downCost.drop 4) 2 36124100 2136459 = false := by
  change scan hit5 (7060706 :: downCost.drop 5) 2 36124100 2136459 = false
  exact scan_reassemble hit5 7060706 (downCost.drop 5) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part177 checkDown5Part178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part180 : scan hit5 (downCost.drop 4) 1 30787895 7472664 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part181 : scan hit5 (downCost.drop 3) 2 36124100 2136459 = false := by
  change scan hit5 (5336205 :: downCost.drop 4) 2 36124100 2136459 = false
  exact scan_reassemble hit5 5336205 (downCost.drop 4) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part179 checkDown5Part180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part182 : scan hit5 (downCost.drop 3) 1 32833120 5427439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part183 : scan hit5 (downCost.drop 2) 2 36124100 2136459 = false := by
  change scan hit5 (3290980 :: downCost.drop 3) 2 36124100 2136459 = false
  exact scan_reassemble hit5 3290980 (downCost.drop 3) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part181 checkDown5Part182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part184 : scan hit5 (downCost.drop 2) 1 33592555 4668004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5Part185 : scan hit5 (downCost.drop 1) 2 36124100 2136459 = false := by
  change scan hit5 (2531545 :: downCost.drop 2) 2 36124100 2136459 = false
  exact scan_reassemble hit5 2531545 (downCost.drop 2) 2 36124100 2136459
    (by decide) (by decide) checkDown5Part183 checkDown5Part184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown5 : scan hit5 (downCost.drop 0) 3 38260559 0 = false := by
  change scan hit5 (2136459 :: downCost.drop 1) 3 38260559 0 = false
  exact scan_reassemble hit5 2136459 (downCost.drop 1) 3 38260559 0
    (by decide) (by decide) checkDown5Part160 checkDown5Part185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    q ≠ 127380088 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 127380088 60808145 3 5 7958984 22547586
      downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2136459,2531545,3290980] : List ℕ).toFinset downCost.toFinset 3 3290980 7958984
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

private def hit6 (q : ℕ) : Bool := (if q < 16985695 then (if q < 14843620 then (if q < 14355811 then (if q < 13998716 then (if q < 13494909 then (if q < 13430705 then (q == 13345512) else (q == 13430705)) else (if q < 13588249 then (q == 13494909) else (if q < 13699702 then (q == 13588249) else (q == 13699702)))) else (if q < 14137320 then (if q < 14043980 then (q == 13998716) else (if q < 14086814 then (q == 14043980) else (q == 14086814))) else (if q < 14178240 then (q == 14137320) else (if q < 14187511 then (q == 14178240) else (q == 14187511))))) else (if q < 14654825 then (if q < 14521246 then (if q < 14386309 then (q == 14355811) else (if q < 14447237 then (q == 14386309) else (q == 14447237))) else (if q < 14598548 then (q == 14521246) else (if q < 14614586 then (q == 14598548) else (q == 14614586)))) else (if q < 14789566 then (if q < 14700089 then (q == 14654825) else (if q < 14746251 then (q == 14700089) else (q == 14746251))) else (if q < 14793429 then (q == 14789566) else (if q < 14834349 then (q == 14793429) else (q == 14834349)))))) else (if q < 16237483 then (if q < 15346083 then (if q < 15103346 then (if q < 14942826 then (q == 14843620) else (if q < 15032980 then (q == 14942826) else (q == 15032980))) else (if q < 15133844 then (q == 15103346) else (if q < 15211823 then (q == 15133844) else (q == 15211823)))) else (if q < 15895154 then (if q < 15402360 then (q == 15346083) else (if q < 15689089 then (q == 15402360) else (q == 15689089))) else (if q < 15969163 then (q == 15895154) else (if q < 16144143 then (q == 15969163) else (q == 16144143))))) else (if q < 16671915 then (if q < 16480897 then (if q < 16238160 then (q == 16237483) else (if q < 16372420 then (q == 16238160) else (q == 16372420))) else (if q < 16551263 then (q == 16480897) else (if q < 16581761 then (q == 16551263) else (q == 16581761)))) else (if q < 16850758 then (if q < 16712154 then (q == 16671915) else (if q < 16716698 then (q == 16712154) else (q == 16716698))) else (if q < 16891678 then (q == 16850758) else (if q < 16985018 then (q == 16891678) else (q == 16985018))))))) else (if q < 20490941 then (if q < 18682601 then (if q < 18026492 then (if q < 17328024 then (if q < 17137006 then (q == 16985695) else (if q < 17228432 then (q == 17137006) else (q == 17228432))) else (if q < 17459689 then (q == 17328024) else (if q < 17884541 then (q == 17459689) else (q == 17884541)))) else (if q < 18429749 then (if q < 18119832 then (q == 18026492) else (if q < 18339595 then (q == 18119832) else (q == 18339595))) else (if q < 18433612 then (q == 18429749) else (if q < 18608592 then (q == 18433612) else (q == 18608592))))) else (if q < 19194335 then (if q < 18867367 then (if q < 18774027 then (q == 18682601) else (if q < 18775941 then (q == 18774027) else (q == 18775941))) else (if q < 18907606 then (q == 18867367) else (if q < 19085858 then (q == 18907606) else (q == 19085858)))) else (if q < 19877666 then (if q < 19430136 then (q == 19194335) else (if q < 19523476 then (q == 19430136) else (q == 19523476))) else (if q < 19941870 then (q == 19877666) else (if q < 20221944 then (q == 19941870) else (q == 20221944)))))) else (if q < 22935382 then (if q < 21147050 then (if q < 20833270 then (if q < 20533775 then (q == 20490941) else (if q < 20625201 then (q == 20533775) else (q == 20625201))) else (if q < 20878053 then (q == 20833270) else (if q < 20968207 then (q == 20878053) else (q == 20968207)))) else (if q < 21580805 then (if q < 21281310 then (q == 21147050) else (if q < 21389787 then (q == 21281310) else (q == 21389787))) else (if q < 22416124 then (q == 21580805) else (if q < 22591104 then (q == 22416124) else (q == 22591104))))) else (if q < 25129562 then (if q < 23338639 then (if q < 23028722 then (q == 22935382) else (if q < 23163659 then (q == 23028722) else (q == 23163659))) else (if q < 24473453 then (q == 23338639) else (if q < 24786556 then (q == 24473453) else (q == 24786556)))) else (if q < 26668905 then (if q < 25220988 then (q == 25129562) else (if q < 25877097 then (q == 25220988) else (q == 25877097))) else (if q < 27325014 then (q == 26668905) else (if q < 29382343 then (q == 27325014) else (q == 29382343))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkUp6 : scan (rejectedDemand queries 127380088 13295189 hit6) upCost 6 47512956 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6Part0 : scan hit6 (downCost.drop 2) 4 29382343 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6Part1 : scan hit6 (downCost.drop 2) 3 26850798 2531545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6Part2 : scan hit6 (downCost.drop 1) 4 29382343 0 = false := by
  change scan hit6 (2531545 :: downCost.drop 2) 4 29382343 0 = false
  exact scan_reassemble hit6 2531545 (downCost.drop 2) 4 29382343 0
    (by decide) (by decide) checkDown6Part0 checkDown6Part1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6Part3 : scan hit6 (downCost.drop 3) 3 27245884 2136459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6Part4 : scan hit6 (downCost.drop 3) 2 23954904 5427439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6Part5 : scan hit6 (downCost.drop 2) 3 27245884 2136459 = false := by
  change scan hit6 (3290980 :: downCost.drop 3) 3 27245884 2136459 = false
  exact scan_reassemble hit6 3290980 (downCost.drop 3) 3 27245884 2136459
    (by decide) (by decide) checkDown6Part3 checkDown6Part4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6Part6 : scan hit6 (downCost.drop 2) 2 24714339 4668004 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6Part7 : scan hit6 (downCost.drop 1) 3 27245884 2136459 = false := by
  change scan hit6 (2531545 :: downCost.drop 2) 3 27245884 2136459 = false
  exact scan_reassemble hit6 2531545 (downCost.drop 2) 3 27245884 2136459
    (by decide) (by decide) checkDown6Part5 checkDown6Part6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checkDown6 : scan hit6 (downCost.drop 0) 4 29382343 0 = false := by
  change scan hit6 (2136459 :: downCost.drop 1) 4 29382343 0 = false
  exact scan_reassemble hit6 2136459 (downCost.drop 1) 4 29382343 0
    (by decide) (by decide) checkDown6Part2 checkDown6Part7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    q ≠ 127380088 + (∑ i ∈ x,i) + (∑ i ∈ y,i) := by
  apply excludes 127380088 60808145 4 6 13295189 31425802
      downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([2136459,2531545,3290980,5336205] : List ℕ).toFinset downCost.toFinset 4 5336205 13295189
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

theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro q hq x y hx hy same part
  have cases : y.card=5 ∨ y.card=6 := by omega
  rcases cases with c5 | c6
  · exact row5 x y hx hy (by omega) c5 hq
  · exact row6 x y hx hy (by omega) c6 hq
end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := SparseExchangePoints.answer
