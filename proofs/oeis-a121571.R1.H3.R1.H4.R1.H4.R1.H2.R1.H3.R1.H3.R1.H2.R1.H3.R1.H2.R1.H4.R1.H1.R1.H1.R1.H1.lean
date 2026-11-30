import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [2538458,4296292,5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 239717577+90030104 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 21636612 then (if q < 16555056 then (if q < 14586632 then (if q < 13730527 then (if q < 13320666 then (if q < 13059551 then (if q < 12880859 then (if q < 12844212 then (if q < 12831090 then (if q < 12828142 then (q == 12813148) else (q == 12828142)) else (if q < 12835964 then (q == 12831090) else (if q < 12836675 then (q == 12835964) else (q == 12836675)))) else (if q < 12858952 then (if q < 12854829 then (q == 12844212) else (if q < 12855472 then (q == 12854829) else (q == 12855472))) else (if q < 12865717 then (q == 12858952) else (if q < 12880216 then (q == 12865717) else (q == 12880216))))) else (if q < 12972290 then (if q < 12945398 then (if q < 12915976 then (q == 12880859) else (if q < 12936633 then (q == 12915976) else (q == 12936633))) else (if q < 12952782 then (q == 12945398) else (if q < 12953425 then (q == 12952782) else (q == 12953425)))) else (if q < 12997677 then (if q < 12976208 then (q == 12972290) else (if q < 12990140 then (q == 12976208) else (q == 12990140))) else (if q < 13046067 then (q == 12997677) else (if q < 13055813 then (q == 13046067) else (q == 13055813)))))) else (if q < 13146678 then (if q < 13069441 then (if q < 13062859 then (if q < 13062216 then (q == 13059551) else (q == 13062216)) else (if q < 13064425 then (q == 13062859) else (if q < 13069389 then (q == 13064425) else (q == 13069389)))) else (if q < 13093669 then (if q < 13076877 then (q == 13069441) else (if q < 13093026 then (q == 13076877) else (q == 13093026))) else (if q < 13121409 then (q == 13093669) else (if q < 13137730 then (q == 13121409) else (q == 13137730))))) else (if q < 13196057 then (if q < 13173859 then (if q < 13165247 then (q == 13146678) else (if q < 13169520 then (q == 13165247) else (q == 13169520))) else (if q < 13178219 then (q == 13173859) else (if q < 13180829 then (q == 13178219) else (q == 13180829)))) else (if q < 13263934 then (if q < 13204669 then (q == 13196057) else (if q < 13238665 then (q == 13204669) else (q == 13238665))) else (if q < 13265902 then (q == 13263934) else (if q < 13291195 then (q == 13265902) else (q == 13291195))))))) else (if q < 13517896 then (if q < 13451981 then (if q < 13356126 then (if q < 13334294 then (if q < 13331684 then (q == 13320666) else (q == 13331684)) else (if q < 13339334 then (q == 13334294) else (if q < 13355483 then (q == 13339334) else (q == 13355483)))) else (if q < 13391274 then (if q < 13380752 then (q == 13356126) else (if q < 13388954 then (q == 13380752) else (q == 13388954))) else (if q < 13430100 then (q == 13391274) else (if q < 13434373 then (q == 13430100) else (q == 13434373))))) else (if q < 13474797 then (if q < 13466243 then (if q < 13458514 then (q == 13451981) else (if q < 13460910 then (q == 13458514) else (q == 13460910))) else (if q < 13467126 then (q == 13466243) else (if q < 13474286 then (q == 13467126) else (q == 13474286)))) else (if q < 13498388 then (if q < 13476896 then (q == 13474797) else (if q < 13492395 then (q == 13476896) else (q == 13492395))) else (if q < 13499976 then (q == 13498388) else (if q < 13505065 then (q == 13499976) else (q == 13505065)))))) else (if q < 13630361 then (if q < 13602364 then (if q < 13575677 then (if q < 13529198 then (q == 13517896) else (if q < 13573259 then (q == 13529198) else (q == 13573259))) else (if q < 13583499 then (q == 13575677) else (if q < 13584231 then (q == 13583499) else (q == 13584231)))) else (if q < 13615041 then (if q < 13604974 then (q == 13602364) else (if q < 13606487 then (q == 13604974) else (q == 13606487))) else (if q < 13627330 then (q == 13615041) else (if q < 13627751 then (q == 13627330) else (q == 13627751))))) else (if q < 13700317 then (if q < 13658140 then (if q < 13645581 then (q == 13630361) else (if q < 13651197 then (q == 13645581) else (q == 13651197))) else (if q < 13658530 then (q == 13658140) else (if q < 13692933 then (q == 13658530) else (q == 13692933)))) else (if q < 13723367 then (if q < 13716834 then (q == 13700317) else (if q < 13722990 then (q == 13716834) else (q == 13722990))) else (if q < 13723743 then (q == 13723367) else (if q < 13726724 then (q == 13723743) else (q == 13726724)))))))) else (if q < 14153788 then (if q < 13928364 then (if q < 13826803 then (if q < 13791441 then (if q < 13739139 then (if q < 13731096 then (q == 13730527) else (q == 13731096)) else (if q < 13756217 then (q == 13739139) else (if q < 13760631 then (q == 13756217) else (q == 13760631)))) else (if q < 13809751 then (if q < 13791655 then (q == 13791441) else (if q < 13799046 then (q == 13791655) else (q == 13799046))) else (if q < 13816924 then (q == 13809751) else (if q < 13825536 then (q == 13816924) else (q == 13825536))))) else (if q < 13871340 then (if q < 13840561 then (if q < 13839740 then (q == 13826803) else (if q < 13840530 then (q == 13839740) else (q == 13840530))) else (if q < 13867217 then (q == 13840561) else (if q < 13868944 then (q == 13867217) else (q == 13868944)))) else (if q < 13883992 then (if q < 13876455 then (q == 13871340) else (if q < 13877498 then (q == 13876455) else (q == 13877498))) else (if q < 13892604 then (q == 13883992) else (if q < 13920597 then (q == 13892604) else (q == 13920597)))))) else (if q < 14058455 then (if q < 13953447 then (if q < 13945866 then (if q < 13935505 then (q == 13928364) else (q == 13935505)) else (if q < 13949021 then (q == 13945866) else (if q < 13949174 then (q == 13949021) else (q == 13949174)))) else (if q < 13986200 then (if q < 13956558 then (q == 13953447) else (if q < 13979984 then (q == 13956558) else (q == 13979984))) else (if q < 14053898 then (q == 13986200) else (if q < 14056131 then (q == 14053898) else (q == 14056131))))) else (if q < 14081829 then (if q < 14068201 then (if q < 14063668 then (q == 14058455) else (if q < 14065992 then (q == 14063668) else (q == 14065992))) else (if q < 14079167 then (q == 14068201) else (if q < 14081777 then (q == 14079167) else (q == 14081777)))) else (if q < 14103018 then (if q < 14089265 then (q == 14081829) else (if q < 14096802 then (q == 14089265) else (q == 14096802))) else (if q < 14133797 then (q == 14103018) else (if q < 14140957 then (q == 14133797) else (q == 14140957))))))) else (if q < 14359259 then (if q < 14250170 then (if q < 14191746 then (if q < 14175311 then (if q < 14159066 then (q == 14153788) else (q == 14159066)) else (if q < 14177635 then (q == 14175311) else (if q < 14181908 then (q == 14177635) else (q == 14181908)))) else (if q < 14217133 then (if q < 14208445 then (q == 14191746) else (if q < 14209596 then (q == 14208445) else (q == 14209596))) else (if q < 14235908 then (q == 14217133) else (if q < 14242441 then (q == 14235908) else (q == 14242441))))) else (if q < 14292129 then (if q < 14265431 then (if q < 14252600 then (q == 14250170) else (if q < 14263222 then (q == 14252600) else (q == 14263222))) else (if q < 14269035 then (q == 14265431) else (if q < 14279007 then (q == 14269035) else (q == 14279007)))) else (if q < 14320794 then (if q < 14294032 then (q == 14292129) else (if q < 14294422 then (q == 14294032) else (q == 14294422))) else (if q < 14328776 then (q == 14320794) else (if q < 14351722 then (q == 14328776) else (q == 14351722)))))) else (if q < 14474259 then (if q < 14401342 then (if q < 14386291 then (if q < 14359604 then (q == 14359259) else (if q < 14374865 then (q == 14359604) else (q == 14374865))) else (if q < 14390414 then (q == 14386291) else (if q < 14398732 then (q == 14390414) else (q == 14398732)))) else (if q < 14445594 then (if q < 14405675 then (q == 14401342) else (if q < 14406065 then (q == 14405675) else (q == 14406065))) else (if q < 14464369 then (q == 14445594) else (if q < 14470902 then (q == 14464369) else (q == 14470902))))) else (if q < 14538976 then (if q < 14503109 then (if q < 14478631 then (q == 14474259) else (if q < 14486674 then (q == 14478631) else (q == 14486674))) else (if q < 14508166 then (q == 14503109) else (if q < 14510776 then (q == 14508166) else (q == 14510776)))) else (if q < 14574338 then (if q < 14541586 then (q == 14538976) else (if q < 14556489 then (q == 14541586) else (q == 14556489))) else (if q < 14583037 then (q == 14574338) else (if q < 14585647 then (q == 14583037) else (q == 14585647))))))))) else (if q < 15667308 then (if q < 15140850 then (if q < 14881332 then (if q < 14726876 then (if q < 14640139 then (if q < 14589242 then (if q < 14588065 then (q == 14586632) else (q == 14588065)) else (if q < 14614752 then (q == 14589242) else (if q < 14618875 then (q == 14614752) else (q == 14618875)))) else (if q < 14696066 then (if q < 14652871 then (q == 14640139) else (if q < 14668132 then (q == 14652871) else (q == 14668132))) else (if q < 14698676 then (q == 14696066) else (if q < 14711851 then (q == 14698676) else (q == 14711851))))) else (if q < 14803666 then (if q < 14739112 then (if q < 14729486 then (q == 14726876) else (if q < 14736502 then (q == 14729486) else (q == 14736502))) else (if q < 14742915 then (q == 14739112) else (if q < 14801433 then (q == 14742915) else (q == 14801433)))) else (if q < 14828669 then (if q < 14804043 then (q == 14803666) else (if q < 14811203 then (q == 14804043) else (q == 14811203))) else (if q < 14829312 then (q == 14828669) else (if q < 14839191 then (q == 14829312) else (q == 14839191)))))) else (if q < 14991943 then (if q < 14939281 then (if q < 14919773 then (if q < 14896380 then (q == 14881332) else (q == 14896380)) else (if q < 14922203 then (q == 14919773) else (if q < 14922714 then (q == 14922203) else (q == 14922714)))) else (if q < 14957131 then (if q < 14940145 then (q == 14939281) else (if q < 14947893 then (q == 14940145) else (q == 14947893))) else (if q < 14964668 then (q == 14957131) else (if q < 14989333 then (q == 14964668) else (q == 14989333))))) else (if q < 15062958 then (if q < 15031416 then (if q < 15026542 then (q == 14991943) else (if q < 15029207 then (q == 15026542) else (q == 15029207))) else (if q < 15032148 then (q == 15031416) else (if q < 15060017 then (q == 15032148) else (q == 15060017)))) else (if q < 15075668 then (if q < 15068223 then (q == 15062958) else (if q < 15073446 then (q == 15068223) else (q == 15073446))) else (if q < 15076056 then (q == 15075668) else (if q < 15093610 then (q == 15076056) else (q == 15093610))))))) else (if q < 15350684 then (if q < 15275610 then (if q < 15178444 then (if q < 15153345 then (if q < 15148234 then (q == 15140850) else (q == 15148234)) else (if q < 15166176 then (q == 15153345) else (if q < 15171660 then (q == 15166176) else (q == 15171660)))) else (if q < 15226911 then (if q < 15201524 then (q == 15178444) else (if q < 15204134 then (q == 15201524) else (q == 15204134))) else (if q < 15229521 then (q == 15226911) else (if q < 15257668 then (q == 15229521) else (q == 15257668))))) else (if q < 15322474 then (if q < 15288478 then (if q < 15281423 then (q == 15275610) else (if q < 15287657 then (q == 15281423) else (q == 15287657))) else (if q < 15306420 then (q == 15288478) else (if q < 15306810 then (q == 15306420) else (q == 15306810)))) else (if q < 15333182 then (if q < 15325415 then (q == 15322474) else (if q < 15331909 then (q == 15325415) else (q == 15331909))) else (if q < 15336777 then (q == 15333182) else (if q < 15347743 then (q == 15336777) else (q == 15347743)))))) else (if q < 15486647 then (if q < 15427901 then (if q < 15397091 then (if q < 15358265 then (q == 15350684) else (if q < 15364946 then (q == 15358265) else (q == 15364946))) else (if q < 15401364 then (q == 15397091) else (if q < 15404475 then (q == 15401364) else (q == 15404475)))) else (if q < 15459386 then (if q < 15434117 then (q == 15427901) else (if q < 15446211 then (q == 15434117) else (q == 15446211))) else (if q < 15474380 then (q == 15459386) else (if q < 15477021 then (q == 15474380) else (q == 15477021))))) else (if q < 15568877 then (if q < 15544719 then (if q < 15505190 then (q == 15486647) else (if q < 15513909 then (q == 15505190) else (q == 15513909))) else (if q < 15550935 then (q == 15544719) else (if q < 15558606 then (q == 15550935) else (q == 15558606)))) else (if q < 15588874 then (if q < 15576204 then (q == 15568877) else (if q < 15586726 then (q == 15576204) else (q == 15586726))) else (if q < 15599020 then (q == 15588874) else (if q < 15601705 then (q == 15599020) else (q == 15601705)))))))) else (if q < 16034549 then (if q < 15823591 then (if q < 15739478 then (if q < 15698087 then (if q < 15670249 then (if q < 15668040 then (q == 15667308) else (q == 15668040)) else (if q < 15683825 then (q == 15670249) else (if q < 15690358 then (q == 15683825) else (q == 15690358)))) else (if q < 15708454 then (if q < 15698850 then (q == 15698087) else (if q < 15706130 then (q == 15698850) else (q == 15706130))) else (if q < 15711139 then (q == 15708454) else (if q < 15739264 then (q == 15711139) else (q == 15739264))))) else (if q < 15806799 then (if q < 15767647 then (if q < 15741949 then (q == 15739478) else (if q < 15742339 then (q == 15741949) else (q == 15742339))) else (if q < 15776742 then (q == 15767647) else (if q < 15779683 then (q == 15776742) else (q == 15779683)))) else (if q < 15807552 then (if q < 15807176 then (q == 15806799) else (if q < 15807521 then (q == 15807176) else (q == 15807521))) else (if q < 15810493 then (q == 15807552) else (if q < 15822948 then (q == 15810493) else (q == 15822948)))))) else (if q < 15951026 then (if q < 15916012 then (if q < 15841048 then (if q < 15834208 then (q == 15823591) else (if q < 15838331 then (q == 15834208) else (q == 15838331))) else (if q < 15841093 then (q == 15841048) else (if q < 15859595 then (q == 15841093) else (q == 15859595)))) else (if q < 15932161 then (if q < 15923549 then (q == 15916012) else (if q < 15925979 then (q == 15923549) else (q == 15925979))) else (if q < 15934591 then (q == 15932161) else (if q < 15950482 then (q == 15934591) else (q == 15950482))))) else (if q < 15981292 then (if q < 15961307 then (if q < 15951669 then (q == 15951026) else (if q < 15960264 then (q == 15951669) else (q == 15960264))) else (if q < 15976413 then (q == 15961307) else (if q < 15977056 then (q == 15976413) else (q == 15977056)))) else (if q < 16025446 then (if q < 16001721 then (q == 15981292) else (if q < 16004406 then (q == 16001721) else (q == 16004406))) else (if q < 16029675 then (q == 16025446) else (if q < 16032983 then (q == 16029675) else (q == 16032983))))))) else (if q < 16318713 then (if q < 16126057 then (if q < 16070009 then (if q < 16041595 then (if q < 16035192 then (q == 16034549) else (q == 16035192)) else (if q < 16056256 then (q == 16041595) else (if q < 16063793 then (q == 16056256) else (q == 16063793)))) else (if q < 16079444 then (if q < 16072405 then (q == 16070009) else (if q < 16072950 then (q == 16072405) else (q == 16072950))) else (if q < 16088056 then (q == 16079444) else (if q < 16100788 then (q == 16088056) else (q == 16100788))))) else (if q < 16175436 then (if q < 16148899 then (if q < 16143983 then (q == 16126057) else (if q < 16144626 then (q == 16143983) else (q == 16144626))) else (if q < 16152010 then (q == 16148899) else (if q < 16174793 then (q == 16152010) else (q == 16174793)))) else (if q < 16259120 then (if q < 16190832 then (q == 16175436) else (if q < 16243749 then (q == 16190832) else (q == 16243749))) else (if q < 16261444 then (q == 16259120) else (if q < 16292254 then (q == 16261444) else (q == 16292254)))))) else (if q < 16437893 then (if q < 16349240 then (if q < 16336409 then (if q < 16326250 then (q == 16318713) else (if q < 16334862 then (q == 16326250) else (q == 16334862))) else (if q < 16344297 then (q == 16336409) else (if q < 16344963 then (q == 16344297) else (q == 16344963)))) else (if q < 16412585 then (if q < 16360131 then (q == 16349240) else (if q < 16388062 then (q == 16360131) else (q == 16388062))) else (if q < 16431360 then (q == 16412585) else (if q < 16437250 then (q == 16431360) else (q == 16437250))))) else (if q < 16489484 then (if q < 16458674 then (if q < 16445622 then (q == 16437893) else (if q < 16453665 then (q == 16445622) else (q == 16453665))) else (if q < 16470100 then (q == 16458674) else (if q < 16473041 then (q == 16470100) else (q == 16473041)))) else (if q < 16521363 then (if q < 16489874 then (q == 16489484) else (if q < 16498428 then (q == 16489874) else (q == 16498428))) else (if q < 16541527 then (q == 16521363) else (if q < 16554711 then (q == 16541527) else (q == 16554711)))))))))) else (if q < 18678229 then (if q < 17553717 then (if q < 17076181 then (if q < 16795660 then (if q < 16680428 then (if q < 16590595 then (if q < 16570994 then (if q < 16570483 then (q == 16555056) else (q == 16570483)) else (if q < 16581743 then (q == 16570994) else (if q < 16585866 then (q == 16581743) else (q == 16585866)))) else (if q < 16614093 then (if q < 16601262 then (q == 16590595) else (if q < 16607130 then (q == 16601262) else (q == 16607130))) else (if q < 16674828 then (q == 16614093) else (if q < 16679696 then (q == 16674828) else (q == 16679696))))) else (if q < 16751941 then (if q < 16711238 then (if q < 16698561 then (q == 16680428) else (if q < 16709906 then (q == 16698561) else (q == 16709906))) else (if q < 16723527 then (q == 16711238) else (if q < 16723948 then (q == 16723527) else (q == 16723948)))) else (if q < 16782084 then (if q < 16754337 then (q == 16751941) else (if q < 16754727 then (q == 16754337) else (q == 16754727))) else (if q < 16784694 then (q == 16782084) else (if q < 16789130 then (q == 16784694) else (q == 16789130)))))) else (if q < 16935937 then (if q < 16848323 then (if q < 16819187 then (if q < 16806182 then (q == 16795660) else (q == 16806182)) else (if q < 16819940 then (q == 16819187) else (if q < 16826724 then (q == 16819940) else (q == 16826724)))) else (if q < 16894128 then (if q < 16863371 then (q == 16848323) else (if q < 16891518 then (q == 16863371) else (q == 16891518))) else (if q < 16922328 then (q == 16894128) else (if q < 16924938 then (q == 16922328) else (q == 16924938))))) else (if q < 17006523 then (if q < 16972652 then (if q < 16938367 then (q == 16935937) else (if q < 16963450 then (q == 16938367) else (q == 16963450))) else (if q < 16973695 then (q == 16972652) else (if q < 16980189 then (q == 16973695) else (q == 16980189)))) else (if q < 17042063 then (if q < 17016794 then (q == 17006523) else (if q < 17023954 then (q == 17016794) else (q == 17023954))) else (if q < 17045371 then (q == 17042063) else (if q < 17046937 then (q == 17045371) else (q == 17046937))))))) else (if q < 17289010 then (if q < 17177419 then (if q < 17120336 then (if q < 17091832 then (if q < 17082397 then (q == 17076181) else (q == 17082397)) else (if q < 17115225 then (q == 17091832) else (if q < 17115957 then (q == 17115225) else (q == 17115957)))) else (if q < 17146767 then (if q < 17133167 then (q == 17120336) else (if q < 17135597 then (q == 17133167) else (q == 17135597))) else (if q < 17152032 then (q == 17146767) else (if q < 17156371 then (q == 17152032) else (q == 17156371))))) else (if q < 17248414 then (if q < 17187395 then (if q < 17184785 then (q == 17177419) else (if q < 17187181 then (q == 17184785) else (q == 17187181))) else (if q < 17224659 then (q == 17187395) else (if q < 17242601 then (q == 17224659) else (q == 17242601)))) else (if q < 17271508 then (if q < 17255469 then (q == 17248414) else (if q < 17268898 then (q == 17255469) else (q == 17268898))) else (if q < 17273411 then (q == 17271508) else (if q < 17273801 then (q == 17273411) else (q == 17273801)))))) else (if q < 17449638 then (if q < 17371466 then (if q < 17338638 then (if q < 17289062 then (q == 17289010) else (if q < 17338130 then (q == 17289062) else (q == 17338130))) else (if q < 17348797 then (q == 17338638) else (if q < 17361628 then (q == 17348797) else (q == 17361628)))) else (if q < 17424973 then (if q < 17409224 then (q == 17371466) else (if q < 17422363 then (q == 17409224) else (q == 17422363))) else (if q < 17434493 then (q == 17424973) else (if q < 17448755 then (q == 17434493) else (q == 17448755))))) else (if q < 17501872 then (if q < 17471062 then (if q < 17456798 then (q == 17449638) else (if q < 17459408 then (q == 17456798) else (q == 17459408))) else (if q < 17480900 then (q == 17471062) else (if q < 17482488 then (q == 17480900) else (q == 17482488)))) else (if q < 17517926 then (if q < 17502262 then (q == 17501872) else (if q < 17511710 then (q == 17502262) else (q == 17511710))) else (if q < 17535868 then (q == 17517926) else (if q < 17543195 then (q == 17535868) else (q == 17543195)))))))) else (if q < 18197173 then (if q < 17903906 then (if q < 17764329 then (if q < 17612873 then (if q < 17566011 then (if q < 17558189 then (q == 17553717) else (q == 17558189)) else (if q < 17588999 then (q == 17566011) else (if q < 17610263 then (q == 17588999) else (q == 17610263)))) else (if q < 17706255 then (if q < 17675445 then (q == 17612873) else (if q < 17682829 then (q == 17675445) else (q == 17682829))) else (if q < 17712952 then (q == 17706255) else (if q < 17754058 then (q == 17712952) else (q == 17754058))))) else (if q < 17808048 then (if q < 17792263 then (if q < 17774167 then (q == 17764329) else (if q < 17789939 then (q == 17774167) else (q == 17789939))) else (if q < 17792880 then (q == 17792263) else (if q < 17794472 then (q == 17792880) else (q == 17794472)))) else (if q < 17863492 then (if q < 17823073 then (q == 17808048) else (if q < 17851456 then (q == 17823073) else (q == 17851456))) else (if q < 17894302 then (q == 17863492) else (if q < 17901582 then (q == 17894302) else (q == 17901582)))))) else (if q < 18036545 then (if q < 17943404 then (if q < 17918017 then (if q < 17917365 then (q == 17903906) else (q == 17917365)) else (if q < 17924902 then (q == 17918017) else (if q < 17934716 then (q == 17924902) else (q == 17934716)))) else (if q < 18018400 then (if q < 17946345 then (q == 17943404) else (if q < 17968712 then (q == 17946345) else (q == 17968712))) else (if q < 18018911 then (q == 18018400) else (if q < 18036342 then (q == 18018911) else (q == 18036342))))) else (if q < 18156759 then (if q < 18119001 then (if q < 18055047 then (q == 18036545) else (if q < 18085530 then (q == 18055047) else (q == 18085530))) else (if q < 18127613 then (q == 18119001) else (if q < 18128345 then (q == 18127613) else (q == 18128345)))) else (if q < 18164420 then (if q < 18157823 then (q == 18156759) else (if q < 18159155 then (q == 18157823) else (q == 18159155))) else (if q < 18171865 then (q == 18164420) else (if q < 18189807 then (q == 18171865) else (q == 18189807))))))) else (if q < 18469186 then (if q < 18360408 then (if q < 18247943 then (if q < 18228435 then (if q < 18206943 then (q == 18197173) else (q == 18206943)) else (if q < 18235112 then (q == 18228435) else (if q < 18237047 then (q == 18235112) else (q == 18237047)))) else (if q < 18274641 then (if q < 18259245 then (q == 18247943) else (if q < 18267857 then (q == 18259245) else (q == 18267857))) else (if q < 18311288 then (q == 18274641) else (if q < 18357377 then (q == 18311288) else (q == 18357377))))) else (if q < 18421612 then (if q < 18388187 then (if q < 18381244 then (q == 18360408) else (if q < 18383854 then (q == 18381244) else (q == 18383854))) else (if q < 18388577 then (q == 18388187) else (if q < 18411367 then (q == 18388577) else (q == 18411367)))) else (if q < 18446881 then (if q < 18428106 then (q == 18421612) else (if q < 18428772 then (q == 18428106) else (q == 18428772))) else (if q < 18460487 then (q == 18446881) else (if q < 18461143 then (q == 18460487) else (q == 18461143)))))) else (if q < 18556850 then (if q < 18524098 then (if q < 18493288 then (if q < 18471871 then (q == 18469186) else (if q < 18490678 then (q == 18471871) else (q == 18490678))) else (if q < 18521488 then (q == 18493288) else (if q < 18521702 then (q == 18521488) else (q == 18521702)))) else (if q < 18537985 then (if q < 18530314 then (q == 18524098) else (if q < 18537474 then (q == 18530314) else (q == 18537474))) else (if q < 18540415 then (q == 18537985) else (if q < 18555583 then (q == 18540415) else (q == 18555583))))) else (if q < 18601387 then (if q < 18570577 then (if q < 18557586 then (q == 18556850) else (if q < 18568253 then (q == 18557586) else (q == 18568253))) else (if q < 18581084 then (q == 18570577) else (if q < 18582237 then (q == 18581084) else (q == 18582237)))) else (if q < 18647419 then (if q < 18622651 then (q == 18601387) else (if q < 18625336 then (q == 18622651) else (q == 18625336))) else (if q < 18650644 then (q == 18647419) else (if q < 18665552 then (q == 18650644) else (q == 18665552))))))))) else (if q < 20030154 then (if q < 19305121 then (if q < 18940686 then (if q < 18786555 then (if q < 18721328 then (if q < 18690939 then (if q < 18690518 then (q == 18678229) else (q == 18690518)) else (if q < 18693880 then (q == 18690939) else (if q < 18711214 then (q == 18693880) else (q == 18711214)))) else (if q < 18783945 then (if q < 18721718 then (q == 18721328) else (if q < 18766446 then (q == 18721718) else (q == 18766446))) else (if q < 18786047 then (q == 18783945) else (if q < 18786178 then (q == 18786047) else (q == 18786178))))) else (if q < 18904715 then (if q < 18863844 then (if q < 18793715 then (q == 18786555) else (if q < 18802327 then (q == 18793715) else (q == 18802327))) else (if q < 18864679 then (q == 18863844) else (if q < 18875880 then (q == 18864679) else (q == 18875880)))) else (if q < 18930405 then (if q < 18905358 then (q == 18904715) else (if q < 18906690 then (q == 18905358) else (q == 18906690))) else (if q < 18937290 then (q == 18930405) else (if q < 18939643 then (q == 18937290) else (q == 18939643)))))) else (if q < 19123362 then (if q < 19013928 then (if q < 18955792 then (if q < 18947180 then (q == 18940686) else (q == 18947180)) else (if q < 18983785 then (q == 18955792) else (if q < 19009054 then (q == 18983785) else (q == 19009054)))) else (if q < 19047259 then (if q < 19022176 then (q == 19013928) else (if q < 19039722 then (q == 19022176) else (q == 19039722))) else (if q < 19058180 then (q == 19047259) else (if q < 19058823 then (q == 19058180) else (q == 19058823))))) else (if q < 19175641 then (if q < 19154172 then (if q < 19130746 then (q == 19123362) else (if q < 19131389 then (q == 19130746) else (q == 19131389))) else (if q < 19158902 then (q == 19154172) else (if q < 19169147 then (q == 19158902) else (q == 19169147)))) else (if q < 19240823 then (if q < 19219406 then (q == 19175641) else (if q < 19240180 then (q == 19219406) else (q == 19240180))) else (if q < 19270990 then (q == 19240823) else (if q < 19271633 then (q == 19270990) else (q == 19271633))))))) else (if q < 19677940 then (if q < 19533447 then (if q < 19416629 then (if q < 19328619 then (if q < 19315788 then (q == 19305121) else (q == 19315788)) else (if q < 19372819 then (q == 19328619) else (if q < 19372871 then (q == 19372819) else (q == 19372871)))) else (if q < 19468863 then (if q < 19438053 then (q == 19416629) else (if q < 19441160 then (q == 19438053) else (q == 19441160))) else (if q < 19469253 then (q == 19468863) else (if q < 19484259 then (q == 19469253) else (q == 19484259))))) else (if q < 19594625 then (if q < 19567364 then (if q < 19534090 then (q == 19533447) else (if q < 19549862 then (q == 19534090) else (q == 19549862))) else (if q < 19569238 then (q == 19567364) else (if q < 19569974 then (q == 19569238) else (q == 19569974)))) else (if q < 19652250 then (if q < 19637724 then (q == 19594625) else (if q < 19649820 then (q == 19637724) else (q == 19649820))) else (if q < 19652761 then (q == 19652250) else (if q < 19654860 then (q == 19652761) else (q == 19654860)))))) else (if q < 19870897 then (if q < 19762195 then (if q < 19731320 then (if q < 19679943 then (q == 19677940) else (if q < 19703327 then (q == 19679943) else (q == 19703327))) else (if q < 19759254 then (q == 19731320) else (if q < 19761463 then (q == 19759254) else (q == 19761463)))) else (if q < 19805715 then (if q < 19790064 then (q == 19762195) else (if q < 19793005 then (q == 19790064) else (q == 19793005))) else (if q < 19806103 then (q == 19805715) else (if q < 19808325 then (q == 19806103) else (q == 19808325))))) else (if q < 19959568 then (if q < 19901707 then (if q < 19876689 then (q == 19870897) else (if q < 19878281 then (q == 19876689) else (q == 19878281))) else (if q < 19908404 then (q == 19901707) else (if q < 19917103 then (q == 19908404) else (q == 19917103)))) else (if q < 19987715 then (if q < 19985391 then (q == 19959568) else (if q < 19985902 then (q == 19985391) else (q == 19985902))) else (if q < 20003333 then (q == 19987715) else (if q < 20018525 then (q == 20003333) else (q == 20018525)))))))) else (if q < 20771642 then (if q < 20388603 then (if q < 20156798 then (if q < 20095336 then (if q < 20055462 then (if q < 20052521 then (q == 20030154) else (q == 20052521)) else (if q < 20059647 then (q == 20055462) else (if q < 20070568 then (q == 20059647) else (q == 20070568)))) else (if q < 20131411 then (if q < 20120354 then (q == 20095336) else (if q < 20126146 then (q == 20120354) else (q == 20126146))) else (if q < 20138856 then (q == 20131411) else (if q < 20143170 then (q == 20138856) else (q == 20143170))))) else (if q < 20283414 then (if q < 20241632 then (if q < 20164164 then (q == 20156798) else (if q < 20231794 then (q == 20164164) else (q == 20231794))) else (if q < 20252604 then (q == 20241632) else (if q < 20280982 then (q == 20252604) else (q == 20280982)))) else (if q < 20331752 then (if q < 20317509 then (q == 20283414) else (if q < 20318921 then (q == 20317509) else (q == 20318921))) else (if q < 20385207 then (q == 20331752) else (if q < 20385259 then (q == 20385207) else (q == 20385259)))))) else (if q < 20552995 then (if q < 20441186 then (if q < 20427478 then (if q < 20395097 then (q == 20388603) else (if q < 20413872 then (q == 20395097) else (q == 20413872))) else (if q < 20428134 then (q == 20427478) else (if q < 20436177 then (q == 20428134) else (q == 20436177)))) else (if q < 20495176 then (if q < 20471996 then (q == 20441186) else (if q < 20472386 then (q == 20471996) else (q == 20472386))) else (if q < 20537568 then (q == 20495176) else (if q < 20545871 then (q == 20537568) else (q == 20545871))))) else (if q < 20689721 then (if q < 20624224 then (if q < 20568378 then (q == 20552995) else (if q < 20589642 then (q == 20568378) else (q == 20589642))) else (if q < 20662208 then (q == 20624224) else (if q < 20664638 then (q == 20662208) else (q == 20664638)))) else (if q < 20733437 then (if q < 20692331 then (q == 20689721) else (if q < 20706460 then (q == 20692331) else (q == 20706460))) else (if q < 20734453 then (q == 20733437) else (if q < 20753038 then (q == 20734453) else (q == 20753038))))))) else (if q < 21207171 then (if q < 20997779 then (if q < 20842871 then (if q < 20802452 then (if q < 20777689 then (q == 20771642) else (q == 20777689)) else (if q < 20818103 then (q == 20802452) else (if q < 20830835 then (q == 20818103) else (q == 20830835)))) else (if q < 20892672 then (if q < 20873681 then (q == 20842871) else (if q < 20889077 then (q == 20873681) else (q == 20889077))) else (if q < 20904281 then (q == 20892672) else (if q < 20989167 then (q == 20904281) else (q == 20989167))))) else (if q < 21097737 then (if q < 21032916 then (if q < 21002106 then (q == 20997779) else (if q < 21015281 then (q == 21002106) else (q == 21015281))) else (if q < 21042542 then (q == 21032916) else (if q < 21064909 then (q == 21042542) else (q == 21064909)))) else (if q < 21136138 then (if q < 21118109 then (q == 21097737) else (if q < 21132742 then (q == 21118109) else (q == 21132742))) else (if q < 21142632 then (q == 21136138) else (if q < 21151244 then (q == 21142632) else (q == 21151244)))))) else (if q < 21408151 then (if q < 21295373 then (if q < 21251410 then (if q < 21237981 then (q == 21207171) else (if q < 21242711 then (q == 21237981) else (q == 21242711))) else (if q < 21254020 then (q == 21251410) else (if q < 21271574 then (q == 21254020) else (q == 21271574)))) else (if q < 21344140 then (if q < 21320642 then (q == 21295373) else (if q < 21331309 then (q == 21320642) else (q == 21331309))) else (if q < 21404875 then (q == 21344140) else (if q < 21407485 then (q == 21404875) else (q == 21407485))))) else (if q < 21500438 then (if q < 21453574 then (if q < 21439866 then (q == 21408151) else (if q < 21451250 then (q == 21439866) else (q == 21451250))) else (if q < 21484384 then (q == 21453574) else (if q < 21484774 then (q == 21484384) else (q == 21484774)))) else (if q < 21561616 then (if q < 21507564 then (q == 21500438) else (if q < 21536229 then (q == 21507564) else (q == 21536229))) else (if q < 21591087 then (q == 21561616) else (if q < 21604715 then (q == 21591087) else (q == 21604715))))))))))) else (if q < 29524441 then (if q < 25233835 then (if q < 23287633 then (if q < 22401318 then (if q < 22019057 then (if q < 21780451 then (if q < 21731331 then (if q < 21651173 then (if q < 21640207 then (q == 21636612) else (q == 21640207)) else (if q < 21653783 then (q == 21651173) else (if q < 21700521 then (q == 21653783) else (q == 21700521)))) else (if q < 21749641 then (if q < 21736570 then (q == 21731331) else (if q < 21746841 then (q == 21736570) else (q == 21746841))) else (if q < 21762816 then (q == 21749641) else (if q < 21765426 then (q == 21762816) else (q == 21765426))))) else (if q < 21884094 then (if q < 21846004 then (if q < 21790077 then (q == 21780451) else (if q < 21845272 then (q == 21790077) else (q == 21845272))) else (if q < 21875395 then (q == 21846004) else (if q < 21876814 then (q == 21875395) else (q == 21876814)))) else (if q < 21993788 then (if q < 21954706 then (q == 21884094) else (if q < 21985516 then (q == 21954706) else (q == 21985516))) else (if q < 22000912 then (q == 21993788) else (if q < 22001555 then (q == 22000912) else (q == 22001555)))))) else (if q < 22219559 then (if q < 22137638 then (if q < 22037559 then (if q < 22026638 then (q == 22019057) else (q == 22026638)) else (if q < 22042908 then (q == 22037559) else (if q < 22110125 then (q == 22042908) else (q == 22110125)))) else (if q < 22155020 then (if q < 22139271 then (q == 22137638) else (if q < 22154377 then (q == 22139271) else (q == 22154377))) else (if q < 22198785 then (q == 22155020) else (if q < 22219442 then (q == 22198785) else (q == 22219442))))) else (if q < 22336413 then (if q < 22250369 then (if q < 22226979 then (q == 22219559) else (if q < 22247973 then (q == 22226979) else (q == 22247973))) else (if q < 22255099 then (q == 22250369) else (if q < 22328876 then (q == 22255099) else (q == 22328876)))) else (if q < 22352250 then (if q < 22338622 then (q == 22336413) else (if q < 22352198 then (q == 22338622) else (q == 22352198))) else (if q < 22359686 then (q == 22352250) else (if q < 22367223 then (q == 22359686) else (q == 22367223))))))) else (if q < 22858392 then (if q < 22663561 then (if q < 22512826 then (if q < 22442999 then (if q < 22429487 then (q == 22401318) else (q == 22429487)) else (if q < 22448056 then (q == 22442999) else (if q < 22478866 then (q == 22448056) else (q == 22478866)))) else (if q < 22622143 then (if q < 22519986 then (q == 22512826) else (if q < 22522927 then (q == 22519986) else (q == 22522927))) else (if q < 22629680 then (q == 22622143) else (if q < 22631629 then (q == 22629680) else (q == 22631629))))) else (if q < 22768559 then (if q < 22741323 then (if q < 22673451 then (q == 22663561) else (if q < 22676392 then (q == 22673451) else (q == 22676392))) else (if q < 22748447 then (q == 22741323) else (if q < 22748958 then (q == 22748447) else (q == 22748958)))) else (if q < 22785094 then (if q < 22773530 then (q == 22768559) else (if q < 22776140 then (q == 22773530) else (q == 22776140))) else (if q < 22856068 then (q == 22785094) else (if q < 22857660 then (q == 22856068) else (q == 22857660)))))) else (if q < 23088124 then (if q < 22967094 then (if q < 22887783 then (if q < 22859663 then (q == 22858392) else (if q < 22885173 then (q == 22859663) else (q == 22885173))) else (if q < 22889202 then (q == 22887783) else (if q < 22901912 then (q == 22889202) else (q == 22901912)))) else (if q < 22999907 then (if q < 22969097 then (q == 22967094) else (if q < 22997904 then (q == 22969097) else (q == 22997904))) else (if q < 23009533 then (q == 22999907) else (if q < 23013336 then (q == 23009533) else (q == 23013336))))) else (if q < 23197558 then (if q < 23141414 then (if q < 23099090 then (q == 23088124) else (if q < 23099733 then (q == 23099090) else (q == 23099733))) else (if q < 23151659 then (q == 23141414) else (if q < 23166801 then (q == 23151659) else (q == 23166801)))) else (if q < 23239367 then (if q < 23201918 then (q == 23197558) else (if q < 23228368 then (q == 23201918) else (q == 23228368))) else (if q < 23260361 then (q == 23239367) else (if q < 23262364 then (q == 23260361) else (q == 23262364)))))))) else (if q < 24222090 then (if q < 23757068 then (if q < 23516094 then (if q < 23379611 then (if q < 23311131 then (if q < 23298300 then (q == 23287633) else (q == 23298300)) else (if q < 23348801 then (q == 23311131) else (if q < 23355383 then (q == 23348801) else (q == 23355383)))) else (if q < 23451765 then (if q < 23420565 then (q == 23379611) else (if q < 23451375 then (q == 23420565) else (q == 23451375))) else (if q < 23474555 then (q == 23451765) else (if q < 23490825 then (q == 23474555) else (q == 23490825))))) else (if q < 23642068 then (if q < 23551844 then (if q < 23523675 then (q == 23516094) else (if q < 23532374 then (q == 23523675) else (q == 23532374))) else (if q < 23603603 then (q == 23551844) else (if q < 23607198 then (q == 23603603) else (q == 23607198)))) else (if q < 23713832 then (if q < 23674896 then (q == 23642068) else (if q < 23685839 then (q == 23674896) else (q == 23685839))) else (if q < 23716632 then (q == 23713832) else (if q < 23747442 then (q == 23716632) else (q == 23747442)))))) else (if q < 23967903 then (if q < 23846625 then (if q < 23784330 then (if q < 23762838 then (q == 23757068) else (q == 23762838)) else (if q < 23785918 then (q == 23784330) else (if q < 23815140 then (q == 23785918) else (q == 23815140)))) else (if q < 23872051 then (if q < 23849235 then (q == 23846625) else (if q < 23869441 then (q == 23849235) else (q == 23869441))) else (if q < 23890916 then (q == 23872051) else (if q < 23916303 then (q == 23890916) else (q == 23916303))))) else (if q < 24077597 then (if q < 24009685 then (if q < 23978875 then (q == 23967903) else (if q < 23981485 then (q == 23978875) else (q == 23981485))) else (if q < 24009899 then (q == 24009685) else (if q < 24012295 then (q == 24009899) else (q == 24012295)))) else (if q < 24121368 then (if q < 24102866 then (q == 24077597) else (if q < 24111478 then (q == 24102866) else (q == 24111478))) else (if q < 24214306 then (q == 24121368) else (if q < 24221447 then (q == 24214306) else (q == 24221447))))))) else (if q < 24760201 then (if q < 24606736 then (if q < 24409990 then (if q < 24274752 then (if q < 24272142 then (q == 24222090) else (q == 24272142)) else (if q < 24300021 then (q == 24274752) else (if q < 24367771 then (q == 24300021) else (q == 24367771)))) else (if q < 24510373 then (if q < 24422431 then (q == 24409990) else (if q < 24461253 then (q == 24422431) else (q == 24461253))) else (if q < 24531865 then (q == 24510373) else (if q < 24562675 then (q == 24531865) else (q == 24562675))))) else (if q < 24687284 then (if q < 24630552 then (if q < 24614718 then (q == 24606736) else (if q < 24619586 then (q == 24614718) else (q == 24619586))) else (if q < 24638451 then (q == 24630552) else (if q < 24663838 then (q == 24638451) else (q == 24663838)))) else (if q < 24729020 then (if q < 24715438 then (q == 24687284) else (if q < 24715949 then (q == 24715438) else (q == 24715949))) else (if q < 24735550 then (q == 24729020) else (if q < 24759830 then (q == 24735550) else (q == 24759830)))))) else (if q < 25055115 then (if q < 24859013 then (if q < 24825383 then (if q < 24796718 then (q == 24760201) else (if q < 24825132 then (q == 24796718) else (q == 24825132))) else (if q < 24827528 then (q == 24825383) else (if q < 24856193 then (q == 24827528) else (q == 24856193)))) else (if q < 24971592 then (if q < 24868903 then (q == 24859013) else (if q < 24968982 then (q == 24868903) else (q == 24968982))) else (if q < 24980291 then (q == 24971592) else (if q < 25022287 then (q == 24980291) else (q == 25022287))))) else (if q < 25133756 then (if q < 25097145 then (if q < 25089608 then (q == 25055115) else (if q < 25089985 then (q == 25089608) else (q == 25089985))) else (if q < 25115254 then (q == 25097145) else (if q < 25118650 then (q == 25115254) else (q == 25118650)))) else (if q < 25206358 then (if q < 25164549 then (q == 25133756) else (if q < 25195359 then (q == 25164549) else (q == 25195359))) else (if q < 25208788 then (q == 25206358) else (if q < 25225223 then (q == 25208788) else (q == 25225223))))))))) else (if q < 27106096 then (if q < 26174327 then (if q < 25745328 then (if q < 25457602 then (if q < 25317358 then (if q < 25250610 then (if q < 25243073 then (q == 25233835) else (q == 25243073)) else (if q < 25312484 then (q == 25250610) else (if q < 25315792 then (q == 25312484) else (q == 25315792)))) else (if q < 25422378 then (if q < 25346602 then (q == 25317358) else (if q < 25362253 then (q == 25346602) else (q == 25362253))) else (if q < 25426792 then (q == 25422378) else (if q < 25434819 then (q == 25426792) else (q == 25434819))))) else (if q < 25619124 then (if q < 25544253 then (if q < 25457816 then (q == 25457602) else (if q < 25483085 then (q == 25457816) else (q == 25483085))) else (if q < 25575063 then (q == 25544253) else (if q < 25609059 then (q == 25575063) else (q == 25609059)))) else (if q < 25727826 then (if q < 25622719 then (q == 25619124) else (if q < 25720059 then (q == 25622719) else (q == 25720059))) else (if q < 25729829 then (q == 25727826) else (if q < 25732153 then (q == 25729829) else (q == 25732153)))))) else (if q < 25958290 then (if q < 25837520 then (if q < 25752909 then (if q < 25747938 then (q == 25745328) else (q == 25747938)) else (if q < 25762963 then (q == 25752909) else (if q < 25772589 then (q == 25762963) else (q == 25772589)))) else (if q < 25883294 then (if q < 25857907 then (q == 25837520) else (if q < 25881291 then (q == 25857907) else (q == 25881291))) else (if q < 25953250 then (q == 25883294) else (if q < 25955860 then (q == 25953250) else (q == 25955860))))) else (if q < 26067503 then (if q < 26062684 then (if q < 25981370 then (q == 25958290) else (if q < 26025420 then (q == 25981370) else (q == 26025420))) else (if q < 26064893 then (q == 26062684) else (if q < 26065294 then (q == 26064893) else (q == 26065294)))) else (if q < 26096104 then (if q < 26078469 then (q == 26067503) else (if q < 26093494 then (q == 26078469) else (q == 26093494))) else (if q < 26109533 then (q == 26096104) else (if q < 26111755 then (q == 26109533) else (q == 26111755))))))) else (if q < 26698527 then (if q < 26383830 then (if q < 26237611 then (if q < 26181297 then (if q < 26176937 then (q == 26174327) else (q == 26176937)) else (if q < 26205137 then (q == 26181297) else (if q < 26207747 then (q == 26205137) else (q == 26207747)))) else (if q < 26334762 then (if q < 26262998 then (q == 26237611) else (if q < 26321134 then (q == 26262998) else (q == 26321134))) else (if q < 26355951 then (q == 26334762) else (if q < 26358561 then (q == 26355951) else (q == 26358561))))) else (if q < 26477364 then (if q < 26461378 then (if q < 26430568 then (q == 26383830) else (if q < 26434841 then (q == 26430568) else (q == 26434841))) else (if q < 26467594 then (q == 26461378) else (if q < 26470204 then (q == 26467594) else (q == 26470204)))) else (if q < 26605442 then (if q < 26495473 then (q == 26477364) else (if q < 26545062 then (q == 26495473) else (q == 26545062))) else (if q < 26630829 then (q == 26605442) else (if q < 26654275 then (q == 26630829) else (q == 26654275)))))) else (if q < 26843639 then (if q < 26742217 then (if q < 26723835 then (if q < 26703395 then (q == 26698527) else (if q < 26717302 then (q == 26703395) else (q == 26717302))) else (if q < 26731564 then (q == 26723835) else (if q < 26739607 then (q == 26731564) else (q == 26739607)))) else (if q < 26812829 then (if q < 26763709 then (q == 26742217) else (if q < 26794519 then (q == 26763709) else (q == 26794519))) else (if q < 26826004 then (q == 26812829) else (if q < 26840998 then (q == 26826004) else (q == 26840998))))) else (if q < 26965638 then (if q < 26871808 then (if q < 26867685 then (q == 26843639) else (if q < 26870295 then (q == 26867685) else (q == 26870295))) else (if q < 26893072 then (q == 26871808) else (if q < 26895682 then (q == 26893072) else (q == 26895682)))) else (if q < 27075072 then (if q < 27056976 then (q == 26965638) else (if q < 27070636 then (q == 27056976) else (q == 27070636))) else (if q < 27082245 then (q == 27075072) else (if q < 27105882 then (q == 27082245) else (q == 27105882)))))))) else (if q < 28288946 then (if q < 27710915 then (if q < 27489752 then (if q < 27292597 then (if q < 27180070 then (if q < 27134265 then (q == 27106096) else (q == 27134265)) else (if q < 27200826 then (q == 27180070) else (if q < 27210880 then (q == 27200826) else (q == 27210880)))) else (if q < 27401810 then (if q < 27368339 then (q == 27292597) else (if q < 27401167 then (q == 27368339) else (q == 27401167))) else (if q < 27446062 then (q == 27401810) else (if q < 27473337 then (q == 27446062) else (q == 27473337))))) else (if q < 27557450 then (if q < 27511244 then (if q < 27506187 then (q == 27489752) else (if q < 27510601 then (q == 27506187) else (q == 27510601))) else (if q < 27541411 then (q == 27511244) else (if q < 27542054 then (q == 27541411) else (q == 27542054)))) else (if q < 27617830 then (if q < 27586115 then (q == 27557450) else (if q < 27589710 then (q == 27586115) else (q == 27589710))) else (if q < 27643217 then (q == 27617830) else (if q < 27699144 then (q == 27643217) else (q == 27699144)))))) else (if q < 27958415 then (if q < 27829137 then (if q < 27803868 then (if q < 27729954 then (q == 27710915) else (if q < 27739580 then (q == 27729954) else (q == 27739580))) else (if q < 27804511 then (q == 27803868) else (if q < 27818171 then (q == 27804511) else (q == 27818171)))) else (if q < 27925281 then (if q < 27831747 then (q == 27829137) else (if q < 27839659 then (q == 27831747) else (q == 27839659))) else (if q < 27927605 then (q == 27925281) else (if q < 27948361 then (q == 27927605) else (q == 27948361))))) else (if q < 28187524 then (if q < 28078746 then (if q < 27992411 then (q == 27958415) else (if q < 28076524 then (q == 27992411) else (q == 28076524))) else (if q < 28148702 then (q == 28078746) else (if q < 28151312 then (q == 28148702) else (q == 28151312)))) else (if q < 28229989 then (if q < 28204602 then (q == 28187524) else (if q < 28220872 then (q == 28204602) else (q == 28220872))) else (if q < 28258136 then (q == 28229989) else (if q < 28260746 then (q == 28258136) else (q == 28260746))))))) else (if q < 28841525 then (if q < 28551403 then (if q < 28413555 then (if q < 28304985 then (if q < 28291556 then (q == 28288946) else (q == 28291556)) else (if q < 28340989 then (q == 28304985) else (if q < 28404943 then (q == 28340989) else (q == 28404943)))) else (if q < 28514377 then (if q < 28458450 then (q == 28413555) else (if q < 28492885 then (q == 28458450) else (q == 28492885))) else (if q < 28522989 then (q == 28514377) else (if q < 28545187 then (q == 28522989) else (q == 28545187))))) else (if q < 28711532 then (if q < 28579282 then (if q < 28553799 then (q == 28551403) else (if q < 28554013 then (q == 28553799) else (q == 28554013))) else (if q < 28602098 then (q == 28579282) else (if q < 28646350 then (q == 28602098) else (q == 28646350)))) else (if q < 28816256 then (if q < 28742342 then (q == 28711532) else (if q < 28807644 then (q == 28742342) else (q == 28807644))) else (if q < 28823416 then (q == 28816256) else (if q < 28826026 then (q == 28823416) else (q == 28826026)))))) else (if q < 29088524 then (if q < 28976881 then (if q < 28937669 then (if q < 28932629 then (q == 28841525) else (if q < 28935059 then (q == 28932629) else (q == 28935059))) else (if q < 28951494 then (q == 28937669) else (if q < 28954104 then (q == 28951494) else (q == 28954104)))) else (if q < 29037627 then (if q < 28979491 then (q == 28976881) else (if q < 29004799 then (q == 28979491) else (q == 29004799))) else (if q < 29042063 then (q == 29037627) else (if q < 29072873 then (q == 29042063) else (q == 29072873))))) else (if q < 29270524 then (if q < 29161090 then (if q < 29091134 then (q == 29088524) else (if q < 29147061 then (q == 29091134) else (q == 29147061))) else (if q < 29177871 then (q == 29161090) else (if q < 29191300 then (q == 29177871) else (q == 29191300)))) else (if q < 29344765 then (if q < 29301334 then (q == 29270524) else (if q < 29335330 then (q == 29301334) else (q == 29335330))) else (if q < 29417331 then (q == 29344765) else (if q < 29440328 then (q == 29417331) else (q == 29440328)))))))))) else (if q < 36872519 then (if q < 32243258 then (if q < 30783247 then (if q < 30047405 then (if q < 29727026 then (if q < 29591063 then (if q < 29557575 then (if q < 29526765 then (q == 29524441) else (q == 29526765)) else (if q < 29563791 then (q == 29557575) else (if q < 29573561 then (q == 29563791) else (q == 29573561)))) else (if q < 29677906 then (if q < 29601730 then (q == 29591063) else (if q < 29614561 then (q == 29601730) else (q == 29614561))) else (if q < 29701639 then (q == 29677906) else (if q < 29723995 then (q == 29701639) else (q == 29723995))))) else (if q < 29894596 then (if q < 29785162 then (if q < 29754805 then (q == 29727026) else (if q < 29755195 then (q == 29754805) else (q == 29755195))) else (if q < 29820032 then (q == 29785162) else (if q < 29835804 then (q == 29820032) else (q == 29835804)))) else (if q < 29963882 then (if q < 29925406 then (q == 29894596) else (if q < 29940802 then (q == 29925406) else (q == 29940802))) else (if q < 29989269 then (q == 29963882) else (if q < 30017262 then (q == 29989269) else (q == 30017262)))))) else (if q < 30424798 then (if q < 30187649 then (if q < 30094267 then (if q < 30050015 then (q == 30047405) else (q == 30050015)) else (if q < 30156839 then (q == 30094267) else (if q < 30159449 then (q == 30156839) else (q == 30159449)))) else (if q < 30271333 then (if q < 30187863 then (q == 30187649) else (if q < 30190259 then (q == 30187863) else (q == 30190259))) else (if q < 30271976 then (q == 30271333) else (if q < 30380546 then (q == 30271976) else (q == 30380546))))) else (if q < 30520790 then (if q < 30452716 then (if q < 30425441 then (q == 30424798) else (if q < 30450106 then (q == 30425441) else (q == 30450106))) else (if q < 30459876 then (q == 30452716) else (if q < 30489980 then (q == 30459876) else (q == 30489980)))) else (if q < 30685907 then (if q < 30603451 then (q == 30520790) else (if q < 30613341 then (q == 30603451) else (q == 30613341))) else (if q < 30688337 then (q == 30685907) else (if q < 30713420 then (q == 30688337) else (q == 30713420))))))) else (if q < 31384322 then (if q < 31038980 then (if q < 30841802 then (if q < 30797550 then (if q < 30795341 then (q == 30783247) else (q == 30795341)) else (if q < 30808516 then (q == 30797550) else (if q < 30826151 then (q == 30808516) else (q == 30826151)))) else (if q < 31018868 then (if q < 30906984 then (q == 30841802) else (if q < 30937794 then (q == 30906984) else (q == 30937794))) else (if q < 31019379 then (q == 31018868) else (if q < 31021478 then (q == 31019379) else (q == 31021478))))) else (if q < 31174943 then (if q < 31128813 then (if q < 31088608 then (q == 31038980) else (if q < 31128081 then (q == 31088608) else (q == 31128081))) else (if q < 31159623 then (q == 31128813) else (if q < 31172333 then (q == 31159623) else (q == 31172333)))) else (if q < 31268325 then (if q < 31200251 then (q == 31174943) else (if q < 31237515 then (q == 31200251) else (q == 31237515))) else (if q < 31275109 then (q == 31268325) else (if q < 31283721 then (q == 31275109) else (q == 31283721)))))) else (if q < 31802795 then (if q < 31524566 then (if q < 31437186 then (if q < 31422080 then (q == 31384322) else (if q < 31428574 then (q == 31422080) else (q == 31428574))) else (if q < 31472264 then (q == 31437186) else (if q < 31493756 then (q == 31472264) else (q == 31493756)))) else (if q < 31725808 then (if q < 31530782 then (q == 31524566) else (if q < 31625729 then (q == 31530782) else (q == 31625729))) else (if q < 31786515 then (q == 31725808) else (if q < 31787023 then (q == 31786515) else (q == 31787023))))) else (if q < 32061258 then (if q < 31956260 then (if q < 31907793 then (q == 31802795) else (if q < 31930873 then (q == 31907793) else (q == 31930873))) else (if q < 32031256 then (q == 31956260) else (if q < 32051368 then (q == 32031256) else (q == 32051368)))) else (if q < 32161337 then (if q < 32131214 then (q == 32061258) else (if q < 32133824 then (q == 32131214) else (q == 32133824))) else (if q < 32184721 then (q == 32161337) else (if q < 32240648 then (q == 32184721) else (q == 32240648)))))))) else (if q < 34254488 then (if q < 33173725 then (if q < 32687260 then (if q < 32484727 then (if q < 32274068 then (if q < 32271458 then (q == 32243258) else (q == 32271458)) else (if q < 32287497 then (q == 32274068) else (if q < 32440962 then (q == 32287497) else (q == 32440962)))) else (if q < 32570442 then (if q < 32533915 then (q == 32484727) else (if q < 32536525 then (q == 32533915) else (q == 32536525))) else (if q < 32638192 then (q == 32570442) else (if q < 32655328 then (q == 32638192) else (q == 32655328))))) else (if q < 32920181 then (if q < 32881359 then (if q < 32798903 then (q == 32687260) else (if q < 32808793 then (q == 32798903) else (q == 32808793))) else (if q < 32908872 then (q == 32881359) else (if q < 32917571 then (q == 32908872) else (q == 32917571)))) else (if q < 33071036 then (if q < 32990793 then (q == 32920181) else (if q < 33021603 then (q == 32990793) else (q == 33021603))) else (if q < 33073646 then (q == 33071036) else (if q < 33143602 then (q == 33073646) else (q == 33143602)))))) else (if q < 33809617 then (if q < 33404177 then (if q < 33283846 then (if q < 33250712 then (q == 33173725) else (if q < 33253036 then (q == 33250712) else (q == 33253036))) else (if q < 33284060 then (q == 33283846) else (if q < 33385675 then (q == 33284060) else (q == 33385675)))) else (if q < 33667716 then (if q < 33546303 then (q == 33404177) else (if q < 33556073 then (q == 33546303) else (q == 33556073))) else (if q < 33692799 then (q == 33667716) else (if q < 33709538 then (q == 33692799) else (q == 33709538))))) else (if q < 34002574 then (if q < 33893140 then (if q < 33821181 then (q == 33809617) else (if q < 33889545 then (q == 33821181) else (q == 33889545))) else (if q < 33921260 then (q == 33893140) else (if q < 33998247 then (q == 33921260) else (q == 33998247)))) else (if q < 34043010 then (if q < 34018359 then (q == 34002574) else (if q < 34033384 then (q == 34018359) else (q == 34033384))) else (if q < 34135177 then (q == 34043010) else (if q < 34151712 then (q == 34135177) else (q == 34151712))))))) else (if q < 35513294 then (if q < 35045772 then (if q < 34765894 then (if q < 34407953 then (if q < 34295841 then (q == 34254488) else (q == 34295841)) else (if q < 34508032 then (q == 34407953) else (if q < 34654251 then (q == 34508032) else (q == 34654251)))) else (if q < 35001380 then (if q < 34882712 then (q == 34765894) else (if q < 34905528 then (q == 34882712) else (q == 34905528))) else (if q < 35003990 then (q == 35001380) else (if q < 35014962 then (q == 35003990) else (q == 35014962))))) else (if q < 35250837 then (if q < 35154845 then (if q < 35110593 then (q == 35045772) else (if q < 35140716 then (q == 35110593) else (q == 35140716))) else (if q < 35157455 then (q == 35154845) else (if q < 35220027 then (q == 35157455) else (q == 35220027)))) else (if q < 35341057 then (if q < 35257534 then (q == 35250837) else (if q < 35308229 then (q == 35257534) else (q == 35308229))) else (if q < 35450491 then (q == 35341057) else (if q < 35481301 then (q == 35450491) else (q == 35481301)))))) else (if q < 36167233 then (if q < 35888251 then (if q < 35751525 then (if q < 35666639 then (q == 35513294) else (if q < 35743758 then (q == 35666639) else (q == 35743758))) else (if q < 35769027 then (q == 35751525) else (if q < 35776608 then (q == 35769027) else (q == 35776608)))) else (if q < 36013768 then (if q < 35904990 then (q == 35888251) else (if q < 36005069 then (q == 35904990) else (q == 36005069))) else (if q < 36088592 then (q == 36013768) else (if q < 36102168 then (q == 36088592) else (q == 36102168))))) else (if q < 36493689 then (if q < 36353445 then (if q < 36198026 then (q == 36167233) else (if q < 36228836 then (q == 36198026) else (q == 36228836))) else (if q < 36462879 then (q == 36353445) else (if q < 36491293 then (q == 36462879) else (q == 36491293)))) else (if q < 36781415 then (if q < 36756146 then (q == 36493689) else (if q < 36763306 then (q == 36756146) else (q == 36763306))) else (if q < 36788996 then (q == 36781415) else (if q < 36849703 then (q == 36788996) else (q == 36849703))))))))) else (if q < 41460885 then (if q < 39067971 then (if q < 37929159 then (if q < 37210414 then (if q < 37012763 then (if q < 36916771 then (if q < 36891384 then (q == 36872519) else (q == 36891384)) else (if q < 36981953 then (q == 36916771) else (if q < 36989337 then (q == 36981953) else (q == 36989337)))) else (if q < 37111946 then (if q < 37098771 then (q == 37012763) else (if q < 37100980 then (q == 37098771) else (q == 37100980))) else (if q < 37114556 then (q == 37111946) else (if q < 37129581 then (q == 37114556) else (q == 37129581))))) else (if q < 37687752 then (if q < 37275220 then (if q < 37224525 then (q == 37210414) else (if q < 37241224 then (q == 37224525) else (q == 37241224))) else (if q < 37392038 then (q == 37275220) else (if q < 37503681 then (q == 37392038) else (q == 37503681)))) else (if q < 37827996 then (if q < 37775694 then (q == 37687752) else (if q < 37797186 then (q == 37775694) else (q == 37797186))) else (if q < 37862091 then (q == 37827996) else (if q < 37903772 then (q == 37862091) else (q == 37903772)))))) else (if q < 38437254 then (if q < 38211223 then (if q < 37980759 then (if q < 37972060 then (q == 37929159) else (q == 37972060)) else (if q < 38090453 then (q == 37980759) else (if q < 38134224 then (q == 38090453) else (q == 38134224)))) else (if q < 38320436 then (if q < 38234303 then (q == 38211223) else (if q < 38236913 then (q == 38234303) else (q == 38236913))) else (if q < 38364688 then (q == 38320436) else (if q < 38429870 then (q == 38364688) else (q == 38429870))))) else (if q < 38839955 then (if q < 38577498 then (if q < 38460680 then (q == 38437254) else (if q < 38546688 then (q == 38460680) else (q == 38546688))) else (if q < 38723137 then (q == 38577498) else (if q < 38748406 then (q == 38723137) else (q == 38748406)))) else (if q < 38958758 then (if q < 38865224 then (q == 38839955) else (if q < 38956328 then (q == 38865224) else (q == 38956328))) else (if q < 38984448 then (q == 38958758) else (if q < 39065762 then (q == 38984448) else (q == 39065762))))))) else (if q < 40108960 then (if q < 39470672 then (if q < 39208215 then (if q < 39112223 then (if q < 39096572 then (q == 39067971) else (q == 39096572)) else (if q < 39177405 then (q == 39112223) else (if q < 39184789 then (q == 39177405) else (q == 39184789)))) else (if q < 39325033 then (if q < 39223611 then (q == 39208215) else (if q < 39294223 then (q == 39223611) else (q == 39294223))) else (if q < 39359029 then (q == 39325033) else (if q < 39377076 then (q == 39359029) else (q == 39377076))))) else (if q < 39968716 then (if q < 39859503 then (if q < 39587490 then (q == 39470672) else (if q < 39742685 then (q == 39587490) else (q == 39742685))) else (if q < 39870763 then (q == 39859503) else (if q < 39896150 then (q == 39870763) else (q == 39896150)))) else (if q < 40012968 then (if q < 39971146 then (q == 39968716) else (if q < 39987581 then (q == 39971146) else (q == 39987581))) else (if q < 40071104 then (q == 40012968) else (if q < 40078150 then (q == 40071104) else (q == 40078150)))))) else (if q < 40832215 then (if q < 40473805 then (if q < 40211348 then (if q < 40124611 then (q == 40108960) else (if q < 40180538 then (q == 40124611) else (q == 40180538))) else (if q < 40371417 then (q == 40211348) else (if q < 40404245 then (q == 40371417) else (q == 40404245)))) else (if q < 40557918 then (if q < 40513679 then (q == 40473805) else (if q < 40544489 then (q == 40513679) else (q == 40544489))) else (if q < 40711383 then (q == 40557918) else (if q < 40806946 then (q == 40711383) else (q == 40806946))))) else (if q < 41261214 then (if q < 41190602 then (if q < 41083492 then (q == 40832215) else (if q < 41151780 then (q == 41083492) else (q == 41151780))) else (if q < 41192926 then (q == 41190602) else (if q < 41223736 then (q == 41192926) else (q == 41223736)))) else (if q < 41344067 then (if q < 41292024 then (q == 41261214) else (if q < 41307420 then (q == 41292024) else (q == 41307420))) else (if q < 41414023 then (q == 41344067) else (if q < 41416633 then (q == 41414023) else (q == 41416633)))))))) else (if q < 45187799 then (if q < 42966960 then (if q < 41938137 then (if q < 41554481 then (if q < 41523457 then (if q < 41486193 then (q == 41460885) else (q == 41486193)) else (if q < 41526067 then (q == 41523457) else (if q < 41554267 then (q == 41526067) else (q == 41554267)))) else (if q < 41819334 then (if q < 41556877 then (q == 41554481) else (if q < 41816724 then (q == 41556877) else (q == 41816724))) else (if q < 41826494 then (q == 41819334) else (if q < 41844603 then (q == 41826494) else (q == 41844603))))) else (if q < 42208420 then (if q < 42054955 then (if q < 41954572 then (q == 41938137) else (if q < 41979959 then (q == 41954572) else (q == 41979959))) else (if q < 42091602 then (q == 42054955) else (if q < 42164168 then (q == 42091602) else (q == 42164168)))) else (if q < 42566869 then (if q < 42273602 then (q == 42208420) else (if q < 42304412 then (q == 42273602) else (q == 42304412))) else (if q < 42838882 then (q == 42566869) else (if q < 42941270 then (q == 42838882) else (q == 42941270)))))) else (if q < 43570002 then (if q < 43190727 then (if q < 43094735 then (if q < 42992347 then (q == 42966960) else (if q < 43050483 then (q == 42992347) else (q == 43050483))) else (if q < 43159917 then (q == 43094735) else (if q < 43167301 then (q == 43159917) else (q == 43167301)))) else (if q < 43307545 then (if q < 43274411 then (q == 43190727) else (if q < 43276735 then (q == 43274411) else (q == 43276735))) else (if q < 43427876 then (q == 43307545) else (if q < 43453184 then (q == 43427876) else (q == 43453184))))) else (if q < 44286799 then (if q < 44107123 then (if q < 43953658 then (q == 43570002) else (if q < 44021946 then (q == 43953658) else (q == 44021946))) else (if q < 44175411 then (q == 44107123) else (if q < 44284189 then (q == 44175411) else (q == 44284189)))) else (if q < 45034334 then (if q < 44437654 then (q == 44286799) else (if q < 44440264 then (q == 44437654) else (q == 44440264))) else (if q < 45051836 then (q == 45034334) else (if q < 45134292 then (q == 45051836) else (q == 45134292))))))) else (if q < 49494157 then (if q < 46286924 then (if q < 46037467 then (if q < 45274536 then (if q < 45243726 then (q == 45187799) else (q == 45243726)) else (if q < 45536993 then (q == 45274536) else (if q < 45920649 then (q == 45536993) else (q == 45920649)))) else (if q < 46174193 then (if q < 46074114 then (q == 46037467) else (if q < 46146680 then (q == 46074114) else (q == 46146680))) else (if q < 46190932 then (q == 46174193) else (if q < 46256114 then (q == 46190932) else (q == 46256114))))) else (if q < 48258002 then (if q < 48004458 then (if q < 46549381 then (q == 46286924) else (if q < 47135645 then (q == 46549381) else (q == 47135645))) else (if q < 48148033 then (q == 48004458) else (if q < 48157923 then (q == 48148033) else (q == 48157923)))) else (if q < 49270390 then (if q < 49016846 then (q == 48258002) else (if q < 49170311 then (q == 49016846) else (q == 49170311))) else (if q < 49353913 then (q == 49270390) else (if q < 49463347 then (q == 49353913) else (q == 49463347)))))) else (if q < 52590354 then (if q < 51577966 then (if q < 51237381 then (if q < 49756614 then (q == 49494157) else (if q < 50115024 then (q == 49756614) else (q == 50115024))) else (if q < 51437722 then (q == 51237381) else (if q < 51547156 then (q == 51437722) else (q == 51547156)))) else (if q < 52377544 then (if q < 51840423 then (q == 51577966) else (if q < 52224079 then (q == 51840423) else (q == 52224079))) else (if q < 52450110 then (q == 52377544) else (if q < 52559544 then (q == 52450110) else (q == 52559544))))) else (if q < 54557345 then (if q < 54417101 then (if q < 52852811 then (q == 52590354) else (if q < 54307888 then (q == 52852811) else (q == 54307888))) else (if q < 54461353 then (q == 54417101) else (if q < 54526535 then (q == 54461353) else (q == 54526535)))) else (if q < 55473741 then (if q < 54819802 then (q == 54557345) else (if q < 55320276 then (q == 54819802) else (q == 55320276))) else (if q < 57287267 then (q == 55473741) else (if q < 57440732 then (q == 57287267) else (q == 57440732))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 239717577 12769977 hit5) (upCost.drop 0) 5 77260127 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 11) 3 57440732 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 11) 2 41501810 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 10) 3 57440732 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 3 57440732 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 3 57440732 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 10) 2 43226311 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 9) 3 57440732 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 3 57440732 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 3 57440732 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 19) 2 45271536 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 19) 1 25739583 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 18) 2 45271536 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 45271536 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 45271536 12169196
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 18) 1 26039102 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 17) 2 45271536 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 45271536 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 45271536 12169196
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 17) 1 26530555 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 16) 2 45271536 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 45271536 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 45271536 12169196
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 16) 1 27075891 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 15) 2 45271536 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 45271536 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 45271536 12169196
    (by decide) (by decide) down5Chunk11 down5Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 15) 1 27270297 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 14) 2 45271536 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 45271536 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 45271536 12169196
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 14) 1 28343548 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 13) 2 45271536 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 45271536 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 45271536 12169196
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 13) 1 28579484 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 12) 2 45271536 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 45271536 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 45271536 12169196
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 12) 1 29073861 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 11) 2 45271536 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 45271536 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 45271536 12169196
    (by decide) (by decide) down5Chunk19 down5Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 11) 1 29332614 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 10) 2 45271536 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 45271536 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 45271536 12169196
    (by decide) (by decide) down5Chunk21 down5Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 10) 1 31057115 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 9) 2 45271536 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 45271536 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 45271536 12169196
    (by decide) (by decide) down5Chunk23 down5Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 8) 3 57440732 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 3 57440732 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 3 57440732 0
    (by decide) (by decide) down5Chunk4 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 19) 2 46030971 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 19) 1 26499018 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 18) 2 46030971 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 46030971 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 46030971 11409761
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 18) 1 26798537 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 17) 2 46030971 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 46030971 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 46030971 11409761
    (by decide) (by decide) down5Chunk29 down5Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 17) 1 27289990 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 16) 2 46030971 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 46030971 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 46030971 11409761
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 16) 1 27835326 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 15) 2 46030971 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 46030971 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 46030971 11409761
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 15) 1 28029732 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 14) 2 46030971 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 46030971 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 46030971 11409761
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 14) 1 29102983 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 13) 2 46030971 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 46030971 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 46030971 11409761
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 13) 1 29338919 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 12) 2 46030971 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 46030971 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 46030971 11409761
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 12) 1 29833296 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 11) 2 46030971 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 46030971 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 46030971 11409761
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 11) 1 30092049 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 10) 2 46030971 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 46030971 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 46030971 11409761
    (by decide) (by decide) down5Chunk43 down5Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 10) 1 31816550 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 9) 2 46030971 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 46030971 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 46030971 11409761
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 9) 1 33861775 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 8) 2 46030971 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 46030971 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 46030971 11409761
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 7) 3 57440732 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 3 57440732 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 3 57440732 0
    (by decide) (by decide) down5Chunk26 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 19) 2 46426057 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 19) 1 26894104 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 18) 2 46426057 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 46426057 11014675
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 18) 1 27193623 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 17) 2 46426057 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 46426057 11014675
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 17) 1 27685076 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 16) 2 46426057 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 46426057 11014675
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 16) 1 28230412 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 15) 2 46426057 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 46426057 11014675
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 15) 1 28424818 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 14) 2 46426057 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 46426057 11014675
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 14) 1 29498069 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 13) 2 46426057 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 46426057 11014675
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 13) 1 29734005 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 12) 2 46426057 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 46426057 11014675
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 12) 1 30228382 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 11) 2 46426057 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 46426057 11014675
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 11) 1 30487135 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 10) 2 46426057 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 46426057 11014675
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 10) 1 32211636 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 9) 2 46426057 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 46426057 11014675
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 9) 1 34256861 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 8) 2 46426057 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 46426057 11014675
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 8) 1 35016296 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 7) 2 46426057 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 46426057 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 46426057 11014675
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 6) 3 57440732 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 3 57440732 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 3 57440732 0
    (by decide) (by decide) down5Chunk50 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 19) 2 47247878 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 19) 1 27715925 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 18) 2 47247878 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 47247878 10192854
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 18) 1 28015444 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 17) 2 47247878 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 47247878 10192854
    (by decide) (by decide) down5Chunk79 down5Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 17) 1 28506897 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 16) 2 47247878 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 47247878 10192854
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 16) 1 29052233 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 15) 2 47247878 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 47247878 10192854
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 15) 1 29246639 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 14) 2 47247878 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 47247878 10192854
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 14) 1 30319890 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 13) 2 47247878 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 47247878 10192854
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 13) 1 30555826 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 12) 2 47247878 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 47247878 10192854
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 12) 1 31050203 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 11) 2 47247878 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 47247878 10192854
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 11) 1 31308956 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 10) 2 47247878 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 47247878 10192854
    (by decide) (by decide) down5Chunk93 down5Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 10) 1 33033457 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 9) 2 47247878 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 47247878 10192854
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 9) 1 35078682 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 8) 2 47247878 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 47247878 10192854
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 8) 1 35838117 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 7) 2 47247878 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 47247878 10192854
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 7) 1 36233203 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 6) 2 47247878 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 47247878 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 47247878 10192854
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 5) 3 57440732 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 3 57440732 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 3 57440732 0
    (by decide) (by decide) down5Chunk76 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 19) 2 48562516 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 19) 1 29030563 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 18) 2 48562516 8878216 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 48562516 8878216
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 18) 1 29330082 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 17) 2 48562516 8878216 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 48562516 8878216
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 17) 1 29821535 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 16) 2 48562516 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 48562516 8878216
    (by decide) (by decide) down5Chunk109 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 16) 1 30366871 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 15) 2 48562516 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 48562516 8878216
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 15) 1 30561277 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 14) 2 48562516 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 48562516 8878216
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 14) 1 31634528 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 13) 2 48562516 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 48562516 8878216
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 13) 1 31870464 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 12) 2 48562516 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 48562516 8878216
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 12) 1 32364841 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 11) 2 48562516 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 48562516 8878216
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 11) 1 32623594 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 10) 2 48562516 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 48562516 8878216
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 10) 1 34348095 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 9) 2 48562516 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 48562516 8878216
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 9) 1 36393320 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 8) 2 48562516 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 48562516 8878216
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 8) 1 37152755 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 7) 2 48562516 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 48562516 8878216
    (by decide) (by decide) down5Chunk127 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 7) 1 37547841 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 6) 2 48562516 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 48562516 8878216
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 6) 1 38369662 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 5) 2 48562516 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 48562516 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 48562516 8878216
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 4) 3 57440732 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 3 57440732 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 3 57440732 0
    (by decide) (by decide) down5Chunk104 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 19) 2 49023324 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 19) 1 29491371 27949361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 18) 2 49023324 8417408 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 49023324 8417408
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 18) 1 29790890 27649842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 17) 2 49023324 8417408 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 49023324 8417408
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 17) 1 30282343 27158389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 16) 2 49023324 8417408 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 49023324 8417408
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 16) 1 30827679 26613053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 15) 2 49023324 8417408 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 49023324 8417408
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 15) 1 31022085 26418647 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 14) 2 49023324 8417408 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 49023324 8417408
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 14) 1 32095336 25345396 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 13) 2 49023324 8417408 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 49023324 8417408
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 13) 1 32331272 25109460 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 12) 2 49023324 8417408 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 49023324 8417408
    (by decide) (by decide) down5Chunk147 down5Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 12) 1 32825649 24615083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 11) 2 49023324 8417408 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 49023324 8417408
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 11) 1 33084402 24356330 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 10) 2 49023324 8417408 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 49023324 8417408
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 10) 1 34808903 22631829 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 9) 2 49023324 8417408 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 49023324 8417408
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 9) 1 36854128 20586604 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 8) 2 49023324 8417408 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 49023324 8417408
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 8) 1 37613563 19827169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 7) 2 49023324 8417408 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 49023324 8417408
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 7) 1 38008649 19432083 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 6) 2 49023324 8417408 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 49023324 8417408
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 6) 1 38830470 18610262 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 5) 2 49023324 8417408 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 49023324 8417408
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 5) 1 40145108 17295624 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 4) 2 49023324 8417408 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 2 49023324 8417408 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 2 49023324 8417408
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 3) 3 57440732 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 4) 3 57440732 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 4) 3 57440732 0
    (by decide) (by decide) down5Chunk134 down5Chunk165

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 19) 2 51505505 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 19) 1 31973552 25467180 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 18) 2 51505505 5935227 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 51505505 5935227
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 18) 1 32273071 25167661 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 17) 2 51505505 5935227 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 51505505 5935227
    (by decide) (by decide) down5Chunk169 down5Chunk170

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 17) 1 32764524 24676208 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 16) 2 51505505 5935227 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 51505505 5935227
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 16) 1 33309860 24130872 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 15) 2 51505505 5935227 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 51505505 5935227
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 15) 1 33504266 23936466 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 14) 2 51505505 5935227 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 51505505 5935227
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 14) 1 34577517 22863215 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 13) 2 51505505 5935227 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 51505505 5935227
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 13) 1 34813453 22627279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 12) 2 51505505 5935227 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 51505505 5935227
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 12) 1 35307830 22132902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 11) 2 51505505 5935227 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 51505505 5935227
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 11) 1 35566583 21874149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 10) 2 51505505 5935227 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 51505505 5935227
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 10) 1 37291084 20149648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 9) 2 51505505 5935227 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 51505505 5935227
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 9) 1 39336309 18104423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 8) 2 51505505 5935227 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 51505505 5935227
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 8) 1 40095744 17344988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 7) 2 51505505 5935227 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 51505505 5935227
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 7) 1 40490830 16949902 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 6) 2 51505505 5935227 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 51505505 5935227
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 6) 1 41312651 16128081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 5) 2 51505505 5935227 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 51505505 5935227
    (by decide) (by decide) down5Chunk193 down5Chunk194

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 5) 1 42627289 14813443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 4) 2 51505505 5935227 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 2 51505505 5935227
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 4) 1 43088097 14352635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 3) 2 51505505 5935227 = false := by
  change scan (hit5) (8417408 :: downCost.drop 4) 2 51505505 5935227 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 4) 2 51505505 5935227
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 2) 3 57440732 0 = false := by
  change scan (hit5) (5935227 :: downCost.drop 3) 3 57440732 0 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 3) 3 57440732 0
    (by decide) (by decide) down5Chunk166 down5Chunk199

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 19) 2 53144440 4296292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 19) 1 33612487 23828245 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 18) 2 53144440 4296292 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 53144440 4296292
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 18) 1 33912006 23528726 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 17) 2 53144440 4296292 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 53144440 4296292
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 17) 1 34403459 23037273 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 16) 2 53144440 4296292 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 53144440 4296292
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 16) 1 34948795 22491937 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 15) 2 53144440 4296292 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 53144440 4296292
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 15) 1 35143201 22297531 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 14) 2 53144440 4296292 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 53144440 4296292
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 14) 1 36216452 21224280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 13) 2 53144440 4296292 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 53144440 4296292
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 13) 1 36452388 20988344 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 12) 2 53144440 4296292 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 53144440 4296292
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 12) 1 36946765 20493967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 11) 2 53144440 4296292 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 53144440 4296292
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 11) 1 37205518 20235214 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 10) 2 53144440 4296292 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 53144440 4296292
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 10) 1 38930019 18510713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 9) 2 53144440 4296292 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 53144440 4296292
    (by decide) (by decide) down5Chunk219 down5Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 9) 1 40975244 16465488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 8) 2 53144440 4296292 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 53144440 4296292
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 8) 1 41734679 15706053 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 7) 2 53144440 4296292 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 53144440 4296292
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 7) 1 42129765 15310967 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 6) 2 53144440 4296292 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 53144440 4296292
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 6) 1 42951586 14489146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 5) 2 53144440 4296292 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 53144440 4296292
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 5) 1 44266224 13174508 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 4) 2 53144440 4296292 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 2 53144440 4296292
    (by decide) (by decide) down5Chunk229 down5Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 4) 1 44727032 12713700 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 3) 2 53144440 4296292 = false := by
  change scan (hit5) (8417408 :: downCost.drop 4) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 4) 2 53144440 4296292
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 3) 1 47209213 10231519 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 2) 2 53144440 4296292 = false := by
  change scan (hit5) (5935227 :: downCost.drop 3) 2 53144440 4296292 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 3) 2 53144440 4296292
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 1) 3 57440732 0 = false := by
  change scan (hit5) (4296292 :: downCost.drop 2) 3 57440732 0 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 2) 3 57440732 0
    (by decide) (by decide) down5Chunk200 down5Chunk235

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 19) 2 54902274 2538458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 19) 1 35370321 22070411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 18) 2 54902274 2538458 = false := by
  change scan (hit5) (19531953 :: downCost.drop 19) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 19) 2 54902274 2538458
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 18) 1 35669840 21770892 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 17) 2 54902274 2538458 = false := by
  change scan (hit5) (19232434 :: downCost.drop 18) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 18) 2 54902274 2538458
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 17) 1 36161293 21279439 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 16) 2 54902274 2538458 = false := by
  change scan (hit5) (18740981 :: downCost.drop 17) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 17) 2 54902274 2538458
    (by decide) (by decide) down5Chunk241 down5Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 16) 1 36706629 20734103 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 15) 2 54902274 2538458 = false := by
  change scan (hit5) (18195645 :: downCost.drop 16) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 16) 2 54902274 2538458
    (by decide) (by decide) down5Chunk243 down5Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 15) 1 36901035 20539697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 14) 2 54902274 2538458 = false := by
  change scan (hit5) (18001239 :: downCost.drop 15) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 15) 2 54902274 2538458
    (by decide) (by decide) down5Chunk245 down5Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk248 : scan (hit5) (downCost.drop 14) 1 37974286 19466446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk249 : scan (hit5) (downCost.drop 13) 2 54902274 2538458 = false := by
  change scan (hit5) (16927988 :: downCost.drop 14) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 14) 2 54902274 2538458
    (by decide) (by decide) down5Chunk247 down5Chunk248

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk250 : scan (hit5) (downCost.drop 13) 1 38210222 19230510 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk251 : scan (hit5) (downCost.drop 12) 2 54902274 2538458 = false := by
  change scan (hit5) (16692052 :: downCost.drop 13) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 13) 2 54902274 2538458
    (by decide) (by decide) down5Chunk249 down5Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk252 : scan (hit5) (downCost.drop 12) 1 38704599 18736133 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk253 : scan (hit5) (downCost.drop 11) 2 54902274 2538458 = false := by
  change scan (hit5) (16197675 :: downCost.drop 12) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 12) 2 54902274 2538458
    (by decide) (by decide) down5Chunk251 down5Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk254 : scan (hit5) (downCost.drop 11) 1 38963352 18477380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk255 : scan (hit5) (downCost.drop 10) 2 54902274 2538458 = false := by
  change scan (hit5) (15938922 :: downCost.drop 11) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 11) 2 54902274 2538458
    (by decide) (by decide) down5Chunk253 down5Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk256 : scan (hit5) (downCost.drop 10) 1 40687853 16752879 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk257 : scan (hit5) (downCost.drop 9) 2 54902274 2538458 = false := by
  change scan (hit5) (14214421 :: downCost.drop 10) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 10) 2 54902274 2538458
    (by decide) (by decide) down5Chunk255 down5Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk258 : scan (hit5) (downCost.drop 9) 1 42733078 14707654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk259 : scan (hit5) (downCost.drop 8) 2 54902274 2538458 = false := by
  change scan (hit5) (12169196 :: downCost.drop 9) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 9) 2 54902274 2538458
    (by decide) (by decide) down5Chunk257 down5Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk260 : scan (hit5) (downCost.drop 8) 1 43492513 13948219 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk261 : scan (hit5) (downCost.drop 7) 2 54902274 2538458 = false := by
  change scan (hit5) (11409761 :: downCost.drop 8) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 8) 2 54902274 2538458
    (by decide) (by decide) down5Chunk259 down5Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk262 : scan (hit5) (downCost.drop 7) 1 43887599 13553133 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk263 : scan (hit5) (downCost.drop 6) 2 54902274 2538458 = false := by
  change scan (hit5) (11014675 :: downCost.drop 7) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 7) 2 54902274 2538458
    (by decide) (by decide) down5Chunk261 down5Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk264 : scan (hit5) (downCost.drop 6) 1 44709420 12731312 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk265 : scan (hit5) (downCost.drop 5) 2 54902274 2538458 = false := by
  change scan (hit5) (10192854 :: downCost.drop 6) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 6) 2 54902274 2538458
    (by decide) (by decide) down5Chunk263 down5Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk266 : scan (hit5) (downCost.drop 5) 1 46024058 11416674 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk267 : scan (hit5) (downCost.drop 4) 2 54902274 2538458 = false := by
  change scan (hit5) (8878216 :: downCost.drop 5) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 5) 2 54902274 2538458
    (by decide) (by decide) down5Chunk265 down5Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk268 : scan (hit5) (downCost.drop 4) 1 46484866 10955866 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk269 : scan (hit5) (downCost.drop 3) 2 54902274 2538458 = false := by
  change scan (hit5) (8417408 :: downCost.drop 4) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 4) 2 54902274 2538458
    (by decide) (by decide) down5Chunk267 down5Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk270 : scan (hit5) (downCost.drop 3) 1 48967047 8473685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk271 : scan (hit5) (downCost.drop 2) 2 54902274 2538458 = false := by
  change scan (hit5) (5935227 :: downCost.drop 3) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 3) 2 54902274 2538458
    (by decide) (by decide) down5Chunk269 down5Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk272 : scan (hit5) (downCost.drop 2) 1 50605982 6834750 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk273 : scan (hit5) (downCost.drop 1) 2 54902274 2538458 = false := by
  change scan (hit5) (4296292 :: downCost.drop 2) 2 54902274 2538458 = false
  exact scan_reassemble (hit5) 4296292 (downCost.drop 2) 2 54902274 2538458
    (by decide) (by decide) down5Chunk271 down5Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 57440732 0 = false := by
  change scan (hit5) (2538458 :: downCost.drop 1) 3 57440732 0 = false
  exact scan_reassemble (hit5) 2538458 (downCost.drop 1) 3 57440732 0
    (by decide) (by decide) down5Chunk236 down5Chunk273

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 239717577 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 239717577 90030104 3 5 12769977 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2538458,4296292,5935227] : List ℕ).toFinset downCost.toFinset 3 5935227 12769977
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := SparseExchangePoints.answer
