import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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



private def downCost : List ℕ := [460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+80762030 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 18910416 then (if q < 11028284 then (if q < 7763210 then (if q < 6291716 then (if q < 5493003 then (if q < 5201175 then (if q < 5025697 then (if q < 4901998 then (if q < 4886423 then (if q < 4865250 then (q == 4848749) else (if q < 4885249 then (q == 4865250) else (q == 4885249))) else (if q < 4897560 then (if q < 4890023 then (q == 4886423) else (q == 4890023)) else (if q < 4901087 then (q == 4897560) else (q == 4901087)))) else (if q < 4957409 then (if q < 4911649 then (q == 4901998) else (if q < 4944934 then (q == 4911649) else (q == 4944934))) else (if q < 4995125 then (if q < 4958438 then (q == 4957409) else (q == 4958438)) else (if q < 5005194 then (q == 4995125) else (q == 5005194))))) else (if q < 5133437 then (if q < 5081304 then (if q < 5042051 then (q == 5025697) else (if q < 5055385 then (q == 5042051) else (q == 5055385))) else (if q < 5106530 then (if q < 5089104 then (q == 5081304) else (q == 5089104)) else (if q < 5120540 then (q == 5106530) else (q == 5120540)))) else (if q < 5159957 then (if q < 5140974 then (if q < 5133477 then (q == 5133437) else (q == 5133477)) else (if q < 5158869 then (q == 5140974) else (q == 5158869))) else (if q < 5172769 then (if q < 5163501 then (q == 5159957) else (q == 5163501)) else (if q < 5193737 then (q == 5172769) else (q == 5193737)))))) else (if q < 5323178 then (if q < 5253839 then (if q < 5227062 then (if q < 5215564 then (q == 5201175) else (if q < 5216952 then (q == 5215564) else (q == 5216952))) else (if q < 5240790 then (if q < 5237090 then (q == 5227062) else (q == 5237090)) else (if q < 5250295 then (q == 5240790) else (q == 5250295)))) else (if q < 5287938 then (if q < 5270512 then (q == 5253839) else (if q < 5283846 then (q == 5270512) else (q == 5283846))) else (if q < 5308417 then (if q < 5287940 then (q == 5287938) else (q == 5287940)) else (if q < 5310555 then (q == 5308417) else (q == 5310555))))) else (if q < 5422198 then (if q < 5332518 then (if q < 5324041 then (q == 5323178) else (if q < 5324455 then (q == 5324041) else (q == 5324455))) else (if q < 5372580 then (if q < 5349267 then (q == 5332518) else (q == 5349267)) else (if q < 5384301 then (q == 5372580) else (q == 5384301)))) else (if q < 5446247 then (if q < 5424810 then (if q < 5422200 then (q == 5422198) else (q == 5422200)) else (if q < 5434320 then (q == 5424810) else (q == 5434320))) else (if q < 5474864 then (if q < 5451069 then (q == 5446247) else (q == 5451069)) else (if q < 5489398 then (q == 5474864) else (q == 5489398))))))) else (if q < 5857284 then (if q < 5659184 then (if q < 5566592 then (if q < 5523536 then (if q < 5507498 then (q == 5493003) else (if q < 5514955 then (q == 5507498) else (q == 5514955))) else (if q < 5542532 then (if q < 5531704 then (q == 5523536) else (q == 5531704)) else (if q < 5559281 then (q == 5542532) else (q == 5559281)))) else (if q < 5583341 then (if q < 5567758 then (q == 5566592) else (if q < 5581895 then (q == 5567758) else (q == 5581895))) else (if q < 5633958 then (if q < 5601043 then (q == 5583341) else (q == 5601043)) else (if q < 5651234 then (q == 5633958) else (q == 5651234))))) else (if q < 5719604 then (if q < 5694218 then (if q < 5667983 then (q == 5659184) else (if q < 5677057 then (q == 5667983) else (q == 5677057))) else (if q < 5704944 then (if q < 5702855 then (q == 5694218) else (q == 5702855)) else (if q < 5705973 then (q == 5704944) else (q == 5705973)))) else (if q < 5776649 then (if q < 5752729 then (if q < 5737317 then (q == 5719604) else (q == 5737317)) else (if q < 5755339 then (q == 5752729) else (q == 5755339))) else (if q < 5802920 then (if q < 5789586 then (q == 5776649) else (q == 5789586)) else (if q < 5814450 then (q == 5802920) else (q == 5814450)))))) else (if q < 6033384 then (if q < 5909948 then (if q < 5873061 then (if q < 5867164 then (q == 5857284) else (if q < 5868075 then (q == 5867164) else (q == 5868075))) else (if q < 5883913 then (if q < 5874710 then (q == 5873061) else (q == 5874710)) else (if q < 5906404 then (q == 5883913) else (q == 5906404)))) else (if q < 5980150 then (if q < 5928335 then (if q < 5910393 then (q == 5909948) else (q == 5910393)) else (if q < 5948710 then (q == 5928335) else (q == 5948710))) else (if q < 6008970 then (if q < 6005376 then (q == 5980150) else (q == 6005376)) else (if q < 6020063 then (q == 6008970) else (q == 6020063))))) else (if q < 6153362 then (if q < 6038085 then (if q < 6035475 then (q == 6033384) else (if q < 6036812 then (q == 6035475) else (q == 6036812))) else (if q < 6131836 then (if q < 6107178 then (q == 6038085) else (q == 6107178)) else (if q < 6140473 then (q == 6131836) else (q == 6140473)))) else (if q < 6238004 then (if q < 6187813 then (if q < 6172345 then (q == 6153362) else (q == 6172345)) else (if q < 6193139 then (q == 6187813) else (q == 6193139))) else (if q < 6274494 then (if q < 6239450 then (q == 6238004) else (q == 6239450)) else (if q < 6290067 then (q == 6274494) else (q == 6290067)))))))) else (if q < 7123248 then (if q < 6692921 then (if q < 6467139 then (if q < 6338657 then (if q < 6315453 then (if q < 6306816 then (q == 6291716) else (if q < 6315293 then (q == 6306816) else (q == 6315293))) else (if q < 6333166 then (if q < 6328787 then (q == 6315453) else (q == 6328787)) else (if q < 6334754 then (q == 6333166) else (q == 6334754)))) else (if q < 6375713 then (if q < 6349915 then (q == 6338657) else (if q < 6350592 then (q == 6349915) else (q == 6350592))) else (if q < 6453934 then (if q < 6450390 then (q == 6375713) else (q == 6450390)) else (if q < 6455475 then (q == 6453934) else (q == 6455475))))) else (if q < 6540022 then (if q < 6484852 then (if q < 6469751 then (q == 6467139) else (if q < 6470559 then (q == 6469751) else (q == 6470559))) else (if q < 6525358 then (if q < 6524184 then (q == 6484852) else (q == 6524184)) else (if q < 6533835 then (q == 6525358) else (q == 6533835)))) else (if q < 6622245 then (if q < 6581394 then (if q < 6550584 then (q == 6540022) else (q == 6550584)) else (if q < 6604819 then (q == 6581394) else (q == 6604819))) else (if q < 6634060 then (if q < 6632661 then (q == 6622245) else (q == 6632661)) else (if q < 6641654 then (q == 6634060) else (q == 6641654)))))) else (if q < 6855887 then (if q < 6767598 then (if q < 6715243 then (if q < 6694320 then (q == 6692921) else (if q < 6698212 then (q == 6694320) else (q == 6698212))) else (if q < 6747599 then (if q < 6731992 then (q == 6715243) else (q == 6731992)) else (if q < 6758472 then (q == 6747599) else (q == 6758472)))) else (if q < 6783531 then (if q < 6779909 then (if q < 6772372 then (q == 6767598) else (q == 6772372)) else (if q < 6783436 then (q == 6779909) else (q == 6783436))) else (if q < 6800280 then (if q < 6784347 then (q == 6783531) else (q == 6784347)) else (if q < 6839138 then (q == 6800280) else (q == 6839138))))) else (if q < 6984896 then (if q < 6924400 then (if q < 6864364 then (q == 6855887) else (if q < 6922781 then (q == 6864364) else (q == 6922781))) else (if q < 6947352 then (if q < 6930603 then (q == 6924400) else (q == 6930603)) else (if q < 6971453 then (q == 6947352) else (q == 6971453)))) else (if q < 7062523 then (if q < 7045772 then (if q < 7041218 then (q == 6984896) else (q == 7041218)) else (if q < 7045774 then (q == 7045772) else (q == 7045774))) else (if q < 7082289 then (if q < 7081875 then (q == 7062523) else (q == 7081875)) else (if q < 7107101 then (q == 7082289) else (q == 7107101))))))) else (if q < 7376252 then (if q < 7237503 then (if q < 7184126 then (if q < 7146433 then (if q < 7125860 then (q == 7123248) else (if q < 7142135 then (q == 7125860) else (q == 7142135))) else (if q < 7153890 then (if q < 7152861 then (q == 7146433) else (q == 7152861)) else (if q < 7181467 then (q == 7153890) else (q == 7181467)))) else (if q < 7205527 then (if q < 7190766 then (q == 7184126) else (if q < 7204081 then (q == 7190766) else (q == 7204081))) else (if q < 7217286 then (if q < 7206693 then (q == 7205527) else (q == 7206693)) else (if q < 7220830 then (q == 7217286) else (q == 7220830))))) else (if q < 7298119 then (if q < 7272893 then (if q < 7250837 then (q == 7237503) else (if q < 7254929 then (q == 7250837) else (q == 7254929))) else (if q < 7281370 then (if q < 7277546 then (q == 7272893) else (q == 7277546)) else (if q < 7290169 then (q == 7281370) else (q == 7290169)))) else (if q < 7341175 then (if q < 7327841 then (if q < 7315992 then (q == 7298119) else (q == 7315992)) else (if q < 7333153 then (q == 7327841) else (q == 7333153))) else (if q < 7354321 then (if q < 7341790 then (q == 7341175) else (q == 7341790)) else (if q < 7371747 then (q == 7354321) else (q == 7371747)))))) else (if q < 7506007 then (if q < 7441855 then (if q < 7389847 then (if q < 7388101 then (q == 7376252) else (if q < 7389189 then (q == 7388101) else (q == 7389189))) else (if q < 7440456 then (if q < 7424881 then (q == 7389847) else (q == 7424881)) else (if q < 7441630 then (q == 7440456) else (q == 7441630)))) else (if q < 7479527 then (if q < 7456389 then (if q < 7450107 then (q == 7441855) else (q == 7450107)) else (if q < 7462778 then (q == 7456389) else (q == 7462778))) else (if q < 7482139 then (if q < 7479529 then (q == 7479527) else (q == 7479529)) else (if q < 7483392 then (q == 7482139) else (q == 7483392))))) else (if q < 7658998 then (if q < 7550332 then (if q < 7511996 then (q == 7506007) else (if q < 7533583 then (q == 7511996) else (q == 7533583))) else (if q < 7632544 then (if q < 7572284 then (q == 7550332) else (q == 7572284)) else (if q < 7658372 then (q == 7632544) else (q == 7658372)))) else (if q < 7737984 then (if q < 7672319 then (if q < 7671935 then (q == 7658998) else (q == 7671935)) else (if q < 7718632 then (q == 7672319) else (q == 7718632))) else (if q < 7754733 then (if q < 7739633 then (q == 7737984) else (q == 7739633)) else (if q < 7755410 then (q == 7754733) else (q == 7755410))))))))) else (if q < 9394345 then (if q < 8537743 then (if q < 8097739 then (if q < 7915056 then (if q < 7812668 then (if q < 7793309 then (if q < 7788753 then (q == 7763210) else (if q < 7792297 then (q == 7788753) else (q == 7792297))) else (if q < 7795919 then (if q < 7794646 then (q == 7793309) else (q == 7794646)) else (if q < 7810058 then (q == 7795919) else (q == 7810058)))) else (if q < 7876939 then (if q < 7846875 then (q == 7812668) else (if q < 7873395 then (q == 7846875) else (q == 7873395))) else (if q < 7898307 then (if q < 7889670 then (q == 7876939) else (q == 7889670)) else (if q < 7914613 then (q == 7898307) else (q == 7914613))))) else (if q < 7997284 then (if q < 7954228 then (if q < 7929002 then (q == 7915056) else (if q < 7950973 then (q == 7929002) else (q == 7950973))) else (if q < 7972101 then (if q < 7967722 then (q == 7954228) else (q == 7967722)) else (if q < 7989527 then (q == 7972101) else (q == 7989527)))) else (if q < 8062705 then (if q < 8045956 then (if q < 8037479 then (q == 7997284) else (q == 8037479)) else (if q < 8049550 then (q == 8045956) else (q == 8049550))) else (if q < 8070162 then (if q < 8066299 then (q == 8062705) else (q == 8066299)) else (if q < 8089325 then (q == 8070162) else (q == 8089325)))))) else (if q < 8232264 then (if q < 8189165 then (if q < 8135636 then (if q < 8120353 then (q == 8097739) else (if q < 8123787 then (q == 8120353) else (q == 8123787))) else (if q < 8138248 then (if q < 8135638 then (q == 8135636) else (q == 8135638)) else (if q < 8172416 then (q == 8138248) else (q == 8172416)))) else (if q < 8206441 then (if q < 8197642 then (q == 8189165) else (if q < 8197802 then (q == 8197642) else (q == 8197802))) else (if q < 8228393 then (if q < 8215515 then (q == 8206441) else (q == 8215515)) else (if q < 8229674 then (q == 8228393) else (q == 8229674))))) else (if q < 8406533 then (if q < 8289934 then (if q < 8245142 then (q == 8232264) else (if q < 8258062 then (q == 8245142) else (q == 8258062))) else (if q < 8380079 then (if q < 8354178 then (q == 8289934) else (q == 8354178)) else (if q < 8390495 then (q == 8380079) else (q == 8390495)))) else (if q < 8466167 then (if q < 8422466 then (if q < 8422371 then (q == 8406533) else (q == 8422371)) else (if q < 8450755 then (q == 8422466) else (q == 8450755))) else (if q < 8487168 then (if q < 8468777 then (q == 8466167) else (q == 8468777)) else (if q < 8530206 then (q == 8487168) else (q == 8530206))))))) else (if q < 8927446 then (if q < 8729287 then (if q < 8682234 then (if q < 8623831 then (if q < 8542181 then (q == 8537743) else (if q < 8571165 then (q == 8542181) else (q == 8571165))) else (if q < 8662148 then (if q < 8632043 then (q == 8623831) else (q == 8632043)) else (if q < 8665203 then (q == 8662148) else (q == 8665203)))) else (if q < 8698983 then (if q < 8684707 then (q == 8682234) else (if q < 8684709 then (q == 8684707) else (q == 8684709))) else (if q < 8722408 then (if q < 8720810 then (q == 8698983) else (q == 8720810)) else (if q < 8725463 then (q == 8722408) else (q == 8725463))))) else (if q < 8845274 then (if q < 8799052 then (if q < 8746036 then (q == 8729287) else (if q < 8781070 then (q == 8746036) else (q == 8781070))) else (if q < 8815801 then (if q < 8812952 then (q == 8799052) else (q == 8812952)) else (if q < 8829701 then (q == 8815801) else (q == 8829701)))) else (if q < 8888373 then (if q < 8867245 then (if q < 8853911 then (q == 8845274) else (q == 8853911)) else (if q < 8885783 then (q == 8867245) else (q == 8885783))) else (if q < 8910695 then (if q < 8889772 then (q == 8888373) else (q == 8889772)) else (if q < 8927444 then (q == 8910695) else (q == 8927444)))))) else (if q < 9210190 then (if q < 9063816 then (if q < 9005597 then (if q < 8963361 then (q == 8927446) else (if q < 8980110 then (q == 8963361) else (q == 8980110))) else (if q < 9012763 then (if q < 9008209 then (q == 9005597) else (q == 9008209)) else (if q < 9028782 then (q == 9012763) else (q == 9028782)))) else (if q < 9129581 then (if q < 9101713 then (if q < 9089042 then (q == 9063816) else (q == 9089042)) else (if q < 9119852 then (q == 9101713) else (q == 9119852))) else (if q < 9198290 then (if q < 9172518 then (q == 9129581) else (q == 9172518)) else (if q < 9199464 then (q == 9198290) else (q == 9199464))))) else (if q < 9271479 then (if q < 9241226 then (if q < 9211219 then (q == 9210190) else (if q < 9236670 then (q == 9211219) else (q == 9236670))) else (if q < 9267935 then (if q < 9257975 then (q == 9241226) else (q == 9257975)) else (if q < 9270450 then (q == 9267935) else (q == 9270450)))) else (if q < 9338738 then (if q < 9308166 then (if q < 9294832 then (q == 9271479) else (q == 9294832)) else (if q < 9321312 then (q == 9308166) else (q == 9321312))) else (if q < 9376919 then (if q < 9355092 then (q == 9338738) else (q == 9355092)) else (if q < 9379578 then (q == 9376919) else (q == 9379578)))))))) else (if q < 10102627 then (if q < 9684891 then (if q < 9528605 then (if q < 9434854 then (if q < 9416832 then (if q < 9402145 then (q == 9394345) else (if q < 9411650 then (q == 9402145) else (q == 9411650))) else (if q < 9432244 then (if q < 9429769 then (q == 9416832) else (q == 9429769)) else (if q < 9433581 then (q == 9432244) else (q == 9433581)))) else (if q < 9472998 then (if q < 9446518 then (q == 9434854) else (if q < 9471910 then (q == 9446518) else (q == 9471910))) else (if q < 9497467 then (if q < 9485810 then (q == 9472998) else (q == 9485810)) else (if q < 9514216 then (q == 9497467) else (q == 9514216))))) else (if q < 9583555 then (if q < 9546587 then (if q < 9537242 then (q == 9528605) else (if q < 9540721 then (q == 9537242) else (q == 9540721))) else (if q < 9563336 then (if q < 9550131 then (q == 9546587) else (q == 9550131)) else (if q < 9583553 then (q == 9563336) else (q == 9583553)))) else (if q < 9637082 then (if q < 9620333 then (if q < 9600981 then (q == 9583555) else (q == 9600981)) else (if q < 9636219 then (q == 9620333) else (q == 9636219))) else (if q < 9674981 then (if q < 9645559 then (q == 9637082) else (q == 9645559)) else (if q < 9677591 then (q == 9674981) else (q == 9677591)))))) else (if q < 9866299 then (if q < 9795313 then (if q < 9737851 then (if q < 9688485 then (q == 9684891) else (if q < 9735241 then (q == 9688485) else (q == 9735241))) else (if q < 9755744 then (if q < 9747361 then (q == 9737851) else (q == 9747361)) else (if q < 9759288 then (q == 9755744) else (q == 9759288)))) else (if q < 9827996 then (if q < 9811351 then (if q < 9796962 then (q == 9795313) else (q == 9796962)) else (if q < 9820539 then (q == 9811351) else (q == 9820539))) else (if q < 9854450 then (if q < 9836577 then (q == 9827996) else (q == 9836577)) else (if q < 9855573 then (q == 9854450) else (q == 9855573))))) else (if q < 9990098 then (if q < 9914084 then (if q < 9867328 then (q == 9866299) else (if q < 9879633 then (q == 9867328) else (q == 9879633))) else (if q < 9955636 then (if q < 9946999 then (q == 9914084) else (q == 9946999)) else (if q < 9964275 then (q == 9955636) else (q == 9964275)))) else (if q < 10019014 then (if q < 10017985 then (if q < 10015896 then (q == 9990098) else (q == 10015896)) else (if q < 10017987 then (q == 10017985) else (q == 10017987))) else (if q < 10029430 then (if q < 10020597 then (q == 10019014) else (q == 10020597)) else (if q < 10089690 then (q == 10029430) else (q == 10089690))))))) else (if q < 10603108 then (if q < 10293191 then (if q < 10181116 then (if q < 10127491 then (if q < 10110065 then (q == 10102627) else (if q < 10110742 then (q == 10110065) else (q == 10110742))) else (if q < 10170325 then (if q < 10164367 then (q == 10127491) else (q == 10164367)) else (if q < 10180205 then (q == 10170325) else (q == 10180205)))) else (if q < 10245002 then (if q < 10196830 then (q == 10181116) else (if q < 10219445 then (q == 10196830) else (q == 10219445))) else (if q < 10272844 then (if q < 10261751 then (q == 10245002) else (q == 10261751)) else (if q < 10280323 then (q == 10272844) else (q == 10280323))))) else (if q < 10437987 then (if q < 10333104 then (if q < 10321169 then (q == 10293191) else (if q < 10331090 then (q == 10321169) else (q == 10331090))) else (if q < 10348516 then (if q < 10333700 then (q == 10333104) else (q == 10333700)) else (if q < 10351126 then (q == 10348516) else (q == 10351126)))) else (if q < 10506180 then (if q < 10453514 then (if q < 10453071 then (q == 10437987) else (q == 10453071)) else (if q < 10485386 then (q == 10453514) else (q == 10485386))) else (if q < 10549630 then (if q < 10544497 then (q == 10506180) else (q == 10544497)) else (if q < 10587535 then (q == 10549630) else (q == 10587535)))))) else (if q < 10821650 then (if q < 10715852 then (if q < 10628494 then (if q < 10604757 then (q == 10603108) else (if q < 10611745 then (q == 10604757) else (q == 10611745))) else (if q < 10651698 then (if q < 10646207 then (q == 10628494) else (q == 10646207)) else (if q < 10689372 then (q == 10651698) else (q == 10689372)))) else (if q < 10768516 then (if q < 10766043 then (if q < 10763431 then (q == 10715852) else (q == 10763431)) else (if q < 10768132 then (q == 10766043) else (q == 10768132))) else (if q < 10783600 then (if q < 10782792 then (q == 10768516) else (q == 10782792)) else (if q < 10786616 then (q == 10783600) else (q == 10786616))))) else (if q < 10917860 then (if q < 10846876 then (if q < 10837225 then (q == 10821650) else (if q < 10838399 then (q == 10837225) else (q == 10838399))) else (if q < 10880161 then (if q < 10877686 then (q == 10846876) else (q == 10877686)) else (if q < 10894435 then (q == 10880161) else (q == 10894435)))) else (if q < 10947101 then (if q < 10930352 then (if q < 10928953 then (q == 10917860) else (q == 10928953)) else (if q < 10945702 then (q == 10930352) else (q == 10945702))) else (if q < 10994504 then (if q < 10968024 then (q == 10947101) else (q == 10968024)) else (if q < 11011253 then (q == 10994504) else (q == 11011253)))))))))) else (if q < 14600430 then (if q < 12773181 then (if q < 11792570 then (if q < 11466931 then (if q < 11293999 then (if q < 11185522 then (if q < 11096572 then (if q < 11068704 then (q == 11028284) else (if q < 11080639 then (q == 11068704) else (q == 11080639))) else (if q < 11152179 then (if q < 11136402 then (q == 11096572) else (q == 11136402)) else (if q < 11177181 then (q == 11152179) else (q == 11177181)))) else (if q < 11237441 then (if q < 11200606 then (q == 11185522) else (if q < 11203661 then (q == 11200606) else (q == 11203661))) else (if q < 11259268 then (if q < 11243644 then (q == 11237441) else (q == 11243644)) else (if q < 11284494 then (q == 11259268) else (q == 11284494))))) else (if q < 11434248 then (if q < 11354259 then (if q < 11298555 then (q == 11293999) else (if q < 11345481 then (q == 11298555) else (q == 11345481))) else (if q < 11378641 then (if q < 11358815 then (q == 11354259) else (q == 11358815)) else (if q < 11394916 then (q == 11378641) else (q == 11394916)))) else (if q < 11459474 then (if q < 11438901 then (if q < 11436907 then (q == 11434248) else (q == 11436907)) else (if q < 11442725 then (q == 11438901) else (q == 11442725))) else (if q < 11465902 then (if q < 11463387 then (q == 11459474) else (q == 11463387)) else (if q < 11465904 then (q == 11465902) else (q == 11465904)))))) else (if q < 11612284 then (if q < 11550544 then (if q < 11513578 then (if q < 11494508 then (q == 11466931) else (if q < 11497167 then (q == 11494508) else (q == 11497167))) else (if q < 11518568 then (if q < 11517122 then (q == 11513578) else (q == 11517122)) else (if q < 11530327 then (q == 11518568) else (q == 11530327)))) else (if q < 11585934 then (if q < 11554796 then (q == 11550544) else (if q < 11569185 then (q == 11554796) else (q == 11569185))) else (if q < 11594571 then (if q < 11594411 then (q == 11585934) else (q == 11594411)) else (if q < 11603210 then (q == 11594571) else (q == 11603210))))) else (if q < 11677662 then (if q < 11640882 then (if q < 11624133 then (q == 11612284) else (if q < 11629033 then (q == 11624133) else (q == 11629033))) else (if q < 11654831 then (if q < 11640884 then (q == 11640882) else (q == 11640884)) else (if q < 11667362 then (q == 11654831) else (q == 11667362)))) else (if q < 11749677 then (if q < 11728240 then (if q < 11702888 then (q == 11677662) else (q == 11702888)) else (if q < 11737922 then (q == 11728240) else (q == 11737922))) else (if q < 11775821 then (if q < 11775819 then (q == 11749677) else (q == 11775819)) else (if q < 11778431 then (q == 11775821) else (q == 11778431))))))) else (if q < 12264014 then (if q < 12051025 then (if q < 11911779 then (if q < 11833290 then (if q < 11795180 then (q == 11792570) else (if q < 11796433 then (q == 11795180) else (q == 11796433))) else (if q < 11883937 then (if q < 11846624 then (q == 11833290) else (q == 11846624)) else (if q < 11885325 then (q == 11883937) else (q == 11885325)))) else (if q < 11971413 then (if q < 11950108 then (q == 11911779) else (if q < 11954664 then (q == 11950108) else (q == 11954664))) else (if q < 11984976 then (if q < 11972039 then (q == 11971413) else (q == 11972039)) else (if q < 11992414 then (q == 11984976) else (q == 11992414))))) else (if q < 12210905 then (if q < 12101794 then (if q < 12052674 then (q == 12051025) else (if q < 12093016 then (q == 12052674) else (q == 12093016))) else (if q < 12108960 then (if q < 12106350 then (q == 12101794) else (q == 12106350)) else (if q < 12186436 then (q == 12108960) else (q == 12186436)))) else (if q < 12227654 then (if q < 12213439 then (if q < 12211348 then (q == 12210905) else (q == 12211348)) else (if q < 12216049 then (q == 12213439) else (q == 12216049))) else (if q < 12247314 then (if q < 12242043 then (q == 12227654) else (q == 12242043)) else (if q < 12250680 then (q == 12247314) else (q == 12250680)))))) else (if q < 12494094 then (if q < 12388419 then (if q < 12333771 then (if q < 12285142 then (q == 12264014) else (if q < 12302331 then (q == 12285142) else (q == 12302331))) else (if q < 12358997 then (if q < 12350520 then (q == 12333771) else (q == 12350520)) else (if q < 12362591 then (q == 12358997) else (q == 12362591)))) else (if q < 12448679 then (if q < 12402366 then (if q < 12391029 then (q == 12388419) else (q == 12391029)) else (if q < 12404978 then (q == 12402366) else (q == 12404978))) else (if q < 12475775 then (if q < 12451289 then (q == 12448679) else (q == 12451289)) else (if q < 12485457 then (q == 12475775) else (q == 12485457))))) else (if q < 12567888 then (if q < 12525966 then (if q < 12510843 then (q == 12494094) else (if q < 12516621 then (q == 12510843) else (q == 12516621))) else (if q < 12541434 then (if q < 12528556 then (q == 12525966) else (q == 12528556)) else (if q < 12542715 then (q == 12541434) else (q == 12542715)))) else (if q < 12667219 then (if q < 12633439 then (if q < 12606959 then (q == 12567888) else (q == 12606959)) else (if q < 12648523 then (q == 12633439) else (q == 12648523))) else (if q < 12719574 then (if q < 12703536 then (q == 12667219) else (q == 12703536)) else (if q < 12735507 then (q == 12719574) else (q == 12735507)))))))) else (if q < 13707942 then (if q < 13316597 then (if q < 13042328 then (if q < 12961495 then (if q < 12935015 then (if q < 12800209 then (q == 12773181) else (if q < 12884824 then (q == 12800209) else (q == 12884824))) else (if q < 12945084 then (if q < 12937490 then (q == 12935015) else (q == 12937490)) else (if q < 12958440 then (q == 12945084) else (q == 12958440)))) else (if q < 12995275 then (if q < 12975189 then (q == 12961495) else (if q < 12978244 then (q == 12975189) else (q == 12978244))) else (if q < 13017102 then (if q < 12997750 then (q == 12995275) else (q == 12997750)) else (if q < 13033851 then (q == 13017102) else (q == 13033851))))) else (if q < 13198824 then (if q < 13125993 then (if q < 13051833 then (q == 13042328) else (if q < 13112093 then (q == 13051833) else (q == 13112093))) else (if q < 13166952 then (if q < 13152513 then (q == 13125993) else (q == 13152513)) else (if q < 13193731 then (q == 13166952) else (q == 13193731)))) else (if q < 13240487 then (if q < 13223738 then (if q < 13223736 then (q == 13198824) else (q == 13223736)) else (if q < 13227830 then (q == 13223738) else (q == 13227830))) else (if q < 13263068 then (if q < 13260990 then (q == 13240487) else (q == 13260990)) else (if q < 13276402 then (q == 13263068) else (q == 13276402)))))) else (if q < 13523231 then (if q < 13414756 then (if q < 13341823 then (if q < 13321250 then (q == 13316597) else (if q < 13325074 then (q == 13321250) else (q == 13325074))) else (if q < 13376857 then (if q < 13362090 then (q == 13341823) else (q == 13362090)) else (if q < 13414754 then (q == 13376857) else (q == 13414754)))) else (if q < 13485559 then (if q < 13429290 then (if q < 13417366 then (q == 13414756) else (q == 13417366)) else (if q < 13432893 then (q == 13429290) else (q == 13432893))) else (if q < 13507511 then (if q < 13506482 then (q == 13485559) else (q == 13506482)) else (if q < 13520716 then (q == 13507511) else (q == 13520716))))) else (if q < 13591124 then (if q < 13540933 then (if q < 13523233 then (q == 13523231) else (if q < 13524260 then (q == 13523233) else (q == 13524260))) else (if q < 13554267 then (if q < 13549711 then (q == 13540933) else (q == 13549711)) else (if q < 13580976 then (q == 13554267) else (q == 13580976)))) else (if q < 13669613 then (if q < 13607873 then (if q < 13593599 then (q == 13591124) else (q == 13593599)) else (if q < 13634353 then (q == 13607873) else (q == 13634353))) else (if q < 13692619 then (if q < 13689960 then (q == 13669613) else (q == 13689960)) else (if q < 13695231 then (q == 13692619) else (q == 13695231))))))) else (if q < 14108354 then (if q < 13859628 then (if q < 13785569 then (if q < 13742810 then (if q < 13724691 then (q == 13707942) else (if q < 13729873 then (q == 13724691) else (q == 13729873))) else (if q < 13747895 then (if q < 13745285 then (q == 13742810) else (q == 13745285)) else (if q < 13750248 then (q == 13747895) else (q == 13750248)))) else (if q < 13837013 then (if q < 13810508 then (q == 13785569) else (if q < 13836336 then (q == 13810508) else (q == 13836336))) else (if q < 13850283 then (if q < 13849840 then (q == 13837013) else (q == 13849840)) else (if q < 13853762 then (q == 13850283) else (q == 13853762))))) else (if q < 13973883 then (if q < 13933374 then (if q < 13896596 then (q == 13859628) else (if q < 13917099 then (q == 13896596) else (q == 13917099))) else (if q < 13971273 then (if q < 13941266 then (q == 13933374) else (q == 13941266)) else (if q < 13972706 then (q == 13971273) else (q == 13972706)))) else (if q < 13997932 then (if q < 13988022 then (if q < 13975365 then (q == 13973883) else (q == 13975365)) else (if q < 13990632 then (q == 13988022) else (q == 13990632))) else (if q < 14068785 then (if q < 14001526 then (q == 13997932) else (q == 14001526)) else (if q < 14093254 then (q == 14068785) else (q == 14093254)))))) else (if q < 14333638 then (if q < 14179340 then (if q < 14133029 then (if q < 14110003 then (q == 14108354) else (if q < 14124392 then (q == 14110003) else (q == 14124392))) else (if q < 14167491 then (if q < 14164901 then (q == 14133029) else (q == 14164901)) else (if q < 14176825 then (q == 14167491) else (q == 14176825)))) else (if q < 14270768 then (if q < 14180369 then (if q < 14179342 then (q == 14179340) else (q == 14179342)) else (if q < 14268677 then (q == 14180369) else (q == 14268677))) else (if q < 14325722 then (if q < 14273378 then (q == 14270768) else (q == 14273378)) else (if q < 14331028 then (q == 14325722) else (q == 14331028))))) else (if q < 14477408 then (if q < 14423106 then (if q < 14342471 then (q == 14333638) else (if q < 14406357 then (q == 14342471) else (q == 14406357))) else (if q < 14441678 then (if q < 14423783 then (q == 14423106) else (q == 14423783)) else (if q < 14442766 then (q == 14441678) else (q == 14442766)))) else (if q < 14573950 then (if q < 14533104 then (if q < 14509871 then (q == 14477408) else (q == 14509871)) else (if q < 14558043 then (q == 14533104) else (q == 14558043))) else (if q < 14593364 then (if q < 14585885 then (q == 14573950) else (q == 14585885)) else (if q < 14597375 then (q == 14593364) else (q == 14597375))))))))) else (if q < 16701460 then (if q < 15691682 then (if q < 15230059 then (if q < 14929487 then (if q < 14766112 then (if q < 14646741 then (if q < 14634210 then (q == 14600430) else (if q < 14644131 then (q == 14634210) else (q == 14644131))) else (if q < 14705852 then (if q < 14690768 then (q == 14646741) else (q == 14690768)) else (if q < 14751028 then (q == 14705852) else (q == 14751028)))) else (if q < 14862671 then (if q < 14840789 then (q == 14766112) else (if q < 14857538 then (q == 14840789) else (q == 14857538))) else (if q < 14924786 then (if q < 14862673 then (q == 14862671) else (q == 14862673)) else (if q < 14926877 then (q == 14924786) else (q == 14926877))))) else (if q < 15079084 then (if q < 15002413 then (if q < 14968633 then (q == 14929487) else (if q < 14985664 then (q == 14968633) else (q == 14985664))) else (if q < 15028893 then (if q < 15018824 then (q == 15002413) else (q == 15018824)) else (if q < 15074431 then (q == 15028893) else (q == 15074431)))) else (if q < 15145417 then (if q < 15099657 then (if q < 15081173 then (q == 15079084) else (q == 15081173)) else (if q < 15134691 then (q == 15099657) else (q == 15134691))) else (if q < 15190727 then (if q < 15189213 then (q == 15145417) else (q == 15189213)) else (if q < 15193202 then (q == 15190727) else (q == 15193202)))))) else (if q < 15475948 then (if q < 15346877 then (if q < 15281065 then (if q < 15241994 then (q == 15230059) else (if q < 15243393 then (q == 15241994) else (q == 15243393))) else (if q < 15307545 then (if q < 15281067 then (q == 15281065) else (q == 15281067)) else (if q < 15311639 then (q == 15307545) else (q == 15311639)))) else (if q < 15423282 then (if q < 15389183 then (if q < 15381745 then (q == 15346877) else (q == 15381745)) else (if q < 15419419 then (q == 15389183) else (q == 15419419))) else (if q < 15449443 then (if q < 15445899 then (q == 15423282) else (q == 15445899)) else (if q < 15473473 then (q == 15449443) else (q == 15473473))))) else (if q < 15598262 then (if q < 15513647 then (if q < 15490222 then (q == 15475948) else (if q < 15498563 then (q == 15490222) else (q == 15498563))) else (if q < 15572309 then (if q < 15516702 then (q == 15513647) else (q == 15516702)) else (if q < 15590291 then (q == 15572309) else (q == 15590291)))) else (if q < 15612818 then (if q < 15610208 then (if q < 15607040 then (q == 15598262) else (q == 15607040)) else (if q < 15611596 then (q == 15610208) else (q == 15611596))) else (if q < 15658522 then (if q < 15624742 then (q == 15612818) else (q == 15624742)) else (if q < 15674933 then (q == 15658522) else (q == 15674933))))))) else (if q < 16088862 then (if q < 15890863 then (if q < 15752560 then (if q < 15732189 then (if q < 15718685 then (q == 15691682) else (if q < 15730540 then (q == 15718685) else (q == 15730540))) else (if q < 15747289 then (if q < 15733199 then (q == 15732189) else (q == 15733199)) else (if q < 15749948 then (q == 15747289) else (q == 15749948)))) else (if q < 15778945 then (if q < 15755766 then (q == 15752560) else (if q < 15776428 then (q == 15755766) else (q == 15776428))) else (if q < 15867837 then (if q < 15826619 then (q == 15778945) else (q == 15826619)) else (if q < 15882226 then (q == 15867837) else (q == 15882226))))) else (if q < 15990703 then (if q < 15937174 then (if q < 15907612 then (q == 15890863) else (if q < 15925325 then (q == 15907612) else (q == 15925325))) else (if q < 15953925 then (if q < 15937176 then (q == 15937174) else (q == 15937176)) else (if q < 15981021 then (q == 15953925) else (q == 15981021)))) else (if q < 16045292 then (if q < 16031212 then (if q < 16028602 then (q == 15990703) else (q == 16028602)) else (if q < 16041281 then (q == 16031212) else (q == 16041281))) else (if q < 16062718 then (if q < 16059174 then (q == 16045292) else (q == 16059174)) else (if q < 16075528 then (q == 16062718) else (q == 16075528)))))) else (if q < 16463686 then (if q < 16267705 then (if q < 16196978 then (if q < 16091472 then (q == 16088862) else (if q < 16146331 then (q == 16091472) else (q == 16146331))) else (if q < 16224820 then (if q < 16208071 then (q == 16196978) else (q == 16208071)) else (if q < 16263149 then (q == 16224820) else (q == 16263149)))) else (if q < 16374794 then (if q < 16305455 then (if q < 16288706 then (q == 16267705) else (q == 16288706)) else (if q < 16324027 then (q == 16305455) else (q == 16324027))) else (if q < 16408669 then (if q < 16406057 then (q == 16374794) else (q == 16406057)) else (if q < 16458287 then (q == 16408669) else (q == 16458287))))) else (if q < 16563721 then (if q < 16523946 then (if q < 16479724 then (q == 16463686) else (if q < 16500095 then (q == 16479724) else (q == 16500095))) else (if q < 16529090 then (if q < 16526480 then (q == 16523946) else (q == 16526480)) else (if q < 16560355 then (q == 16529090) else (q == 16560355)))) else (if q < 16646812 then (if q < 16624599 then (if q < 16615372 then (q == 16563721) else (q == 16615372)) else (if q < 16637130 then (q == 16624599) else (q == 16637130))) else (if q < 16684711 then (if q < 16657759 then (q == 16646812) else (q == 16657759)) else (if q < 16687321 then (q == 16684711) else (q == 16687321)))))))) else (if q < 17820552 then (if q < 17364874 then (if q < 17069473 then (if q < 16867336 then (if q < 16788816 then (if q < 16704070 then (q == 16701460) else (if q < 16718019 then (q == 16704070) else (q == 16718019))) else (if q < 16829662 then (if q < 16807135 then (q == 16788816) else (q == 16807135)) else (if q < 16839007 then (q == 16829662) else (q == 16839007)))) else (if q < 16920000 then (if q < 16880929 then (q == 16867336) else (if q < 16903251 then (q == 16880929) else (q == 16903251))) else (if q < 16946480 then (if q < 16920002 then (q == 16920000) else (q == 16920002)) else (if q < 16961564 then (q == 16946480) else (q == 16961564))))) else (if q < 17229226 then (if q < 17112408 then (if q < 17071562 then (q == 17069473) else (if q < 17086222 then (q == 17071562) else (q == 17086222))) else (if q < 17181116 then (if q < 17156204 then (q == 17112408) else (q == 17156204)) else (if q < 17197865 then (q == 17181116) else (q == 17197865)))) else (if q < 17271481 then (if q < 17248056 then (if q < 17233782 then (q == 17229226) else (q == 17233782)) else (if q < 17250531 then (q == 17248056) else (q == 17250531))) else (if q < 17313868 then (if q < 17274536 then (q == 17271481) else (q == 17274536)) else (if q < 17330143 then (q == 17313868) else (q == 17330143)))))) else (if q < 17576111 then (if q < 17506772 then (if q < 17476519 then (if q < 17372134 then (q == 17364874) else (if q < 17465554 then (q == 17372134) else (q == 17465554))) else (if q < 17490023 then (if q < 17480611 then (q == 17476519) else (q == 17480611)) else (if q < 17503228 then (q == 17490023) else (q == 17503228)))) else (if q < 17540871 then (if q < 17523445 then (if q < 17507091 then (q == 17506772) else (q == 17507091)) else (if q < 17536779 then (q == 17523445) else (q == 17536779))) else (if q < 17574031 then (if q < 17557282 then (q == 17540871) else (q == 17557282)) else (if q < 17576109 then (q == 17574031) else (q == 17576109))))) else (if q < 17675131 then (if q < 17629638 then (if q < 17612889 then (q == 17576111) else (if q < 17614871 then (q == 17612889) else (q == 17614871))) else (if q < 17667537 then (if q < 17638115 then (q == 17629638) else (q == 17638115)) else (if q < 17670147 then (q == 17667537) else (q == 17670147)))) else (if q < 17742331 then (if q < 17727797 then (if q < 17682071 then (q == 17675131) else (q == 17682071)) else (if q < 17730407 then (q == 17727797) else (q == 17730407))) else (if q < 17819523 then (if q < 17817008 then (q == 17742331) else (q == 17817008)) else (if q < 17819525 then (q == 17819523) else (q == 17819525))))))) else (if q < 18288406 then (if q < 18098610 then (if q < 17948012 then (if q < 17853974 then (if q < 17833757 then (q == 17820552) else (if q < 17836274 then (q == 17833757) else (q == 17836274))) else (if q < 17906640 then (if q < 17904165 then (q == 17853974) else (q == 17904165)) else (if q < 17927641 then (q == 17906640) else (q == 17927641)))) else (if q < 18008272 then (if q < 17957877 then (q == 17948012) else (if q < 17982654 then (q == 17957877) else (q == 17982654))) else (if q < 18063289 then (if q < 18020983 then (q == 18008272) else (q == 18020983)) else (if q < 18081861 then (q == 18063289) else (q == 18081861))))) else (if q < 18162881 then (if q < 18136720 then (if q < 18102621 then (q == 18098610) else (if q < 18132628 then (q == 18102621) else (q == 18132628))) else (if q < 18150054 then (if q < 18149377 then (q == 18136720) else (q == 18149377)) else (if q < 18159337 then (q == 18150054) else (q == 18159337)))) else (if q < 18270980 then (if q < 18237558 then (if q < 18230140 then (q == 18162881) else (q == 18230140)) else (if q < 18254307 then (q == 18237558) else (q == 18254307))) else (if q < 18285747 then (if q < 18284314 then (q == 18270980) else (q == 18284314)) else (if q < 18286924 then (q == 18285747) else (q == 18286924)))))) else (if q < 18569670 then (if q < 18432123 then (if q < 18326256 then (if q < 18291018 then (q == 18288406) else (if q < 18323646 then (q == 18291018) else (q == 18323646))) else (if q < 18406295 then (if q < 18346035 then (q == 18326256) else (q == 18346035)) else (if q < 18425278 then (q == 18406295) else (q == 18425278)))) else (if q < 18492383 then (if q < 18477942 then (if q < 18446070 then (q == 18432123) else (q == 18446070)) else (if q < 18489866 then (q == 18477942) else (q == 18489866))) else (if q < 18519479 then (if q < 18515616 then (q == 18492383) else (q == 18515616)) else (if q < 18567060 then (q == 18519479) else (q == 18567060))))) else (if q < 18719398 then (if q < 18604121 then (if q < 18583809 then (q == 18569670) else (if q < 18586419 then (q == 18583809) else (q == 18586419))) else (if q < 18694459 then (if q < 18638763 then (q == 18604121) else (q == 18638763)) else (if q < 18708408 then (q == 18694459) else (q == 18708408)))) else (if q < 18829396 then (if q < 18755807 then (if q < 18754719 then (q == 18719398) else (q == 18754719)) else (if q < 18820051 then (q == 18755807) else (q == 18820051))) else (if q < 18870242 then (if q < 18846145 then (q == 18829396) else (q == 18846145)) else (if q < 18886991 then (q == 18870242) else (q == 18886991))))))))))) else (if q < 29603147 then (if q < 23968492 then (if q < 21463123 then (if q < 20046240 then (if q < 19594108 then (if q < 19239918 then (if q < 19038553 then (if q < 18987060 then (if q < 18913471 then (q == 18910416) else (if q < 18951145 then (q == 18913471) else (q == 18951145))) else (if q < 19003809 then (if q < 19002144 then (q == 18987060) else (q == 19002144)) else (if q < 19018893 then (q == 19003809) else (q == 19018893)))) else (if q < 19171725 then (if q < 19115454 then (q == 19038553) else (if q < 19153830 then (q == 19115454) else (q == 19153830))) else (if q < 19196217 then (if q < 19175714 then (q == 19171725) else (q == 19175714)) else (if q < 19238445 then (q == 19196217) else (q == 19238445))))) else (if q < 19405794 then (if q < 19281674 then (if q < 19242528 then (q == 19239918) else (if q < 19264925 then (q == 19242528) else (q == 19264925))) else (if q < 19331865 then (if q < 19298705 then (q == 19281674) else (q == 19298705)) else (if q < 19387472 then (q == 19331865) else (q == 19387472)))) else (if q < 19502254 then (if q < 19458458 then (if q < 19455943 then (q == 19405794) else (q == 19455943)) else (if q < 19458460 then (q == 19458458) else (q == 19458460))) else (if q < 19564420 then (if q < 19543100 then (q == 19502254) else (q == 19543100)) else (if q < 19580774 then (q == 19564420) else (q == 19580774)))))) else (if q < 19788989 then (if q < 19715711 then (if q < 19659918 then (if q < 19607254 then (q == 19594108) else (if q < 19624680 then (q == 19607254) else (q == 19624680))) else (if q < 19698680 then (if q < 19685475 then (q == 19659918) else (q == 19685475)) else (if q < 19702224 then (q == 19698680) else (q == 19702224)))) else (if q < 19736323 then (if q < 19720796 then (q == 19715711) else (if q < 19732460 then (q == 19720796) else (q == 19732460))) else (if q < 19771563 then (if q < 19758940 then (q == 19736323) else (q == 19758940)) else (if q < 19786514 then (q == 19771563) else (q == 19786514))))) else (if q < 19963533 then (if q < 19911303 then (if q < 19894554 then (q == 19788989) else (if q < 19903332 then (q == 19894554) else (q == 19903332))) else (if q < 19925859 then (if q < 19923249 then (q == 19911303) else (q == 19923249)) else (if q < 19937783 then (q == 19925859) else (q == 19937783)))) else (if q < 20031726 then (if q < 19987974 then (if q < 19984970 then (q == 19963533) else (q == 19984970)) else (if q < 20014977 then (q == 19987974) else (q == 20014977))) else (if q < 20043581 then (if q < 20041686 then (q == 20031726) else (q == 20041686)) else (if q < 20045230 then (q == 20043581) else (q == 20045230))))))) else (if q < 20687835 then (if q < 20344253 then (if q < 20208605 then (if q < 20153329 then (if q < 20048852 then (q == 20046240) else (if q < 20065601 then (q == 20048852) else (q == 20065601))) else (if q < 20203904 then (if q < 20189957 then (q == 20153329) else (q == 20189957)) else (if q < 20205995 then (q == 20203904) else (q == 20205995)))) else (if q < 20277313 then (if q < 20220529 then (q == 20208605) else (if q < 20250217 then (q == 20220529) else (q == 20250217))) else (if q < 20328309 then (if q < 20294062 then (q == 20277313) else (q == 20294062)) else (if q < 20341643 then (q == 20328309) else (q == 20341643))))) else (if q < 20486470 then (if q < 20372215 then (if q < 20354789 then (q == 20344253) else (if q < 20358333 then (q == 20354789) else (q == 20358333))) else (if q < 20468331 then (if q < 20388569 then (q == 20372215) else (q == 20388569)) else (if q < 20482607 then (q == 20468331) else (q == 20482607)))) else (if q < 20619642 then (if q < 20576808 then (if q < 20521112 then (q == 20486470) else (q == 20521112)) else (if q < 20601747 then (q == 20576808) else (q == 20601747))) else (if q < 20641079 then (if q < 20637068 then (q == 20619642) else (q == 20637068)) else (if q < 20661450 then (q == 20641079) else (q == 20661450)))))) else (if q < 21000362 then (if q < 20813136 then (if q < 20771328 then (if q < 20711068 then (q == 20687835) else (if q < 20721710 then (q == 20711068) else (q == 20721710))) else (if q < 20792765 then (if q < 20776727 then (q == 20771328) else (q == 20776727)) else (if q < 20796387 then (q == 20792765) else (q == 20796387)))) else (if q < 20950171 then (if q < 20903860 then (if q < 20877380 then (q == 20813136) else (q == 20877380)) else (if q < 20937640 then (q == 20903860) else (q == 20937640))) else (if q < 20970800 then (if q < 20954051 then (q == 20950171) else (q == 20954051)) else (if q < 20997752 then (q == 20970800) else (q == 20997752))))) else (if q < 21232917 then (if q < 21163628 then (if q < 21054074 then (q == 21000362) else (if q < 21138716 then (q == 21054074) else (q == 21138716))) else (if q < 21216292 then (if q < 21180377 then (q == 21163628) else (q == 21180377)) else (if q < 21216294 then (q == 21216292) else (q == 21216294)))) else (if q < 21367177 then (if q < 21322254 then (if q < 21233043 then (q == 21232917) else (q == 21233043)) else (if q < 21354646 then (q == 21322254) else (q == 21354646))) else (if q < 21384603 then (if q < 21382514 then (q == 21367177) else (q == 21382514)) else (if q < 21425449 then (q == 21384603) else (q == 21425449)))))))) else (if q < 22586633 then (if q < 21930524 then (if q < 21776903 then (if q < 21626909 then (if q < 21494157 then (if q < 21469245 then (q == 21463123) else (if q < 21489603 then (q == 21469245) else (q == 21489603))) else (if q < 21542267 then (if q < 21533489 then (q == 21494157) else (q == 21533489)) else (if q < 21546823 then (q == 21542267) else (q == 21546823)))) else (if q < 21685175 then (if q < 21653912 then (q == 21626909) else (if q < 21664583 then (q == 21653912) else (q == 21664583))) else (if q < 21742804 then (if q < 21687787 then (q == 21685175) else (q == 21687787)) else (if q < 21776226 then (q == 21742804) else (q == 21776226))))) else (if q < 21828892 then (if q < 21799520 then (if q < 21789560 then (q == 21776903) else (if q < 21793652 then (q == 21789560) else (q == 21793652))) else (if q < 21816269 then (if q < 21803064 then (q == 21799520) else (q == 21803064)) else (if q < 21820132 then (q == 21816269) else (q == 21820132)))) else (if q < 21911163 then (if q < 21870323 then (if q < 21836486 then (q == 21828892) else (q == 21836486)) else (if q < 21889152 then (q == 21870323) else (q == 21889152))) else (if q < 21925930 then (if q < 21916248 then (q == 21911163) else (q == 21916248)) else (if q < 21927912 then (q == 21925930) else (q == 21927912)))))) else (if q < 22261053 then (if q < 22072306 then (if q < 21978363 then (if q < 21963829 then (q == 21930524) else (if q < 21966439 then (q == 21963829) else (q == 21966439))) else (if q < 21983188 then (if q < 21980578 then (q == 21978363) else (q == 21980578)) else (if q < 21995112 then (q == 21983188) else (q == 21995112)))) else (if q < 22210658 then (if q < 22130049 then (if q < 22119232 then (q == 22072306) else (q == 22119232)) else (if q < 22132566 then (q == 22130049) else (q == 22132566))) else (if q < 22240682 then (if q < 22237138 then (q == 22210658) else (q == 22237138)) else (if q < 22244304 then (q == 22240682) else (q == 22244304))))) else (if q < 22435322 then (if q < 22394902 then (if q < 22270918 then (q == 22261053) else (if q < 22334642 then (q == 22270918) else (q == 22334642))) else (if q < 22412118 then (if q < 22398913 then (q == 22394902) else (q == 22398913)) else (if q < 22415662 then (q == 22412118) else (q == 22415662)))) else (if q < 22501991 then (if q < 22449761 then (if q < 22445669 then (q == 22435322) else (q == 22445669)) else (if q < 22472378 then (q == 22449761) else (q == 22472378))) else (if q < 22550599 then (if q < 22543799 then (q == 22501991) else (q == 22543799)) else (if q < 22584021 then (q == 22550599) else (q == 22584021))))))) else (if q < 23249526 then (if q < 22866767 then (if q < 22728415 then (if q < 22639297 then (if q < 22604059 then (q == 22586633) else (if q < 22636687 then (q == 22604059) else (q == 22636687))) else (if q < 22676971 then (if q < 22659076 then (q == 22639297) else (q == 22659076)) else (if q < 22678059 then (q == 22676971) else (q == 22678059)))) else (if q < 22802563 then (if q < 22738319 then (q == 22728415) else (if q < 22745164 then (q == 22738319) else (q == 22745164))) else (if q < 22828657 then (if q < 22811908 then (q == 22802563) else (q == 22811908)) else (if q < 22832520 then (q == 22828657) else (q == 22832520))))) else (if q < 23021065 then (if q < 22917162 then (if q < 22880101 then (q == 22866767) else (if q < 22882711 then (q == 22880101) else (q == 22882711))) else (if q < 22990751 then (if q < 22961189 then (q == 22917162) else (q == 22961189)) else (if q < 23007500 then (q == 22990751) else (q == 23007500)))) else (if q < 23183283 then (if q < 23133092 then (if q < 23021449 then (q == 23021065) else (q == 23021449)) else (if q < 23142437 then (q == 23133092) else (q == 23142437))) else (if q < 23220957 then (if q < 23199908 then (q == 23183283) else (q == 23199908)) else (if q < 23247437 then (q == 23220957) else (q == 23247437)))))) else (if q < 23551486 then (if q < 23415838 then (if q < 23315185 then (if q < 23264186 then (q == 23249526) else (if q < 23300101 then (q == 23264186) else (q == 23300101))) else (if q < 23351594 then (if q < 23334168 then (q == 23315185) else (q == 23334168)) else (if q < 23411746 then (q == 23351594) else (q == 23411746)))) else (if q < 23484766 then (if q < 23428495 then (if q < 23424506 then (q == 23415838) else (q == 23424506)) else (if q < 23438455 then (q == 23428495) else (q == 23438455))) else (if q < 23546932 then (if q < 23509258 then (q == 23484766) else (q == 23509258)) else (if q < 23550098 then (q == 23546932) else (q == 23550098))))) else (if q < 23771501 then (if q < 23658575 then (if q < 23577966 then (q == 23551486) else (if q < 23617298 then (q == 23577966) else (q == 23617298))) else (if q < 23718835 then (if q < 23711241 then (q == 23658575) else (q == 23711241)) else (if q < 23768984 then (q == 23718835) else (q == 23768984)))) else (if q < 23877461 then (if q < 23860712 then (if q < 23860035 then (q == 23771501) else (q == 23860035)) else (if q < 23877066 then (q == 23860712) else (q == 23877066))) else (if q < 23893815 then (if q < 23883239 then (q == 23877461) else (q == 23883239)) else (if q < 23920295 then (q == 23893815) else (q == 23920295))))))))) else (if q < 26647683 then (if q < 25304766 then (if q < 24590354 then (if q < 24298011 then (if q < 24084604 then (if q < 23998516 then (if q < 23973577 then (q == 23968492) else (if q < 23994972 then (q == 23973577) else (q == 23994972))) else (if q < 24028752 then (if q < 24011721 then (q == 23998516) else (q == 24011721)) else (if q < 24033837 then (q == 24028752) else (q == 24033837)))) else (if q < 24259825 then (if q < 24203041 then (q == 24084604) else (if q < 24207595 then (q == 24203041) else (q == 24207595))) else (if q < 24281262 then (if q < 24276574 then (q == 24259825) else (q == 24276574)) else (if q < 24294467 then (q == 24281262) else (q == 24294467))))) else (if q < 24450843 then (if q < 24328018 then (if q < 24301633 then (q == 24298011) else (if q < 24314684 then (q == 24301633) else (q == 24314684))) else (if q < 24361893 then (if q < 24354727 then (q == 24328018) else (q == 24354727)) else (if q < 24367350 then (q == 24361893) else (q == 24367350)))) else (if q < 24519036 then (if q < 24468982 then (if q < 24466370 then (q == 24450843) else (q == 24466370)) else (if q < 24502998 then (q == 24468982) else (q == 24502998))) else (if q < 24533570 then (if q < 24521646 then (q == 24519036) else (q == 24521646)) else (if q < 24559320 then (q == 24533570) else (q == 24559320)))))) else (if q < 24889849 then (if q < 24778899 then (if q < 24641350 then (if q < 24624601 then (q == 24590354) else (if q < 24629686 then (q == 24624601) else (q == 24629686))) else (if q < 24667830 then (if q < 24643962 then (q == 24641350) else (q == 24643962)) else (if q < 24728708 then (q == 24667830) else (q == 24728708)))) else (if q < 24859892 then (if q < 24795648 then (if q < 24781372 then (q == 24778899) else (q == 24781372)) else (if q < 24799511 then (q == 24795648) else (q == 24799511))) else (if q < 24873100 then (if q < 24872423 then (q == 24859892) else (q == 24872423)) else (if q < 24886372 then (q == 24873100) else (q == 24886372))))) else (if q < 25024109 then (if q < 24954120 then (if q < 24932683 then (q == 24889849) else (if q < 24950576 then (q == 24932683) else (q == 24950576))) else (if q < 24974491 then (if q < 24957742 then (q == 24954120) else (q == 24957742)) else (if q < 25007360 then (q == 24974491) else (q == 25007360)))) else (if q < 25215429 then (if q < 25173672 then (if q < 25109428 then (q == 25024109) else (q == 25109428)) else (if q < 25190421 then (q == 25173672) else (q == 25190421))) else (if q < 25216901 then (if q < 25216517 then (q == 25215429) else (q == 25216517)) else (if q < 25267092 then (q == 25216901) else (q == 25267092))))))) else (if q < 26052301 then (if q < 25635295 then (if q < 25476669 then (if q < 25391497 then (if q < 25306855 then (q == 25304766) else (if q < 25367115 then (q == 25306855) else (q == 25367115))) else (if q < 25451757 then (if q < 25416409 then (q == 25391497) else (q == 25416409)) else (if q < 25469075 then (q == 25451757) else (q == 25469075)))) else (if q < 25529335 then (if q < 25499647 then (q == 25476669) else (if q < 25516001 then (q == 25499647) else (q == 25516001))) else (if q < 25607427 then (if q < 25545958 then (q == 25529335) else (q == 25545958)) else (if q < 25633907 then (q == 25607427) else (q == 25633907))))) else (if q < 25846530 then (if q < 25742384 then (if q < 25667687 then (q == 25635295) else (if q < 25680218 then (q == 25667687) else (q == 25680218))) else (if q < 25776164 then (if q < 25759415 then (q == 25742384) else (q == 25759415)) else (if q < 25802644 then (q == 25776164) else (q == 25802644)))) else (if q < 25962964 then (if q < 25940568 then (if q < 25898760 then (q == 25846530) else (q == 25898760)) else (if q < 25960875 then (q == 25940568) else (q == 25960875))) else (if q < 25977624 then (if q < 25966953 then (q == 25962964) else (q == 25966953)) else (if q < 26000828 then (q == 25977624) else (q == 26000828)))))) else (if q < 26291404 then (if q < 26141933 then (if q < 26089267 then (if q < 26055845 then (q == 26052301) else (if q < 26072518 then (q == 26055845) else (q == 26072518))) else (if q < 26112561 then (if q < 26089944 then (q == 26089267) else (q == 26089944)) else (if q < 26125184 then (q == 26112561) else (q == 26125184)))) else (if q < 26243565 then (if q < 26226816 then (if q < 26224204 then (q == 26141933) else (q == 26224204)) else (if q < 26229289 then (q == 26226816) else (q == 26229289))) else (if q < 26276870 then (if q < 26263536 then (q == 26243565) else (q == 26263536)) else (if q < 26279480 then (q == 26276870) else (q == 26279480))))) else (if q < 26506950 then (if q < 26385347 then (if q < 26317154 then (q == 26291404) else (if q < 26372013 then (q == 26317154) else (q == 26372013))) else (if q < 26417834 then (if q < 26398493 then (q == 26385347) else (q == 26398493)) else (if q < 26432273 then (q == 26417834) else (q == 26432273)))) else (if q < 26550179 then (if q < 26523699 then (if q < 26512035 then (q == 26506950) else (q == 26512035)) else (if q < 26526311 then (q == 26523699) else (q == 26526311))) else (if q < 26596677 then (if q < 26557345 then (q == 26550179) else (q == 26557345)) else (if q < 26646295 then (q == 26596677) else (q == 26646295)))))))) else (if q < 28156327 then (if q < 27398350 then (if q < 26974351 then (if q < 26815032 then (if q < 26725159 then (if q < 26708410 then (q == 26647683) else (if q < 26711954 then (q == 26708410) else (q == 26711954))) else (if q < 26754772 then (if q < 26748363 then (q == 26725159) else (q == 26748363)) else (if q < 26786037 then (q == 26754772) else (q == 26786037)))) else (if q < 26856840 then (if q < 26839414 then (q == 26815032) else (if q < 26840091 then (q == 26839414) else (q == 26840091))) else (if q < 26943701 then (if q < 26899674 then (q == 26856840) else (q == 26899674)) else (if q < 26973263 then (q == 26943701) else (q == 26973263))))) else (if q < 27124949 then (if q < 27041456 then (if q < 26990012 then (q == 26974351) else (if q < 26991100 then (q == 26990012) else (q == 26991100))) else (if q < 27064689 then (if q < 27055344 then (q == 27041456) else (q == 27055344)) else (if q < 27115604 then (q == 27064689) else (q == 27115604)))) else (if q < 27273846 then (if q < 27182420 then (if q < 27179808 then (q == 27124949) else (q == 27179808)) else (if q < 27257481 then (q == 27182420) else (q == 27257481))) else (if q < 27303792 then (if q < 27274230 then (q == 27273846) else (q == 27274230)) else (if q < 27334106 then (q == 27303792) else (q == 27334106)))))) else (if q < 27737547 then (if q < 27562567 then (if q < 27500218 then (if q < 27410881 then (q == 27398350) else (if q < 27442146 then (q == 27410881) else (q == 27442146))) else (if q < 27533998 then (if q < 27512949 then (q == 27500218) else (q == 27512949)) else (if q < 27560478 then (q == 27533998) else (q == 27560478)))) else (if q < 27711453 then (if q < 27647209 then (if q < 27599810 then (q == 27562567) else (q == 27599810)) else (if q < 27691236 then (q == 27647209) else (q == 27691236))) else (if q < 27724787 then (if q < 27720798 then (q == 27711453) else (q == 27720798)) else (if q < 27728879 then (q == 27724787) else (q == 27728879))))) else (if q < 27930339 then (if q < 27859973 then (if q < 27751496 then (q == 27737547) else (if q < 27843224 then (q == 27751496) else (q == 27843224))) else (if q < 27865751 then (if q < 27863139 then (q == 27859973) else (q == 27863139)) else (if q < 27929955 then (q == 27865751) else (q == 27929955)))) else (if q < 28007533 then (if q < 27956089 then (if q < 27954867 then (q == 27930339) else (q == 27954867)) else (if q < 27971616 then (q == 27956089) else (q == 27971616))) else (if q < 28129847 then (if q < 28024282 then (q == 28007533) else (q == 28024282)) else (if q < 28145885 then (q == 28129847) else (q == 28145885))))))) else (if q < 28855612 then (if q < 28512606 then (if q < 28281533 then (if q < 28190107 then (if q < 28173076 then (q == 28156327) else (if q < 28173753 then (q == 28173076) else (q == 28173753))) else (if q < 28233954 then (if q < 28196280 then (q == 28190107) else (q == 28196280)) else (if q < 28269869 then (q == 28233954) else (q == 28269869)))) else (if q < 28308013 then (if q < 28284145 then (q == 28281533) else (if q < 28286618 then (q == 28284145) else (q == 28286618))) else (if q < 28455822 then (if q < 28347345 then (q == 28308013) else (q == 28347345)) else (if q < 28479026 then (q == 28455822) else (q == 28479026))))) else (if q < 28613286 then (if q < 28590759 then (if q < 28516082 then (q == 28512606) else (if q < 28572866 then (q == 28516082) else (q == 28572866))) else (if q < 28607508 then (if q < 28594303 then (q == 28590759) else (q == 28594303)) else (if q < 28612198 then (q == 28607508) else (q == 28612198)))) else (if q < 28703624 then (if q < 28627725 then (if q < 28614674 then (q == 28613286) else (q == 28614674)) else (if q < 28680391 then (q == 28627725) else (q == 28680391))) else (if q < 28763884 then (if q < 28721763 then (q == 28703624) else (q == 28721763)) else (if q < 28782023 then (q == 28763884) else (q == 28782023)))))) else (if q < 29185464 then (if q < 28981489 then (if q < 28937642 then (if q < 28872361 then (q == 28855612) else (if q < 28890063 then (q == 28872361) else (q == 28890063))) else (if q < 28942727 then (if q < 28940254 then (q == 28937642) else (q == 28940254)) else (if q < 28957003 then (q == 28942727) else (q == 28957003)))) else (if q < 29139153 then (if q < 29041749 then (if q < 29031680 then (q == 28981489) else (q == 29031680)) else (if q < 29091940 then (q == 29041749) else (q == 29091940))) else (if q < 29168715 then (if q < 29156184 then (q == 29139153) else (q == 29156184)) else (if q < 29172933 then (q == 29168715) else (q == 29172933))))) else (if q < 29359733 then (if q < 29263617 then (if q < 29186141 then (q == 29185464) else (if q < 29199413 then (q == 29186141) else (q == 29199413))) else (if q < 29320401 then (if q < 29270783 then (q == 29263617) else (q == 29270783)) else (if q < 29324495 then (q == 29320401) else (q == 29324495)))) else (if q < 29486713 then (if q < 29468210 then (if q < 29377872 then (q == 29359733) else (q == 29377872)) else (if q < 29482159 then (q == 29468210) else (q == 29482159))) else (if q < 29529558 then (if q < 29528470 then (q == 29486713) else (q == 29528470)) else (if q < 29593802 then (q == 29529558) else (q == 29593802)))))))))) else (if q < 37260293 then (if q < 32925239 then (if q < 31153132 then (if q < 30385559 then (if q < 29923080 then (if q < 29768782 then (if q < 29637598 then (if q < 29617807 then (q == 29603147) else (if q < 29619896 then (q == 29617807) else (q == 29619896))) else (if q < 29704538 then (if q < 29687789 then (q == 29637598) else (q == 29687789)) else (if q < 29729450 then (q == 29704538) else (q == 29729450)))) else (if q < 29812688 then (if q < 29782116 then (q == 29768782) else (if q < 29795262 then (q == 29782116) else (q == 29795262))) else (if q < 29903719 then (if q < 29829042 then (q == 29812688) else (q == 29829042)) else (if q < 29920468 then (q == 29903719) else (q == 29920468))))) else (if q < 30211801 then (if q < 30038676 then (if q < 29946948 then (q == 29923080) else (if q < 30012196 then (q == 29946948) else (q == 30012196))) else (if q < 30072456 then (if q < 30055425 then (q == 30038676) else (q == 30055425)) else (if q < 30151541 then (q == 30072456) else (q == 30151541)))) else (if q < 30253609 then (if q < 30229694 then (if q < 30213656 then (q == 30211801) else (q == 30213656)) else (if q < 30236860 then (q == 30229694) else (q == 30236860))) else (if q < 30276005 then (if q < 30273916 then (q == 30253609) else (q == 30273916)) else (if q < 30365342 then (q == 30276005) else (q == 30365342)))))) else (if q < 30807650 then (if q < 30630195 then (if q < 30494547 then (if q < 30438225 then (q == 30385559) else (if q < 30479597 then (q == 30438225) else (q == 30479597))) else (if q < 30576577 then (if q < 30539857 then (q == 30494547) else (q == 30539857)) else (if q < 30579189 then (q == 30576577) else (q == 30579189)))) else (if q < 30685054 then (if q < 30668305 then (q == 30630195) else (if q < 30670615 then (q == 30668305) else (q == 30670615))) else (if q < 30730875 then (if q < 30711534 then (q == 30685054) else (q == 30711534)) else (if q < 30772412 then (q == 30730875) else (q == 30772412))))) else (if q < 30959336 then (if q < 30825076 then (if q < 30819991 then (q == 30807650) else (if q < 30822603 then (q == 30819991) else (q == 30822603))) else (if q < 30909718 then (if q < 30839352 then (q == 30825076) else (q == 30839352)) else (if q < 30947392 then (q == 30909718) else (q == 30947392)))) else (if q < 31082329 then (if q < 31051064 then (if q < 31021451 then (q == 30959336) else (q == 31021451)) else (if q < 31067813 then (q == 31051064) else (q == 31067813))) else (if q < 31135706 then (if q < 31099078 then (q == 31082329) else (q == 31099078)) else (if q < 31152455 then (q == 31135706) else (q == 31152455))))))) else (if q < 32033839 then (if q < 31570138 then (if q < 31326724 then (if q < 31242082 then (if q < 31226044 then (q == 31153132) else (if q < 31239993 then (q == 31226044) else (q == 31239993))) else (if q < 31286304 then (if q < 31256742 then (q == 31242082) else (q == 31256742)) else (if q < 31287392 then (q == 31286304) else (q == 31287392)))) else (if q < 31377730 then (if q < 31351636 then (q == 31326724) else (if q < 31368385 then (q == 31351636) else (q == 31368385))) else (if q < 31495461 then (if q < 31435201 then (q == 31377730) else (q == 31435201)) else (if q < 31519947 then (q == 31495461) else (q == 31519947))))) else (if q < 31723922 then (if q < 31651131 then (if q < 31570522 then (q == 31570138) else (if q < 31586887 then (q == 31570522) else (q == 31586887))) else (if q < 31694927 then (if q < 31677611 then (q == 31651131) else (q == 31677611)) else (if q < 31711391 then (q == 31694927) else (q == 31711391)))) else (if q < 31912851 then (if q < 31813259 then (if q < 31755187 then (q == 31723922) else (q == 31755187)) else (if q < 31852591 then (q == 31813259) else (q == 31852591))) else (if q < 32004277 then (if q < 31987528 then (q == 31912851) else (q == 31987528)) else (if q < 32024494 then (q == 32004277) else (q == 32024494)))))) else (if q < 32530246 then (if q < 32267908 then (if q < 32156265 then (if q < 32096005 then (q == 32033839) else (if q < 32118532 then (q == 32096005) else (q == 32118532))) else (if q < 32242996 then (if q < 32178792 then (q == 32156265) else (q == 32178792)) else (if q < 32252381 then (q == 32242996) else (q == 32252381)))) else (if q < 32442888 then (if q < 32307240 then (if q < 32269130 then (q == 32267908) else (q == 32269130)) else (if q < 32320574 then (q == 32307240) else (q == 32320574))) else (if q < 32461538 then (if q < 32458926 then (q == 32442888) else (q == 32458926)) else (if q < 32469368 then (q == 32461538) else (q == 32469368))))) else (if q < 32752114 then (if q < 32597186 then (if q < 32546995 then (q == 32530246) else (if q < 32582910 then (q == 32546995) else (q == 32582910))) else (if q < 32689999 then (if q < 32660386 then (q == 32597186) else (q == 32660386)) else (if q < 32721264 then (q == 32689999) else (q == 32721264)))) else (if q < 32825647 then (if q < 32774641 then (if q < 32768863 then (q == 32752114) else (q == 32768863)) else (if q < 32792067 then (q == 32774641) else (q == 32792067))) else (if q < 32864979 then (if q < 32829741 then (q == 32825647) else (q == 32829741)) else (if q < 32903800 then (q == 32864979) else (q == 32903800)))))))) else (if q < 34916716 then (if q < 33764502 then (if q < 33277781 then (if q < 33108393 then (if q < 32999916 then (if q < 32926327 then (q == 32925239) else (if q < 32964001 then (q == 32926327) else (q == 32964001))) else (if q < 33018055 then (if q < 33016665 then (q == 32999916) else (q == 33016665)) else (if q < 33034804 then (q == 33018055) else (q == 33034804)))) else (if q < 33193035 then (if q < 33142844 then (q == 33108393) else (if q < 33168653 then (q == 33142844) else (q == 33168653))) else (if q < 33209073 then (if q < 33203104 then (q == 33193035) else (q == 33203104)) else (if q < 33253295 then (q == 33209073) else (q == 33253295))))) else (if q < 33481756 then (if q < 33408965 then (if q < 33294530 then (q == 33277781) else (if q < 33344721 then (q == 33294530) else (q == 33344721))) else (if q < 33452194 then (if q < 33435445 then (q == 33408965) else (q == 33435445)) else (if q < 33469225 then (q == 33452194) else (q == 33469225)))) else (if q < 33637536 then (if q < 33577276 then (if q < 33485850 then (q == 33481756) else (q == 33485850)) else (if q < 33620110 then (q == 33577276) else (q == 33620110))) else (if q < 33690913 then (if q < 33672774 then (q == 33637536) else (q == 33672774)) else (if q < 33734940 then (q == 33690913) else (q == 33734940)))))) else (if q < 34325237 then (if q < 34065074 then (if q < 33906843 then (if q < 33781251 then (q == 33764502) else (if q < 33795200 then (q == 33781251) else (q == 33795200))) else (if q < 33950639 then (if q < 33916188 then (q == 33906843) else (q == 33916188)) else (if q < 34000830 then (q == 33950639) else (q == 34000830)))) else (if q < 34216760 then (if q < 34108303 then (if q < 34081823 then (q == 34065074) else (q == 34081823)) else (if q < 34169181 then (q == 34108303) else (q == 34169181))) else (if q < 34233385 then (if q < 34219372 then (q == 34216760) else (q == 34219372)) else (if q < 34236121 then (q == 34233385) else (q == 34236121))))) else (if q < 34549901 then (if q < 34447833 then (if q < 34351717 then (q == 34325237) else (if q < 34391049 then (q == 34351717) else (q == 34391049))) else (if q < 34526697 then (if q < 34464582 then (q == 34447833) else (q == 34464582)) else (if q < 34542735 then (q == 34526697) else (q == 34542735)))) else (if q < 34792638 then (if q < 34656990 then (if q < 34587575 then (q == 34549901) else (q == 34587575)) else (if q < 34747328 then (q == 34656990) else (q == 34747328))) else (if q < 34831970 then (if q < 34807588 then (q == 34792638) else (q == 34807588)) else (if q < 34892230 then (q == 34831970) else (q == 34892230))))))) else (if q < 35947423 then (if q < 35403437 then (if q < 35120691 then (if q < 34983656 then (if q < 34966907 then (q == 34916716) else (if q < 34981346 then (q == 34966907) else (q == 34981346))) else (if q < 35075384 then (if q < 35025193 then (q == 34983656) else (q == 35025193)) else (if q < 35085453 then (q == 35075384) else (q == 35085453)))) else (if q < 35260433 then (if q < 35135644 then (q == 35120691) else (if q < 35243684 then (q == 35135644) else (q == 35243684))) else (if q < 35364105 then (if q < 35335110 then (q == 35260433) else (q == 35335110)) else (if q < 35395370 then (q == 35364105) else (q == 35395370))))) else (if q < 35639765 then (if q < 35502459 then (if q < 35448747 then (q == 35403437) else (if q < 35492774 then (q == 35448747) else (q == 35492774))) else (if q < 35553034 then (if q < 35539085 then (q == 35502459) else (q == 35539085)) else (if q < 35555123 then (q == 35553034) else (q == 35555123)))) else (if q < 35731493 then (if q < 35677439 then (if q < 35664677 then (q == 35639765) else (q == 35664677)) else (if q < 35681302 then (q == 35677439) else (q == 35681302))) else (if q < 35832988 then (if q < 35748242 then (q == 35731493) else (q == 35748242)) else (if q < 35883179 then (q == 35832988) else (q == 35883179)))))) else (if q < 36714319 then (if q < 36226510 then (if q < 35991219 then (if q < 35964172 then (q == 35947423) else (if q < 35990652 then (q == 35964172) else (q == 35990652))) else (if q < 36148883 then (if q < 36007968 then (q == 35991219) else (q == 36007968)) else (if q < 36165632 then (q == 36148883) else (q == 36165632)))) else (if q < 36431573 then (if q < 36409046 then (if q < 36300569 then (q == 36226510) else (q == 36300569)) else (if q < 36414824 then (q == 36409046) else (q == 36414824))) else (if q < 36565422 then (if q < 36505162 then (q == 36431573) else (q == 36505162)) else (if q < 36620281 then (q == 36565422) else (q == 36620281))))) else (if q < 37034305 then (if q < 36843287 then (if q < 36774579 then (q == 36714319) else (if q < 36783027 then (q == 36774579) else (q == 36783027))) else (if q < 36974045 then (if q < 36882619 then (q == 36843287) else (q == 36882619)) else (if q < 37003040 then (q == 36974045) else (q == 37003040)))) else (if q < 37126033 then (if q < 37087682 then (if q < 37065155 then (q == 37034305) else (q == 37065155)) else (if q < 37125356 then (q == 37087682) else (q == 37125356))) else (if q < 37161271 then (if q < 37142782 then (q == 37126033) else (q == 37142782)) else (if q < 37178020 then (q == 37161271) else (q == 37178020))))))))) else (if q < 43630663 then (if q < 39990480 then (if q < 38532413 then (if q < 37738631 then (if q < 37455885 then (if q < 37331096 then (if q < 37277042 then (q == 37260293) else (if q < 37312957 then (q == 37277042) else (q == 37312957))) else (if q < 37421434 then (if q < 37370428 then (q == 37331096) else (q == 37370428)) else (if q < 37439136 then (q == 37421434) else (q == 37439136)))) else (if q < 37559788 then (if q < 37506076 then (q == 37455885) else (if q < 37522114 then (q == 37506076) else (q == 37522114))) else (if q < 37630154 then (if q < 37590822 then (q == 37559788) else (q == 37590822)) else (if q < 37722006 then (q == 37630154) else (q == 37722006))))) else (if q < 38031232 then (if q < 37872891 then (if q < 37748486 then (q == 37738631) else (if q < 37798891 then (q == 37748486) else (q == 37798891))) else (if q < 37890317 then (if q < 37873568 then (q == 37872891) else (q == 37873568)) else (if q < 37933151 then (q == 37890317) else (q == 37933151)))) else (if q < 38378115 then (if q < 38077543 then (if q < 38047981 then (q == 38031232) else (q == 38047981)) else (if q < 38215897 then (q == 38077543) else (q == 38215897))) else (if q < 38472153 then (if q < 38421962 then (q == 38378115) else (q == 38421962)) else (if q < 38482222 then (q == 38472153) else (q == 38482222)))))) else (if q < 39279948 then (if q < 38970031 then (if q < 38760874 then (if q < 38546426 then (q == 38532413) else (if q < 38704090 then (q == 38546426) else (q == 38704090))) else (if q < 38899228 then (if q < 38764968 then (q == 38760874) else (q == 38764968)) else (if q < 38900616 then (q == 38899228) else (q == 38900616)))) else (if q < 39078071 then (if q < 39043620 then (if q < 39007705 then (q == 38970031) else (q == 39007705)) else (if q < 39060369 then (q == 39043620) else (q == 39060369))) else (if q < 39145011 then (if q < 39128262 then (q == 39078071) else (q == 39128262)) else (if q < 39229757 then (q == 39145011) else (q == 39229757))))) else (if q < 39556725 then (if q < 39338234 then (if q < 39317622 then (q == 39279948) else (if q < 39321485 then (q == 39317622) else (q == 39321485))) else (if q < 39496465 then (if q < 39388425 then (q == 39338234) else (q == 39388425)) else (if q < 39512503 then (q == 39496465) else (q == 39512503)))) else (if q < 39755240 then (if q < 39663814 then (if q < 39648151 then (q == 39556725) else (q == 39648151)) else (if q < 39716478 then (q == 39663814) else (q == 39716478))) else (if q < 39815500 then (if q < 39805815 then (q == 39755240) else (q == 39805815)) else (if q < 39973731 then (q == 39815500) else (q == 39973731))))))) else (if q < 41683469 then (if q < 41010611 then (if q < 40522802 then (if q < 40260464 then (if q < 39994343 then (q == 39990480) else (if q < 40044534 then (q == 39994343) else (q == 40044534))) else (if q < 40411349 then (if q < 40304260 then (q == 40260464) else (q == 40304260)) else (if q < 40461924 then (q == 40411349) else (q == 40461924)))) else (if q < 40765539 then (if q < 40539551 then (q == 40522802) else (if q < 40727865 then (q == 40539551) else (q == 40727865))) else (if q < 40956557 then (if q < 40818203 then (q == 40765539) else (q == 40818203)) else (if q < 40960420 then (q == 40956557) else (q == 40960420))))) else (if q < 41378814 then (if q < 41135400 then (if q < 41027360 then (q == 41010611) else (if q < 41096068 then (q == 41027360) else (q == 41096068))) else (if q < 41270337 then (if q < 41195660 then (q == 41135400) else (q == 41195660)) else (if q < 41287086 then (q == 41270337) else (q == 41287086)))) else (if q < 41474312 then (if q < 41438397 then (if q < 41421648 then (q == 41378814) else (q == 41421648)) else (if q < 41439074 then (q == 41438397) else (q == 41439074))) else (if q < 41573334 then (if q < 41513074 then (q == 41474312) else (q == 41513074)) else (if q < 41612666 then (q == 41573334) else (q == 41612666)))))) else (if q < 42718254 then (if q < 42051672 then (if q < 41856080 then (if q < 41721143 then (q == 41683469) else (if q < 41752177 then (q == 41721143) else (q == 41752177))) else (if q < 41943195 then (if q < 41872829 then (q == 41856080) else (q == 41872829)) else (if q < 42034923 then (q == 41943195) else (q == 42034923)))) else (if q < 42344273 then (if q < 42185932 then (if q < 42169183 then (q == 42051672) else (q == 42169183)) else (if q < 42186609 then (q == 42185932) else (q == 42186609))) else (if q < 42468678 then (if q < 42404474 then (q == 42344273) else (q == 42404474)) else (if q < 42528938 then (q == 42468678) else (q == 42528938))))) else (if q < 43212269 then (if q < 43017749 then (if q < 42735003 then (q == 42718254) else (if q < 42785194 then (q == 42735003) else (q == 42785194))) else (if q < 43078009 then (if q < 43060583 then (q == 43017749) else (q == 43060583)) else (if q < 43152009 then (q == 43078009) else (q == 43152009)))) else (if q < 43391112 then (if q < 43320746 then (if q < 43303997 then (q == 43212269) else (q == 43303997)) else (if q < 43356661 then (q == 43320746) else (q == 43356661))) else (if q < 43478977 then (if q < 43441303 then (q == 43391112) else (q == 43441303)) else (if q < 43495015 then (q == 43478977) else (q == 43495015)))))))) else (if q < 48212887 then (if q < 45734689 then (if q < 44835843 then (if q < 43976855 then (if q < 43808118 then (if q < 43634526 then (q == 43630663) else (if q < 43673858 then (q == 43634526) else (q == 43673858))) else (if q < 43825544 then (if q < 43809506 then (q == 43808118) else (q == 43809506)) else (if q < 43916595 then (q == 43825544) else (q == 43916595)))) else (if q < 44226512 then (if q < 44051532 then (q == 43976855) else (if q < 44068281 then (q == 44051532) else (q == 44068281))) else (if q < 44724390 then (if q < 44286772 then (q == 44226512) else (q == 44286772)) else (if q < 44775583 then (q == 44724390) else (q == 44775583))))) else (if q < 45323652 then (if q < 45117912 then (if q < 44942932 then (q == 44835843) else (if q < 45078580 then (q == 44942932) else (q == 45078580))) else (if q < 45269598 then (if q < 45252849 then (q == 45117912) else (q == 45252849)) else (if q < 45273461 then (q == 45269598) else (q == 45273461)))) else (if q < 45583378 then (if q < 45431692 then (if q < 45361326 then (q == 45323652) else (q == 45361326)) else (if q < 45448441 then (q == 45431692) else (q == 45448441))) else (if q < 45690467 then (if q < 45674429 then (q == 45583378) else (q == 45674429)) else (if q < 45691855 then (q == 45690467) else (q == 45691855)))))) else (if q < 47031295 then (if q < 46169121 then (if q < 45925707 then (if q < 45826115 then (q == 45734689) else (if q < 45865447 then (q == 45826115) else (q == 45865447))) else (if q < 46034184 then (if q < 46017435 then (q == 45925707) else (q == 46017435)) else (if q < 46108861 then (q == 46034184) else (q == 46108861)))) else (if q < 46717515 then (if q < 46482224 then (if q < 46347964 then (q == 46169121) else (q == 46347964)) else (if q < 46700766 then (q == 46482224) else (q == 46700766))) else (if q < 46781719 then (if q < 46764970 then (q == 46717515) else (q == 46764970)) else (if q < 47000261 then (q == 46781719) else (q == 47000261))))) else (if q < 47556778 then (if q < 47330790 then (if q < 47313364 then (q == 47031295) else (if q < 47314041 then (q == 47313364) else (q == 47314041))) else (if q < 47448301 then (if q < 47373624 then (q == 47330790) else (q == 47373624)) else (if q < 47465050 then (q == 47448301) else (q == 47465050)))) else (if q < 47792018 then (if q < 47656370 then (if q < 47617038 then (q == 47556778) else (q == 47617038)) else (if q < 47747796 then (q == 47656370) else (q == 47747796))) else (if q < 47986899 then (if q < 47808056 then (q == 47792018) else (q == 47808056)) else (if q < 48121159 then (q == 47986899) else (q == 48121159))))))) else (if q < 51626405 then (if q < 49744733 then (if q < 49195713 then (if q < 48403905 then (if q < 48229636 then (q == 48212887) else (if q < 48364573 then (q == 48229636) else (q == 48364573))) else (if q < 48758095 then (if q < 48539553 then (q == 48403905) else (q == 48539553)) else (if q < 49088624 then (q == 48758095) else (q == 49088624)))) else (if q < 49430953 then (if q < 49255973 then (q == 49195713) else (if q < 49414204 then (q == 49255973) else (q == 49414204))) else (if q < 49565890 then (if q < 49505630 then (q == 49430953) else (q == 49505630)) else (if q < 49674367 then (q == 49565890) else (q == 49674367))))) else (if q < 50330476 then (if q < 50003508 then (if q < 49851822 then (q == 49744733) else (if q < 49987470 then (q == 49851822) else (q == 49987470))) else (if q < 50178488 then (if q < 50161739 then (q == 50003508) else (q == 50161739)) else (if q < 50270216 then (q == 50178488) else (q == 50270216)))) else (if q < 51078011 then (if q < 50953547 then (if q < 50421902 then (q == 50330476) else (q == 50421902)) else (if q < 51013807 then (q == 50953547) else (q == 51013807))) else (if q < 51313302 then (if q < 51296553 then (q == 51078011) else (q == 51296553)) else (if q < 51609656 then (q == 51313302) else (q == 51609656)))))) else (if q < 53818671 then (if q < 52060837 then (if q < 51869819 then (if q < 51627082 then (q == 51626405) else (if q < 51761342 then (q == 51627082) else (q == 51761342))) else (if q < 51969411 then (if q < 51909151 then (q == 51869819) else (q == 51909151)) else (if q < 52044088 then (q == 51969411) else (q == 52044088)))) else (if q < 53492005 then (if q < 52716946 then (if q < 52525928 then (q == 52060837) else (q == 52525928)) else (if q < 53071136 then (q == 52716946) else (q == 53071136))) else (if q < 53666985 then (if q < 53508754 then (q == 53492005) else (q == 53508754)) else (if q < 53727245 then (q == 53666985) else (q == 53727245))))) else (if q < 55922697 then (if q < 54583257 then (if q < 54164863 then (q == 53818671) else (if q < 54474780 then (q == 54164863) else (q == 54474780))) else (if q < 55549334 then (if q < 55266588 then (q == 54583257) else (q == 55266588)) else (if q < 55609594 then (q == 55549334) else (q == 55609594)))) else (if q < 57805046 then (if q < 56222192 then (if q < 56205443 then (q == 55922697) else (q == 56205443)) else (if q < 56357129 then (q == 56222192) else (q == 56357129))) else (if q < 59862375 then (if q < 57980026 then (q == 57805046) else (q == 57980026)) else (if q < 60518484 then (q == 59862375) else (q == 60518484))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk0 : scan (rejectedDemand queries 140121294 4833521 hit4) (upCost.drop 2) 4 75928509 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk1 : scan (rejectedDemand queries 140121294 4833521 hit4) (upCost.drop 2) 3 71807393 4121116 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk2 : scan (rejectedDemand queries 140121294 4833521 hit4) (upCost.drop 1) 4 75928509 0 = false := by
  change scan (rejectedDemand queries 140121294 4833521 hit4) (4121116 :: upCost.drop 2) 4 75928509 0 = false
  exact scan_reassemble (rejectedDemand queries 140121294 4833521 hit4) 4121116 (upCost.drop 2) 4 75928509 0
    (by decide) (by decide) up4Chunk0 up4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4Chunk3 : scan (rejectedDemand queries 140121294 4833521 hit4) (upCost.drop 1) 3 73446328 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 140121294 4833521 hit4) (upCost.drop 0) 4 75928509 0 = false := by
  change scan (rejectedDemand queries 140121294 4833521 hit4) (2482181 :: upCost.drop 1) 4 75928509 0 = false
  exact scan_reassemble (rejectedDemand queries 140121294 4833521 hit4) 2482181 (upCost.drop 1) 4 75928509 0
    (by decide) (by decide) up4Chunk2 up4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 34) 3 60518484 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 34) 2 46546603 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 33) 3 60518484 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 34) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 34) 3 60518484 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 33) 2 46568522 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 32) 3 60518484 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 33) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 33) 3 60518484 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 32) 2 46580966 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 31) 3 60518484 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 32) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 32) 3 60518484 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 31) 2 46624932 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 30) 3 60518484 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 31) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 31) 3 60518484 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 30) 2 46660383 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 29) 3 60518484 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 30) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 30) 3 60518484 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 29) 2 46724066 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 28) 3 60518484 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 29) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 29) 3 60518484 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 28) 2 46831512 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 27) 3 60518484 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 28) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 28) 3 60518484 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 27) 2 46896225 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 26) 3 60518484 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 27) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 27) 3 60518484 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 26) 2 46931602 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 25) 3 60518484 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 26) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 26) 3 60518484 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 25) 2 47008805 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 24) 3 60518484 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 25) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 25) 3 60518484 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 24) 2 47050799 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 23) 3 60518484 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 24) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 24) 3 60518484 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 23) 2 47142004 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 22) 3 60518484 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 23) 3 60518484 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 23) 3 60518484 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 22) 2 47546576 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 21) 3 60518484 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 22) 3 60518484 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 22) 3 60518484 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 21) 2 47689723 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 20) 3 60518484 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 21) 3 60518484 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 21) 3 60518484 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 20) 2 47930454 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 19) 3 60518484 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 20) 3 60518484 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 20) 3 60518484 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 19) 2 48018061 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 18) 3 60518484 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 19) 3 60518484 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 19) 3 60518484 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 18) 2 48516325 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 17) 3 60518484 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 18) 3 60518484 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 18) 3 60518484 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 17) 2 48628830 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 16) 3 60518484 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 17) 3 60518484 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 17) 3 60518484 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 16) 2 48994195 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 15) 3 60518484 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 16) 3 60518484 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 16) 3 60518484 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 15) 2 49403939 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 14) 3 60518484 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 3 60518484 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 3 60518484 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 15) 2 49703458 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 15) 1 38588913 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 14) 2 49703458 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 49703458 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 49703458 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 13) 3 60518484 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 3 60518484 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 3 60518484 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 15) 2 50194911 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 15) 1 39080366 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 14) 2 50194911 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 50194911 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 50194911 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 14) 1 39379885 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 13) 2 50194911 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 50194911 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 50194911 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 12) 3 60518484 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 3 60518484 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 3 60518484 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 15) 2 50740247 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 15) 1 39625702 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 14) 2 50740247 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 50740247 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 50740247 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 14) 1 39925221 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 13) 2 50740247 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 50740247 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 50740247 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 13) 1 40416674 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 12) 2 50740247 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 50740247 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 50740247 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 11) 3 60518484 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 3 60518484 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 3 60518484 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 15) 2 50934653 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 15) 1 39820108 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 14) 2 50934653 9583831 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 50934653 9583831 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 50934653 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 14) 1 40119627 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 13) 2 50934653 9583831 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 50934653 9583831 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 50934653 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 13) 1 40611080 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 12) 2 50934653 9583831 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 50934653 9583831 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 50934653 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 12) 1 41156416 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 11) 2 50934653 9583831 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 2 50934653 9583831 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 2 50934653 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 10) 3 60518484 0 = false := by
  change scan (hit4) (9583831 :: downCost.drop 11) 3 60518484 0 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 11) 3 60518484 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 15) 2 52007904 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 15) 1 40893359 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 14) 2 52007904 8510580 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 52007904 8510580 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 52007904 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 14) 1 41192878 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 13) 2 52007904 8510580 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 52007904 8510580 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 52007904 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 13) 1 41684331 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 12) 2 52007904 8510580 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 52007904 8510580 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 52007904 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 12) 1 42229667 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 11) 2 52007904 8510580 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 2 52007904 8510580 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 2 52007904 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 11) 1 42424073 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 10) 2 52007904 8510580 = false := by
  change scan (hit4) (9583831 :: downCost.drop 11) 2 52007904 8510580 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 11) 2 52007904 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 9) 3 60518484 0 = false := by
  change scan (hit4) (8510580 :: downCost.drop 10) 3 60518484 0 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 10) 3 60518484 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 15) 2 52243840 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 15) 1 41129295 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 14) 2 52243840 8274644 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 52243840 8274644 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 52243840 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 14) 1 41428814 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 13) 2 52243840 8274644 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 52243840 8274644 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 52243840 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 13) 1 41920267 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 12) 2 52243840 8274644 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 52243840 8274644 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 52243840 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 12) 1 42465603 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 11) 2 52243840 8274644 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 2 52243840 8274644 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 2 52243840 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 11) 1 42660009 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 10) 2 52243840 8274644 = false := by
  change scan (hit4) (9583831 :: downCost.drop 11) 2 52243840 8274644 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 11) 2 52243840 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 10) 1 43733260 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 9) 2 52243840 8274644 = false := by
  change scan (hit4) (8510580 :: downCost.drop 10) 2 52243840 8274644 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 10) 2 52243840 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 8) 3 60518484 0 = false := by
  change scan (hit4) (8274644 :: downCost.drop 9) 3 60518484 0 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 9) 3 60518484 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 15) 2 52738217 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 15) 1 41623672 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 14) 2 52738217 7780267 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 52738217 7780267 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 52738217 7780267
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 14) 1 41923191 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 13) 2 52738217 7780267 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 52738217 7780267 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 52738217 7780267
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 13) 1 42414644 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 12) 2 52738217 7780267 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 52738217 7780267 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 52738217 7780267
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 12) 1 42959980 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 11) 2 52738217 7780267 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 2 52738217 7780267 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 2 52738217 7780267
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 11) 1 43154386 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 10) 2 52738217 7780267 = false := by
  change scan (hit4) (9583831 :: downCost.drop 11) 2 52738217 7780267 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 11) 2 52738217 7780267
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 10) 1 44227637 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 9) 2 52738217 7780267 = false := by
  change scan (hit4) (8510580 :: downCost.drop 10) 2 52738217 7780267 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 10) 2 52738217 7780267
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 9) 1 44463573 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 8) 2 52738217 7780267 = false := by
  change scan (hit4) (8274644 :: downCost.drop 9) 2 52738217 7780267 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 9) 2 52738217 7780267
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 7) 3 60518484 0 = false := by
  change scan (hit4) (7780267 :: downCost.drop 8) 3 60518484 0 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 8) 3 60518484 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 15) 2 52996970 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 15) 1 41882425 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 14) 2 52996970 7521514 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 52996970 7521514 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 52996970 7521514
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 14) 1 42181944 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 13) 2 52996970 7521514 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 52996970 7521514 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 52996970 7521514
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 13) 1 42673397 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 12) 2 52996970 7521514 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 52996970 7521514 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 52996970 7521514
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 12) 1 43218733 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 11) 2 52996970 7521514 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 2 52996970 7521514 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 2 52996970 7521514
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 11) 1 43413139 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 10) 2 52996970 7521514 = false := by
  change scan (hit4) (9583831 :: downCost.drop 11) 2 52996970 7521514 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 11) 2 52996970 7521514
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 10) 1 44486390 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 9) 2 52996970 7521514 = false := by
  change scan (hit4) (8510580 :: downCost.drop 10) 2 52996970 7521514 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 10) 2 52996970 7521514
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 9) 1 44722326 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 8) 2 52996970 7521514 = false := by
  change scan (hit4) (8274644 :: downCost.drop 9) 2 52996970 7521514 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 9) 2 52996970 7521514
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 8) 1 45216703 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 7) 2 52996970 7521514 = false := by
  change scan (hit4) (7780267 :: downCost.drop 8) 2 52996970 7521514 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 8) 2 52996970 7521514
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 6) 3 60518484 0 = false := by
  change scan (hit4) (7521514 :: downCost.drop 7) 3 60518484 0 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 7) 3 60518484 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 15) 2 54721471 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 15) 1 43606926 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 14) 2 54721471 5797013 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 54721471 5797013 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 54721471 5797013
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 14) 1 43906445 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 13) 2 54721471 5797013 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 54721471 5797013 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 54721471 5797013
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 13) 1 44397898 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 12) 2 54721471 5797013 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 54721471 5797013 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 54721471 5797013
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 12) 1 44943234 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 11) 2 54721471 5797013 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 2 54721471 5797013 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 2 54721471 5797013
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 11) 1 45137640 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 10) 2 54721471 5797013 = false := by
  change scan (hit4) (9583831 :: downCost.drop 11) 2 54721471 5797013 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 11) 2 54721471 5797013
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 10) 1 46210891 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 9) 2 54721471 5797013 = false := by
  change scan (hit4) (8510580 :: downCost.drop 10) 2 54721471 5797013 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 10) 2 54721471 5797013
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 9) 1 46446827 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 8) 2 54721471 5797013 = false := by
  change scan (hit4) (8274644 :: downCost.drop 9) 2 54721471 5797013 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 9) 2 54721471 5797013
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 8) 1 46941204 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 7) 2 54721471 5797013 = false := by
  change scan (hit4) (7780267 :: downCost.drop 8) 2 54721471 5797013 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 8) 2 54721471 5797013
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 7) 1 47199957 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 6) 2 54721471 5797013 = false := by
  change scan (hit4) (7521514 :: downCost.drop 7) 2 54721471 5797013 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 7) 2 54721471 5797013
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 5) 3 60518484 0 = false := by
  change scan (hit4) (5797013 :: downCost.drop 6) 3 60518484 0 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 6) 3 60518484 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 15) 2 56766696 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 15) 1 45652151 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 14) 2 56766696 3751788 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 56766696 3751788 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 56766696 3751788
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 14) 1 45951670 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 13) 2 56766696 3751788 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 56766696 3751788 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 56766696 3751788
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 13) 1 46443123 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 12) 2 56766696 3751788 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 56766696 3751788 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 56766696 3751788
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 12) 1 46988459 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 11) 2 56766696 3751788 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 2 56766696 3751788 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 2 56766696 3751788
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 11) 1 47182865 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 10) 2 56766696 3751788 = false := by
  change scan (hit4) (9583831 :: downCost.drop 11) 2 56766696 3751788 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 11) 2 56766696 3751788
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 10) 1 48256116 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 9) 2 56766696 3751788 = false := by
  change scan (hit4) (8510580 :: downCost.drop 10) 2 56766696 3751788 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 10) 2 56766696 3751788
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 9) 1 48492052 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 8) 2 56766696 3751788 = false := by
  change scan (hit4) (8274644 :: downCost.drop 9) 2 56766696 3751788 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 9) 2 56766696 3751788
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 8) 1 48986429 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 7) 2 56766696 3751788 = false := by
  change scan (hit4) (7780267 :: downCost.drop 8) 2 56766696 3751788 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 8) 2 56766696 3751788
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 7) 1 49245182 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 6) 2 56766696 3751788 = false := by
  change scan (hit4) (7521514 :: downCost.drop 7) 2 56766696 3751788 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 7) 2 56766696 3751788
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 6) 1 50969683 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 5) 2 56766696 3751788 = false := by
  change scan (hit4) (5797013 :: downCost.drop 6) 2 56766696 3751788 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 6) 2 56766696 3751788
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 4) 3 60518484 0 = false := by
  change scan (hit4) (3751788 :: downCost.drop 5) 3 60518484 0 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 5) 3 60518484 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 15) 2 57526131 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 15) 1 46411586 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 14) 2 57526131 2992353 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 57526131 2992353 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 57526131 2992353
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 14) 1 46711105 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 13) 2 57526131 2992353 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 57526131 2992353 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 57526131 2992353
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 13) 1 47202558 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 12) 2 57526131 2992353 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 57526131 2992353 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 57526131 2992353
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 12) 1 47747894 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 11) 2 57526131 2992353 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 2 57526131 2992353 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 2 57526131 2992353
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 11) 1 47942300 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 10) 2 57526131 2992353 = false := by
  change scan (hit4) (9583831 :: downCost.drop 11) 2 57526131 2992353 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 11) 2 57526131 2992353
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 10) 1 49015551 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 9) 2 57526131 2992353 = false := by
  change scan (hit4) (8510580 :: downCost.drop 10) 2 57526131 2992353 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 10) 2 57526131 2992353
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 9) 1 49251487 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 8) 2 57526131 2992353 = false := by
  change scan (hit4) (8274644 :: downCost.drop 9) 2 57526131 2992353 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 9) 2 57526131 2992353
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 8) 1 49745864 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 7) 2 57526131 2992353 = false := by
  change scan (hit4) (7780267 :: downCost.drop 8) 2 57526131 2992353 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 8) 2 57526131 2992353
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 7) 1 50004617 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 6) 2 57526131 2992353 = false := by
  change scan (hit4) (7521514 :: downCost.drop 7) 2 57526131 2992353 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 7) 2 57526131 2992353
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 6) 1 51729118 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 5) 2 57526131 2992353 = false := by
  change scan (hit4) (5797013 :: downCost.drop 6) 2 57526131 2992353 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 6) 2 57526131 2992353
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 5) 1 53774343 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 4) 2 57526131 2992353 = false := by
  change scan (hit4) (3751788 :: downCost.drop 5) 2 57526131 2992353 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 5) 2 57526131 2992353
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 3) 3 60518484 0 = false := by
  change scan (hit4) (2992353 :: downCost.drop 4) 3 60518484 0 = false
  exact scan_reassemble (hit4) 2992353 (downCost.drop 4) 3 60518484 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 15) 2 57921217 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 15) 1 46806672 13711812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 14) 2 57921217 2597267 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 57921217 2597267
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 14) 1 47106191 13412293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 13) 2 57921217 2597267 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 57921217 2597267
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 13) 1 47597644 12920840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 12) 2 57921217 2597267 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 57921217 2597267
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 12) 1 48142980 12375504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 11) 2 57921217 2597267 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 2 57921217 2597267
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 11) 1 48337386 12181098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 10) 2 57921217 2597267 = false := by
  change scan (hit4) (9583831 :: downCost.drop 11) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 11) 2 57921217 2597267
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 10) 1 49410637 11107847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 9) 2 57921217 2597267 = false := by
  change scan (hit4) (8510580 :: downCost.drop 10) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 10) 2 57921217 2597267
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 9) 1 49646573 10871911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 8) 2 57921217 2597267 = false := by
  change scan (hit4) (8274644 :: downCost.drop 9) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 9) 2 57921217 2597267
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 8) 1 50140950 10377534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 7) 2 57921217 2597267 = false := by
  change scan (hit4) (7780267 :: downCost.drop 8) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 8) 2 57921217 2597267
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 7) 1 50399703 10118781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 6) 2 57921217 2597267 = false := by
  change scan (hit4) (7521514 :: downCost.drop 7) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 7) 2 57921217 2597267
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 6) 1 52124204 8394280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 5) 2 57921217 2597267 = false := by
  change scan (hit4) (5797013 :: downCost.drop 6) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 6) 2 57921217 2597267
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 5) 1 54169429 6349055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 4) 2 57921217 2597267 = false := by
  change scan (hit4) (3751788 :: downCost.drop 5) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 5) 2 57921217 2597267
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 4) 1 54928864 5589620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 3) 2 57921217 2597267 = false := by
  change scan (hit4) (2992353 :: downCost.drop 4) 2 57921217 2597267 = false
  exact scan_reassemble (hit4) 2992353 (downCost.drop 4) 2 57921217 2597267
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 2) 3 60518484 0 = false := by
  change scan (hit4) (2597267 :: downCost.drop 3) 3 60518484 0 = false
  exact scan_reassemble (hit4) 2597267 (downCost.drop 3) 3 60518484 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 15) 2 58743038 1775446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 15) 1 47628493 12889991 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 14) 2 58743038 1775446 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 58743038 1775446
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 14) 1 47928012 12590472 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 13) 2 58743038 1775446 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 58743038 1775446
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 13) 1 48419465 12099019 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 12) 2 58743038 1775446 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 58743038 1775446
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 12) 1 48964801 11553683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 11) 2 58743038 1775446 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 2 58743038 1775446
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 11) 1 49159207 11359277 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 10) 2 58743038 1775446 = false := by
  change scan (hit4) (9583831 :: downCost.drop 11) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 11) 2 58743038 1775446
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 10) 1 50232458 10286026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 9) 2 58743038 1775446 = false := by
  change scan (hit4) (8510580 :: downCost.drop 10) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 10) 2 58743038 1775446
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 9) 1 50468394 10050090 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 8) 2 58743038 1775446 = false := by
  change scan (hit4) (8274644 :: downCost.drop 9) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 9) 2 58743038 1775446
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 8) 1 50962771 9555713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 7) 2 58743038 1775446 = false := by
  change scan (hit4) (7780267 :: downCost.drop 8) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 8) 2 58743038 1775446
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 7) 1 51221524 9296960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 6) 2 58743038 1775446 = false := by
  change scan (hit4) (7521514 :: downCost.drop 7) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 7) 2 58743038 1775446
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 6) 1 52946025 7572459 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 5) 2 58743038 1775446 = false := by
  change scan (hit4) (5797013 :: downCost.drop 6) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 6) 2 58743038 1775446
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 5) 1 54991250 5527234 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 4) 2 58743038 1775446 = false := by
  change scan (hit4) (3751788 :: downCost.drop 5) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 5) 2 58743038 1775446
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 4) 1 55750685 4767799 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 3) 2 58743038 1775446 = false := by
  change scan (hit4) (2992353 :: downCost.drop 4) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 2992353 (downCost.drop 4) 2 58743038 1775446
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 3) 1 56145771 4372713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 2) 2 58743038 1775446 = false := by
  change scan (hit4) (2597267 :: downCost.drop 3) 2 58743038 1775446 = false
  exact scan_reassemble (hit4) 2597267 (downCost.drop 3) 2 58743038 1775446
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk248 : scan (hit4) (downCost.drop 1) 3 60518484 0 = false := by
  change scan (hit4) (1775446 :: downCost.drop 2) 3 60518484 0 = false
  exact scan_reassemble (hit4) 1775446 (downCost.drop 2) 3 60518484 0
    (by decide) (by decide) down4Chunk220 down4Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk249 : scan (hit4) (downCost.drop 15) 2 60057676 460808 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk250 : scan (hit4) (downCost.drop 15) 1 48943131 11575353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk251 : scan (hit4) (downCost.drop 14) 2 60057676 460808 = false := by
  change scan (hit4) (11114545 :: downCost.drop 15) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 15) 2 60057676 460808
    (by decide) (by decide) down4Chunk249 down4Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk252 : scan (hit4) (downCost.drop 14) 1 49242650 11275834 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk253 : scan (hit4) (downCost.drop 13) 2 60057676 460808 = false := by
  change scan (hit4) (10815026 :: downCost.drop 14) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 14) 2 60057676 460808
    (by decide) (by decide) down4Chunk251 down4Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk254 : scan (hit4) (downCost.drop 13) 1 49734103 10784381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk255 : scan (hit4) (downCost.drop 12) 2 60057676 460808 = false := by
  change scan (hit4) (10323573 :: downCost.drop 13) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 13) 2 60057676 460808
    (by decide) (by decide) down4Chunk253 down4Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk256 : scan (hit4) (downCost.drop 12) 1 50279439 10239045 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk257 : scan (hit4) (downCost.drop 11) 2 60057676 460808 = false := by
  change scan (hit4) (9778237 :: downCost.drop 12) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 12) 2 60057676 460808
    (by decide) (by decide) down4Chunk255 down4Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk258 : scan (hit4) (downCost.drop 11) 1 50473845 10044639 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk259 : scan (hit4) (downCost.drop 10) 2 60057676 460808 = false := by
  change scan (hit4) (9583831 :: downCost.drop 11) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 11) 2 60057676 460808
    (by decide) (by decide) down4Chunk257 down4Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk260 : scan (hit4) (downCost.drop 10) 1 51547096 8971388 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk261 : scan (hit4) (downCost.drop 9) 2 60057676 460808 = false := by
  change scan (hit4) (8510580 :: downCost.drop 10) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 10) 2 60057676 460808
    (by decide) (by decide) down4Chunk259 down4Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk262 : scan (hit4) (downCost.drop 9) 1 51783032 8735452 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk263 : scan (hit4) (downCost.drop 8) 2 60057676 460808 = false := by
  change scan (hit4) (8274644 :: downCost.drop 9) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 9) 2 60057676 460808
    (by decide) (by decide) down4Chunk261 down4Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk264 : scan (hit4) (downCost.drop 8) 1 52277409 8241075 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk265 : scan (hit4) (downCost.drop 7) 2 60057676 460808 = false := by
  change scan (hit4) (7780267 :: downCost.drop 8) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 8) 2 60057676 460808
    (by decide) (by decide) down4Chunk263 down4Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk266 : scan (hit4) (downCost.drop 7) 1 52536162 7982322 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk267 : scan (hit4) (downCost.drop 6) 2 60057676 460808 = false := by
  change scan (hit4) (7521514 :: downCost.drop 7) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 7521514 (downCost.drop 7) 2 60057676 460808
    (by decide) (by decide) down4Chunk265 down4Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk268 : scan (hit4) (downCost.drop 6) 1 54260663 6257821 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk269 : scan (hit4) (downCost.drop 5) 2 60057676 460808 = false := by
  change scan (hit4) (5797013 :: downCost.drop 6) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 5797013 (downCost.drop 6) 2 60057676 460808
    (by decide) (by decide) down4Chunk267 down4Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk270 : scan (hit4) (downCost.drop 5) 1 56305888 4212596 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk271 : scan (hit4) (downCost.drop 4) 2 60057676 460808 = false := by
  change scan (hit4) (3751788 :: downCost.drop 5) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 3751788 (downCost.drop 5) 2 60057676 460808
    (by decide) (by decide) down4Chunk269 down4Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk272 : scan (hit4) (downCost.drop 4) 1 57065323 3453161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk273 : scan (hit4) (downCost.drop 3) 2 60057676 460808 = false := by
  change scan (hit4) (2992353 :: downCost.drop 4) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 2992353 (downCost.drop 4) 2 60057676 460808
    (by decide) (by decide) down4Chunk271 down4Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk274 : scan (hit4) (downCost.drop 3) 1 57460409 3058075 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk275 : scan (hit4) (downCost.drop 2) 2 60057676 460808 = false := by
  change scan (hit4) (2597267 :: downCost.drop 3) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 2597267 (downCost.drop 3) 2 60057676 460808
    (by decide) (by decide) down4Chunk273 down4Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk276 : scan (hit4) (downCost.drop 2) 1 58282230 2236254 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk277 : scan (hit4) (downCost.drop 1) 2 60057676 460808 = false := by
  change scan (hit4) (1775446 :: downCost.drop 2) 2 60057676 460808 = false
  exact scan_reassemble (hit4) 1775446 (downCost.drop 2) 2 60057676 460808
    (by decide) (by decide) down4Chunk275 down4Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 60518484 0 = false := by
  change scan (hit4) (460808 :: downCost.drop 1) 3 60518484 0 = false
  exact scan_reassemble (hit4) 460808 (downCost.drop 1) 3 60518484 0
    (by decide) (by decide) down4Chunk248 down4Chunk277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 80762030 3 4 4833521 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([460808,1775446,2597267] : List ℕ).toFinset downCost.toFinset 3 2597267 4833521
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299] : List ℕ).toFinset upCost.toFinset 4 7761299 20243546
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := SparseExchangePoints.answer
