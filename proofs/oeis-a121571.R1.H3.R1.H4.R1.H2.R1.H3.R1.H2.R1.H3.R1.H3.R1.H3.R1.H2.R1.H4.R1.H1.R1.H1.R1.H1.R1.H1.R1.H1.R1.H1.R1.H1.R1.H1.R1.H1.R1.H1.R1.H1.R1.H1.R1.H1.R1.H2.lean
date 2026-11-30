import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893]
private def queries : List ℕ := [203558415,203755684,204189487,204214524,204726258,204770821,205531130,206271853,206357657,206365193,208123027,208281705,208467305,208477302,209077266,209337036,210005376,210661485,211546880,212989424,214166731,214914266]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 149705125+65209141 := by decide +kernel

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
private def hit4Block0 (q : ℕ) : Bool := (if q < 31327057 then (if q < 31157090 then (if q < 31071286 then (if q < 31030366 then (if q < 30930718 then (q == 30929335) else (if q < 30986672 then (q == 30930718) else (q == 30986672))) else (if q < 31061822 then (q == 31030366) else (if q < 31067195 then (q == 31061822) else (q == 31067195)))) else (if q < 31083233 then (if q < 31073200 then (q == 31071286) else (if q < 31081283 then (q == 31073200) else (q == 31081283))) else (if q < 31093575 then (q == 31083233) else (if q < 31136039 then (q == 31093575) else (q == 31136039))))) else (if q < 31268555 then (if q < 31208137 then (if q < 31164626 then (q == 31157090) else (if q < 31165303 then (q == 31164626) else (q == 31165303))) else (if q < 31228830 then (q == 31208137) else (if q < 31258213 then (q == 31228830) else (q == 31258213)))) else (if q < 31299563 then (if q < 31272341 then (q == 31268555) else (if q < 31286167 then (q == 31272341) else (q == 31286167))) else (if q < 31316614 then (q == 31299563) else (if q < 31323304 then (q == 31316614) else (q == 31323304)))))) else (if q < 31507632 then (if q < 31421104 then (if q < 31408040 then (if q < 31383117 then (q == 31327057) else (if q < 31395809 then (q == 31383117) else (q == 31395809))) else (if q < 31410201 then (q == 31408040) else (if q < 31414292 then (q == 31410201) else (q == 31414292)))) else (if q < 31491594 then (if q < 31474543 then (q == 31421104) else (if q < 31478406 then (q == 31474543) else (q == 31478406))) else (if q < 31500096 then (q == 31491594) else (if q < 31501627 then (q == 31500096) else (q == 31501627))))) else (if q < 31586827 then (if q < 31527378 then (if q < 31508904 then (q == 31507632) else (if q < 31518901 then (q == 31508904) else (q == 31518901))) else (if q < 31541795 then (q == 31527378) else (if q < 31552415 then (q == 31541795) else (q == 31552415)))) else (if q < 31633221 then (if q < 31599058 then (q == 31586827) else (if q < 31610893 then (q == 31599058) else (q == 31610893))) else (if q < 31681247 then (q == 31633221) else (if q < 31686475 then (q == 31681247) else (q == 31686475)))))))
private def hit4Block1 (q : ℕ) : Bool := (if q < 32130652 then (if q < 31941017 then (if q < 31818821 then (if q < 31777901 then (if q < 31727395 then (q == 31702358) else (if q < 31737392 then (q == 31727395) else (q == 31737392))) else (if q < 31778242 then (q == 31777901) else (if q < 31813199 then (q == 31778242) else (q == 31813199)))) else (if q < 31828818 then (if q < 31820735 then (q == 31818821) else (if q < 31821412 then (q == 31820735) else (q == 31821412))) else (if q < 31912161 then (q == 31828818) else (if q < 31929212 then (q == 31912161) else (q == 31929212))))) else (if q < 32088159 then (if q < 31979413 then (if q < 31953222 then (q == 31941017) else (if q < 31955672 then (q == 31953222) else (q == 31955672))) else (if q < 32026890 then (q == 31979413) else (if q < 32064149 then (q == 32026890) else (q == 32064149)))) else (if q < 32112694 then (if q < 32093532 then (q == 32088159) else (if q < 32108712 then (q == 32093532) else (q == 32108712))) else (if q < 32118865 then (q == 32112694) else (if q < 32120230 then (q == 32118865) else (q == 32120230)))))) else (if q < 32289330 then (if q < 32196636 then (if q < 32163741 then (if q < 32157736 then (q == 32130652) else (if q < 32161827 then (q == 32157736) else (q == 32161827))) else (if q < 32165013 then (q == 32163741) else (if q < 32175010 then (q == 32165013) else (q == 32175010)))) else (if q < 32255167 then (if q < 32239129 then (q == 32196636) else (if q < 32247631 then (q == 32239129) else (q == 32247631))) else (if q < 32267002 then (q == 32255167) else (if q < 32283692 then (q == 32267002) else (q == 32283692))))) else (if q < 32434010 then (if q < 32393027 then (if q < 32337356 then (q == 32289330) else (if q < 32378635 then (q == 32337356) else (q == 32378635))) else (if q < 32397807 then (q == 32393027) else (if q < 32428782 then (q == 32397807) else (q == 32428782)))) else (if q < 32509739 then (if q < 32474930 then (q == 32434010) else (if q < 32484927 then (q == 32474930) else (q == 32484927))) else (if q < 32525777 then (q == 32509739) else (if q < 32568270 then (q == 32525777) else (q == 32568270)))))))
private def hit4Block2 (q : ℕ) : Bool := (if q < 33044001 then (if q < 32811684 then (if q < 32700757 then (if q < 32609357 then (if q < 32593404 then (q == 32583407) else (if q < 32597126 then (q == 32593404) else (q == 32597126))) else (if q < 32676747 then (q == 32609357) else (if q < 32688552 then (q == 32676747) else (q == 32688552)))) else (if q < 32720258 then (if q < 32706130 then (q == 32700757) else (if q < 32706807 then (q == 32706130) else (q == 32706807))) else (if q < 32774974 then (q == 32720258) else (if q < 32788200 then (q == 32774974) else (q == 32788200))))) else (if q < 32944171 then (if q < 32869021 then (if q < 32841067 then (q == 32811684) else (if q < 32852745 then (q == 32841067) else (q == 32852745))) else (if q < 32911276 then (q == 32869021) else (if q < 32922460 then (q == 32911276) else (q == 32922460)))) else (if q < 32955549 then (if q < 32949544 then (q == 32944171) else (if q < 32953635 then (q == 32949544) else (q == 32953635))) else (if q < 32986664 then (q == 32955549) else (if q < 33034744 then (q == 32986664) else (q == 33034744)))))) else (if q < 33344661 then (if q < 33140562 then (if q < 33081138 then (if q < 33046975 then (q == 33044001) else (if q < 33049136 then (q == 33046975) else (q == 33049136))) else (if q < 33084891 then (q == 33081138) else (if q < 33130529 then (q == 33084891) else (q == 33130529)))) else (if q < 33265466 then (if q < 33150904 then (q == 33140562) else (if q < 33193368 then (q == 33150904) else (q == 33193368))) else (if q < 33266738 then (q == 33265466) else (if q < 33276735 then (q == 33266738) else (q == 33276735))))) else (if q < 33535735 then (if q < 33424144 then (if q < 33356892 then (q == 33344661) else (if q < 33373943 then (q == 33356892) else (q == 33373943))) else (if q < 33444309 then (q == 33424144) else (if q < 33453138 then (q == 33444309) else (q == 33453138)))) else (if q < 33584707 then (if q < 33536076 then (q == 33535735) else (if q < 33578569 then (q == 33536076) else (q == 33578569))) else (if q < 33600280 then (q == 33584707) else (if q < 33605653 then (q == 33600280) else (q == 33605653)))))))
private def hit4Block3 (q : ℕ) : Bool := (if q < 34166041 then (if q < 33878064 then (if q < 33784724 then (if q < 33695548 then (if q < 33619741 then (q == 33609744) else (if q < 33687046 then (q == 33619741) else (q == 33687046))) else (if q < 33703084 then (q == 33695548) else (if q < 33737247 then (q == 33703084) else (q == 33737247)))) else (if q < 33835571 then (if q < 33796671 then (q == 33784724) else (if q < 33807013 then (q == 33796671) else (q == 33807013))) else (if q < 33870528 then (q == 33835571) else (if q < 33876699 then (q == 33870528) else (q == 33876699))))) else (if q < 34036742 then (if q < 33932844 then (if q < 33921575 then (q == 33878064) else (if q < 33922847 then (q == 33921575) else (q == 33922847))) else (if q < 34013001 then (q == 33932844) else (if q < 34030052 then (q == 34013001) else (q == 34030052)))) else (if q < 34148674 then (if q < 34121478 then (q == 34036742) else (if q < 34136469 then (q == 34121478) else (q == 34136469))) else (if q < 34149351 then (q == 34148674) else (if q < 34150861 then (q == 34149351) else (q == 34150861)))))) else (if q < 34392088 then (if q < 34240816 then (if q < 34219705 then (if q < 34171679 then (q == 34166041) else (if q < 34191844 then (q == 34171679) else (q == 34191844))) else (if q < 34222342 then (q == 34219705) else (if q < 34232339 then (q == 34222342) else (q == 34232339)))) else (if q < 34357279 then (if q < 34265853 then (q == 34240816) else (if q < 34283611 then (q == 34265853) else (q == 34283611))) else (if q < 34359193 then (q == 34357279) else (if q < 34367276 then (q == 34359193) else (q == 34367276))))) else (if q < 34583106 then (if q < 34479475 then (if q < 34434581 then (q == 34392088) else (if q < 34450619 then (q == 34434581) else (q == 34450619))) else (if q < 34491680 then (q == 34479475) else (if q < 34532808 then (q == 34491680) else (q == 34532808)))) else (if q < 34669110 then (if q < 34588479 then (q == 34583106) else (if q < 34625599 then (q == 34588479) else (q == 34625599))) else (if q < 34713383 then (q == 34669110) else (if q < 34777587 then (q == 34713383) else (q == 34777587)))))))
private def hit4Block4 (q : ℕ) : Bool := (if q < 35619596 then (if q < 35147815 then (if q < 34898396 then (if q < 34822150 then (if q < 34804809 then (q == 34792578) else (if q < 34806970 then (q == 34804809) else (q == 34806970))) else (if q < 34832303 then (q == 34822150) else (if q < 34869013 then (q == 34832303) else (q == 34869013)))) else (if q < 35012878 then (if q < 34926350 then (q == 34898396) else (if q < 34967240 then (q == 34926350) else (q == 34967240))) else (if q < 35048197 then (q == 35012878) else (if q < 35092073 then (q == 35048197) else (q == 35092073))))) else (if q < 35460918 then (if q < 35244588 then (if q < 35227010 then (q == 35147815) else (if q < 35239215 then (q == 35227010) else (q == 35239215))) else (if q < 35325981 then (q == 35244588) else (if q < 35326658 then (q == 35325981) else (q == 35326658)))) else (if q < 35569395 then (if q < 35525122 then (q == 35460918) else (if q < 35554505 then (q == 35525122) else (q == 35554505))) else (if q < 35582459 then (q == 35569395) else (if q < 35593405 then (q == 35582459) else (q == 35593405)))))) else (if q < 35980176 then (if q < 35760413 then (if q < 35667073 then (if q < 35635898 then (q == 35619596) else (if q < 35662982 then (q == 35635898) else (q == 35662982))) else (if q < 35668987 then (q == 35667073) else (if q < 35752877 then (q == 35668987) else (q == 35752877)))) else (if q < 35805196 then (if q < 35794576 then (q == 35760413) else (if q < 35803924 then (q == 35794576) else (q == 35803924))) else (if q < 35815193 then (q == 35805196) else (if q < 35895350 then (q == 35815193) else (q == 35895350))))) else (if q < 36208453 then (if q < 36073516 then (if q < 35990173 then (q == 35980176) else (if q < 36031023 then (q == 35990173) else (q == 36031023))) else (if q < 36074193 then (q == 36073516) else (if q < 36117027 then (q == 36074193) else (q == 36117027)))) else (if q < 36316930 then (if q < 36225504 then (q == 36208453) else (if q < 36249514 then (q == 36225504) else (q == 36249514))) else (if q < 36323182 then (q == 36316930) else (if q < 36340940 then (q == 36323182) else (q == 36340940)))))))
private def hit4Block5 (q : ℕ) : Bool := (if q < 37788857 then (if q < 36973039 then (if q < 36590137 then (if q < 36416522 then (if q < 36408986 then (q == 36346313) else (if q < 36415157 then (q == 36408986) else (q == 36415157))) else (if q < 36507948 then (q == 36416522) else (if q < 36551459 then (q == 36507948) else (q == 36551459)))) else (if q < 36689319 then (if q < 36674927 then (q == 36590137) else (if q < 36687132 then (q == 36674927) else (q == 36687132))) else (if q < 36770712 then (q == 36689319) else (if q < 36849907 then (q == 36770712) else (q == 36849907))))) else (if q < 37301917 then (if q < 37105526 then (if q < 36997049 then (q == 36973039) else (if q < 37002422 then (q == 36997049) else (q == 37002422))) else (if q < 37164057 then (q == 37105526) else (if q < 37208330 then (q == 37164057) else (q == 37208330)))) else (if q < 37436854 then (if q < 37343267 then (q == 37301917) else (if q < 37426821 then (q == 37343267) else (q == 37426821))) else (if q < 37518247 then (q == 37436854) else (if q < 37676925 then (q == 37518247) else (q == 37676925)))))) else (if q < 38472486 then (if q < 38131863 then (if q < 37872522 then (if q < 37862525 then (q == 37788857) else (if q < 37864439 then (q == 37862525) else (q == 37864439))) else (if q < 37955865 then (q == 37872522) else (if q < 37999376 then (q == 37955865) else (q == 37999376)))) else (if q < 38282833 then (if q < 38174356 then (q == 38131863) else (if q < 38265782 then (q == 38174356) else (q == 38265782))) else (if q < 38333034 then (q == 38282833) else (if q < 38444966 then (q == 38333034) else (q == 38444966))))) else (if q < 38879398 then (if q < 38611974 then (if q < 38518634 then (q == 38472486) else (if q < 38528631 then (q == 38518634) else (q == 38528631))) else (if q < 38732256 then (q == 38611974) else (if q < 38744461 then (q == 38732256) else (q == 38744461)))) else (if q < 38966164 then (if q < 38884771 then (q == 38879398) else (if q < 38921891 then (q == 38884771) else (q == 38921891))) else (if q < 39030368 then (q == 38966164) else (if q < 39059751 then (q == 39030368) else (q == 39059751)))))))
private def hit4Block6 (q : ℕ) : Bool := (if q < 40804240 then (if q < 39921768 then (if q < 39400596 then (if q < 39309170 then (q == 39128595) else (if q < 39388365 then (q == 39309170) else (q == 39388365))) else (if q < 39622273 then (q == 39400596) else (if q < 39713699 then (q == 39622273) else (q == 39713699)))) else (if q < 40369808 then (if q < 40056705 then (q == 39921768) else (if q < 40327315 then (q == 40056705) else (q == 40327315))) else (if q < 40669303 then (if q < 40502295 then (q == 40369808) else (q == 40502295)) else (if q < 40712814 then (q == 40669303) else (q == 40712814))))) else (if q < 42384644 then (if q < 41598209 then (if q < 40942100 then (q == 40804240) else (if q < 41504622 then (q == 40942100) else (q == 41504622))) else (if q < 41679602 then (q == 41598209) else (if q < 42252157 then (q == 41679602) else (q == 42252157)))) else (if q < 43561951 then (if q < 42427137 then (q == 42384644) else (if q < 43040753 then (q == 42427137) else (q == 43040753))) else (if q < 44309486 then (if q < 44218060 then (q == 43561951) else (q == 44218060)) else (if q < 44965595 then (q == 44309486) else (q == 44965595))))))
private def hit4 (q : ℕ) : Bool := (if q < 33609744 then (if q < 31702358 then hit4Block0 q else (if q < 32583407 then hit4Block1 q else hit4Block2 q)) else (if q < 36346313 then (if q < 34792578 then hit4Block3 q else hit4Block4 q) else (if q < 39128595 then hit4Block5 q else hit4Block6 q)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 149705125 30916836 hit4) (upCost.drop 0) 4 34292305 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan hit4 (downCost.drop 23) 3 44965595 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan hit4 (downCost.drop 23) 2 30993714 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan hit4 (downCost.drop 22) 3 44965595 0 = false := by
  change scan hit4 (13971881 :: downCost.drop 23) 3 44965595 0 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 23) 3 44965595 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan hit4 (downCost.drop 22) 2 31015633 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan hit4 (downCost.drop 21) 3 44965595 0 = false := by
  change scan hit4 (13949962 :: downCost.drop 22) 3 44965595 0 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 22) 3 44965595 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan hit4 (downCost.drop 21) 2 31028077 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan hit4 (downCost.drop 20) 3 44965595 0 = false := by
  change scan hit4 (13937518 :: downCost.drop 21) 3 44965595 0 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 21) 3 44965595 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan hit4 (downCost.drop 20) 2 31072043 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan hit4 (downCost.drop 19) 3 44965595 0 = false := by
  change scan hit4 (13893552 :: downCost.drop 20) 3 44965595 0 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 20) 3 44965595 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan hit4 (downCost.drop 19) 2 31107494 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan hit4 (downCost.drop 18) 3 44965595 0 = false := by
  change scan hit4 (13858101 :: downCost.drop 19) 3 44965595 0 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 19) 3 44965595 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan hit4 (downCost.drop 18) 2 31171177 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan hit4 (downCost.drop 17) 3 44965595 0 = false := by
  change scan hit4 (13794418 :: downCost.drop 18) 3 44965595 0 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 18) 3 44965595 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan hit4 (downCost.drop 17) 2 31278623 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan hit4 (downCost.drop 16) 3 44965595 0 = false := by
  change scan hit4 (13686972 :: downCost.drop 17) 3 44965595 0 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 17) 3 44965595 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan hit4 (downCost.drop 16) 2 31343336 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan hit4 (downCost.drop 15) 3 44965595 0 = false := by
  change scan hit4 (13622259 :: downCost.drop 16) 3 44965595 0 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 16) 3 44965595 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan hit4 (downCost.drop 15) 2 31378713 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan hit4 (downCost.drop 14) 3 44965595 0 = false := by
  change scan hit4 (13586882 :: downCost.drop 15) 3 44965595 0 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 15) 3 44965595 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan hit4 (downCost.drop 14) 2 31455916 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan hit4 (downCost.drop 13) 3 44965595 0 = false := by
  change scan hit4 (13509679 :: downCost.drop 14) 3 44965595 0 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 14) 3 44965595 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan hit4 (downCost.drop 13) 2 31497910 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan hit4 (downCost.drop 12) 3 44965595 0 = false := by
  change scan hit4 (13467685 :: downCost.drop 13) 3 44965595 0 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 13) 3 44965595 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan hit4 (downCost.drop 12) 2 31589115 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan hit4 (downCost.drop 11) 3 44965595 0 = false := by
  change scan hit4 (13376480 :: downCost.drop 12) 3 44965595 0 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 12) 3 44965595 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan hit4 (downCost.drop 11) 2 31993687 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan hit4 (downCost.drop 10) 3 44965595 0 = false := by
  change scan hit4 (12971908 :: downCost.drop 11) 3 44965595 0 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 11) 3 44965595 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan hit4 (downCost.drop 10) 2 32136834 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan hit4 (downCost.drop 9) 3 44965595 0 = false := by
  change scan hit4 (12828761 :: downCost.drop 10) 3 44965595 0 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 10) 3 44965595 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan hit4 (downCost.drop 9) 2 32377565 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan hit4 (downCost.drop 8) 3 44965595 0 = false := by
  change scan hit4 (12588030 :: downCost.drop 9) 3 44965595 0 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 9) 3 44965595 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan hit4 (downCost.drop 8) 2 32465172 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan hit4 (downCost.drop 7) 3 44965595 0 = false := by
  change scan hit4 (12500423 :: downCost.drop 8) 3 44965595 0 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 8) 3 44965595 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan hit4 (downCost.drop 7) 2 32963436 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan hit4 (downCost.drop 6) 3 44965595 0 = false := by
  change scan hit4 (12002159 :: downCost.drop 7) 3 44965595 0 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 7) 3 44965595 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan hit4 (downCost.drop 6) 2 33075941 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan hit4 (downCost.drop 5) 3 44965595 0 = false := by
  change scan hit4 (11889654 :: downCost.drop 6) 3 44965595 0 = false
  exact scan_reassemble hit4 11889654 (downCost.drop 6) 3 44965595 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan hit4 (downCost.drop 5) 2 33441306 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan hit4 (downCost.drop 4) 3 44965595 0 = false := by
  change scan hit4 (11524289 :: downCost.drop 5) 3 44965595 0 = false
  exact scan_reassemble hit4 11524289 (downCost.drop 5) 3 44965595 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan hit4 (downCost.drop 4) 2 33851050 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan hit4 (downCost.drop 3) 3 44965595 0 = false := by
  change scan hit4 (11114545 :: downCost.drop 4) 3 44965595 0 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 4) 3 44965595 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan hit4 (downCost.drop 4) 2 34150569 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan hit4 (downCost.drop 4) 1 23036024 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan hit4 (downCost.drop 3) 2 34150569 10815026 = false := by
  change scan hit4 (11114545 :: downCost.drop 4) 2 34150569 10815026 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 4) 2 34150569 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan hit4 (downCost.drop 2) 3 44965595 0 = false := by
  change scan hit4 (10815026 :: downCost.drop 3) 3 44965595 0 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 3) 3 44965595 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan hit4 (downCost.drop 4) 2 34642022 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan hit4 (downCost.drop 4) 1 23527477 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan hit4 (downCost.drop 3) 2 34642022 10323573 = false := by
  change scan hit4 (11114545 :: downCost.drop 4) 2 34642022 10323573 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 4) 2 34642022 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan hit4 (downCost.drop 3) 1 23826996 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan hit4 (downCost.drop 2) 2 34642022 10323573 = false := by
  change scan hit4 (10815026 :: downCost.drop 3) 2 34642022 10323573 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 3) 2 34642022 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan hit4 (downCost.drop 1) 3 44965595 0 = false := by
  change scan hit4 (10323573 :: downCost.drop 2) 3 44965595 0 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 2) 3 44965595 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan hit4 (downCost.drop 4) 2 35187358 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan hit4 (downCost.drop 4) 1 24072813 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan hit4 (downCost.drop 3) 2 35187358 9778237 = false := by
  change scan hit4 (11114545 :: downCost.drop 4) 2 35187358 9778237 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 4) 2 35187358 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan hit4 (downCost.drop 3) 1 24372332 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan hit4 (downCost.drop 2) 2 35187358 9778237 = false := by
  change scan hit4 (10815026 :: downCost.drop 3) 2 35187358 9778237 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 3) 2 35187358 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan hit4 (downCost.drop 2) 1 24863785 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan hit4 (downCost.drop 1) 2 35187358 9778237 = false := by
  change scan hit4 (10323573 :: downCost.drop 2) 2 35187358 9778237 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 2) 2 35187358 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 3 44965595 0 = false := by
  change scan hit4 (9778237 :: downCost.drop 1) 3 44965595 0 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 1) 3 44965595 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 149705125 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 149705125 65209141 3 4 30916836 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([9778237,10323573,10815026] : List ℕ).toFinset downCost.toFinset 3 10815026 30916836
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
