import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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



private def downCost : List ℕ := [2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 143179369+77703955 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 17780774 then (if q < 14872198 then (if q < 13588154 then (if q < 13076947 then (if q < 12857368 then (if q < 12622077 then (if q < 12592515 then (if q < 12575766 then (q == 12549286) else (q == 12575766)) else (if q < 12599681 then (q == 12592515) else (if q < 12609546 then (q == 12599681) else (q == 12609546)))) else (if q < 12788389 then (if q < 12750746 then (q == 12622077) else (q == 12750746)) else (if q < 12811006 then (q == 12788389) else (if q < 12840619 then (q == 12811006) else (q == 12840619))))) else (if q < 12942010 then (if q < 12919483 then (if q < 12882427 then (q == 12857368) else (q == 12882427)) else (if q < 12922649 then (q == 12919483) else (if q < 12925261 then (q == 12922649) else (q == 12925261)))) else (if q < 13015599 then (if q < 12942687 then (q == 12942010) else (q == 12942687)) else (if q < 13016687 then (q == 13015599) else (if q < 13031126 then (q == 13016687) else (q == 13031126)))))) else (if q < 13293464 then (if q < 13205395 then (if q < 13167285 then (if q < 13083792 then (q == 13076947) else (q == 13083792)) else (if q < 13171148 then (q == 13167285) else (if q < 13185424 then (q == 13171148) else (q == 13185424)))) else (if q < 13224756 then (if q < 13222144 then (q == 13205395) else (q == 13222144)) else (if q < 13248624 then (q == 13224756) else (if q < 13255790 then (q == 13248624) else (q == 13255790))))) else (if q < 13445150 then (if q < 13346128 then (if q < 13309502 then (q == 13293464) else (q == 13309502)) else (if q < 13359693 then (q == 13346128) else (if q < 13376442 then (q == 13359693) else (q == 13376442)))) else (if q < 13513477 then (if q < 13453217 then (q == 13445150) else (if q < 13484482 then (q == 13453217) else (q == 13484482))) else (if q < 13538536 then (q == 13513477) else (if q < 13555285 then (q == 13538536) else (q == 13555285))))))) else (if q < 14101259 then (if q < 13823394 then (if q < 13689545 then (if q < 13604903 then (if q < 13602814 then (q == 13588154) else (q == 13602814)) else (if q < 13667018 then (q == 13604903) else (if q < 13672796 then (q == 13667018) else (q == 13672796)))) else (if q < 13727896 then (if q < 13690222 then (q == 13689545) else (q == 13690222)) else (if q < 13763134 then (q == 13727896) else (if q < 13781273 then (q == 13763134) else (q == 13781273))))) else (if q < 13972291 then (if q < 13885560 then (if q < 13841533 then (q == 13823394) else (q == 13841533)) else (if q < 13931871 then (q == 13885560) else (if q < 13932959 then (q == 13931871) else (q == 13932959)))) else (if q < 14032551 then (if q < 13997203 then (q == 13972291) else (q == 13997203)) else (if q < 14040999 then (q == 14032551) else (if q < 14057463 then (q == 14040999) else (q == 14057463)))))) else (if q < 14558418 then (if q < 14261012 then (if q < 14216089 then (if q < 14198663 then (q == 14101259) else (q == 14198663)) else (if q < 14232443 then (q == 14216089) else (if q < 14258923 then (q == 14232443) else (q == 14258923)))) else (if q < 14384005 then (if q < 14350349 then (q == 14261012) else (q == 14350349)) else (if q < 14400754 then (q == 14384005) else (if q < 14541669 then (q == 14400754) else (q == 14541669))))) else (if q < 14670061 then (if q < 14615202 then (if q < 14589068 then (q == 14558418) else (q == 14589068)) else (if q < 14633095 then (q == 14615202) else (if q < 14653312 then (q == 14633095) else (q == 14653312)))) else (if q < 14804998 then (if q < 14679406 then (q == 14670061) else (if q < 14693355 then (q == 14679406) else (q == 14693355))) else (if q < 14807610 then (q == 14804998) else (if q < 14824359 then (q == 14807610) else (q == 14824359)))))))) else (if q < 16114792 then (if q < 15420208 then (if q < 15138139 then (if q < 15006458 then (if q < 14932399 then (if q < 14897948 then (q == 14872198) else (q == 14897948)) else (if q < 14979978 then (q == 14932399) else (if q < 14982590 then (q == 14979978) else (q == 14982590)))) else (if q < 15084085 then (if q < 15067336 then (q == 15006458) else (q == 15067336)) else (if q < 15114935 then (q == 15084085) else (if q < 15134276 then (q == 15114935) else (q == 15134276))))) else (if q < 15289204 then (if q < 15211051 then (if q < 15175813 then (q == 15138139) else (q == 15175813)) else (if q < 15228477 then (q == 15211051) else (if q < 15271311 then (q == 15228477) else (q == 15271311)))) else (if q < 15313119 then (if q < 15305953 then (q == 15289204) else (q == 15305953)) else (if q < 15362737 then (q == 15313119) else (if q < 15366831 then (q == 15362737) else (q == 15366831)))))) else (if q < 15740194 then (if q < 15571894 then (if q < 15554057 then (if q < 15480468 then (q == 15420208) else (q == 15480468)) else (if q < 15555145 then (q == 15554057) else (if q < 15570806 then (q == 15555145) else (q == 15570806)))) else (if q < 15679934 then (if q < 15645483 then (q == 15571894) else (q == 15645483)) else (if q < 15705743 then (q == 15679934) else (if q < 15730125 then (q == 15705743) else (q == 15730125))))) else (if q < 15898862 then (if q < 15831922 then (if q < 15790385 then (q == 15740194) else (q == 15790385)) else (if q < 15848671 then (q == 15831922) else (if q < 15884586 then (q == 15848671) else (q == 15884586)))) else (if q < 16018846 then (if q < 15923348 then (q == 15898862) else (if q < 15983608 then (q == 15923348) else (q == 15983608))) else (if q < 16022940 then (q == 16018846) else (if q < 16081012 then (q == 16022940) else (q == 16081012))))))) else (if q < 16888807 then (if q < 16579457 then (if q < 16265677 then (if q < 16141272 then (if q < 16127323 then (q == 16114792) else (q == 16127323)) else (if q < 16158588 then (q == 16141272) else (if q < 16228003 then (q == 16158588) else (q == 16228003)))) else (if q < 16316252 then (if q < 16301592 then (q == 16265677) else (q == 16301592)) else (if q < 16318341 then (q == 16316252) else (if q < 16427895 then (q == 16318341) else (q == 16427895))))) else (if q < 16737121 then (if q < 16596206 then (if q < 16582193 then (q == 16579457) else (q == 16582193)) else (if q < 16646397 then (q == 16596206) else (if q < 16710641 then (q == 16646397) else (q == 16710641)))) else (if q < 16814748 then (if q < 16753870 then (q == 16737121) else (if q < 16770901 then (q == 16753870) else (q == 16770901))) else (if q < 16862327 then (q == 16814748) else (if q < 16864939 then (q == 16862327) else (q == 16864939)))))) else (if q < 17470857 then (if q < 17178042 then (if q < 17093400 then (if q < 17063787 then (q == 16888807) else (q == 17063787)) else (if q < 17124665 then (q == 17093400) else (if q < 17153660 then (q == 17124665) else (q == 17153660)))) else (if q < 17238302 then (if q < 17195468 then (q == 17178042) else (q == 17195468)) else (if q < 17328640 then (q == 17238302) else (if q < 17329728 then (q == 17328640) else (q == 17329728))))) else (if q < 17606505 then (if q < 17521048 then (if q < 17518436 then (q == 17470857) else (q == 17518436)) else (if q < 17537797 then (q == 17521048) else (if q < 17562283 then (q == 17537797) else (q == 17562283)))) else (if q < 17672734 then (if q < 17612474 then (q == 17606505) else (if q < 17622543 then (q == 17612474) else (q == 17622543))) else (if q < 17749509 then (q == 17672734) else (if q < 17766258 then (q == 17749509) else (q == 17766258))))))))) else (if q < 22581624 then (if q < 19806838 then (if q < 18794450 then (if q < 18198601 then (if q < 17985837 then (if q < 17851577 then (if q < 17797523 then (q == 17780774) else (q == 17797523)) else (if q < 17889251 then (q == 17851577) else (if q < 17901195 then (q == 17889251) else (q == 17901195)))) else (if q < 18040937 then (if q < 18023511 then (q == 17985837) else (q == 18023511)) else (if q < 18076175 then (q == 18040937) else (if q < 18094314 then (q == 18076175) else (q == 18094314))))) else (if q < 18354040 then (if q < 18268583 then (if q < 18218392 then (q == 18198601) else (q == 18218392)) else (if q < 18285332 then (q == 18268583) else (if q < 18310244 then (q == 18285332) else (q == 18310244)))) else (if q < 18572582 then (if q < 18511704 then (q == 18354040) else (q == 18511704)) else (if q < 18636786 then (q == 18572582) else (if q < 18697046 then (q == 18636786) else (q == 18697046)))))) else (if q < 19320117 then (if q < 19120651 then (if q < 18946136 then (if q < 18854710 then (q == 18794450) else (q == 18854710)) else (if q < 18966353 then (q == 18946136) else (if q < 19060391 then (q == 18966353) else (q == 19060391)))) else (if q < 19228691 then (if q < 19210989 then (q == 19120651) else (q == 19210989)) else (if q < 19245440 then (q == 19228691) else (if q < 19295631 then (q == 19245440) else (q == 19295631))))) else (if q < 19602245 then (if q < 19488854 then (if q < 19380377 then (q == 19320117) else (q == 19380377)) else (if q < 19524092 then (q == 19488854) else (if q < 19528186 then (q == 19524092) else (q == 19528186)))) else (if q < 19679872 then (if q < 19662446 then (q == 19602245) else (if q < 19663123 then (q == 19662446) else (q == 19663123))) else (if q < 19716500 then (q == 19679872) else (if q < 19733249 then (q == 19716500) else (q == 19733249))))))) else (if q < 21127789 then (if q < 20236389 then (if q < 19976226 then (if q < 19868186 then (if q < 19867098 then (q == 19806838) else (q == 19867098)) else (if q < 19905860 then (q == 19868186) else (if q < 19958524 then (q == 19905860) else (q == 19958524)))) else (if q < 20043166 then (if q < 19992975 then (q == 19976226) else (q == 19992975)) else (if q < 20084703 then (q == 20043166) else (if q < 20144963 then (q == 20084703) else (q == 20144963))))) else (if q < 20578718 then (if q < 20335981 then (if q < 20275721 then (q == 20236389) else (q == 20275721)) else (if q < 20394053 then (q == 20335981) else (if q < 20561969 then (q == 20394053) else (q == 20561969)))) else (if q < 21023682 then (if q < 20614633 then (q == 20578718) else (if q < 20892498 then (q == 20614633) else (q == 20892498))) else (if q < 21050162 then (q == 21023682) else (if q < 21111040 then (q == 21050162) else (q == 21111040)))))) else (if q < 21834089 then (if q < 21491083 then (if q < 21286020 then (if q < 21177980 then (q == 21127789) else (q == 21177980)) else (if q < 21406441 then (q == 21286020) else (if q < 21437706 then (q == 21406441) else (q == 21437706)))) else (if q < 21723638 then (if q < 21544795 then (q == 21491083) else (q == 21544795)) else (if q < 21773829 then (q == 21723638) else (if q < 21783898 then (q == 21773829) else (q == 21783898))))) else (if q < 22062550 then (if q < 21875324 then (if q < 21858575 then (q == 21834089) else (q == 21858575)) else (if q < 21925515 then (q == 21875324) else (if q < 22033555 then (q == 21925515) else (q == 22033555)))) else (if q < 22202292 then (if q < 22093815 then (q == 22062550) else (if q < 22200904 then (q == 22093815) else (q == 22200904))) else (if q < 22336552 then (q == 22202292) else (if q < 22531433 then (q == 22336552) else (q == 22531433)))))))) else (if q < 26513945 then (if q < 24218901 then (if q < 23633158 then (if q < 23168369 then (if q < 22885623 then (if q < 22619298 then (q == 22581624) else (q == 22619298)) else (if q < 22949827 then (q == 22885623) else (if q < 23107491 then (q == 22949827) else (q == 23107491)))) else (if q < 23373432 then (if q < 23302629 then (q == 23168369) else (q == 23302629)) else (if q < 23481472 then (q == 23373432) else (if q < 23541732 then (q == 23481472) else (q == 23541732))))) else (if q < 23975487 then (if q < 23841227 then (if q < 23824478 then (q == 23633158) else (q == 23824478)) else (if q < 23915904 then (q == 23841227) else (if q < 23958738 then (q == 23915904) else (q == 23958738)))) else (if q < 24029541 then (if q < 23976164 then (q == 23975487) else (q == 23976164)) else (if q < 24067215 then (q == 24029541) else (if q < 24119879 then (q == 24067215) else (q == 24119879)))))) else (if q < 25599061 then (if q < 24588762 then (if q < 24289267 then (if q < 24258233 then (q == 24218901) else (q == 24258233)) else (if q < 24397744 then (q == 24289267) else (if q < 24572013 then (q == 24397744) else (q == 24572013)))) else (if q < 24875010 then (if q < 24814750 then (q == 24588762) else (q == 24814750)) else (if q < 25363821 then (q == 24875010) else (if q < 25424081 then (q == 25363821) else (q == 25424081))))) else (if q < 26019930 then (if q < 25841087 then (if q < 25706150 then (q == 25599061) else (q == 25706150)) else (if q < 25857836 then (q == 25841087) else (if q < 26016067 then (q == 25857836) else (q == 26016067)))) else (if q < 26171616 then (if q < 26036679 then (q == 26019930) else (if q < 26086870 then (q == 26036679) else (q == 26086870))) else (if q < 26346596 then (q == 26171616) else (if q < 26453685 then (q == 26346596) else (q == 26453685))))))) else (if q < 30093868 then (if q < 28228945 then (if q < 27794513 then (if q < 27463984 then (if q < 26932339 then (q == 26513945) else (q == 26932339)) else (if q < 27481410 then (q == 27463984) else (if q < 27615670 then (q == 27481410) else (q == 27615670)))) else (if q < 28077259 then (if q < 27898416 then (q == 27794513) else (q == 27898416)) else (if q < 28137519 then (q == 28077259) else (if q < 28211519 then (q == 28137519) else (q == 28211519))))) else (if q < 28885054 then (if q < 28380256 then (if q < 28271779 then (q == 28228945) else (q == 28271779)) else (if q < 28554525 then (q == 28380256) else (if q < 28571274 then (q == 28554525) else (q == 28571274)))) else (if q < 29676862 then (if q < 29127791 then (q == 28885054) else (if q < 29346333 then (q == 29127791) else (q == 29346333))) else (if q < 30002442 then (q == 29676862) else (if q < 30019191 then (q == 30002442) else (q == 30019191)))))) else (if q < 32524560 then (if q < 30766726 then (if q < 30329108 then (if q < 30154128 then (q == 30093868) else (q == 30154128)) else (if q < 30332971 then (q == 30329108) else (if q < 30749977 then (q == 30332971) else (q == 30749977)))) else (if q < 32059771 then (if q < 31777025 then (q == 30766726) else (q == 31777025)) else (if q < 32211457 then (q == 32059771) else (if q < 32390300 then (q == 32211457) else (q == 32390300))))) else (if q < 34315483 then (if q < 32867566 then (if q < 32807306 then (q == 32524560) else (q == 32807306)) else (if q < 33659374 then (q == 32867566) else (if q < 34255223 then (q == 33659374) else (q == 34255223)))) else (if q < 36372812 then (if q < 34406909 then (q == 34315483) else (if q < 35063018 then (q == 34406909) else (q == 35063018))) else (if q < 37120347 then (q == 36372812) else (if q < 38568264 then (q == 37120347) else (q == 38568264))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 143179369 12541154 hit6) (upCost.drop 0) 6 65162801 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 12) 3 38568264 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 12) 2 27453719 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 11) 3 38568264 0 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 3 38568264 0 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 3 38568264 0
    (by decide) (by decide) down6Chunk0 down6Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 11) 2 27753238 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 10) 3 38568264 0 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 3 38568264 0 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 3 38568264 0
    (by decide) (by decide) down6Chunk2 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 12) 2 28244691 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 12) 1 17130146 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 11) 2 28244691 10323573 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 28244691 10323573 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 28244691 10323573
    (by decide) (by decide) down6Chunk5 down6Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 11) 1 17429665 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 10) 2 28244691 10323573 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 28244691 10323573 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 28244691 10323573
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 9) 3 38568264 0 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 3 38568264 0 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 3 38568264 0
    (by decide) (by decide) down6Chunk4 down6Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 12) 2 28790027 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 12) 1 17675482 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 11) 2 28790027 9778237 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 28790027 9778237 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 28790027 9778237
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 11) 1 17975001 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 10) 2 28790027 9778237 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 28790027 9778237 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 28790027 9778237
    (by decide) (by decide) down6Chunk13 down6Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 10) 1 18466454 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 9) 2 28790027 9778237 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 28790027 9778237 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 28790027 9778237
    (by decide) (by decide) down6Chunk15 down6Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 8) 3 38568264 0 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 3 38568264 0 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 3 38568264 0
    (by decide) (by decide) down6Chunk10 down6Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 12) 2 28984433 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 12) 1 17869888 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 11) 2 28984433 9583831 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 28984433 9583831 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 28984433 9583831
    (by decide) (by decide) down6Chunk19 down6Chunk20

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 11) 1 18169407 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 10) 2 28984433 9583831 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 28984433 9583831 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 28984433 9583831
    (by decide) (by decide) down6Chunk21 down6Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 10) 1 18660860 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 9) 2 28984433 9583831 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 28984433 9583831 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 28984433 9583831
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 9) 1 19206196 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 8) 2 28984433 9583831 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 28984433 9583831 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 28984433 9583831
    (by decide) (by decide) down6Chunk25 down6Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 7) 3 38568264 0 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 3 38568264 0 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 3 38568264 0
    (by decide) (by decide) down6Chunk18 down6Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 12) 2 30057684 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 12) 1 18943139 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 11) 2 30057684 8510580 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 30057684 8510580 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 30057684 8510580
    (by decide) (by decide) down6Chunk29 down6Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 11) 1 19242658 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 10) 2 30057684 8510580 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 30057684 8510580 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 30057684 8510580
    (by decide) (by decide) down6Chunk31 down6Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 10) 1 19734111 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 9) 2 30057684 8510580 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 30057684 8510580 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 30057684 8510580
    (by decide) (by decide) down6Chunk33 down6Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 9) 1 20279447 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 8) 2 30057684 8510580 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 30057684 8510580 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 30057684 8510580
    (by decide) (by decide) down6Chunk35 down6Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 8) 1 20473853 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 7) 2 30057684 8510580 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 30057684 8510580 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 30057684 8510580
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 6) 3 38568264 0 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 3 38568264 0 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 3 38568264 0
    (by decide) (by decide) down6Chunk28 down6Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 12) 2 30293620 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 12) 1 19179075 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 11) 2 30293620 8274644 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 30293620 8274644 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 30293620 8274644
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 11) 1 19478594 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 10) 2 30293620 8274644 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 30293620 8274644 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 30293620 8274644
    (by decide) (by decide) down6Chunk43 down6Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 10) 1 19970047 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 9) 2 30293620 8274644 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 30293620 8274644 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 30293620 8274644
    (by decide) (by decide) down6Chunk45 down6Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 9) 1 20515383 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 8) 2 30293620 8274644 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 30293620 8274644 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 30293620 8274644
    (by decide) (by decide) down6Chunk47 down6Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 8) 1 20709789 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 7) 2 30293620 8274644 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 30293620 8274644 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 30293620 8274644
    (by decide) (by decide) down6Chunk49 down6Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 7) 1 21783040 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 6) 2 30293620 8274644 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 30293620 8274644 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 30293620 8274644
    (by decide) (by decide) down6Chunk51 down6Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 5) 3 38568264 0 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 3 38568264 0 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 3 38568264 0
    (by decide) (by decide) down6Chunk40 down6Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 12) 2 30787997 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 12) 1 19673452 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 11) 2 30787997 7780267 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 30787997 7780267 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 30787997 7780267
    (by decide) (by decide) down6Chunk55 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 11) 1 19972971 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 10) 2 30787997 7780267 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 30787997 7780267 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 30787997 7780267
    (by decide) (by decide) down6Chunk57 down6Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 10) 1 20464424 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 9) 2 30787997 7780267 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 30787997 7780267 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 30787997 7780267
    (by decide) (by decide) down6Chunk59 down6Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 9) 1 21009760 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 8) 2 30787997 7780267 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 30787997 7780267 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 30787997 7780267
    (by decide) (by decide) down6Chunk61 down6Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 8) 1 21204166 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 7) 2 30787997 7780267 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 30787997 7780267 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 30787997 7780267
    (by decide) (by decide) down6Chunk63 down6Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 7) 1 22277417 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 6) 2 30787997 7780267 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 30787997 7780267 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 30787997 7780267
    (by decide) (by decide) down6Chunk65 down6Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 6) 1 22513353 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 5) 2 30787997 7780267 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 30787997 7780267 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 30787997 7780267
    (by decide) (by decide) down6Chunk67 down6Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 4) 3 38568264 0 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 3 38568264 0 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 3 38568264 0
    (by decide) (by decide) down6Chunk54 down6Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 12) 2 31046750 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 12) 1 19932205 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 11) 2 31046750 7521514 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 31046750 7521514 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 31046750 7521514
    (by decide) (by decide) down6Chunk71 down6Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 11) 1 20231724 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 10) 2 31046750 7521514 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 31046750 7521514 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 31046750 7521514
    (by decide) (by decide) down6Chunk73 down6Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 10) 1 20723177 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 9) 2 31046750 7521514 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 31046750 7521514 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 31046750 7521514
    (by decide) (by decide) down6Chunk75 down6Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 9) 1 21268513 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 8) 2 31046750 7521514 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 31046750 7521514 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 31046750 7521514
    (by decide) (by decide) down6Chunk77 down6Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan (hit6) (downCost.drop 8) 1 21462919 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan (hit6) (downCost.drop 7) 2 31046750 7521514 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 31046750 7521514 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 31046750 7521514
    (by decide) (by decide) down6Chunk79 down6Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan (hit6) (downCost.drop 7) 1 22536170 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan (hit6) (downCost.drop 6) 2 31046750 7521514 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 31046750 7521514 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 31046750 7521514
    (by decide) (by decide) down6Chunk81 down6Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan (hit6) (downCost.drop 6) 1 22772106 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan (hit6) (downCost.drop 5) 2 31046750 7521514 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 31046750 7521514 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 31046750 7521514
    (by decide) (by decide) down6Chunk83 down6Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan (hit6) (downCost.drop 5) 1 23266483 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan (hit6) (downCost.drop 4) 2 31046750 7521514 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 31046750 7521514 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 31046750 7521514
    (by decide) (by decide) down6Chunk85 down6Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan (hit6) (downCost.drop 3) 3 38568264 0 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 3 38568264 0 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 3 38568264 0
    (by decide) (by decide) down6Chunk70 down6Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan (hit6) (downCost.drop 12) 2 32771251 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan (hit6) (downCost.drop 12) 1 21656706 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan (hit6) (downCost.drop 11) 2 32771251 5797013 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 32771251 5797013 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 32771251 5797013
    (by decide) (by decide) down6Chunk89 down6Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan (hit6) (downCost.drop 11) 1 21956225 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan (hit6) (downCost.drop 10) 2 32771251 5797013 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 32771251 5797013 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 32771251 5797013
    (by decide) (by decide) down6Chunk91 down6Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan (hit6) (downCost.drop 10) 1 22447678 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan (hit6) (downCost.drop 9) 2 32771251 5797013 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 32771251 5797013 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 32771251 5797013
    (by decide) (by decide) down6Chunk93 down6Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan (hit6) (downCost.drop 9) 1 22993014 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan (hit6) (downCost.drop 8) 2 32771251 5797013 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 32771251 5797013 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 32771251 5797013
    (by decide) (by decide) down6Chunk95 down6Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan (hit6) (downCost.drop 8) 1 23187420 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan (hit6) (downCost.drop 7) 2 32771251 5797013 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 32771251 5797013 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 32771251 5797013
    (by decide) (by decide) down6Chunk97 down6Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk100 : scan (hit6) (downCost.drop 7) 1 24260671 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk101 : scan (hit6) (downCost.drop 6) 2 32771251 5797013 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 32771251 5797013 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 32771251 5797013
    (by decide) (by decide) down6Chunk99 down6Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk102 : scan (hit6) (downCost.drop 6) 1 24496607 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk103 : scan (hit6) (downCost.drop 5) 2 32771251 5797013 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 32771251 5797013 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 32771251 5797013
    (by decide) (by decide) down6Chunk101 down6Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk104 : scan (hit6) (downCost.drop 5) 1 24990984 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk105 : scan (hit6) (downCost.drop 4) 2 32771251 5797013 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 32771251 5797013 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 32771251 5797013
    (by decide) (by decide) down6Chunk103 down6Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk106 : scan (hit6) (downCost.drop 4) 1 25249737 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk107 : scan (hit6) (downCost.drop 3) 2 32771251 5797013 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 32771251 5797013 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 32771251 5797013
    (by decide) (by decide) down6Chunk105 down6Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk108 : scan (hit6) (downCost.drop 2) 3 38568264 0 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 3 38568264 0 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 3 38568264 0
    (by decide) (by decide) down6Chunk88 down6Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk109 : scan (hit6) (downCost.drop 12) 2 34816476 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk110 : scan (hit6) (downCost.drop 12) 1 23701931 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk111 : scan (hit6) (downCost.drop 11) 2 34816476 3751788 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 34816476 3751788 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 34816476 3751788
    (by decide) (by decide) down6Chunk109 down6Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk112 : scan (hit6) (downCost.drop 11) 1 24001450 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk113 : scan (hit6) (downCost.drop 10) 2 34816476 3751788 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 34816476 3751788 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 34816476 3751788
    (by decide) (by decide) down6Chunk111 down6Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk114 : scan (hit6) (downCost.drop 10) 1 24492903 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk115 : scan (hit6) (downCost.drop 9) 2 34816476 3751788 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 34816476 3751788 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 34816476 3751788
    (by decide) (by decide) down6Chunk113 down6Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk116 : scan (hit6) (downCost.drop 9) 1 25038239 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk117 : scan (hit6) (downCost.drop 8) 2 34816476 3751788 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 34816476 3751788 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 34816476 3751788
    (by decide) (by decide) down6Chunk115 down6Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk118 : scan (hit6) (downCost.drop 8) 1 25232645 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk119 : scan (hit6) (downCost.drop 7) 2 34816476 3751788 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 34816476 3751788 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 34816476 3751788
    (by decide) (by decide) down6Chunk117 down6Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk120 : scan (hit6) (downCost.drop 7) 1 26305896 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk121 : scan (hit6) (downCost.drop 6) 2 34816476 3751788 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 34816476 3751788 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 34816476 3751788
    (by decide) (by decide) down6Chunk119 down6Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk122 : scan (hit6) (downCost.drop 6) 1 26541832 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk123 : scan (hit6) (downCost.drop 5) 2 34816476 3751788 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 34816476 3751788 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 34816476 3751788
    (by decide) (by decide) down6Chunk121 down6Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk124 : scan (hit6) (downCost.drop 5) 1 27036209 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk125 : scan (hit6) (downCost.drop 4) 2 34816476 3751788 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 34816476 3751788 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 34816476 3751788
    (by decide) (by decide) down6Chunk123 down6Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk126 : scan (hit6) (downCost.drop 4) 1 27294962 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk127 : scan (hit6) (downCost.drop 3) 2 34816476 3751788 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 34816476 3751788 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 34816476 3751788
    (by decide) (by decide) down6Chunk125 down6Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk128 : scan (hit6) (downCost.drop 3) 1 29019463 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk129 : scan (hit6) (downCost.drop 2) 2 34816476 3751788 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 2 34816476 3751788 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 2 34816476 3751788
    (by decide) (by decide) down6Chunk127 down6Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk130 : scan (hit6) (downCost.drop 1) 3 38568264 0 = false := by
  change scan (hit6) (3751788 :: downCost.drop 2) 3 38568264 0 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 2) 3 38568264 0
    (by decide) (by decide) down6Chunk108 down6Chunk129

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk131 : scan (hit6) (downCost.drop 12) 2 35575911 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk132 : scan (hit6) (downCost.drop 12) 1 24461366 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk133 : scan (hit6) (downCost.drop 11) 2 35575911 2992353 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 35575911 2992353 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 35575911 2992353
    (by decide) (by decide) down6Chunk131 down6Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk134 : scan (hit6) (downCost.drop 11) 1 24760885 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk135 : scan (hit6) (downCost.drop 10) 2 35575911 2992353 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 35575911 2992353 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 35575911 2992353
    (by decide) (by decide) down6Chunk133 down6Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk136 : scan (hit6) (downCost.drop 10) 1 25252338 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk137 : scan (hit6) (downCost.drop 9) 2 35575911 2992353 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 35575911 2992353 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 35575911 2992353
    (by decide) (by decide) down6Chunk135 down6Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk138 : scan (hit6) (downCost.drop 9) 1 25797674 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk139 : scan (hit6) (downCost.drop 8) 2 35575911 2992353 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 35575911 2992353 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 35575911 2992353
    (by decide) (by decide) down6Chunk137 down6Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk140 : scan (hit6) (downCost.drop 8) 1 25992080 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk141 : scan (hit6) (downCost.drop 7) 2 35575911 2992353 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 35575911 2992353 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 35575911 2992353
    (by decide) (by decide) down6Chunk139 down6Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk142 : scan (hit6) (downCost.drop 7) 1 27065331 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk143 : scan (hit6) (downCost.drop 6) 2 35575911 2992353 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 35575911 2992353 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 35575911 2992353
    (by decide) (by decide) down6Chunk141 down6Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk144 : scan (hit6) (downCost.drop 6) 1 27301267 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk145 : scan (hit6) (downCost.drop 5) 2 35575911 2992353 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 35575911 2992353 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 35575911 2992353
    (by decide) (by decide) down6Chunk143 down6Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk146 : scan (hit6) (downCost.drop 5) 1 27795644 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk147 : scan (hit6) (downCost.drop 4) 2 35575911 2992353 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 35575911 2992353 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 35575911 2992353
    (by decide) (by decide) down6Chunk145 down6Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk148 : scan (hit6) (downCost.drop 4) 1 28054397 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk149 : scan (hit6) (downCost.drop 3) 2 35575911 2992353 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 35575911 2992353 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 35575911 2992353
    (by decide) (by decide) down6Chunk147 down6Chunk148

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk150 : scan (hit6) (downCost.drop 3) 1 29778898 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk151 : scan (hit6) (downCost.drop 2) 2 35575911 2992353 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 2 35575911 2992353 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 2 35575911 2992353
    (by decide) (by decide) down6Chunk149 down6Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk152 : scan (hit6) (downCost.drop 2) 1 31824123 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk153 : scan (hit6) (downCost.drop 1) 2 35575911 2992353 = false := by
  change scan (hit6) (3751788 :: downCost.drop 2) 2 35575911 2992353 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 2) 2 35575911 2992353
    (by decide) (by decide) down6Chunk151 down6Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 3 38568264 0 = false := by
  change scan (hit6) (2992353 :: downCost.drop 1) 3 38568264 0 = false
  exact scan_reassemble (hit6) 2992353 (downCost.drop 1) 3 38568264 0
    (by decide) (by decide) down6Chunk130 down6Chunk153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143179369 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143179369 77703955 3 6 12541154 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([2992353,3751788,5797013] : List ℕ).toFinset downCost.toFinset 3 5797013 12541154
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408,10474737] : List ℕ).toFinset upCost.toFinset 6 10474737 39135691
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up6
  · simpa only [List.drop_zero] using down6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
