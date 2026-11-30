import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

import Mathlib.Tactic.Eval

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


private def downCost : List ℕ := [2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 141896740+78986584 := by decide +kernel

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
private def hit3 (q : ℕ) : Bool := (if q < 24324033 then (if q < 14023332 then (if q < 9735517 then (if q < 7779990 then (if q < 6590648 then (if q < 6029913 then (if q < 5813265 then (if q < 5785470 then (if q < 5604295 then (q == 5596758) else (if q < 5665173 then (q == 5604295) else (q == 5665173))) else (if q < 5789601 then (if q < 5788039 then (q == 5785470) else (q == 5788039)) else (if q < 5795839 then (q == 5789601) else (q == 5795839)))) else (if q < 5922299 then (if q < 5870236 then (if q < 5827275 then (q == 5813265) else (q == 5827275)) else (if q < 5879504 then (q == 5870236) else (q == 5879504))) else (if q < 5947525 then (if q < 5943825 then (q == 5922299) else (q == 5943825)) else (if q < 5960574 then (q == 5947525) else (q == 5960574))))) else (if q < 6412708 then (if q < 6152982 then (if q < 6031190 then (q == 6029913) else (if q < 6141055 then (q == 6031190) else (q == 6141055))) else (if q < 6181599 then (if q < 6157804 then (q == 6152982) else (q == 6157804)) else (if q < 6230271 then (q == 6181599) else (q == 6230271)))) else (if q < 6562835 then (if q < 6538062 then (if q < 6483384 then (q == 6412708) else (q == 6483384)) else (if q < 6554811 then (q == 6538062) else (q == 6554811))) else (if q < 6573899 then (if q < 6570372 then (q == 6562835) else (q == 6570372)) else (if q < 6574810 then (q == 6573899) else (q == 6574810)))))) else (if q < 7240570 then (if q < 7041489 then (if q < 6635070 then (if q < 6616683 then (q == 6590648) else (if q < 6617128 then (q == 6616683) else (q == 6617128))) else (if q < 6899874 then (if q < 6813913 then (q == 6635070) else (q == 6813913)) else (if q < 6981229 then (q == 6899874) else (q == 6981229)))) else (if q < 7194419 then (if q < 7160669 then (if q < 7045392 then (q == 7041489) else (q == 7045392)) else (if q < 7162210 then (q == 7160669) else (q == 7162210))) else (if q < 7230919 then (if q < 7210920 then (q == 7194419) else (q == 7210920)) else (if q < 7232093 then (q == 7230919) else (q == 7232093))))) else (if q < 7545873 then (if q < 7401055 then (if q < 7257319 then (if q < 7246757 then (q == 7240570) else (q == 7246757)) else (if q < 7340795 then (q == 7257319) else (q == 7340795))) else (if q < 7479107 then (if q < 7454334 then (q == 7401055) else (q == 7454334)) else (if q < 7486644 then (q == 7479107) else (q == 7486644)))) else (if q < 7629516 then (if q < 7571099 then (if q < 7562622 then (q == 7545873) else (q == 7562622)) else (if q < 7582760 then (q == 7571099) else (q == 7582760))) else (if q < 7654087 then (if q < 7637338 then (q == 7629516) else (q == 7637338)) else (if q < 7678188 then (q == 7654087) else (q == 7678188))))))) else (if q < 8680424 then (if q < 8048525 then (if q < 7913428 then (if q < 7860625 then (if q < 7789024 then (q == 7779990) else (if q < 7853168 then (q == 7789024) else (q == 7853168))) else (if q < 7910816 then (if q < 7888202 then (q == 7860625) else (q == 7888202)) else (if q < 7912262 then (q == 7910816) else (q == 7912262)))) else (if q < 7996904 then (if q < 7979628 then (if q < 7927565 then (q == 7913428) else (q == 7927565)) else (if q < 7988105 then (q == 7979628) else (q == 7988105))) else (if q < 8022727 then (if q < 8004854 then (q == 7996904) else (q == 8004854)) else (if q < 8039888 then (q == 8022727) else (q == 8039888))))) else (if q < 8499032 then (if q < 8212834 then (if q < 8082987 then (q == 8048525) else (if q < 8148590 then (q == 8082987) else (q == 8148590))) else (if q < 8365733 then (if q < 8218731 then (q == 8212834) else (q == 8218731)) else (if q < 8379054 then (q == 8365733) else (q == 8379054)))) else (if q < 8657708 then (if q < 8620164 then (if q < 8583674 then (q == 8499032) else (q == 8583674)) else (if q < 8635737 then (q == 8620164) else (q == 8635737))) else (if q < 8674457 then (if q < 8660963 then (q == 8657708) else (q == 8660963)) else (if q < 8678836 then (q == 8674457) else (q == 8678836)))))) else (if q < 9276273 then (if q < 9093269 then (if q < 8799604 then (if q < 8696262 then (q == 8680424) else (if q < 8796060 then (q == 8696262) else (q == 8796060))) else (if q < 8879505 then (if q < 8830522 then (q == 8799604) else (q == 8830522)) else (if q < 9060913 then (q == 8879505) else (q == 9060913)))) else (if q < 9184808 then (if q < 9129106 then (if q < 9113268 then (q == 9093269) else (q == 9113268)) else (if q < 9129201 then (q == 9129106) else (q == 9129201))) else (if q < 9236941 then (if q < 9210034 then (q == 9184808) else (q == 9210034)) else (if q < 9244478 then (q == 9236941) else (q == 9244478))))) else (if q < 9487805 then (if q < 9427545 then (if q < 9391442 then (if q < 9330566 then (q == 9276273) else (q == 9330566)) else (if q < 9391444 then (q == 9391442) else (q == 9391444))) else (if q < 9436022 then (if q < 9427959 then (q == 9427545) else (q == 9427959)) else (if q < 9452771 then (q == 9436022) else (q == 9452771)))) else (if q < 9596507 then (if q < 9536436 then (if q < 9519687 then (q == 9487805) else (q == 9519687)) else (if q < 9549751 then (q == 9536436) else (q == 9549751))) else (if q < 9670096 then (if q < 9627040 then (q == 9596507) else (q == 9627040)) else (if q < 9686845 then (q == 9670096) else (q == 9686845)))))))) else (if q < 11950379 then (if q < 10796425 then (if q < 10235340 then (if q < 10083654 then (if q < 9808448 then (if q < 9770551 then (q == 9735517) else (if q < 9795777 then (q == 9770551) else (q == 9795777))) else (if q < 9917954 then (if q < 9879253 then (q == 9808448) else (q == 9879253)) else (if q < 9978214 then (q == 9917954) else (q == 9978214)))) else (if q < 10138979 then (if q < 10108880 then (if q < 10101080 then (q == 10083654) else (q == 10101080)) else (if q < 10123567 then (q == 10108880) else (q == 10123567))) else (if q < 10141589 then (if q < 10140316 then (q == 10138979) else (q == 10140316)) else (if q < 10192545 then (q == 10141589) else (q == 10192545))))) else (if q < 10454096 then (if q < 10296643 then (if q < 10243977 then (q == 10235340) else (if q < 10256866 then (q == 10243977) else (q == 10256866))) else (if q < 10391626 then (if q < 10342954 then (q == 10296643) else (q == 10342954)) else (if q < 10395220 then (q == 10391626) else (q == 10395220)))) else (if q < 10561185 then (if q < 10518086 then (if q < 10466023 then (q == 10454096) else (q == 10466023)) else (if q < 10543312 then (q == 10518086) else (q == 10543312))) else (if q < 10725749 then (if q < 10574063 then (q == 10561185) else (q == 10574063)) else (if q < 10736165 then (q == 10725749) else (q == 10736165)))))) else (if q < 11358433 then (if q < 11027904 then (if q < 10875876 then (if q < 10851103 then (q == 10796425) else (if q < 10871102 then (q == 10851103) else (q == 10871102))) else (if q < 10886940 then (if q < 10883413 then (q == 10875876) else (q == 10883413)) else (if q < 10887851 then (q == 10886940) else (q == 10887851)))) else (if q < 11212915 then (if q < 11144722 then (if q < 11074957 then (q == 11027904) else (q == 11074957)) else (if q < 11158622 then (q == 11144722) else (q == 11158622))) else (if q < 11294270 then (if q < 11256365 then (q == 11212915) else (q == 11256365)) else (if q < 11309031 then (q == 11294270) else (q == 11309031))))) else (if q < 11637087 then (if q < 11543960 then (if q < 11493351 then (if q < 11475251 then (q == 11358433) else (q == 11475251)) else (if q < 11528385 then (q == 11493351) else (q == 11528385))) else (if q < 11553611 then (if q < 11545134 then (q == 11543960) else (q == 11545134)) else (if q < 11586896 then (q == 11553611) else (q == 11586896)))) else (if q < 11843137 then (if q < 11762502 then (if q < 11653836 then (q == 11637087) else (q == 11653836)) else (if q < 11775439 then (q == 11762502) else (q == 11775439))) else (if q < 11892257 then (if q < 11858914 then (q == 11843137) else (q == 11858914)) else (if q < 11895801 then (q == 11892257) else (q == 11895801))))))) else (if q < 12991877 then (if q < 12309945 then (if q < 12173666 then (if q < 12093031 then (if q < 11966003 then (q == 11950379) else (if q < 11991229 then (q == 11966003) else (q == 11991229))) else (if q < 12149460 then (if q < 12140983 then (q == 12093031) else (q == 12140983)) else (if q < 12166209 then (q == 12149460) else (q == 12166209)))) else (if q < 12275920 then (if q < 12223857 then (if q < 12201243 then (q == 12173666) else (q == 12201243)) else (if q < 12225303 then (q == 12223857) else (q == 12225303))) else (if q < 12301146 then (if q < 12292669 then (q == 12275920) else (q == 12292669)) else (if q < 12301306 then (q == 12301146) else (q == 12301306))))) else (if q < 12590672 then (if q < 12361566 then (if q < 12319019 then (q == 12309945) else (if q < 12335768 then (q == 12319019) else (q == 12335768))) else (if q < 12510037 then (if q < 12456412 then (q == 12361566) else (q == 12456412)) else (if q < 12525875 then (q == 12510037) else (q == 12525875)))) else (if q < 12933205 then (if q < 12678774 then (if q < 12618514 then (q == 12590672) else (q == 12618514)) else (if q < 12916456 then (q == 12678774) else (q == 12916456))) else (if q < 12957415 then (if q < 12948778 then (q == 12933205) else (q == 12948778)) else (if q < 12970749 then (q == 12957415) else (q == 12970749)))))) else (if q < 13589314 then (if q < 13274623 then (if q < 13132286 then (if q < 13109101 then (q == 12991877) else (if q < 13111713 then (q == 13109101) else (q == 13111713))) else (if q < 13192546 then (if q < 13167320 then (q == 13132286) else (q == 13167320)) else (if q < 13223356 then (q == 13192546) else (q == 13223356)))) else (if q < 13373954 then (if q < 13313694 then (if q < 13276022 then (q == 13274623) else (q == 13276022)) else (if q < 13340174 then (q == 13313694) else (q == 13340174))) else (if q < 13442242 then (if q < 13426309 then (q == 13373954) else (q == 13426309)) else (if q < 13497849 then (q == 13442242) else (q == 13497849))))) else (if q < 13859248 then (if q < 13740586 then (if q < 13704485 then (if q < 13644225 then (q == 13589314) else (q == 13644225)) else (if q < 13723837 then (q == 13704485) else (q == 13723837))) else (if q < 13788395 then (if q < 13749063 then (q == 13740586) else (q == 13749063)) else (if q < 13832728 then (q == 13788395) else (q == 13832728)))) else (if q < 13940081 then (if q < 13900466 then (if q < 13862792 then (q == 13859248) else (q == 13862792)) else (if q < 13914855 then (q == 13900466) else (q == 13914855))) else (if q < 13969803 then (if q < 13957954 then (q == 13940081) else (q == 13957954)) else (if q < 13983137 then (q == 13969803) else (q == 13983137))))))))) else (if q < 18634376 then (if q < 16316943 then (if q < 15184143 then (if q < 14454630 then (if q < 14192294 then (if q < 14083592 then (if q < 14031809 then (q == 14023332) else (if q < 14048558 then (q == 14031809) else (q == 14048558))) else (if q < 14121491 then (if q < 14121489 then (q == 14083592) else (q == 14121489)) else (if q < 14124101 then (q == 14121491) else (q == 14124101)))) else (if q < 14376348 then (if q < 14230995 then (if q < 14214246 then (q == 14192294) else (q == 14214246)) else (if q < 14300334 then (q == 14230995) else (q == 14300334))) else (if q < 14436608 then (if q < 14396695 then (q == 14376348) else (q == 14396695)) else (if q < 14452020 then (q == 14436608) else (q == 14452020))))) else (if q < 14708261 then (if q < 14609684 then (if q < 14556575 then (q == 14454630) else (if q < 14557018 then (q == 14556575) else (q == 14557018))) else (if q < 14679441 then (if q < 14648001 then (q == 14609684) else (q == 14648001)) else (if q < 14704667 then (q == 14679441) else (q == 14704667)))) else (if q < 14874226 then (if q < 14839764 then (if q < 14831127 then (q == 14708261) else (q == 14831127)) else (if q < 14871636 then (q == 14839764) else (q == 14871636))) else (if q < 15032457 then (if q < 14887104 then (q == 14874226) else (q == 14887104)) else (if q < 15049206 then (q == 15032457) else (q == 15049206)))))) else (if q < 15806392 then (if q < 15397503 then (if q < 15307165 then (if q < 15280685 then (q == 15184143) else (if q < 15304110 then (q == 15280685) else (q == 15304110))) else (if q < 15362772 then (if q < 15340945 then (q == 15307165) else (q == 15340945)) else (if q < 15387998 then (q == 15362772) else (q == 15387998)))) else (if q < 15569408 then (if q < 15471663 then (if q < 15457763 then (q == 15397503) else (q == 15457763)) else (if q < 15569406 then (q == 15471663) else (q == 15569406))) else (if q < 15670744 then (if q < 15622072 then (q == 15569408) else (q == 15622072)) else (if q < 15781166 then (q == 15670744) else (q == 15781166))))) else (if q < 16053612 then (if q < 15899937 then (if q < 15852152 then (if q < 15841426 then (q == 15806392) else (q == 15841426)) else (if q < 15853181 then (q == 15852152) else (q == 15853181))) else (if q < 15950128 then (if q < 15936794 then (q == 15899937) else (q == 15936794)) else (if q < 16015283 then (q == 15950128) else (q == 16015283)))) else (if q < 16156178 then (if q < 16088480 then (if q < 16075543 then (q == 16053612) else (q == 16075543)) else (if q < 16095918 then (q == 16088480) else (q == 16095918))) else (if q < 16205298 then (if q < 16182683 then (q == 16156178) else (q == 16182683)) else (if q < 16279044 then (q == 16205298) else (q == 16279044))))))) else (if q < 17609986 then (if q < 16914806 then (if q < 16597598 then (if q < 16438924 then (if q < 16319553 then (q == 16316943) else (if q < 16437275 then (q == 16319553) else (q == 16437275))) else (if q < 16462501 then (if q < 16454024 then (q == 16438924) else (q == 16454024)) else (if q < 16588961 then (q == 16462501) else (q == 16588961)))) else (if q < 16752027 then (if q < 16632060 then (if q < 16614347 then (q == 16597598) else (q == 16614347)) else (if q < 16671392 then (q == 16632060) else (q == 16671392))) else (if q < 16823078 then (if q < 16769453 then (q == 16752027) else (q == 16769453)) else (if q < 16903713 then (q == 16823078) else (q == 16903713))))) else (if q < 17420101 then (if q < 17229497 then (if q < 16931555 then (q == 16914806) else (if q < 17186459 then (q == 16931555) else (q == 17186459))) else (if q < 17331334 then (if q < 17270456 then (q == 17229497) else (q == 17270456)) else (if q < 17364494 then (q == 17331334) else (q == 17364494)))) else (if q < 17480361 then (if q < 17428578 then (if q < 17424754 then (q == 17420101) else (q == 17424754)) else (if q < 17445327 then (q == 17428578) else (q == 17445327))) else (if q < 17587664 then (if q < 17536397 then (q == 17480361) else (q == 17536397)) else (if q < 17589063 then (q == 17587664) else (q == 17589063)))))) else (if q < 18213507 then (if q < 17957266 then (if q < 17653215 then (if q < 17626735 then (q == 17609986) else (if q < 17626737 then (q == 17626735) else (q == 17626737))) else (if q < 17935961 then (if q < 17819143 then (q == 17653215) else (q == 17819143)) else (if q < 17940517 then (q == 17935961) else (q == 17940517)))) else (if q < 18078869 then (if q < 18036878 then (if q < 18020603 then (q == 17957266) else (q == 18020603)) else (if q < 18076210 then (q == 18036878) else (q == 18076210))) else (if q < 18172289 then (if q < 18101436 then (q == 18078869) else (q == 18101436)) else (if q < 18196758 then (q == 18172289) else (q == 18196758))))) else (if q < 18344850 then (if q < 18282844 then (if q < 18236533 then (if q < 18227896 then (q == 18213507) else (q == 18227896)) else (if q < 18270995 then (q == 18236533) else (q == 18270995))) else (if q < 18319624 then (if q < 18282846 then (q == 18282844) else (q == 18282846)) else (if q < 18336373 then (q == 18319624) else (q == 18336373)))) else (if q < 18437142 then (if q < 18376882 then (if q < 18374272 then (q == 18344850) else (q == 18374272)) else (if q < 18434532 then (q == 18376882) else (q == 18434532))) else (if q < 18553741 then (if q < 18527287 then (q == 18437142) else (q == 18527287)) else (if q < 18613375 then (q == 18553741) else (q == 18613375)))))))) else (if q < 21610595 then (if q < 20162678 then (if q < 19576977 then (if q < 19030381 then (if q < 18869616 then (if q < 18689389 then (q == 18634376) else (if q < 18809356 then (q == 18689389) else (q == 18809356))) else (if q < 18961042 then (if q < 18944293 then (q == 18869616) else (q == 18944293)) else (if q < 18992482 then (q == 18961042) else (q == 18992482)))) else (if q < 19248921 then (if q < 19152805 then (if q < 19032991 then (q == 19030381) else (q == 19032991)) else (if q < 19184677 then (q == 19152805) else (q == 19184677))) else (if q < 19415143 then (if q < 19345498 then (q == 19248921) else (q == 19345498)) else (if q < 19526786 then (q == 19415143) else (q == 19526786))))) else (if q < 19710544 then (if q < 19617151 then (if q < 19579452 then (q == 19576977) else (if q < 19593726 then (q == 19579452) else (q == 19593726))) else (if q < 19675813 then (if q < 19620206 then (q == 19617151) else (q == 19620206)) else (if q < 19693795 then (q == 19675813) else (q == 19693795)))) else (if q < 19902952 then (if q < 19835693 then (if q < 19822189 then (q == 19710544) else (q == 19822189)) else (if q < 19882449 then (q == 19835693) else (q == 19882449))) else (if q < 19983785 then (if q < 19958559 then (q == 19902952) else (q == 19958559)) else (if q < 20094207 then (q == 19983785) else (q == 20094207)))))) else (if q < 20632594 then (if q < 20366653 then (if q < 20166222 then (if q < 20165193 then (q == 20162678) else (if q < 20165195 then (q == 20165193) else (q == 20165195))) else (if q < 20311575 then (if q < 20249835 then (q == 20166222) else (q == 20249835)) else (if q < 20328324 then (q == 20311575) else (q == 20328324)))) else (if q < 20478298 then (if q < 20408959 then (if q < 20392210 then (q == 20366653) else (q == 20392210)) else (if q < 20427531 then (q == 20408959) else (q == 20427531))) else (if q < 20583228 then (if q < 20495724 then (q == 20478298) else (q == 20495724)) else (if q < 20629984 then (q == 20583228) else (q == 20629984))))) else (if q < 21065068 then (if q < 20910639 then (if q < 20750316 then (if q < 20691705 then (q == 20632594) else (q == 20691705)) else (if q < 20751965 then (q == 20750316) else (q == 20751965))) else (if q < 20915340 then (if q < 20912730 then (q == 20910639) else (q == 20912730)) else (if q < 20984433 then (q == 20915340) else (q == 20984433)))) else (if q < 21332730 then (if q < 21215912 then (if q < 21175066 then (q == 21065068) else (q == 21175066)) else (if q < 21227847 then (q == 21215912) else (q == 21227847))) else (if q < 21499500 then (if q < 21347814 then (q == 21332730) else (q == 21347814)) else (if q < 21584115 then (q == 21499500) else (q == 21584115))))))) else (if q < 22687313 then (if q < 22253558 then (if q < 21923027 then (if q < 21677535 then (if q < 21644375 then (q == 21610595) else (if q < 21660786 then (q == 21644375) else (q == 21660786))) else (if q < 21733142 then (if q < 21716393 then (q == 21677535) else (q == 21716393)) else (if q < 21741619 then (q == 21733142) else (q == 21741619)))) else (if q < 22061381 then (if q < 21939778 then (if q < 21923029 then (q == 21923027) else (q == 21923029)) else (if q < 22031145 then (q == 21939778) else (q == 22031145))) else (if q < 22240224 then (if q < 22132184 then (q == 22061381) else (q == 22132184)) else (if q < 22249002 then (q == 22240224) else (q == 22249002))))) else (if q < 22509799 then (if q < 22389251 then (if q < 22333644 then (q == 22253558) else (if q < 22360647 then (q == 22333644) else (q == 22360647))) else (if q < 22394522 then (if q < 22391910 then (q == 22389251) else (q == 22391910)) else (if q < 22449539 then (q == 22394522) else (q == 22449539)))) else (if q < 22622983 then (if q < 22549574 then (if q < 22535627 then (q == 22509799) else (q == 22535627)) else (if q < 22595887 then (q == 22549574) else (q == 22595887))) else (if q < 22670564 then (if q < 22632665 then (q == 22622983) else (q == 22632665)) else (if q < 22673174 then (q == 22670564) else (q == 22673174)))))) else (if q < 23728184 then (if q < 23257334 then (if q < 22947417 then (if q < 22689923 then (q == 22687313) else (if q < 22866782 then (q == 22689923) else (q == 22866782))) else (if q < 23122397 then (if q < 23105648 then (q == 22947417) else (q == 23105648)) else (if q < 23142057 then (q == 23122397) else (q == 23142057)))) else (if q < 23509298 then (if q < 23343422 then (if q < 23299721 then (q == 23257334) else (q == 23299721)) else (if q < 23346032 then (q == 23343422) else (q == 23346032))) else (if q < 23561964 then (if q < 23561962 then (q == 23509298) else (q == 23561962)) else (if q < 23667924 then (q == 23561964) else (q == 23667924))))) else (if q < 24135230 then (if q < 24006836 then (if q < 23890018 then (if q < 23839827 then (q == 23728184) else (q == 23839827)) else (if q < 23892493 then (q == 23890018) else (q == 23892493))) else (if q < 24118481 then (if q < 24088474 then (q == 24006836) else (q == 24088474)) else (if q < 24122573 then (q == 24118481) else (q == 24122573)))) else (if q < 24256833 then (if q < 24148734 then (if q < 24145190 then (q == 24135230) else (q == 24145190)) else (if q < 24215993 then (q == 24148734) else (q == 24215993))) else (if q < 24309499 then (if q < 24271600 then (q == 24256833) else (q == 24271600)) else (if q < 24312109 then (q == 24309499) else (q == 24312109)))))))))) else (if q < 37421054 then (if q < 30936429 then (if q < 27762079 then (if q < 26029434 then (if q < 25157578 then (if q < 24705251 then (if q < 24478236 then (if q < 24417976 then (q == 24324033) else (if q < 24475719 then (q == 24417976) else (q == 24475719))) else (if q < 24624616 then (if q < 24589974 then (q == 24478236) else (q == 24589974)) else (if q < 24680312 then (q == 24624616) else (q == 24680312)))) else (if q < 24896269 then (if q < 24744583 then (if q < 24740572 then (q == 24705251) else (q == 24740572)) else (if q < 24791339 then (q == 24744583) else (q == 24791339))) else (if q < 25004746 then (if q < 24987997 then (q == 24896269) else (q == 24987997)) else (if q < 25074085 then (q == 25004746) else (q == 25074085))))) else (if q < 25593107 then (if q < 25336421 then (if q < 25225771 then (q == 25157578) else (if q < 25228381 then (q == 25225771) else (q == 25228381))) else (if q < 25528953 then (if q < 25488107 then (q == 25336421) else (q == 25488107)) else (if q < 25566627 then (q == 25528953) else (q == 25566627)))) else (if q < 25880407 then (if q < 25660855 then (if q < 25645771 then (q == 25593107) else (q == 25645771)) else (if q < 25757416 then (q == 25660855) else (q == 25757416))) else (if q < 25923636 then (if q < 25897156 then (q == 25880407) else (q == 25897156)) else (if q < 25973827 then (q == 25923636) else (q == 25973827)))))) else (if q < 26762580 then (if q < 26344186 then (if q < 26222736 then (if q < 26175810 then (q == 26029434) else (if q < 26206382 then (q == 26175810) else (q == 26206382))) else (if q < 26314162 then (if q < 26236070 then (q == 26222736) else (q == 26236070)) else (if q < 26340642 then (q == 26314162) else (q == 26340642)))) else (if q < 26626932 then (if q < 26553265 then (if q < 26374422 then (q == 26344186) else (q == 26374422)) else (if q < 26605495 then (q == 26553265) else (q == 26605495))) else (if q < 26673688 then (if q < 26647303 then (q == 26626932) else (q == 26647303)) else (if q < 26707563 then (q == 26673688) else (q == 26707563))))) else (if q < 27218770 then (if q < 26970271 then (if q < 26848668 then (if q < 26831919 then (q == 26762580) else (q == 26831919)) else (if q < 26936024 then (q == 26848668) else (q == 26936024))) else (if q < 26986215 then (if q < 26983605 then (q == 26970271) else (q == 26983605)) else (if q < 27124569 then (q == 26986215) else (q == 27124569)))) else (if q < 27455098 then (if q < 27353030 then (if q < 27303412 then (q == 27218770) else (q == 27303412)) else (if q < 27418689 then (q == 27353030) else (q == 27418689))) else (if q < 27612762 then (if q < 27519342 then (q == 27455098) else (q == 27519342)) else (if q < 27650436 then (q == 27612762) else (q == 27650436))))))) else (if q < 29185761 then (if q < 28470854 then (if q < 28306545 then (if q < 27875005 then (if q < 27814745 then (q == 27762079) else (if q < 27822339 then (q == 27814745) else (q == 27822339))) else (if q < 27980965 then (if q < 27964216 then (q == 27875005) else (q == 27964216)) else (if q < 28105085 then (q == 27980965) else (q == 28105085)))) else (if q < 28418188 then (if q < 28397971 then (if q < 28384766 then (q == 28306545) else (q == 28384766)) else (if q < 28401515 then (q == 28397971) else (q == 28401515))) else (if q < 28435614 then (if q < 28431522 then (q == 28418188) else (q == 28431522)) else (if q < 28458231 then (q == 28435614) else (q == 28458231))))) else (if q < 28714268 then (if q < 28622540 then (if q < 28569874 then (q == 28470854) else (if q < 28572486 then (q == 28569874) else (q == 28572486))) else (if q < 28637074 then (if q < 28625150 then (q == 28622540) else (q == 28625150)) else (if q < 28662824 then (q == 28637074) else (q == 28662824)))) else (if q < 28976604 then (if q < 28852620 then (if q < 28731017 then (q == 28714268) else (q == 28731017)) else (if q < 28903015 then (q == 28852620) else (q == 28903015))) else (if q < 29054080 then (if q < 28993353 then (q == 28976604) else (q == 28993353)) else (if q < 29057624 then (q == 29054080) else (q == 29057624)))))) else (if q < 30188894 then (if q < 29603151 then (if q < 29320021 then (if q < 29301038 then (q == 29185761) else (if q < 29318933 then (q == 29301038) else (q == 29318933))) else (if q < 29410359 then (if q < 29387126 then (q == 29320021) else (q == 29387126)) else (if q < 29470619 then (q == 29410359) else (q == 29470619)))) else (if q < 29879668 then (if q < 29845888 then (if q < 29649462 then (q == 29603151) else (q == 29649462)) else (if q < 29862919 then (q == 29845888) else (q == 29862919))) else (if q < 30066468 then (if q < 29906148 then (q == 29879668) else (q == 29906148)) else (if q < 30070457 then (q == 30066468) else (q == 30070457))))) else (if q < 30535777 then (if q < 30475517 then (if q < 30300537 then (if q < 30193448 then (q == 30188894) else (q == 30193448)) else (if q < 30353203 then (q == 30300537) else (q == 30353203))) else (if q < 30501997 then (if q < 30488851 then (q == 30475517) else (q == 30488851)) else (if q < 30519423 then (q == 30501997) else (q == 30519423)))) else (if q < 30629815 then (if q < 30615539 then (if q < 30610454 then (q == 30535777) else (q == 30610454)) else (if q < 30627203 then (q == 30615539) else (q == 30627203))) else (if q < 30858276 then (if q < 30653683 then (q == 30629815) else (q == 30653683)) else (if q < 30918536 then (q == 30858276) else (q == 30918536)))))))) else (if q < 34142180 then (if q < 32582530 then (if q < 31832383 then (if q < 31285924 then (if q < 30960344 then (if q < 30939973 then (q == 30936429) else (if q < 30943595 then (q == 30939973) else (q == 30943595))) else (if q < 31201282 then (if q < 31144960 then (q == 30960344) else (q == 31144960)) else (if q < 31283312 then (q == 31201282) else (q == 31283312)))) else (if q < 31514385 then (if q < 31437610 then (if q < 31377350 then (q == 31285924) else (q == 31377350)) else (if q < 31501854 then (q == 31437610) else (q == 31501854))) else (if q < 31616453 then (if q < 31531811 then (q == 31514385) else (q == 31531811)) else (if q < 31666071 then (q == 31616453) else (q == 31666071))))) else (if q < 32111037 then (if q < 31963477 then (if q < 31946728 then (q == 31832383) else (if q < 31948817 then (q == 31946728) else (q == 31948817))) else (if q < 32058371 then (if q < 32033459 then (q == 31963477) else (q == 32033459)) else (if q < 32075120 then (q == 32058371) else (q == 32075120)))) else (if q < 32357866 then (if q < 32249389 then (if q < 32127786 then (q == 32111037) else (q == 32127786)) else (if q < 32277257 then (q == 32249389) else (q == 32277257))) else (if q < 32418126 then (if q < 32384346 then (q == 32357866) else (q == 32384346)) else (if q < 32559326 then (q == 32418126) else (q == 32559326)))))) else (if q < 33289645 then (if q < 32825267 then (if q < 32697807 then (if q < 32619586 then (q == 32582530) else (if q < 32694263 then (q == 32619586) else (q == 32694263))) else (if q < 32731229 then (if q < 32711012 then (q == 32697807) else (q == 32711012)) else (if q < 32783895 then (q == 32731229) else (q == 32783895)))) else (if q < 33013975 then (if q < 32959116 then (if q < 32885527 then (q == 32825267) else (q == 32885527)) else (if q < 32975865 then (q == 32959116) else (q == 32975865))) else (if q < 33165661 then (if q < 33027309 then (q == 33013975) else (q == 33027309)) else (if q < 33168273 then (q == 33165661) else (q == 33168273))))) else (if q < 33631974 then (if q < 33481376 then (if q < 33396734 then (if q < 33367121 then (q == 33289645) else (q == 33367121)) else (if q < 33427999 then (q == 33396734) else (q == 33427999))) else (if q < 33571714 then (if q < 33498802 then (q == 33481376) else (q == 33498802)) else (if q < 33585663 then (q == 33571714) else (q == 33585663)))) else (if q < 33723400 then (if q < 33697306 then (if q < 33633062 then (q == 33631974) else (q == 33633062)) else (if q < 33706651 then (q == 33697306) else (q == 33706651))) else (if q < 33916192 then (if q < 33915808 then (q == 33723400) else (q == 33915808)) else (if q < 34115700 then (q == 33916192) else (q == 34115700))))))) else (if q < 35673642 then (if q < 34926107 then (if q < 34598051 then (if q < 34333198 then (if q < 34158929 then (q == 34142180) else (if q < 34175960 then (q == 34158929) else (q == 34175960))) else (if q < 34441675 then (if q < 34379509 then (q == 34333198) else (q == 34379509)) else (if q < 34501935 then (q == 34441675) else (q == 34501935)))) else (if q < 34788558 then (if q < 34666244 then (if q < 34613578 then (q == 34598051) else (q == 34613578)) else (if q < 34771809 then (q == 34666244) else (q == 34771809))) else (if q < 34875916 then (if q < 34815038 then (q == 34788558) else (q == 34815038)) else (if q < 34923495 then (q == 34875916) else (q == 34923495))))) else (if q < 35256636 then (if q < 35097784 then (if q < 34928580 then (q == 34926107) else (if q < 34942856 then (q == 34928580) else (q == 34942856))) else (if q < 35171317 then (if q < 35154568 then (q == 35097784) else (q == 35154568)) else (if q < 35249470 then (q == 35171317) else (q == 35249470)))) else (if q < 35514323 then (if q < 35363725 then (if q < 35345586 then (q == 35256636) else (q == 35345586)) else (if q < 35454063 then (q == 35363725) else (q == 35454063))) else (if q < 35598965 then (if q < 35538705 then (q == 35514323) else (q == 35538705)) else (if q < 35623451 then (q == 35598965) else (q == 35623451)))))) else (if q < 36565042 then (if q < 36199509 then (if q < 35781115 then (if q < 35690391 then (q == 35673642) else (if q < 35754635 then (q == 35690391) else (q == 35754635))) else (if q < 35827426 then (if q < 35814895 then (q == 35781115) else (q == 35814895)) else (if q < 36110172 then (q == 35827426) else (q == 36110172)))) else (if q < 36371412 then (if q < 36261858 then (if q < 36259769 then (q == 36199509) else (q == 36259769)) else (if q < 36346500 then (q == 36261858) else (q == 36346500))) else (if q < 36424078 then (if q < 36410744 then (q == 36371412) else (q == 36410744)) else (if q < 36562430 then (q == 36424078) else (q == 36562430))))) else (if q < 36933245 then (if q < 36793503 then (if q < 36670907 then (if q < 36654158 then (q == 36565042) else (q == 36654158)) else (if q < 36697387 then (q == 36670907) else (q == 36697387))) else (if q < 36872367 then (if q < 36855618 then (q == 36793503) else (q == 36855618)) else (if q < 36895571 then (q == 36872367) else (q == 36895571)))) else (if q < 37211897 then (if q < 37121559 then (if q < 37007304 then (q == 36933245) else (q == 37007304)) else (if q < 37138308 then (q == 37121559) else (q == 37138308))) else (if q < 37312577 then (if q < 37272157 then (q == 37211897) else (q == 37272157)) else (if q < 37327016 then (q == 37312577) else (q == 37327016))))))))) else (if q < 46290113 then (if q < 41434600 then (if q < 39239148 then (if q < 38293093 then (if q < 37838444 then (if q < 37680780 then (if q < 37481314 then (q == 37421054) else (if q < 37589354 then (q == 37481314) else (q == 37589354))) else (if q < 37741040 then (if q < 37709775 then (q == 37680780) else (q == 37709775)) else (if q < 37794417 then (q == 37741040) else (q == 37794417)))) else (if q < 38010347 then (if q < 37884755 then (if q < 37868006 then (q == 37838444) else (q == 37868006)) else (if q < 37898704 then (q == 37884755) else (q == 37898704))) else (if q < 38077163 then (if q < 38019692 then (q == 38010347) else (q == 38019692)) else (if q < 38228849 then (q == 38077163) else (q == 38228849))))) else (if q < 38754716 then (if q < 38455221 then (if q < 38336889 then (q == 38293093) else (if q < 38428741 then (q == 38336889) else (q == 38428741))) else (if q < 38646239 then (if q < 38494553 then (q == 38455221) else (q == 38494553)) else (if q < 38737967 then (q == 38646239) else (q == 38737967)))) else (if q < 39084850 then (if q < 38850832 then (if q < 38760494 then (q == 38754716) else (q == 38760494)) else (if q < 38911092 then (q == 38850832) else (q == 38911092))) else (if q < 39178888 then (if q < 39128697 then (q == 39084850) else (q == 39128697)) else (if q < 39188957 then (q == 39178888) else (q == 39188957)))))) else (if q < 40050927 then (if q < 39676766 then (if q < 39471703 then (if q < 39410825 then (q == 39239148) else (if q < 39467609 then (q == 39410825) else (q == 39467609))) else (if q < 39605963 then (if q < 39506941 then (q == 39471703) else (q == 39506941)) else (if q < 39658627 then (q == 39605963) else (q == 39658627)))) else (if q < 39834997 then (if q < 39767104 then (if q < 39750355 then (q == 39676766) else (q == 39750355)) else (if q < 39784806 then (q == 39767104) else (q == 39784806))) else (if q < 39936492 then (if q < 39851746 then (q == 39834997) else (q == 39851746)) else (if q < 39986683 then (q == 39936492) else (q == 39986683))))) else (if q < 40817823 then (if q < 40376902 then (if q < 40094156 then (if q < 40067676 then (q == 40050927) else (q == 40067676)) else (if q < 40219238 then (q == 40094156) else (q == 40219238))) else (if q < 40512550 then (if q < 40423213 then (q == 40376902) else (q == 40423213)) else (if q < 40723785 then (q == 40512550) else (q == 40723785)))) else (if q < 41168659 then (if q < 40967199 then (if q < 40878083 then (q == 40817823) else (q == 40878083)) else (if q < 41106544 then (q == 40967199) else (q == 41106544))) else (if q < 41246286 then (if q < 41229537 then (q == 41168659) else (q == 41229537)) else (if q < 41389290 then (q == 41246286) else (q == 41389290))))))) else (if q < 43616007 then (if q < 42319401 then (if q < 41734095 then (if q < 41625618 then (if q < 41473932 then (q == 41434600) else (if q < 41524938 then (q == 41473932) else (q == 41524938))) else (if q < 41667155 then (if q < 41663292 then (q == 41625618) else (q == 41663292)) else (if q < 41717346 then (q == 41667155) else (q == 41717346)))) else (if q < 41993821 then (if q < 41902395 then (if q < 41842135 then (q == 41734095) else (q == 41842135)) else (if q < 41977072 then (q == 41902395) else (q == 41977072))) else (if q < 42151485 then (if q < 42134736 then (q == 41993821) else (q == 42134736)) else (if q < 42181047 then (q == 42151485) else (q == 42181047))))) else (if q < 43073535 then (if q < 42649930 then (if q < 42390204 then (q == 42319401) else (if q < 42606134 then (q == 42390204) else (q == 42606134))) else (if q < 42868472 then (if q < 42807594 then (q == 42649930) else (q == 42807594)) else (if q < 43051008 then (q == 42868472) else (q == 43051008)))) else (if q < 43356281 then (if q < 43147124 then (if q < 43111209 then (q == 43073535) else (q == 43111209)) else (if q < 43163873 then (q == 43147124) else (q == 43163873))) else (if q < 43441738 then (if q < 43424989 then (q == 43356281) else (q == 43424989)) else (if q < 43491929 then (q == 43441738) else (q == 43491929)))))) else (if q < 44689943 then (if q < 44063396 then (if q < 43784744 then (if q < 43724484 then (q == 43616007) else (if q < 43767318 then (q == 43724484) else (q == 43767318))) else (if q < 43858744 then (if q < 43819982 then (q == 43784744) else (q == 43819982)) else (if q < 43919004 then (q == 43858744) else (q == 43919004)))) else (if q < 44363968 then (if q < 44148038 then (if q < 44097847 then (q == 44063396) else (q == 44097847)) else (if q < 44201750 then (q == 44148038) else (q == 44201750))) else (if q < 44514853 then (if q < 44380593 then (q == 44363968) else (q == 44380593)) else (if q < 44532279 then (q == 44514853) else (q == 44532279))))) else (if q < 45786973 then (if q < 45482318 then (if q < 45114115 then (if q < 45063924 then (q == 44689943) else (q == 45063924)) else (if q < 45130864 then (q == 45114115) else (q == 45130864))) else (if q < 45649667 then (if q < 45542578 then (q == 45482318) else (q == 45542578)) else (if q < 45702331 then (q == 45649667) else (q == 45702331)))) else (if q < 45980196 then (if q < 45959584 then (if q < 45824647 then (q == 45786973) else (q == 45824647)) else (if q < 45976333 then (q == 45959584) else (q == 45976333))) else (if q < 46138427 then (if q < 46030387 then (q == 45980196) else (q == 46030387)) else (if q < 46155176 then (q == 46138427) else (q == 46155176)))))))) else (if q < 52507409 then (if q < 49427156 then (if q < 47929048 then (if q < 47407501 then (if q < 46572182 then (if q < 46397202 then (q == 46290113) else (if q < 46447777 then (q == 46397202) else (q == 46447777))) else (if q < 47121253 then (if q < 46632442 then (q == 46572182) else (q == 46632442)) else (if q < 47181513 then (q == 47121253) else (q == 47181513)))) else (if q < 47669322 then (if q < 47460165 then (if q < 47424250 then (q == 47407501) else (q == 47424250)) else (if q < 47598519 then (q == 47460165) else (q == 47598519))) else (if q < 47738030 then (if q < 47706996 then (q == 47669322) else (q == 47706996)) else (if q < 47777362 then (q == 47738030) else (q == 47777362))))) else (if q < 48363105 then (if q < 48037525 then (if q < 48020099 then (q == 47929048) else (if q < 48020776 then (q == 48020099) else (q == 48020776))) else (if q < 48155036 then (if q < 48080359 then (q == 48037525) else (q == 48080359)) else (if q < 48171785 then (q == 48155036) else (q == 48171785)))) else (if q < 48827894 then (if q < 48514791 then (if q < 48454531 then (q == 48363105) else (q == 48454531)) else (if q < 48693634 then (q == 48514791) else (q == 48693634))) else (if q < 49110640 then (if q < 49046436 then (q == 48827894) else (q == 49046436)) else (if q < 49376965 then (q == 49110640) else (q == 49376965)))))) else (if q < 50885223 then (if q < 50120939 then (if q < 49793971 then (if q < 49464830 then (q == 49427156) else (if q < 49659711 then (q == 49464830) else (q == 49659711))) else (if q < 49902448 then (if q < 49795359 then (q == 49793971) else (q == 49795359)) else (if q < 49962708 then (q == 49902448) else (q == 49962708)))) else (if q < 50451468 then (if q < 50212365 then (if q < 50137688 then (q == 50120939) else (q == 50137688)) else (if q < 50272625 then (q == 50212365) else (q == 50272625))) else (if q < 50710243 then (if q < 50558557 then (q == 50451468) else (q == 50558557)) else (if q < 50868474 then (q == 50710243) else (q == 50868474))))) else (if q < 51911560 then (if q < 51660282 then (if q < 51417545 then (if q < 51103765 then (q == 50885223) else (q == 51103765)) else (if q < 51434294 then (q == 51417545) else (q == 51434294))) else (if q < 51759874 then (if q < 51720542 then (q == 51660282) else (q == 51720542)) else (if q < 51851300 then (q == 51759874) else (q == 51851300)))) else (if q < 52316391 then (if q < 52020037 then (if q < 52003288 then (q == 51911560) else (q == 52003288)) else (if q < 52090403 then (q == 52020037) else (q == 52090403))) else (if q < 52333817 then (if q < 52333140 then (q == 52316391) else (q == 52333140)) else (if q < 52468077 then (q == 52333817) else (q == 52468077))))))) else (if q < 56256069 then (if q < 54373720 then (if q < 53423681 then (if q < 52750823 then (if q < 52615886 then (q == 52507409) else (if q < 52676146 then (q == 52615886) else (q == 52676146))) else (if q < 53299217 then (if q < 52767572 then (q == 52750823) else (q == 52767572)) else (if q < 53359477 then (q == 53299217) else (q == 53359477)))) else (if q < 53972752 then (if q < 53777871 then (if q < 53642223 then (q == 53423681) else (q == 53642223)) else (if q < 53955326 then (q == 53777871) else (q == 53955326))) else (if q < 54198740 then (if q < 54107012 then (q == 53972752) else (q == 54107012)) else (if q < 54215489 then (q == 54198740) else (q == 54215489))))) else (if q < 55416806 then (if q < 54525406 then (if q < 54389758 then (q == 54373720) else (if q < 54433980 then (q == 54389758) else (q == 54433980))) else (if q < 55181515 then (if q < 54871598 then (q == 54525406) else (q == 54871598)) else (if q < 55400057 then (q == 55181515) else (q == 55400057)))) else (if q < 56012655 then (if q < 55837675 then (if q < 55730586 then (q == 55416806) else (q == 55730586)) else (if q < 55973323 then (q == 55837675) else (q == 55973323))) else (if q < 56147592 then (if q < 56072915 then (q == 56012655) else (q == 56072915)) else (if q < 56164341 then (q == 56147592) else (q == 56164341)))))) else (if q < 58702799 then (if q < 57595509 then (if q < 56820450 then (if q < 56316329 then (q == 56256069) else (if q < 56629432 then (q == 56316329) else (q == 56629432))) else (if q < 56928927 then (if q < 56912178 then (q == 56820450) else (q == 56912178)) else (if q < 57063864 then (q == 56928927) else (q == 57063864)))) else (if q < 58268367 then (if q < 57895004 then (if q < 57612258 then (q == 57595509) else (q == 57612258)) else (if q < 57955264 then (q == 57895004) else (q == 57955264))) else (if q < 58551113 then (if q < 58511781 then (q == 58268367) else (q == 58511781)) else (if q < 58686761 then (q == 58551113) else (q == 58686761))))) else (if q < 61225219 then (if q < 60308947 then (if q < 59713098 then (if q < 59652838 then (q == 58702799) else (q == 59652838)) else (if q < 60150716 then (q == 59713098) else (q == 60150716))) else (if q < 60460633 then (if q < 60325696 then (q == 60308947) else (q == 60325696)) else (if q < 60569110 then (q == 60460633) else (q == 60569110)))) else (if q < 62864154 then (if q < 62191296 then (if q < 61908550 then (q == 61225219) else (q == 61908550)) else (if q < 62208045 then (q == 62191296) else (q == 62208045))) else (if q < 64621988 then (if q < 63965879 then (q == 62864154) else (q == 63965879)) else (if q < 66504337 then (q == 64621988) else (q == 66504337)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up3 : scan (rejectedDemand queries 141896740 5589620 hit3) (upCost.drop 0) 3 73396964 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk0 : scan hit3 (downCost.drop 13) 2 66504337 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk1 : scan hit3 (downCost.drop 13) 1 55389792 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk2 : scan hit3 (downCost.drop 12) 2 66504337 0 = false := by
  change scan hit3 (11114545 :: downCost.drop 13) 2 66504337 0 = false
  exact scan_reassemble hit3 11114545 (downCost.drop 13) 2 66504337 0
    (by decide) (by decide) down3Chunk0 down3Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk3 : scan hit3 (downCost.drop 12) 1 55689311 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk4 : scan hit3 (downCost.drop 11) 2 66504337 0 = false := by
  change scan hit3 (10815026 :: downCost.drop 12) 2 66504337 0 = false
  exact scan_reassemble hit3 10815026 (downCost.drop 12) 2 66504337 0
    (by decide) (by decide) down3Chunk2 down3Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk5 : scan hit3 (downCost.drop 11) 1 56180764 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk6 : scan hit3 (downCost.drop 10) 2 66504337 0 = false := by
  change scan hit3 (10323573 :: downCost.drop 11) 2 66504337 0 = false
  exact scan_reassemble hit3 10323573 (downCost.drop 11) 2 66504337 0
    (by decide) (by decide) down3Chunk4 down3Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk7 : scan hit3 (downCost.drop 10) 1 56726100 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk8 : scan hit3 (downCost.drop 9) 2 66504337 0 = false := by
  change scan hit3 (9778237 :: downCost.drop 10) 2 66504337 0 = false
  exact scan_reassemble hit3 9778237 (downCost.drop 10) 2 66504337 0
    (by decide) (by decide) down3Chunk6 down3Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk9 : scan hit3 (downCost.drop 9) 1 56920506 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk10 : scan hit3 (downCost.drop 8) 2 66504337 0 = false := by
  change scan hit3 (9583831 :: downCost.drop 9) 2 66504337 0 = false
  exact scan_reassemble hit3 9583831 (downCost.drop 9) 2 66504337 0
    (by decide) (by decide) down3Chunk8 down3Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk11 : scan hit3 (downCost.drop 8) 1 57993757 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk12 : scan hit3 (downCost.drop 7) 2 66504337 0 = false := by
  change scan hit3 (8510580 :: downCost.drop 8) 2 66504337 0 = false
  exact scan_reassemble hit3 8510580 (downCost.drop 8) 2 66504337 0
    (by decide) (by decide) down3Chunk10 down3Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk13 : scan hit3 (downCost.drop 7) 1 58229693 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk14 : scan hit3 (downCost.drop 6) 2 66504337 0 = false := by
  change scan hit3 (8274644 :: downCost.drop 7) 2 66504337 0 = false
  exact scan_reassemble hit3 8274644 (downCost.drop 7) 2 66504337 0
    (by decide) (by decide) down3Chunk12 down3Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk15 : scan hit3 (downCost.drop 6) 1 58724070 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk16 : scan hit3 (downCost.drop 5) 2 66504337 0 = false := by
  change scan hit3 (7780267 :: downCost.drop 6) 2 66504337 0 = false
  exact scan_reassemble hit3 7780267 (downCost.drop 6) 2 66504337 0
    (by decide) (by decide) down3Chunk14 down3Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk17 : scan hit3 (downCost.drop 5) 1 58982823 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk18 : scan hit3 (downCost.drop 4) 2 66504337 0 = false := by
  change scan hit3 (7521514 :: downCost.drop 5) 2 66504337 0 = false
  exact scan_reassemble hit3 7521514 (downCost.drop 5) 2 66504337 0
    (by decide) (by decide) down3Chunk16 down3Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk19 : scan hit3 (downCost.drop 4) 1 60707324 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk20 : scan hit3 (downCost.drop 3) 2 66504337 0 = false := by
  change scan hit3 (5797013 :: downCost.drop 4) 2 66504337 0 = false
  exact scan_reassemble hit3 5797013 (downCost.drop 4) 2 66504337 0
    (by decide) (by decide) down3Chunk18 down3Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk21 : scan hit3 (downCost.drop 3) 1 62752549 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk22 : scan hit3 (downCost.drop 2) 2 66504337 0 = false := by
  change scan hit3 (3751788 :: downCost.drop 3) 2 66504337 0 = false
  exact scan_reassemble hit3 3751788 (downCost.drop 3) 2 66504337 0
    (by decide) (by decide) down3Chunk20 down3Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk23 : scan hit3 (downCost.drop 2) 1 63511984 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk24 : scan hit3 (downCost.drop 1) 2 66504337 0 = false := by
  change scan hit3 (2992353 :: downCost.drop 2) 2 66504337 0 = false
  exact scan_reassemble hit3 2992353 (downCost.drop 2) 2 66504337 0
    (by decide) (by decide) down3Chunk22 down3Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3Chunk25 : scan hit3 (downCost.drop 1) 1 63907070 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down3 : scan hit3 (downCost.drop 0) 2 66504337 0 = false := by
  change scan hit3 (2597267 :: downCost.drop 1) 2 66504337 0 = false
  exact scan_reassemble hit3 2597267 (downCost.drop 1) 2 66504337 0
    (by decide) (by decide) down3Chunk24 down3Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=3) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 141896740 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 141896740 78986584 2 3 5589620 12482247 downCost upCost queries hit3 downOrder upOrder qBound
  · exact floor ([2597267,2992353] : List ℕ).toFinset downCost.toFinset 2 2992353 5589620
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950] : List ℕ).toFinset upCost.toFinset 3 5878950 12482247
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up3
  · simpa only [List.drop_zero] using down3
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=3 := by omega
  exact row3 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
