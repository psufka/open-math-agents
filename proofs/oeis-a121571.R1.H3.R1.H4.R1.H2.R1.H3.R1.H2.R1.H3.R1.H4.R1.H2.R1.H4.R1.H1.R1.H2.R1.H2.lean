import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def hit5 (q : ℕ) : Bool := (if q < 20383376 then (if q < 16084995 then (if q < 14205412 then (if q < 13303416 then (if q < 12891867 then (if q < 12744058 then (if q < 12609121 then (if q < 12558354 then (if q < 12553269 then (q == 12541605) else (if q < 12557132 then (q == 12553269) else (q == 12557132))) else (if q < 12592372 then (if q < 12579749 then (q == 12558354) else (q == 12579749)) else (if q < 12596464 then (q == 12592372) else (q == 12596464)))) else (if q < 12689884 then (if q < 12609798 then (q == 12609121) else (if q < 12619081 then (q == 12609798) else (q == 12619081))) else (if q < 12730724 then (if q < 12727558 then (q == 12689884) else (q == 12727558)) else (if q < 12732112 then (q == 12730724) else (q == 12732112))))) else (if q < 12839201 then (if q < 12750762 then (if q < 12746668 then (q == 12744058) else (if q < 12748150 then (q == 12746668) else (q == 12748150))) else (if q < 12784342 then (if q < 12758592 then (q == 12750762) else (q == 12758592)) else (if q < 12805779 then (q == 12784342) else (q == 12805779)))) else (if q < 12866039 then (if q < 12852535 then (q == 12839201) else (if q < 12862495 then (q == 12852535) else (q == 12862495))) else (if q < 12885022 then (if q < 12879244 then (q == 12866039) else (q == 12879244)) else (if q < 12886410 then (q == 12885022) else (q == 12886410)))))) else (if q < 13058087 then (if q < 12990887 then (if q < 12952127 then (if q < 12899461 then (q == 12891867) else (if q < 12949610 then (q == 12899461) else (q == 12949610))) else (if q < 12975360 then (if q < 12974138 then (q == 12952127) else (q == 12974138)) else (if q < 12979223 then (q == 12975360) else (q == 12979223)))) else (if q < 13029414 then (if q < 12993499 then (q == 12990887) else (if q < 13026804 then (q == 12993499) else (q == 13026804))) else (if q < 13043553 then (if q < 13041338 then (q == 13029414) else (q == 13041338)) else (if q < 13046163 then (q == 13043553) else (q == 13046163))))) else (if q < 13192347 then (if q < 13149118 then (if q < 13063865 then (q == 13058087) else (if q < 13114871 then (q == 13063865) else (q == 13114871))) else (if q < 13175598 then (if q < 13154203 then (q == 13149118) else (q == 13154203)) else (if q < 13179142 then (q == 13175598) else (q == 13179142)))) else (if q < 13214463 then (if q < 13193024 then (q == 13192347) else (if q < 13209378 then (q == 13193024) else (q == 13209378))) else (if q < 13253225 then (if q < 13215551 then (q == 13214463) else (q == 13215551)) else (if q < 13289140 then (q == 13253225) else (q == 13289140))))))) else (if q < 13739946 then (if q < 13508644 then (if q < 13457200 then (if q < 13324028 then (if q < 13305889 then (q == 13303416) else (if q < 13307279 then (q == 13305889) else (q == 13307279))) else (if q < 13410889 then (if q < 13397617 then (q == 13324028) else (q == 13397617)) else (if q < 13440451 then (q == 13410889) else (q == 13440451)))) else (if q < 13475093 then (if q < 13457877 then (q == 13457200) else (if q < 13461888 then (q == 13457877) else (q == 13461888))) else (if q < 13482259 then (if q < 13478637 then (q == 13475093) else (q == 13478637)) else (if q < 13498297 then (q == 13482259) else (q == 13498297))))) else (if q < 13633945 then (if q < 13542519 then (if q < 13531877 then (q == 13508644) else (if q < 13535353 then (q == 13531877) else (q == 13535353))) else (if q < 13613574 then (if q < 13592137 then (q == 13542519) else (q == 13592137)) else (if q < 13631469 then (q == 13613574) else (q == 13631469)))) else (if q < 13698189 then (if q < 13646996 then (q == 13633945) else (if q < 13649608 then (q == 13646996) else (q == 13649608))) else (if q < 13702272 then (if q < 13699662 then (q == 13698189) else (q == 13699662)) else (if q < 13724669 then (q == 13702272) else (q == 13724669)))))) else (if q < 13980137 then (if q < 13865538 then (if q < 13758449 then (if q < 13741034 then (q == 13739946) else (if q < 13741418 then (q == 13741034) else (q == 13741418))) else (if q < 13791609 then (if q < 13770980 then (q == 13758449) else (q == 13770980)) else (if q < 13801294 then (q == 13791609) else (q == 13801294)))) else (if q < 13909334 then (if q < 13874883 then (q == 13865538) else (if q < 13891632 then (q == 13874883) else (q == 13891632))) else (if q < 13961998 then (if q < 13959525 then (q == 13909334) else (q == 13959525)) else (if q < 13976274 then (q == 13961998) else (q == 13976274))))) else (if q < 14070475 then (if q < 14040518 then (if q < 14001186 then (q == 13980137) else (if q < 14024164 then (q == 14001186) else (q == 14024164))) else (if q < 14053852 then (if q < 14053726 then (q == 14040518) else (q == 14053726)) else (if q < 14066998 then (q == 14053852) else (q == 14066998)))) else (if q < 14187986 then (if q < 14158424 then (if q < 14084424 then (q == 14070475) else (q == 14084424)) else (if q < 14175455 then (q == 14158424) else (q == 14175455))) else (if q < 14196067 then (if q < 14192204 then (q == 14187986) else (q == 14192204)) else (if q < 14204735 then (q == 14196067) else (q == 14204735)))))))) else (if q < 15091727 then (if q < 14649701 then (if q < 14474721 then (if q < 14354298 then (if q < 14283932 then (if q < 14218684 then (q == 14205412) else (if q < 14246258 then (q == 14218684) else (q == 14246258))) else (if q < 14310412 then (if q < 14290054 then (q == 14283932) else (q == 14290054)) else (if q < 14327161 then (q == 14310412) else (q == 14327161)))) else (if q < 14397143 then (if q < 14363076 then (q == 14354298) else (if q < 14371047 then (q == 14363076) else (q == 14371047))) else (if q < 14423277 then (if q < 14397527 then (q == 14397143) else (q == 14397527)) else (if q < 14447718 then (q == 14423277) else (q == 14447718))))) else (if q < 14525345 then (if q < 14491470 then (if q < 14485392 then (q == 14474721) else (if q < 14487481 then (q == 14485392) else (q == 14487481))) else (if q < 14505984 then (if q < 14501430 then (q == 14491470) else (q == 14501430)) else (if q < 14508596 then (q == 14505984) else (q == 14508596)))) else (if q < 14613073 then (if q < 14547741 then (q == 14525345) else (if q < 14597035 then (q == 14547741) else (q == 14597035))) else (if q < 14637078 then (if q < 14614461 then (q == 14613073) else (q == 14614461)) else (if q < 14640941 then (q == 14637078) else (q == 14640941)))))) else (if q < 14848313 then (if q < 14753806 then (if q < 14709961 then (if q < 14657295 then (q == 14649701) else (if q < 14680273 then (q == 14657295) else (q == 14680273))) else (if q < 14748721 then (if q < 14737057 then (q == 14709961) else (q == 14737057)) else (if q < 14751333 then (q == 14748721) else (q == 14751333)))) else (if q < 14803997 then (if q < 14788053 then (q == 14753806) else (if q < 14801387 then (q == 14788053) else (q == 14801387))) else (if q < 14815921 then (if q < 14814533 then (q == 14803997) else (q == 14814533)) else (if q < 14831959 then (q == 14815921) else (q == 14831959))))) else (if q < 15031467 then (if q < 14942351 then (if q < 14923010 then (q == 14848313) else (if q < 14940041 then (q == 14923010) else (q == 14940041))) else (if q < 14956790 then (if q < 14946214 then (q == 14942351) else (q == 14946214)) else (if q < 14983270 then (q == 14956790) else (q == 14983270)))) else (if q < 15061491 then (if q < 15036552 then (q == 15031467) else (if q < 15057947 then (q == 15036552) else (q == 15057947))) else (if q < 15079386 then (if q < 15074696 then (q == 15061491) else (q == 15074696)) else (if q < 15081862 then (q == 15079386) else (q == 15081862))))))) else (if q < 15598460 then (if q < 15339549 then (if q < 15232927 then (if q < 15147579 then (if q < 15096812 then (q == 15091727) else (if q < 15121194 then (q == 15096812) else (q == 15121194))) else (if q < 15181454 then (if q < 15170812 then (q == 15147579) else (q == 15170812)) else (if q < 15231072 then (q == 15181454) else (q == 15231072)))) else (if q < 15270570 then (if q < 15236471 then (q == 15232927) else (if q < 15256131 then (q == 15236471) else (q == 15256131))) else (if q < 15293187 then (if q < 15272880 then (q == 15270570) else (q == 15272880)) else (if q < 15322800 then (q == 15293187) else (q == 15322800))))) else (if q < 15457496 then (if q < 15407442 then (if q < 15364608 then (q == 15339549) else (if q < 15404830 then (q == 15364608) else (q == 15404830))) else (if q < 15424191 then (if q < 15409915 then (q == 15407442) else (q == 15409915)) else (if q < 15424868 then (q == 15424191) else (q == 15424868)))) else (if q < 15498868 then (if q < 15460106 then (q == 15457496) else (if q < 15497780 then (q == 15460106) else (q == 15497780))) else (if q < 15559128 then (if q < 15513818 then (q == 15498868) else (q == 15513818)) else (if q < 15565973 then (q == 15559128) else (q == 15565973)))))) else (if q < 15828309 then (if q < 15704325 then (if q < 15649466 then (if q < 15623372 then (q == 15598460) else (if q < 15640121 then (q == 15623372) else (q == 15640121))) else (if q < 15687576 then (if q < 15653329 then (q == 15649466) else (q == 15653329)) else (if q < 15692661 then (q == 15687576) else (q == 15692661)))) else (if q < 15737971 then (if q < 15706937 then (q == 15704325) else (if q < 15730805 then (q == 15706937) else (q == 15730805))) else (if q < 15791683 then (if q < 15781998 then (q == 15737971) else (q == 15781998)) else (if q < 15826921 then (q == 15791683) else (q == 15826921))))) else (if q < 15935398 then (if q < 15844347 then (if q < 15841874 then (q == 15828309) else (if q < 15842258 then (q == 15841874) else (q == 15842258))) else (if q < 15922867 then (if q < 15858623 then (q == 15844347) else (q == 15858623)) else (if q < 15928989 then (q == 15922867) else (q == 15928989)))) else (if q < 15995658 then (if q < 15953901 then (if q < 15949347 then (q == 15935398) else (q == 15949347)) else (if q < 15966663 then (q == 15953901) else (q == 15966663))) else (if q < 16037466 then (if q < 16020717 then (q == 15995658) else (q == 16020717)) else (if q < 16070335 then (q == 16037466) else (q == 16070335))))))))) else (if q < 18037326 then (if q < 17115276 then (if q < 16578976 then (if q < 16296230 then (if q < 16236647 then (if q < 16154977 then (if q < 16087084 then (q == 16084995) else (if q < 16124327 then (q == 16087084) else (q == 16124327))) else (if q < 16172403 then (if q < 16171726 then (q == 16154977) else (q == 16171726)) else (if q < 16235970 then (q == 16172403) else (q == 16235970)))) else (if q < 16253396 then (if q < 16245315 then (q == 16236647) else (if q < 16249304 then (q == 16245315) else (q == 16249304))) else (if q < 16276013 then (if q < 16259264 then (q == 16253396) else (q == 16259264)) else (if q < 16279876 then (q == 16276013) else (q == 16279876))))) else (if q < 16438107 then (if q < 16367741 then (if q < 16305575 then (q == 16296230) else (if q < 16330067 then (q == 16305575) else (q == 16330067))) else (if q < 16387656 then (if q < 16370907 then (q == 16367741) else (q == 16370907)) else (if q < 16390268 then (q == 16387656) else (q == 16390268)))) else (if q < 16479384 then (if q < 16454472 then (q == 16438107) else (if q < 16454856 then (q == 16454472) else (q == 16454856))) else (if q < 16532050 then (if q < 16514732 then (q == 16479384) else (q == 16514732)) else (if q < 16539644 then (q == 16532050) else (q == 16539644)))))) else (if q < 16832530 then (if q < 16704048 then (if q < 16670402 then (if q < 16589793 then (q == 16578976) else (if q < 16592310 then (q == 16589793) else (q == 16592310))) else (if q < 16696882 then (if q < 16680844 then (q == 16670402) else (q == 16680844)) else (if q < 16698270 then (q == 16696882) else (q == 16698270)))) else (if q < 16730662 then (if q < 16714624 then (q == 16704048) else (if q < 16720797 then (q == 16714624) else (q == 16720797))) else (if q < 16743193 then (if q < 16741104 then (q == 16730662) else (q == 16741104)) else (if q < 16794386 then (q == 16743193) else (q == 16794386))))) else (if q < 17003543 then (if q < 16905413 then (if q < 16854646 then (q == 16832530) else (if q < 16871862 then (q == 16854646) else (q == 16871862))) else (if q < 16932122 then (if q < 16909505 then (q == 16905413) else (q == 16909505)) else (if q < 16961735 then (q == 16932122) else (q == 16961735)))) else (if q < 17043765 then (if q < 17023850 then (q == 17003543) else (if q < 17040599 then (q == 17023850) else (q == 17040599))) else (if q < 17063803 then (if q < 17046377 then (q == 17043765) else (q == 17046377)) else (if q < 17097383 then (q == 17063803) else (q == 17097383))))))) else (if q < 17488639 then (if q < 17292264 then (if q < 17188159 then (if q < 17136715 then (if q < 17118820 then (q == 17115276) else (if q < 17135493 then (q == 17118820) else (q == 17135493))) else (if q < 17152242 then (if q < 17137803 then (q == 17136715) else (q == 17137803)) else (if q < 17175536 then (q == 17152242) else (q == 17175536)))) else (if q < 17271652 then (if q < 17198063 then (q == 17188159) else (if q < 17204908 then (q == 17198063) else (q == 17204908))) else (if q < 17288401 then (if q < 17287179 then (q == 17271652) else (q == 17287179)) else (if q < 17289791 then (q == 17288401) else (q == 17289791))))) else (if q < 17380129 then (if q < 17339845 then (if q < 17306540 then (q == 17292264) else (if q < 17326511 then (q == 17306540) else (q == 17326511))) else (if q < 17354379 then (if q < 17342455 then (q == 17339845) else (q == 17342455)) else (if q < 17376906 then (q == 17354379) else (q == 17376906)))) else (if q < 17462159 then (if q < 17414580 then (q == 17380129) else (if q < 17450495 then (q == 17414580) else (q == 17450495))) else (if q < 17467244 then (if q < 17464771 then (q == 17462159) else (q == 17464771)) else (if q < 17480809 then (q == 17467244) else (q == 17480809)))))) else (if q < 17771385 then (if q < 17680701 then (if q < 17602181 then (if q < 17549517 then (q == 17488639) else (if q < 17566266 then (q == 17549517) else (q == 17566266))) else (if q < 17620320 then (if q < 17616457 then (q == 17602181) else (q == 17616457)) else (if q < 17659652 then (q == 17620320) else (q == 17659652)))) else (if q < 17709270 then (if q < 17693232 then (q == 17680701) else (if q < 17707181 then (q == 17693232) else (q == 17707181))) else (if q < 17723930 then (if q < 17710658 then (q == 17709270) else (q == 17710658)) else (if q < 17753492 then (q == 17723930) else (q == 17753492))))) else (if q < 17849012 then (if q < 17793912 then (if q < 17774929 then (q == 17771385) else (if q < 17788134 then (q == 17774929) else (q == 17788134))) else (if q < 17811338 then (if q < 17795300 then (q == 17793912) else (q == 17795300)) else (if q < 17844918 then (q == 17811338) else (q == 17844918)))) else (if q < 17962649 then (if q < 17902389 then (if q < 17884250 then (q == 17849012) else (q == 17884250)) else (if q < 17944510 then (q == 17902389) else (q == 17944510))) else (if q < 18011230 then (if q < 18006676 then (q == 17962649) else (q == 18006676)) else (if q < 18036238 then (q == 18011230) else (q == 18036238)))))))) else (if q < 19236051 then (if q < 18662785 then (if q < 18336810 then (if q < 18178579 then (if q < 18054075 then (if q < 18037710 then (q == 18037326) else (if q < 18052987 then (q == 18037710) else (q == 18052987))) else (if q < 18127664 then (if q < 18118319 then (q == 18054075) else (q == 18118319)) else (if q < 18162115 then (q == 18127664) else (q == 18162115)))) else (if q < 18222375 then (if q < 18187924 then (q == 18178579) else (if q < 18212306 then (q == 18187924) else (q == 18212306))) else (if q < 18319779 then (if q < 18272566 then (q == 18222375) else (q == 18272566)) else (if q < 18320456 then (q == 18319779) else (q == 18320456))))) else (if q < 18471465 then (if q < 18366767 then (if q < 18337205 then (q == 18336810) else (if q < 18353559 then (q == 18337205) else (q == 18353559))) else (if q < 18428236 then (if q < 18380039 then (q == 18366767) else (q == 18380039)) else (if q < 18454716 then (q == 18428236) else (q == 18454716)))) else (if q < 18505121 then (if q < 18488496 then (q == 18471465) else (if q < 18501027 then (q == 18488496) else (q == 18501027))) else (if q < 18596973 then (if q < 18563193 then (q == 18505121) else (q == 18563193)) else (if q < 18623453 then (q == 18596973) else (q == 18623453)))))) else (if q < 18910076 then (if q < 18774428 then (if q < 18719569 then (if q < 18667339 then (q == 18662785) else (if q < 18710184 then (q == 18667339) else (q == 18710184))) else (if q < 18754211 then (if q < 18736318 then (q == 18719569) else (q == 18736318)) else (if q < 18761377 then (q == 18754211) else (q == 18761377)))) else (if q < 18798433 then (if q < 18783773 then (q == 18774428) else (if q < 18787762 then (q == 18783773) else (q == 18787762))) else (if q < 18814471 then (if q < 18800522 then (q == 18798433) else (q == 18800522)) else (if q < 18821637 then (q == 18814471) else (q == 18821637))))) else (if q < 19064374 then (if q < 18962742 then (if q < 18926114 then (q == 18910076) else (if q < 18928726 then (q == 18926114) else (q == 18928726))) else (if q < 19019064 then (if q < 18993314 then (q == 18962742) else (q == 18993314)) else (if q < 19050098 then (q == 19019064) else (q == 19050098)))) else (if q < 19127574 then (if q < 19101094 then (if q < 19084345 then (q == 19064374) else (q == 19084345)) else (if q < 19103706 then (q == 19101094) else (q == 19103706))) else (if q < 19192822 then (if q < 19188452 then (q == 19127574) else (q == 19188452)) else (if q < 19219302 then (q == 19192822) else (q == 19219302))))))) else (if q < 19764510 then (if q < 19417486 then (if q < 19332844 then (if q < 19255392 then (if q < 19238643 then (q == 19236051) else (if q < 19253082 then (q == 19238643) else (q == 19253082))) else (if q < 19296929 then (if q < 19259255 then (q == 19255392) else (q == 19259255)) else (if q < 19332167 then (q == 19296929) else (q == 19332167)))) else (if q < 19349593 then (if q < 19344508 then (q == 19332844) else (if q < 19347120 then (q == 19344508) else (q == 19347120))) else (if q < 19392427 then (if q < 19370988 then (q == 19349593) else (q == 19370988)) else (if q < 19410320 then (q == 19392427) else (q == 19410320))))) else (if q < 19606846 then (if q < 19483853 then (if q < 19434235 then (q == 19417486) else (if q < 19467104 then (q == 19434235) else (q == 19467104))) else (if q < 19569172 then (if q < 19545968 then (q == 19483853) else (q == 19545968)) else (if q < 19575581 then (q == 19569172) else (q == 19575581)))) else (if q < 19675173 then (if q < 19635841 then (q == 19606846) else (if q < 19660223 then (q == 19635841) else (q == 19660223))) else (if q < 19677649 then (if q < 19676261 then (q == 19675173) else (q == 19676261)) else (if q < 19720483 then (q == 19677649) else (q == 19720483)))))) else (if q < 20044464 then (if q < 19911501 then (if q < 19811909 then (if q < 19766599 then (q == 19764510) else (if q < 19810821 then (q == 19766599) else (q == 19810821))) else (if q < 19851241 then (if q < 19826859 then (q == 19811909) else (q == 19826859)) else (if q < 19876153 then (q == 19851241) else (q == 19876153)))) else (if q < 20000617 then (if q < 19936413 then (q == 19911501) else (if q < 19953038 then (q == 19936413) else (q == 19953038))) else (if q < 20005702 then (if q < 20003229 then (q == 20000617) else (q == 20003229)) else (if q < 20019978 then (q == 20005702) else (q == 20019978))))) else (if q < 20219159 then (if q < 20104724 then (if q < 20094655 then (q == 20044464) else (if q < 20095039 then (q == 20094655) else (q == 20095039))) else (if q < 20154915 then (if q < 20139962 then (q == 20104724) else (q == 20139962)) else (if q < 20202128 then (q == 20154915) else (q == 20202128)))) else (if q < 20262388 then (if q < 20235908 then (if q < 20231690 then (q == 20219159) else (q == 20231690)) else (if q < 20248439 then (q == 20235908) else (q == 20248439))) else (if q < 20279704 then (if q < 20262955 then (q == 20262388) else (q == 20262955)) else (if q < 20333758 then (q == 20279704) else (q == 20333758)))))))))) else (if q < 26511722 then (if q < 23067252 then (if q < 21642164 then (if q < 20993885 then (if q < 20700573 then (if q < 20549011 then (if q < 20437368 then (if q < 20420619 then (q == 20383376) else (if q < 20422708 then (q == 20420619) else (q == 20422708))) else (if q < 20512045 then (if q < 20468018 then (q == 20437368) else (q == 20468018)) else (if q < 20532262 then (q == 20512045) else (q == 20532262)))) else (if q < 20572305 then (if q < 20549688 then (q == 20549011) else (if q < 20558356 then (q == 20549688) else (q == 20558356))) else (if q < 20683948 then (if q < 20680782 then (q == 20572305) else (q == 20680782)) else (if q < 20686560 then (q == 20683948) else (q == 20686560))))) else (if q < 20831757 then (if q < 20751148 then (if q < 20703309 then (q == 20700573) else (if q < 20750764 then (q == 20703309) else (q == 20750764))) else (if q < 20776898 then (if q < 20767513 then (q == 20751148) else (q == 20767513)) else (if q < 20792425 then (q == 20776898) else (q == 20792425)))) else (if q < 20892017 then (if q < 20845091 then (q == 20831757) else (if q < 20858237 then (q == 20845091) else (q == 20858237))) else (if q < 20983443 then (if q < 20966694 then (q == 20892017) else (q == 20966694)) else (if q < 20986055 then (q == 20983443) else (q == 20986055)))))) else (if q < 21336891 then (if q < 21214516 then (if q < 21054763 then (if q < 21009923 then (q == 20993885) else (if q < 21017089 then (q == 21009923) else (q == 21017089))) else (if q < 21168154 then (if q < 21107427 then (q == 21054763) else (q == 21107427)) else (if q < 21184903 then (q == 21168154) else (q == 21184903)))) else (if q < 21276631 then (if q < 21245781 then (q == 21214516) else (if q < 21274776 then (q == 21245781) else (q == 21274776))) else (if q < 21299835 then (if q < 21299158 then (q == 21276631) else (q == 21299158)) else (if q < 21316584 then (q == 21299835) else (q == 21316584))))) else (if q < 21450844 then (if q < 21433007 then (if q < 21359418 then (q == 21336891) else (if q < 21428317 then (q == 21359418) else (q == 21428317))) else (if q < 21448534 then (if q < 21434095 then (q == 21433007) else (q == 21434095)) else (if q < 21449756 then (q == 21448534) else (q == 21449756)))) else (if q < 21542572 then (if q < 21501200 then (q == 21450844) else (if q < 21524433 then (q == 21501200) else (q == 21524433))) else (if q < 21602832 then (if q < 21584693 then (q == 21542572) else (q == 21584693)) else (if q < 21639552 then (q == 21602832) else (q == 21639552))))))) else (if q < 22289019 then (if q < 21993742 then (if q < 21793850 then (if q < 21727621 then (if q < 21693170 then (q == 21642164) else (if q < 21710872 then (q == 21693170) else (q == 21710872))) else (if q < 21763536 then (if q < 21733590 then (q == 21727621) else (q == 21733590)) else (if q < 21777812 then (q == 21763536) else (q == 21777812)))) else (if q < 21870625 then (if q < 21802298 then (q == 21793850) else (if q < 21862558 then (q == 21802298) else (q == 21862558))) else (if q < 21959962 then (if q < 21901890 then (q == 21870625) else (q == 21901890)) else (if q < 21972693 then (q == 21959962) else (q == 21972693))))) else (if q < 22144627 then (if q < 22020222 then (if q < 22006273 then (q == 21993742) else (if q < 22010367 then (q == 22006273) else (q == 22010367))) else (if q < 22084426 then (if q < 22022311 then (q == 22020222) else (q == 22022311)) else (if q < 22106953 then (q == 22084426) else (q == 22106953)))) else (if q < 22180542 then (if q < 22145304 then (q == 22144627) else (if q < 22162053 then (q == 22145304) else (q == 22162053))) else (if q < 22198681 then (if q < 22197291 then (q == 22180542) else (q == 22197291)) else (if q < 22215430 then (q == 22198681) else (q == 22215430)))))) else (if q < 22632820 then (if q < 22431360 then (if q < 22349279 then (if q < 22302968 then (q == 22289019) else (if q < 22319717 then (q == 22302968) else (q == 22319717))) else (if q < 22389699 then (if q < 22350367 then (q == 22349279) else (q == 22350367)) else (if q < 22414611 then (q == 22389699) else (q == 22414611)))) else (if q < 22475156 then (if q < 22440705 then (q == 22431360) else (if q < 22458407 then (q == 22440705) else (q == 22458407))) else (if q < 22589591 then (if q < 22525347 then (q == 22475156) else (q == 22525347)) else (if q < 22616071 then (q == 22589591) else (q == 22616071))))) else (if q < 22767757 then (if q < 22693698 then (if q < 22633497 then (q == 22632820) else (if q < 22649851 then (q == 22633497) else (q == 22649851))) else (if q < 22743889 then (if q < 22741277 then (q == 22693698) else (q == 22741277)) else (if q < 22757902 then (q == 22743889) else (q == 22757902)))) else (if q < 22972350 then (if q < 22876234 then (if q < 22818162 then (q == 22767757) else (q == 22818162)) else (if q < 22915566 then (q == 22876234) else (q == 22915566))) else (if q < 23032610 then (if q < 22975826 then (q == 22972350) else (q == 22975826)) else (if q < 23050503 then (q == 23032610) else (q == 23050503)))))))) else (if q < 24544731 then (if q < 23784239 then (if q < 23501493 then (if q < 23332105 then (if q < 23096814 then (if q < 23074418 then (q == 23067252) else (if q < 23087469 then (q == 23074418) else (q == 23087469))) else (if q < 23241767 then (if q < 23181507 then (q == 23096814) else (q == 23181507)) else (if q < 23315356 then (q == 23241767) else (q == 23315356)))) else (if q < 23399998 then (if q < 23349807 then (q == 23332105) else (if q < 23397386 then (q == 23349807) else (q == 23397386))) else (if q < 23441233 then (if q < 23416747 then (q == 23399998) else (q == 23416747)) else (if q < 23491424 then (q == 23441233) else (q == 23491424))))) else (if q < 23645208 then (if q < 23551684 then (if q < 23505863 then (q == 23501493) else (if q < 23532343 then (q == 23505863) else (q == 23532343))) else (if q < 23609970 then (if q < 23593221 then (q == 23551684) else (q == 23593221)) else (if q < 23628459 then (q == 23609970) else (q == 23628459)))) else (if q < 23723361 then (if q < 23645885 then (q == 23645208) else (if q < 23660161 then (q == 23645885) else (q == 23660161))) else (if q < 23768201 then (if q < 23730527 then (q == 23723361) else (q == 23730527)) else (if q < 23780145 then (q == 23768201) else (q == 23780145)))))) else (if q < 24164282 then (if q < 23989302 then (if q < 23919887 then (if q < 23837616 then (q == 23784239) else (if q < 23888622 then (q == 23837616) else (q == 23888622))) else (if q < 23973264 then (if q < 23927954 then (q == 23919887) else (q == 23927954)) else (if q < 23988214 then (q == 23973264) else (q == 23988214)))) else (if q < 24077551 then (if q < 24026976 then (q == 23989302) else (if q < 24062891 then (q == 24026976) else (q == 24062891))) else (if q < 24097342 then (if q < 24079640 then (q == 24077551) else (q == 24079640)) else (if q < 24147533 then (q == 24097342) else (q == 24147533))))) else (if q < 24357505 then (if q < 24256010 then (if q < 24189194 then (q == 24164282) else (if q < 24205819 then (q == 24189194) else (q == 24205819))) else (if q < 24316270 then (if q < 24266079 then (q == 24256010) else (q == 24266079)) else (if q < 24340756 then (q == 24316270) else (q == 24340756)))) else (if q < 24498420 then (if q < 24407696 then (q == 24357505) else (if q < 24471940 then (q == 24407696) else (q == 24471940))) else (if q < 24515736 then (if q < 24515169 then (q == 24498420) else (q == 24515169)) else (if q < 24532200 then (q == 24515736) else (q == 24532200))))))) else (if q < 25595450 then (if q < 25144798 then (if q < 24845303 then (if q < 24683085 then (if q < 24575996 then (q == 24544731) else (if q < 24673400 then (q == 24575996) else (q == 24673400))) else (if q < 24735749 then (if q < 24733660 then (q == 24683085) else (q == 24733660)) else (if q < 24825086 then (q == 24735749) else (q == 24825086)))) else (if q < 25013614 then (if q < 24939341 then (q == 24845303) else (if q < 24999601 then (q == 24939341) else (q == 24999601))) else (if q < 25089939 then (if q < 25063805 then (q == 25013614) else (q == 25063805)) else (if q < 25128049 then (q == 25089939) else (q == 25128049))))) else (if q < 25407136 then (if q < 25279735 then (if q < 25171278 then (q == 25144798) else (if q < 25232156 then (q == 25171278) else (q == 25232156))) else (if q < 25299096 then (if q < 25282347 then (q == 25279735) else (q == 25282347)) else (if q < 25367804 then (q == 25299096) else (q == 25367804)))) else (if q < 25527557 then (if q < 25481195 then (q == 25407136) else (if q < 25510808 then (q == 25481195) else (q == 25510808))) else (if q < 25558822 then (if q < 25542073 then (q == 25527557) else (q == 25542073)) else (if q < 25589672 then (q == 25558822) else (q == 25589672)))))) else (if q < 26023913 then (if q < 25784810 then (if q < 25650550 then (if q < 25612199 then (q == 25595450) else (if q < 25612876 then (q == 25612199) else (q == 25612876))) else (if q < 25746048 then (if q < 25685788 then (q == 25650550) else (q == 25685788)) else (if q < 25747136 then (q == 25746048) else (q == 25747136)))) else (if q < 25894945 then (if q < 25837474 then (q == 25784810) else (if q < 25855613 then (q == 25837474) else (q == 25855613))) else (if q < 25963653 then (if q < 25955205 then (q == 25894945) else (q == 25955205)) else (if q < 25979691 then (q == 25963653) else (q == 25979691))))) else (if q < 26273003 then (if q < 26115339 then (if q < 26029882 then (q == 26023913) else (if q < 26046631 then (q == 26029882) else (q == 26046631))) else (if q < 26183666 then (if q < 26154671 then (q == 26115339) else (q == 26154671)) else (if q < 26214931 then (q == 26183666) else (q == 26214931)))) else (if q < 26440919 then (if q < 26323408 then (if q < 26306659 then (q == 26273003) else (q == 26306659)) else (if q < 26398085 then (q == 26323408) else (q == 26398085))) else (if q < 26458345 then (if q < 26457668 then (q == 26440919) else (q == 26457668)) else (if q < 26493583 then (q == 26458345) else (q == 26493583))))))))) else (if q < 32050566 then (if q < 28811461 then (if q < 27713039 then (if q < 27070943 then (if q < 26771448 then (if q < 26616009 then (if q < 26555749 then (q == 26511722) else (if q < 26602060 then (q == 26555749) else (q == 26602060))) else (if q < 26727652 then (if q < 26702740 then (q == 26616009) else (q == 26702740)) else (if q < 26740414 then (q == 26727652) else (q == 26740414)))) else (if q < 26989990 then (if q < 26902632 then (q == 26771448) else (if q < 26929112 then (q == 26902632) else (q == 26929112))) else (if q < 27054194 then (if q < 27006739 then (q == 26989990) else (q == 27006739)) else (if q < 27056930 then (q == 27054194) else (q == 27056930))))) else (if q < 27477799 then (if q < 27285391 then (if q < 27211858 then (q == 27070943) else (if q < 27228607 then (q == 27211858) else (q == 27228607))) else (if q < 27363544 then (if q < 27289485 then (q == 27285391) else (q == 27289485)) else (if q < 27423745 then (q == 27363544) else (q == 27423745)))) else (if q < 27602588 then (if q < 27494548 then (q == 27477799) else (if q < 27568137 then (q == 27494548) else (q == 27568137))) else (if q < 27652779 then (if q < 27628397 then (q == 27602588) else (q == 27628397)) else (if q < 27662848 then (q == 27652779) else (q == 27662848)))))) else (if q < 28224246 then (if q < 27945594 then (if q < 27804465 then (if q < 27737525 then (q == 27713039) else (if q < 27754274 then (q == 27737525) else (q == 27754274))) else (if q < 27906262 then (if q < 27846002 then (q == 27804465) else (q == 27846002)) else (if q < 27941500 then (q == 27906262) else (q == 27941500)))) else (if q < 28081242 then (if q < 28037020 then (q == 27945594) else (if q < 28079854 then (q == 28037020) else (q == 28079854))) else (if q < 28150657 then (if q < 28097280 then (q == 28081242) else (q == 28097280)) else (if q < 28188331 then (q == 28150657) else (q == 28188331))))) else (if q < 28498248 then (if q < 28340017 then (if q < 28240995 then (q == 28224246) else (if q < 28323268 then (q == 28240995) else (q == 28323268))) else (if q < 28410383 then (if q < 28375932 then (q == 28340017) else (q == 28375932)) else (if q < 28460574 then (q == 28410383) else (q == 28460574)))) else (if q < 28569051 then (if q < 28502111 then (q == 28498248) else (if q < 28518860 then (q == 28502111) else (q == 28518860))) else (if q < 28693129 then (if q < 28653797 then (q == 28569051) else (q == 28653797)) else (if q < 28784981 then (q == 28693129) else (q == 28784981))))))) else (if q < 30292732 then (if q < 29794854 then (if q < 29441090 then (if q < 28986441 then (if q < 28828777 then (q == 28811461) else (if q < 28935866 then (q == 28828777) else (q == 28935866))) else (if q < 29047319 then (if q < 28996126 then (q == 28986441) else (q == 28996126)) else (if q < 29252382 then (q == 29047319) else (q == 29252382)))) else (if q < 29545197 then (if q < 29484937 then (q == 29441090) else (if q < 29535128 then (q == 29484937) else (q == 29535128))) else (if q < 29703428 then (if q < 29595388 then (q == 29545197) else (q == 29595388)) else (if q < 29720177 then (q == 29703428) else (q == 29720177))))) else (if q < 29998829 then (if q < 29908491 then (if q < 29823849 then (q == 29794854) else (if q < 29855114 then (q == 29823849) else (q == 29855114))) else (if q < 29962203 then (if q < 29946165 then (q == 29908491) else (q == 29946165)) else (if q < 29963591 then (q == 29962203) else (q == 29963591)))) else (if q < 30141046 then (if q < 30097851 then (q == 29998829) else (if q < 30137183 then (q == 30097851) else (q == 30137183))) else (if q < 30207986 then (if q < 30191237 then (q == 30141046) else (q == 30191237)) else (if q < 30276694 then (q == 30207986) else (q == 30276694)))))) else (if q < 31303031 then (if q < 30693700 then (if q < 30450963 then (if q < 30342923 then (q == 30292732) else (if q < 30380597 then (q == 30342923) else (q == 30380597))) else (if q < 30559440 then (if q < 30467712 then (q == 30450963) else (q == 30467712)) else (if q < 30619700 then (q == 30559440) else (q == 30619700)))) else (if q < 30868790 then (if q < 30711126 then (q == 30693700) else (if q < 30753960 then (q == 30711126) else (q == 30753960))) else (if q < 31053455 then (if q < 31036706 then (q == 30868790) else (q == 31036706)) else (if q < 31242771 then (q == 31053455) else (q == 31242771))))) else (if q < 31736786 then (if q < 31585100 then (if q < 31367235 then (q == 31303031) else (if q < 31524899 then (q == 31367235) else (q == 31524899))) else (if q < 31602526 then (if q < 31585777 then (q == 31585100) else (q == 31585777)) else (if q < 31720037 then (q == 31602526) else (q == 31720037)))) else (if q < 31898880 then (if q < 31828514 then (if q < 31790840 then (q == 31736786) else (q == 31790840)) else (if q < 31881178 then (q == 31828514) else (q == 31881178))) else (if q < 31965820 then (if q < 31915629 then (q == 31898880) else (q == 31915629)) else (if q < 32019532 then (q == 31965820) else (q == 32019532)))))))) else (if q < 36494667 then (if q < 34123558 then (if q < 32811289 then (if q < 32392895 then (if q < 32258635 then (if q < 32159043 then (q == 32050566) else (if q < 32198375 then (q == 32159043) else (q == 32198375))) else (if q < 32333312 then (if q < 32332635 then (q == 32258635) else (q == 32332635)) else (if q < 32350061 then (q == 32333312) else (q == 32350061)))) else (if q < 32537287 then (if q < 32484623 then (q == 32392895) else (if q < 32501372 then (q == 32484623) else (q == 32501372))) else (if q < 32636309 then (if q < 32576049 then (q == 32537287) else (q == 32576049)) else (if q < 32675641 then (q == 32636309) else (q == 32675641))))) else (if q < 33777366 then (if q < 33232158 then (if q < 32815152 then (q == 32811289) else (if q < 33006170 then (q == 32815152) else (q == 33006170))) else (if q < 33360360 then (if q < 33248907 then (q == 33232158) else (q == 33248907)) else (if q < 33467449 then (q == 33360360) else (q == 33467449)))) else (if q < 33848169 then (if q < 33781229 then (q == 33777366) else (if q < 33797978 then (q == 33781229) else (q == 33797978))) else (if q < 34016469 then (if q < 33956209 then (q == 33848169) else (q == 33956209)) else (if q < 34107895 then (q == 34016469) else (q == 34107895)))))) else (if q < 35225283 then (if q < 34504278 then (if q < 34275244 then (if q < 34214984 then (q == 34123558) else (if q < 34259206 then (q == 34214984) else (q == 34259206))) else (if q < 34450224 then (if q < 34433475 then (q == 34275244) else (q == 34433475)) else (if q < 34454087 then (q == 34450224) else (q == 34454087)))) else (if q < 34764004 then (if q < 34541952 then (q == 34504278) else (if q < 34693638 then (q == 34541952) else (q == 34693638))) else (if q < 34872481 then (if q < 34871093 then (q == 34764004) else (q == 34871093)) else (if q < 35006741 then (q == 34872481) else (q == 35006741))))) else (if q < 35898818 then (if q < 35555812 then (if q < 35289487 then (q == 35225283) else (if q < 35349747 then (q == 35289487) else (q == 35349747))) else (if q < 35881392 then (if q < 35838558 then (q == 35555812) else (q == 35838558)) else (if q < 35898141 then (q == 35881392) else (q == 35898141)))) else (if q < 36180887 then (if q < 36033078 then (if q < 35972818 then (q == 35898818) else (q == 35972818)) else (if q < 36141555 then (q == 36033078) else (q == 36141555))) else (if q < 36315824 then (if q < 36211921 then (q == 36180887) else (q == 36211921)) else (if q < 36332573 then (q == 36315824) else (q == 36332573))))))) else (if q < 40134173 then (if q < 38090407 then (if q < 36889090 then (if q < 36645676 then (if q < 36511416 then (q == 36494667) else (if q < 36628927 then (q == 36511416) else (q == 36628927))) else (if q < 36737404 then (if q < 36646353 then (q == 36645676) else (q == 36646353)) else (if q < 36797664 then (q == 36737404) else (q == 36797664)))) else (if q < 37545199 then (if q < 36928422 then (q == 36889090) else (if q < 36988682 then (q == 36928422) else (q == 36988682))) else (if q < 37780490 then (if q < 37763741 then (q == 37545199) else (q == 37763741)) else (if q < 37938721 then (q == 37780490) else (q == 37938721))))) else (if q < 38686256 then (if q < 38376339 then (if q < 38094270 then (q == 38090407) else (if q < 38269250 then (q == 38094270) else (q == 38269250))) else (if q < 38511276 then (if q < 38436599 then (q == 38376339) else (q == 38436599)) else (if q < 38528025 then (q == 38511276) else (q == 38528025)))) else (if q < 39184134 then (if q < 38746516 then (q == 38686256) else (if q < 38854993 then (q == 38746516) else (q == 38854993))) else (if q < 39602528 then (if q < 39538324 then (q == 39184134) else (q == 39538324)) else (if q < 39821070 then (q == 39602528) else (q == 39821070)))))) else (if q < 42076782 then (if q < 40628865 then (if q < 40285859 then (if q < 40151599 then (q == 40134173) else (if q < 40194433 then (q == 40151599) else (q == 40194433))) else (if q < 40493928 then (if q < 40477179 then (q == 40285859) else (q == 40477179)) else (if q < 40568605 then (q == 40493928) else (q == 40568605)))) else (if q < 41050445 then (if q < 40807708 then (q == 40628865) else (if q < 40941968 then (q == 40807708) else (q == 40941968))) else (if q < 41241463 then (if q < 41224714 then (q == 41050445) else (q == 41224714)) else (if q < 42016522 then (q == 41241463) else (q == 42016522))))) else (if q < 44447214 then (if q < 42689380 then (if q < 42251762 then (q == 42076782) else (if q < 42672631 then (q == 42251762) else (q == 42672631))) else (if q < 42999297 then (if q < 42824317 then (q == 42689380) else (q == 42824317)) else (if q < 44134111 then (q == 42999297) else (q == 44134111)))) else (if q < 45537755 then (if q < 44790220 then (if q < 44729960 then (q == 44447214) else (q == 44729960)) else (if q < 44881646 then (q == 44790220) else (q == 44881646))) else (if q < 46985672 then (if q < 46329563 then (q == 45537755) else (q == 46329563)) else (if q < 49043001 then (q == 46985672) else (q == 49043001)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk0 : scan (rejectedDemand queries 143179369 12541154 hit5) (upCost.drop 1) 5 65162801 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5Chunk1 : scan (rejectedDemand queries 143179369 12541154 hit5) (upCost.drop 1) 4 62680620 2482181 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 143179369 12541154 hit5) (upCost.drop 0) 5 65162801 0 = false := by
  change scan (rejectedDemand queries 143179369 12541154 hit5) (2482181 :: upCost.drop 1) 5 65162801 0 = false
  exact scan_reassemble (rejectedDemand queries 143179369 12541154 hit5) 2482181 (upCost.drop 1) 5 65162801 0
    (by decide) (by decide) up5Chunk0 up5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 31) 3 49043001 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 31) 2 35071120 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 30) 3 49043001 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 31) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 31) 3 49043001 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 30) 2 35093039 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 29) 3 49043001 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 30) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 30) 3 49043001 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 29) 2 35105483 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 28) 3 49043001 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 29) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 29) 3 49043001 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 28) 2 35149449 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 27) 3 49043001 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 28) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 28) 3 49043001 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 27) 2 35184900 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 26) 3 49043001 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 27) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 27) 3 49043001 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 26) 2 35248583 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 25) 3 49043001 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 26) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 26) 3 49043001 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 25) 2 35356029 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 24) 3 49043001 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 25) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 25) 3 49043001 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 24) 2 35420742 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 23) 3 49043001 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 24) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 24) 3 49043001 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 23) 2 35456119 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 22) 3 49043001 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 23) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 23) 3 49043001 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 22) 2 35533322 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 21) 3 49043001 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 22) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 22) 3 49043001 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 21) 2 35575316 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 20) 3 49043001 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 21) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 21) 3 49043001 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 20) 2 35666521 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 19) 3 49043001 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 20) 3 49043001 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 20) 3 49043001 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 19) 2 36071093 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 18) 3 49043001 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 19) 3 49043001 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 19) 3 49043001 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 18) 2 36214240 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 17) 3 49043001 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 18) 3 49043001 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 18) 3 49043001 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 17) 2 36454971 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 16) 3 49043001 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 17) 3 49043001 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 17) 3 49043001 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 16) 2 36542578 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 15) 3 49043001 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 16) 3 49043001 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 16) 3 49043001 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 15) 2 37040842 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 14) 3 49043001 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 15) 3 49043001 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 15) 3 49043001 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 14) 2 37153347 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 13) 3 49043001 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 14) 3 49043001 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 14) 3 49043001 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 13) 2 37518712 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 12) 3 49043001 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 13) 3 49043001 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 13) 3 49043001 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 12) 2 37928456 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 11) 3 49043001 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 3 49043001 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 3 49043001 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 12) 2 38227975 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 12) 1 27113430 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 11) 2 38227975 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 38227975 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 38227975 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 10) 3 49043001 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 3 49043001 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 3 49043001 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 12) 2 38719428 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 12) 1 27604883 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 11) 2 38719428 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 38719428 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 38719428 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 11) 1 27904402 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 10) 2 38719428 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 38719428 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 38719428 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 9) 3 49043001 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 3 49043001 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 3 49043001 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 12) 2 39264764 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 12) 1 28150219 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 11) 2 39264764 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 39264764 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 39264764 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 11) 1 28449738 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 10) 2 39264764 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 39264764 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 39264764 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 10) 1 28941191 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 9) 2 39264764 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 39264764 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 39264764 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 8) 3 49043001 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 3 49043001 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 3 49043001 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 12) 2 39459170 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 12) 1 28344625 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 11) 2 39459170 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 39459170 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 39459170 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 11) 1 28644144 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 10) 2 39459170 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 39459170 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 39459170 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 10) 1 29135597 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 9) 2 39459170 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 39459170 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 39459170 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 9) 1 29680933 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 8) 2 39459170 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 39459170 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 39459170 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 7) 3 49043001 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 3 49043001 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 3 49043001 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 12) 2 40532421 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 12) 1 29417876 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 11) 2 40532421 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 40532421 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 40532421 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 11) 1 29717395 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 10) 2 40532421 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 40532421 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 40532421 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 10) 1 30208848 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 9) 2 40532421 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 40532421 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 40532421 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 9) 1 30754184 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 8) 2 40532421 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 40532421 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 40532421 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 8) 1 30948590 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 7) 2 40532421 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 40532421 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 40532421 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 6) 3 49043001 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 3 49043001 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 3 49043001 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 12) 2 40768357 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 12) 1 29653812 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 11) 2 40768357 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 40768357 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 40768357 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 11) 1 29953331 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 10) 2 40768357 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 40768357 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 40768357 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 10) 1 30444784 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 9) 2 40768357 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 40768357 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 40768357 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 9) 1 30990120 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 8) 2 40768357 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 40768357 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 40768357 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 8) 1 31184526 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 7) 2 40768357 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 40768357 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 40768357 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 7) 1 32257777 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 6) 2 40768357 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 40768357 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 40768357 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 5) 3 49043001 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 3 49043001 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 3 49043001 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 12) 2 41262734 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 12) 1 30148189 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 11) 2 41262734 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 41262734 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 41262734 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 11) 1 30447708 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 10) 2 41262734 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 41262734 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 41262734 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 10) 1 30939161 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 9) 2 41262734 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 41262734 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 41262734 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 9) 1 31484497 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 8) 2 41262734 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 41262734 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 41262734 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 8) 1 31678903 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 7) 2 41262734 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 41262734 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 41262734 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 7) 1 32752154 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 6) 2 41262734 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 41262734 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 41262734 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 6) 1 32988090 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 5) 2 41262734 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 41262734 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 41262734 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 4) 3 49043001 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 3 49043001 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 3 49043001 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 12) 2 41521487 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 12) 1 30406942 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 11) 2 41521487 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 41521487 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 41521487 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 11) 1 30706461 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 10) 2 41521487 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 41521487 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 41521487 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 10) 1 31197914 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 9) 2 41521487 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 41521487 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 41521487 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 9) 1 31743250 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 8) 2 41521487 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 41521487 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 41521487 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 8) 1 31937656 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 7) 2 41521487 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 41521487 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 41521487 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 7) 1 33010907 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 6) 2 41521487 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 41521487 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 41521487 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 6) 1 33246843 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 5) 2 41521487 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 41521487 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 41521487 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 5) 1 33741220 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 4) 2 41521487 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 41521487 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 41521487 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 3) 3 49043001 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 3 49043001 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 3 49043001 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 12) 2 43245988 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 12) 1 32131443 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 11) 2 43245988 5797013 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 43245988 5797013 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 43245988 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 11) 1 32430962 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 10) 2 43245988 5797013 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 43245988 5797013 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 43245988 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 10) 1 32922415 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 9) 2 43245988 5797013 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 43245988 5797013 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 43245988 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 9) 1 33467751 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 8) 2 43245988 5797013 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 43245988 5797013 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 43245988 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 8) 1 33662157 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 7) 2 43245988 5797013 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 43245988 5797013 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 43245988 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 7) 1 34735408 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 6) 2 43245988 5797013 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 43245988 5797013 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 43245988 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 6) 1 34971344 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 5) 2 43245988 5797013 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 43245988 5797013 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 43245988 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 5) 1 35465721 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 4) 2 43245988 5797013 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 43245988 5797013 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 43245988 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 4) 1 35724474 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 3) 2 43245988 5797013 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 2 43245988 5797013 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 2 43245988 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 2) 3 49043001 0 = false := by
  change scan (hit5) (5797013 :: downCost.drop 3) 3 49043001 0 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 3) 3 49043001 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 12) 2 45291213 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 12) 1 34176668 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 11) 2 45291213 3751788 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 45291213 3751788 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 45291213 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 11) 1 34476187 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 10) 2 45291213 3751788 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 45291213 3751788 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 45291213 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 10) 1 34967640 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 9) 2 45291213 3751788 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 45291213 3751788 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 45291213 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 9) 1 35512976 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 8) 2 45291213 3751788 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 45291213 3751788 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 45291213 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 8) 1 35707382 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 7) 2 45291213 3751788 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 45291213 3751788 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 45291213 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 7) 1 36780633 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 6) 2 45291213 3751788 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 45291213 3751788 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 45291213 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 6) 1 37016569 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 5) 2 45291213 3751788 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 45291213 3751788 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 45291213 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 5) 1 37510946 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 4) 2 45291213 3751788 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 45291213 3751788 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 45291213 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 4) 1 37769699 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 3) 2 45291213 3751788 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 2 45291213 3751788 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 2 45291213 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 3) 1 39494200 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 2) 2 45291213 3751788 = false := by
  change scan (hit5) (5797013 :: downCost.drop 3) 2 45291213 3751788 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 3) 2 45291213 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 1) 3 49043001 0 = false := by
  change scan (hit5) (3751788 :: downCost.drop 2) 3 49043001 0 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 2) 3 49043001 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 12) 2 46050648 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 12) 1 34936103 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 11) 2 46050648 2992353 = false := by
  change scan (hit5) (11114545 :: downCost.drop 12) 2 46050648 2992353 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 12) 2 46050648 2992353
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 11) 1 35235622 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 10) 2 46050648 2992353 = false := by
  change scan (hit5) (10815026 :: downCost.drop 11) 2 46050648 2992353 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 11) 2 46050648 2992353
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 10) 1 35727075 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 9) 2 46050648 2992353 = false := by
  change scan (hit5) (10323573 :: downCost.drop 10) 2 46050648 2992353 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 10) 2 46050648 2992353
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 9) 1 36272411 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 8) 2 46050648 2992353 = false := by
  change scan (hit5) (9778237 :: downCost.drop 9) 2 46050648 2992353 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 9) 2 46050648 2992353
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 8) 1 36466817 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 7) 2 46050648 2992353 = false := by
  change scan (hit5) (9583831 :: downCost.drop 8) 2 46050648 2992353 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 8) 2 46050648 2992353
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 7) 1 37540068 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 6) 2 46050648 2992353 = false := by
  change scan (hit5) (8510580 :: downCost.drop 7) 2 46050648 2992353 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 7) 2 46050648 2992353
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 6) 1 37776004 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 5) 2 46050648 2992353 = false := by
  change scan (hit5) (8274644 :: downCost.drop 6) 2 46050648 2992353 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 6) 2 46050648 2992353
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 5) 1 38270381 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 4) 2 46050648 2992353 = false := by
  change scan (hit5) (7780267 :: downCost.drop 5) 2 46050648 2992353 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 5) 2 46050648 2992353
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 4) 1 38529134 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 3) 2 46050648 2992353 = false := by
  change scan (hit5) (7521514 :: downCost.drop 4) 2 46050648 2992353 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 4) 2 46050648 2992353
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 3) 1 40253635 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 2) 2 46050648 2992353 = false := by
  change scan (hit5) (5797013 :: downCost.drop 3) 2 46050648 2992353 = false
  exact scan_reassemble (hit5) 5797013 (downCost.drop 3) 2 46050648 2992353
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 2) 1 42298860 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 1) 2 46050648 2992353 = false := by
  change scan (hit5) (3751788 :: downCost.drop 2) 2 46050648 2992353 = false
  exact scan_reassemble (hit5) 3751788 (downCost.drop 2) 2 46050648 2992353
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 49043001 0 = false := by
  change scan (hit5) (2992353 :: downCost.drop 1) 3 49043001 0 = false
  exact scan_reassemble (hit5) 2992353 (downCost.drop 1) 3 49043001 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143179369 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143179369 77703955 3 5 12541154 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2992353,3751788,5797013] : List ℕ).toFinset downCost.toFinset 3 5797013 12541154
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := SparseExchangePoints.answer
