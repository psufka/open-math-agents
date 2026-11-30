import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+74792972 := by decide +kernel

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
private def hit5Block0 (q : ℕ) : Bool := (if q < 33455753 then (if q < 33322628 then (if q < 33258445 then (if q < 33236824 then (if q < 33145836 then (q == 33139146) else (if q < 33230572 then (q == 33145836) else (q == 33230572))) else (if q < 33243636 then (q == 33236824) else (if q < 33254582 then (q == 33243636) else (q == 33254582)))) else (if q < 33280773 then (if q < 33259955 then (q == 33258445) else (if q < 33275135 then (q == 33259955) else (q == 33275135))) else (if q < 33297075 then (q == 33280773) else (if q < 33300938 then (q == 33297075) else (q == 33300938))))) else (if q < 33341433 then (if q < 33328799 then (if q < 33324159 then (q == 33322628) else (if q < 33328250 then (q == 33324159) else (q == 33328250))) else (if q < 33330164 then (q == 33328799) else (if q < 33331436 then (q == 33330164) else (q == 33331436)))) else (if q < 33414054 then (if q < 33349910 then (q == 33341433) else (if q < 33374947 then (q == 33349910) else (q == 33374947))) else (if q < 33421590 then (q == 33414054) else (if q < 33433425 then (q == 33421590) else (q == 33433425)))))) else (if q < 33734693 then (if q < 33600433 then (if q < 33476370 then (if q < 33465101 then (q == 33455753) else (if q < 33466373 then (q == 33465101) else (q == 33466373))) else (if q < 33503779 then (q == 33476370) else (if q < 33588569 then (q == 33503779) else (q == 33588569)))) else (if q < 33643944 then (if q < 33600774 then (q == 33600433) else (if q < 33641353 then (q == 33600774) else (q == 33641353))) else (if q < 33651350 then (q == 33643944) else (if q < 33692200 then (q == 33651350) else (q == 33692200))))) else (if q < 33910691 then (if q < 33778204 then (if q < 33735370 then (q == 33734693) else (if q < 33763549 then (q == 33735370) else (q == 33763549))) else (if q < 33873230 then (q == 33778204) else (if q < 33886681 then (q == 33873230) else (q == 33886681)))) else (if q < 33941397 then (if q < 33916064 then (q == 33910691) else (if q < 33931244 then (q == 33916064) else (q == 33931244))) else (if q < 33978107 then (q == 33941397) else (if q < 33984359 then (q == 33978107) else (q == 33984359)))))))
private def hit5Block1 (q : ℕ) : Bool := (if q < 34744992 then (if q < 34348309 then (if q < 34121972 then (if q < 34070163 then (if q < 34019168 then (q == 34007490) else (if q < 34035444 then (q == 34019168) else (q == 34035444))) else (if q < 34076334 then (q == 34070163) else (if q < 34077699 then (q == 34076334) else (q == 34077699)))) else (if q < 34251314 then (if q < 34201167 then (q == 34121972) else (if q < 34215559 then (q == 34201167) else (q == 34215559))) else (if q < 34256909 then (q == 34251314) else (if q < 34336104 then (q == 34256909) else (q == 34336104))))) else (if q < 34590567 then (if q < 34435752 then (if q < 34350496 then (q == 34348309) else (if q < 34431889 then (q == 34350496) else (q == 34431889))) else (if q < 34511084 then (q == 34435752) else (if q < 34529339 then (q == 34511084) else (q == 34529339)))) else (if q < 34663599 then (if q < 34610732 then (q == 34590567) else (if q < 34634216 then (q == 34610732) else (q == 34634216))) else (if q < 34691553 then (q == 34663599) else (if q < 34702499 then (q == 34691553) else (q == 34702499)))))) else (if q < 35004444 then (if q < 34861971 then (if q < 34776167 then (if q < 34766703 then (q == 34744992) else (if q < 34772076 then (q == 34766703) else (q == 34772076))) else (if q < 34778081 then (q == 34776167) else (if q < 34786164 then (q == 34778081) else (q == 34786164)))) else (if q < 34913018 then (if q < 34869507 then (q == 34861971) else (if q < 34903670 then (q == 34869507) else (q == 34903670))) else (if q < 34963094 then (q == 34913018) else (if q < 34973436 then (q == 34963094) else (q == 34973436))))) else (if q < 35196475 then (if q < 35099267 then (if q < 35087998 then (q == 35004444) else (if q < 35089270 then (q == 35087998) else (q == 35089270))) else (if q < 35179424 then (q == 35099267) else (if q < 35183287 then (q == 35179424) else (q == 35183287)))) else (if q < 35338102 then (if q < 35246676 then (q == 35196475) else (if q < 35315774 then (q == 35246676) else (q == 35315774))) else (if q < 35358267 then (q == 35338102) else (if q < 35358608 then (q == 35358267) else (q == 35358608)))))))
private def hit5Block2 (q : ℕ) : Bool := (if q < 36042237 then (if q < 35660553 then (if q < 35523702 then (if q < 35442273 then (if q < 35407239 then (q == 35386128) else (if q < 35432276 then (q == 35407239) else (q == 35432276))) else (if q < 35450034 then (q == 35442273) else (if q < 35518080 then (q == 35450034) else (q == 35518080)))) else (if q < 35617042 then (if q < 35525616 then (q == 35523702) else (if q < 35533699 then (q == 35525616) else (q == 35533699))) else (if q < 35645898 then (q == 35617042) else (if q < 35658103 then (q == 35645898) else (q == 35658103))))) else (if q < 35944010 then (if q < 35798413 then (if q < 35699231 then (q == 35660553) else (if q < 35793040 then (q == 35699231) else (q == 35793040))) else (if q < 35835533 then (q == 35798413) else (if q < 35879806 then (q == 35835533) else (q == 35879806)))) else (if q < 35973393 then (if q < 35959001 then (q == 35944010) else (if q < 35971883 then (q == 35959001) else (q == 35971883))) else (if q < 35988573 then (q == 35973393) else (if q < 35994211 then (q == 35988573) else (q == 35994211)))))) else (if q < 36493081 then (if q < 36273151 then (if q < 36179811 then (if q < 36106143 then (q == 36042237) else (if q < 36133663 then (q == 36106143) else (q == 36133663))) else (if q < 36189808 then (q == 36179811) else (if q < 36214620 then (q == 36189808) else (q == 36214620)))) else (if q < 36393433 then (if q < 36302007 then (q == 36273151) else (if q < 36314238 then (q == 36302007) else (q == 36314238))) else (if q < 36405638 then (q == 36393433) else (if q < 36411011 then (q == 36405638) else (q == 36411011))))) else (if q < 36748882 then (if q < 36627341 then (if q < 36535915 then (q == 36493081) else (if q < 36545948 then (q == 36535915) else (q == 36545948))) else (if q < 36691545 then (q == 36627341) else (if q < 36720928 then (q == 36691545) else (q == 36720928)))) else (if q < 36835410 then (if q < 36786019 then (q == 36748882) else (if q < 36789772 then (q == 36786019) else (q == 36789772))) else (if q < 36970347 then (q == 36835410) else (if q < 36971619 then (q == 36970347) else (q == 36971619)))))))
private def hit5Block3 (q : ℕ) : Bool := (if q < 38030985 then (if q < 37575409 then (if q < 37283450 then (if q < 37149190 then (if q < 37049542 then (q == 36981616) else (if q < 37061773 then (q == 37049542) else (q == 37061773))) else (if q < 37240616 then (q == 37149190) else (if q < 37240957 then (q == 37240616) else (q == 37240957)))) else (if q < 37415937 then (if q < 37374876 then (q == 37283450) else (if q < 37391927 then (q == 37374876) else (q == 37391927))) else (if q < 37442128 then (q == 37415937) else (if q < 37489605 then (q == 37442128) else (q == 37489605))))) else (if q < 37717882 then (if q < 37626456 then (if q < 37581580 then (q == 37575409) else (if q < 37582945 then (q == 37581580) else (q == 37582945))) else (if q < 37627728 then (q == 37626456) else (if q < 37637725 then (q == 37627728) else (q == 37637725)))) else (if q < 37855742 then (if q < 37841350 then (q == 37717882) else (if q < 37853555 then (q == 37841350) else (q == 37853555))) else (if q < 37896725 then (q == 37855742) else (if q < 37988492 then (q == 37896725) else (q == 37988492)))))) else (if q < 38603277 then (if q < 38373991 then (if q < 38168845 then (if q < 38139462 then (q == 38030985) else (if q < 38163472 then (q == 38139462) else (q == 38163472))) else (if q < 38237689 then (q == 38168845) else (if q < 38330480 then (q == 38237689) else (q == 38330480)))) else (if q < 38509690 then (if q < 38418264 then (q == 38373991) else (if q < 38497459 then (q == 38418264) else (q == 38497459))) else (if q < 38511851 then (q == 38509690) else (if q < 38593244 then (q == 38511851) else (q == 38593244))))) else (if q < 39499457 then (if q < 39259386 then (if q < 39030862 then (q == 38603277) else (if q < 39165799 then (q == 39030862) else (q == 39165799))) else (if q < 39298286 then (q == 39259386) else (if q < 39340779 then (q == 39298286) else (q == 39340779)))) else (if q < 39695054 then (if q < 39611389 then (q == 39499457) else (if q < 39685057 then (q == 39611389) else (q == 39685057))) else (if q < 39778397 then (q == 39695054) else (if q < 39821908 then (q == 39778397) else (q == 39821908)))))))
private def hit5Block4 (q : ℕ) : Bool := (if q < 41493738 then (if q < 40475593 then (if q < 40051194 then (if q < 39954395 then (q == 39913334) else (if q < 40045821 then (q == 39954395) else (q == 40045821))) else (if q < 40088314 then (q == 40051194) else (if q < 40295018 then (q == 40088314) else (q == 40295018)))) else (if q < 40707303 then (if q < 40554788 then (q == 40475593) else (if q < 40701930 then (q == 40554788) else (q == 40701930))) else (if q < 41131702 then (if q < 40788696 then (q == 40707303) else (q == 40788696)) else (if q < 41223128 then (q == 41131702) else (q == 41223128))))) else (if q < 42764632 then (if q < 41970663 then (if q < 41536231 then (q == 41493738) else (if q < 41879237 then (q == 41536231) else (q == 41879237))) else (if q < 42626772 then (if q < 42149847 then (q == 41970663) else (q == 42149847)) else (if q < 42671045 then (q == 42626772) else (q == 42671045)))) else (if q < 44074689 then (if q < 43327154 then (q == 42764632) else (if q < 43418580 then (q == 43327154) else (q == 43418580))) else (if q < 45384483 then (if q < 44207176 then (q == 44074689) else (q == 44207176)) else (if q < 46132018 then (q == 45384483) else (q == 46132018))))))
private def hit5 (q : ℕ) : Bool := (if q < 35386128 then (if q < 34007490 then hit5Block0 q else hit5Block1 q) else (if q < 36981616 then hit5Block2 q else (if q < 39913334 then hit5Block3 q else hit5Block4 q)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 140121294 33125226 hit5) (upCost.drop 0) 5 41667746 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 2) 5 46132018 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 3) 4 40335005 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 4) 3 32813491 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 4) 2 25033224 21098794 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 3) 3 32813491 13318527 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 32813491 13318527 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 32813491 13318527
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 2) 4 40335005 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 4 40335005 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 4 40335005 5797013
    (by decide) (by decide) down5Chunk1 down5Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 1) 5 46132018 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 5 46132018 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 5 46132018 0
    (by decide) (by decide) down5Chunk0 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 4) 4 42380230 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 5) 3 34599963 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 5) 2 26325319 19806699 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 4) 3 34599963 11532055 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 34599963 11532055 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 34599963 11532055
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 3) 4 42380230 3751788 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 4 42380230 3751788 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 4 42380230 3751788
    (by decide) (by decide) down5Chunk7 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 6) 3 34858716 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 6) 2 26348136 19783882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 5) 3 34858716 11273302 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 34858716 11273302 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 34858716 11273302
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 5) 2 26584072 19547946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 4) 3 34858716 11273302 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 34858716 11273302 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 34858716 11273302
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 4) 2 27078449 19053569 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 3) 3 34858716 11273302 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 34858716 11273302 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 34858716 11273302
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 2) 4 42380230 3751788 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 4 42380230 3751788 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 4 42380230 3751788
    (by decide) (by decide) down5Chunk11 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 8) 3 36583217 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 8) 2 26804980 19327038 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 7) 3 36583217 9548801 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 3 36583217 9548801 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 3 36583217 9548801
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 7) 2 26999386 19132632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 6) 3 36583217 9548801 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 3 36583217 9548801 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 3 36583217 9548801
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 8) 2 28072637 18059381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 8) 1 18294400 27837618 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 7) 2 28072637 18059381 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 28072637 18059381 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 28072637 18059381
    (by decide) (by decide) down5Chunk25 down5Chunk26

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 7) 1 18488806 27643212 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 6) 2 28072637 18059381 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 28072637 18059381 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 28072637 18059381
    (by decide) (by decide) down5Chunk27 down5Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 5) 3 36583217 9548801 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 36583217 9548801 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 36583217 9548801
    (by decide) (by decide) down5Chunk24 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 11) 2 28308573 17823445 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 11) 1 17194028 28937990 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 10) 2 28308573 17823445 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 28308573 17823445 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 28308573 17823445
    (by decide) (by decide) down5Chunk31 down5Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 10) 1 17493547 28638471 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 9) 2 28308573 17823445 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 28308573 17823445 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 28308573 17823445
    (by decide) (by decide) down5Chunk33 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 9) 1 17985000 28147018 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 8) 2 28308573 17823445 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 28308573 17823445 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 28308573 17823445
    (by decide) (by decide) down5Chunk35 down5Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 8) 1 18530336 27601682 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 7) 2 28308573 17823445 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 28308573 17823445 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 28308573 17823445
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 7) 1 18724742 27407276 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 6) 2 28308573 17823445 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 28308573 17823445 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 28308573 17823445
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 6) 1 19797993 26334025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 5) 2 28308573 17823445 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 28308573 17823445 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 28308573 17823445
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 4) 3 36583217 9548801 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 36583217 9548801 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 36583217 9548801
    (by decide) (by decide) down5Chunk30 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 11) 2 28802950 17329068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 11) 1 17688405 28443613 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 10) 2 28802950 17329068 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 28802950 17329068 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 28802950 17329068
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 10) 1 17987924 28144094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 9) 2 28802950 17329068 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 28802950 17329068 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 28802950 17329068
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 9) 1 18479377 27652641 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 8) 2 28802950 17329068 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 28802950 17329068 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 28802950 17329068
    (by decide) (by decide) down5Chunk49 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 8) 1 19024713 27107305 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 7) 2 28802950 17329068 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 28802950 17329068 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 28802950 17329068
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 7) 1 19219119 26912899 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 6) 2 28802950 17329068 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 28802950 17329068 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 28802950 17329068
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 6) 1 20292370 25839648 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 5) 2 28802950 17329068 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 28802950 17329068 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 28802950 17329068
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 5) 1 20528306 25603712 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 4) 2 28802950 17329068 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 28802950 17329068 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 28802950 17329068
    (by decide) (by decide) down5Chunk57 down5Chunk58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 3) 3 36583217 9548801 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 36583217 9548801 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 36583217 9548801
    (by decide) (by decide) down5Chunk44 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 11) 2 29061703 17070315 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 11) 1 17947158 28184860 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 10) 2 29061703 17070315 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29061703 17070315 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29061703 17070315
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 10) 1 18246677 27885341 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 9) 2 29061703 17070315 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 29061703 17070315 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 29061703 17070315
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 9) 1 18738130 27393888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 8) 2 29061703 17070315 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 29061703 17070315 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 29061703 17070315
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 8) 1 19283466 26848552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 7) 2 29061703 17070315 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 29061703 17070315 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 29061703 17070315
    (by decide) (by decide) down5Chunk67 down5Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 7) 1 19477872 26654146 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 6) 2 29061703 17070315 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 29061703 17070315 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 29061703 17070315
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 6) 1 20551123 25580895 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 5) 2 29061703 17070315 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 29061703 17070315 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 29061703 17070315
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 5) 1 20787059 25344959 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 4) 2 29061703 17070315 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 29061703 17070315 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 29061703 17070315
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 4) 1 21281436 24850582 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 3) 2 29061703 17070315 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 29061703 17070315 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 29061703 17070315
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 2) 3 36583217 9548801 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 3 36583217 9548801 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 3 36583217 9548801
    (by decide) (by decide) down5Chunk60 down5Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 1) 4 42380230 3751788 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 4 42380230 3751788 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 4 42380230 3751788
    (by decide) (by decide) down5Chunk19 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 5 46132018 0 = false := by
  change scan hit5 (3751788 :: downCost.drop 1) 5 46132018 0 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 1) 5 46132018 0
    (by decide) (by decide) down5Chunk6 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 74792972 5 5 33125226 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([3751788,5797013,7521514,7780267,8274644] : List ℕ).toFinset downCost.toFinset 5 8274644 33125226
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := SparseExchangePoints.answer
