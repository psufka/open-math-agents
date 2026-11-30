import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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


private def downCost : List ℕ := [0,460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319]
private def queries : List ℕ := [165059824,165244958,165317004,165435580,165596933,165819259,166018891,166214345,166253042,166254827,166401984,166610609,166623400,166749204,167007957,167036166,167402571,167905194,168147039,168200001,168284333,168310371,168350804,168414959,168732458,168811612,168940442,169345692,169345743,169345801,169346030,169346225,169346848,169348629,169349530,169353491,169357456,169359927,169366014,169378559,169396171,169403373,169429645,169451564,169464008,169507974,169543425,169551857,169607108,169714554,169758288,169779267,169814644,169872185,169891847,169933841,170025046,170310591,170336880,170429618]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+30308324 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩))
    (by omega)


private def hit4Block0 (q : ℕ) : Bool := (if q < 6475261 then (if q < 5498851 then (if q < 5097156 then (if q < 4945976 then (if q < 4880118 then (if q < 4852364 then (if q < 4839819 then (q == 4833732) else (if q < 4846842 then (q == 4839819) else (q == 4846842))) else (if q < 4869976 then (if q < 4854017 then (q == 4852364) else (q == 4854017)) else (if q < 4877178 then (q == 4869976) else (q == 4877178)))) else (if q < 4911558 then (if q < 4890725 then (if q < 4882293 then (q == 4880118) else (q == 4882293)) else (if q < 4903450 then (q == 4890725) else (q == 4903450))) else (if q < 4931220 then (if q < 4925369 then (q == 4911558) else (q == 4925369)) else (if q < 4937813 then (q == 4931220) else (q == 4937813))))) else (if q < 5025662 then (if q < 4981779 then (if q < 4952164 then (q == 4945976) else (if q < 4973214 then (q == 4952164) else (q == 4973214))) else (if q < 5001896 then (if q < 4997942 then (q == 4981779) else (q == 4997942)) else (if q < 5017230 then (q == 5001896) else (q == 5017230)))) else (if q < 5064419 then (if q < 5053422 then (if q < 5036861 then (q == 5025662) else (q == 5036861)) else (if q < 5063150 then (q == 5053422) else (q == 5063150))) else (if q < 5070740 then (if q < 5068761 then (q == 5064419) else (q == 5068761)) else (if q < 5080913 then (q == 5070740) else (q == 5080913)))))) else (if q < 5272709 then (if q < 5206055 then (if q < 5153512 then (if q < 5118135 then (q == 5097156) else (if q < 5121723 then (q == 5118135) else (q == 5121723))) else (if q < 5188359 then (if q < 5155888 then (q == 5153512) else (q == 5155888)) else (if q < 5193396 then (q == 5188359) else (q == 5193396)))) else (if q < 5233878 then (if q < 5230715 then (if q < 5211053 then (q == 5206055) else (q == 5211053)) else (if q < 5232093 then (q == 5230715) else (q == 5232093))) else (if q < 5253072 then (if q < 5243741 then (q == 5233878) else (q == 5243741)) else (if q < 5272526 then (q == 5253072) else (q == 5272526))))) else (if q < 5365652 then (if q < 5336681 then (if q < 5288449 then (q == 5272709) else (if q < 5296703 then (q == 5288449) else (q == 5296703))) else (if q < 5349964 then (if q < 5345990 then (q == 5336681) else (q == 5345990)) else (if q < 5363914 then (q == 5349964) else (q == 5363914)))) else (if q < 5407646 then (if q < 5381035 then (if q < 5376253 then (q == 5365652) else (q == 5376253)) else (if q < 5407073 then (q == 5381035) else (q == 5407073))) else (if q < 5454419 then (if q < 5447506 then (q == 5407646) else (q == 5447506)) else (if q < 5468991 then (q == 5454419) else (q == 5468991))))))) else (if q < 6268570 then (if q < 5862164 then (if q < 5675748 then (if q < 5602451 then (if q < 5511661 then (q == 5498851) else (if q < 5589660 then (q == 5511661) else (q == 5589660))) else (if q < 5654051 then (if q < 5649459 then (q == 5602451) else (q == 5649459)) else (if q < 5654180 then (q == 5654051) else (q == 5654180)))) else (if q < 5784396 then (if q < 5733334 then (if q < 5728255 then (q == 5675748) else (q == 5728255)) else (if q < 5768486 then (q == 5733334) else (q == 5768486))) else (if q < 5829160 then (if q < 5810685 then (q == 5784396) else (q == 5810685)) else (if q < 5849505 then (q == 5829160) else (q == 5849505))))) else (if q < 6037144 then (if q < 5903423 then (if q < 5888202 then (q == 5862164) else (if q < 5889987 then (q == 5888202) else (q == 5889987))) else (if q < 5987008 then (if q < 5908314 then (q == 5903423) else (q == 5908314)) else (if q < 6015217 then (q == 5987008) else (q == 6015217)))) else (if q < 6267465 then (if q < 6258560 then (if q < 6245769 then (q == 6037144) else (q == 6245769)) else (if q < 6267414 then (q == 6258560) else (q == 6267414))) else (if q < 6267752 then (if q < 6267523 then (q == 6267465) else (q == 6267523)) else (if q < 6267947 then (q == 6267752) else (q == 6267947)))))) else (if q < 6429696 then (if q < 6300281 then (if q < 6275213 then (if q < 6270351 then (q == 6268570) else (if q < 6271252 then (q == 6270351) else (q == 6271252))) else (if q < 6281649 then (if q < 6279178 then (q == 6275213) else (q == 6279178)) else (if q < 6287736 then (q == 6281649) else (q == 6287736)))) else (if q < 6373286 then (if q < 6325095 then (if q < 6317893 then (q == 6300281) else (q == 6317893)) else (if q < 6351367 then (q == 6325095) else (q == 6351367))) else (if q < 6384364 then (if q < 6381622 then (q == 6373286) else (q == 6381622)) else (if q < 6385730 then (q == 6384364) else (q == 6385730))))) else (if q < 6445331 then (if q < 6442503 then (if q < 6442394 then (q == 6429696) else (if q < 6442445 then (q == 6442394) else (q == 6442445))) else (if q < 6442927 then (if q < 6442732 then (q == 6442503) else (q == 6442732)) else (if q < 6443550 then (q == 6442927) else (q == 6443550)))) else (if q < 6456629 then (if q < 6450193 then (if q < 6446232 then (q == 6445331) else (q == 6446232)) else (if q < 6454158 then (q == 6450193) else (q == 6454158))) else (if q < 6465147 then (if q < 6462716 then (q == 6456629) else (q == 6462716)) else (if q < 6473579 then (q == 6465147) else (q == 6473579)))))))) else (if q < 8332542 then (if q < 7121748 then (if q < 6703810 then (if q < 6604676 then (if q < 6526347 then (if q < 6492873 then (q == 6475261) else (if q < 6500075 then (q == 6492873) else (q == 6500075))) else (if q < 6548266 then (if q < 6528830 then (q == 6526347) else (q == 6528830)) else (if q < 6560710 then (q == 6548266) else (q == 6560710)))) else (if q < 6648559 then (if q < 6640127 then (if q < 6636276 then (q == 6604676) else (q == 6636276)) else (if q < 6643117 then (q == 6640127) else (q == 6643117))) else (if q < 6680010 then (if q < 6671326 then (q == 6648559) else (q == 6671326)) else (if q < 6700989 then (q == 6680010) else (q == 6700989))))) else (if q < 6875969 then (if q < 6811256 then (if q < 6736366 then (q == 6703810) else (if q < 6793907 then (q == 6736366) else (q == 6793907))) else (if q < 6854990 then (if q < 6813569 then (q == 6811256) else (q == 6813569)) else (if q < 6855563 then (q == 6854990) else (q == 6855563)))) else (if q < 6968887 then (if q < 6911346 then (if q < 6884245 then (q == 6875969) else (q == 6884245)) else (if q < 6946768 then (q == 6911346) else (q == 6946768))) else (if q < 7030543 then (if q < 6988549 then (q == 6968887) else (q == 6988549)) else (if q < 7037731 then (q == 7030543) else (q == 7037731)))))) else (if q < 7782199 then (if q < 7329855 then (if q < 7232313 then (if q < 7126090 then (q == 7121748) else (if q < 7179052 then (q == 7126090) else (q == 7179052))) else (if q < 7263384 then (if q < 7258602 then (q == 7232313) else (q == 7258602)) else (if q < 7289422 then (q == 7263384) else (q == 7289422)))) else (if q < 7433582 then (if q < 7394010 then (if q < 7351340 then (q == 7329855) else (q == 7351340)) else (if q < 7407293 then (q == 7394010) else (q == 7407293))) else (if q < 7540354 then (if q < 7526320 then (q == 7433582) else (q == 7526320)) else (if q < 7711509 then (q == 7540354) else (q == 7711509))))) else (if q < 8324743 then (if q < 7919493 then (if q < 7790663 then (q == 7782199) else (if q < 7835161 then (q == 7790663) else (q == 7835161))) else (if q < 7985964 then (if q < 7945531 then (q == 7919493) else (q == 7945531)) else (if q < 8050119 then (q == 7985964) else (q == 8050119)))) else (if q < 8325276 then (if q < 8324852 then (if q < 8324794 then (q == 8324743) else (q == 8324794)) else (if q < 8325081 then (q == 8324852) else (q == 8325081))) else (if q < 8327680 then (if q < 8325899 then (q == 8325276) else (q == 8325899)) else (if q < 8328581 then (q == 8327680) else (q == 8328581))))))) else (if q < 8983789 then (if q < 8575602 then (if q < 8382424 then (if q < 8345065 then (if q < 8336507 then (q == 8332542) else (if q < 8338978 then (q == 8336507) else (q == 8338978))) else (if q < 8367618 then (if q < 8357610 then (q == 8345065) else (q == 8357610)) else (if q < 8375222 then (q == 8367618) else (q == 8375222)))) else (if q < 8446772 then (if q < 8430615 then (if q < 8408696 then (q == 8382424) else (q == 8408696)) else (if q < 8443059 then (q == 8430615) else (q == 8443059))) else (if q < 8522476 then (if q < 8487025 then (q == 8446772) else (q == 8487025)) else (if q < 8530908 then (q == 8522476) else (q == 8530908))))) else (if q < 8870898 then (if q < 8737339 then (if q < 8586159 then (q == 8575602) else (if q < 8693605 then (q == 8586159) else (q == 8693605))) else (if q < 8793695 then (if q < 8758318 then (q == 8737339) else (q == 8758318)) else (if q < 8851236 then (q == 8793695) else (q == 8851236)))) else (if q < 8980961 then (if q < 8980852 then (if q < 8912892 then (q == 8870898) else (q == 8912892)) else (if q < 8980903 then (q == 8980852) else (q == 8980903))) else (if q < 8981385 then (if q < 8981190 then (q == 8980961) else (q == 8981190)) else (if q < 8982008 then (q == 8981385) else (q == 8982008)))))) else (if q < 9187017 then (if q < 9013719 then (if q < 8992616 then (if q < 8984690 then (q == 8983789) else (if q < 8988651 then (q == 8984690) else (q == 8988651))) else (if q < 9001174 then (if q < 8995087 then (q == 8992616) else (q == 8995087)) else (if q < 9004097 then (q == 9001174) else (q == 9004097)))) else (if q < 9086724 then (if q < 9038533 then (if q < 9031331 then (q == 9013719) else (q == 9031331)) else (if q < 9064805 then (q == 9038533) else (q == 9064805))) else (if q < 9143134 then (if q < 9099168 then (q == 9086724) else (q == 9099168)) else (if q < 9178585 then (q == 9143134) else (q == 9178585))))) else (if q < 9449804 then (if q < 9349714 then (if q < 9289642 then (if q < 9242268 then (q == 9187017) else (q == 9242268)) else (if q < 9315931 then (q == 9289642) else (q == 9315931))) else (if q < 9408669 then (if q < 9393448 then (q == 9349714) else (q == 9393448)) else (if q < 9414427 then (q == 9408669) else (q == 9414427)))) else (if q < 9660206 then (if q < 9527007 then (if q < 9507345 then (q == 9449804) else (q == 9507345)) else (if q < 9569001 then (q == 9527007) else (q == 9569001))) else (if q < 9972040 then (if q < 9945751 then (q == 9660206) else (q == 9945751)) else (if q < 10064778 then (q == 9972040) else (q == 10064778)))))))))
private def hit4 (q : ℕ) : Bool := hit4Block0 q

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 140121294 4833521 hit4) (upCost.drop 0) 4 25474803 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 4 10064778 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 30308324 4 4 4833521 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([0,460808,1775446,2597267] : List ℕ).toFinset downCost.toFinset 4 2597267 4833521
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (same.trans rank) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := SparseExchangePoints.answer
