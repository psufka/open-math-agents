import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def hit6 (q : ℕ) : Bool := (if q < 24572013 then (if q < 22093815 then (if q < 21177980 then (if q < 20578718 then (if q < 20275721 then (if q < 20144963 then (q == 20084703) else (if q < 20236389 then (q == 20144963) else (q == 20236389))) else (if q < 20394053 then (if q < 20335981 then (q == 20275721) else (q == 20335981)) else (if q < 20561969 then (q == 20394053) else (q == 20561969)))) else (if q < 21023682 then (if q < 20614633 then (q == 20578718) else (if q < 20892498 then (q == 20614633) else (q == 20892498))) else (if q < 21111040 then (if q < 21050162 then (q == 21023682) else (q == 21050162)) else (if q < 21127789 then (q == 21111040) else (q == 21127789))))) else (if q < 21773829 then (if q < 21437706 then (if q < 21286020 then (q == 21177980) else (if q < 21406441 then (q == 21286020) else (q == 21406441))) else (if q < 21544795 then (if q < 21491083 then (q == 21437706) else (q == 21491083)) else (if q < 21723638 then (q == 21544795) else (q == 21723638)))) else (if q < 21875324 then (if q < 21834089 then (if q < 21783898 then (q == 21773829) else (q == 21783898)) else (if q < 21858575 then (q == 21834089) else (q == 21858575))) else (if q < 22033555 then (if q < 21925515 then (q == 21875324) else (q == 21925515)) else (if q < 22062550 then (q == 22033555) else (q == 22062550)))))) else (if q < 23541732 then (if q < 22885623 then (if q < 22336552 then (if q < 22200904 then (q == 22093815) else (if q < 22202292 then (q == 22200904) else (q == 22202292))) else (if q < 22581624 then (if q < 22531433 then (q == 22336552) else (q == 22531433)) else (if q < 22619298 then (q == 22581624) else (q == 22619298)))) else (if q < 23168369 then (if q < 22949827 then (q == 22885623) else (if q < 23107491 then (q == 22949827) else (q == 23107491))) else (if q < 23373432 then (if q < 23302629 then (q == 23168369) else (q == 23302629)) else (if q < 23481472 then (q == 23373432) else (q == 23481472))))) else (if q < 23976164 then (if q < 23841227 then (if q < 23633158 then (q == 23541732) else (if q < 23824478 then (q == 23633158) else (q == 23824478))) else (if q < 23958738 then (if q < 23915904 then (q == 23841227) else (q == 23915904)) else (if q < 23975487 then (q == 23958738) else (q == 23975487)))) else (if q < 24218901 then (if q < 24067215 then (if q < 24029541 then (q == 23976164) else (q == 24029541)) else (if q < 24119879 then (q == 24067215) else (q == 24119879))) else (if q < 24289267 then (if q < 24258233 then (q == 24218901) else (q == 24258233)) else (if q < 24397744 then (q == 24289267) else (q == 24397744))))))) else (if q < 28380256 then (if q < 26171616 then (if q < 25706150 then (if q < 24875010 then (if q < 24588762 then (q == 24572013) else (if q < 24814750 then (q == 24588762) else (q == 24814750))) else (if q < 25424081 then (if q < 25363821 then (q == 24875010) else (q == 25363821)) else (if q < 25599061 then (q == 25424081) else (q == 25599061)))) else (if q < 26016067 then (if q < 25841087 then (q == 25706150) else (if q < 25857836 then (q == 25841087) else (q == 25857836))) else (if q < 26036679 then (if q < 26019930 then (q == 26016067) else (q == 26019930)) else (if q < 26086870 then (q == 26036679) else (q == 26086870))))) else (if q < 27615670 then (if q < 26513945 then (if q < 26346596 then (q == 26171616) else (if q < 26453685 then (q == 26346596) else (q == 26453685))) else (if q < 27463984 then (if q < 26932339 then (q == 26513945) else (q == 26932339)) else (if q < 27481410 then (q == 27463984) else (q == 27481410)))) else (if q < 28137519 then (if q < 27898416 then (if q < 27794513 then (q == 27615670) else (q == 27794513)) else (if q < 28077259 then (q == 27898416) else (q == 28077259))) else (if q < 28228945 then (if q < 28211519 then (q == 28137519) else (q == 28211519)) else (if q < 28271779 then (q == 28228945) else (q == 28271779)))))) else (if q < 31777025 then (if q < 30002442 then (if q < 28885054 then (if q < 28554525 then (q == 28380256) else (if q < 28571274 then (q == 28554525) else (q == 28571274))) else (if q < 29346333 then (if q < 29127791 then (q == 28885054) else (q == 29127791)) else (if q < 29676862 then (q == 29346333) else (q == 29676862)))) else (if q < 30329108 then (if q < 30093868 then (if q < 30019191 then (q == 30002442) else (q == 30019191)) else (if q < 30154128 then (q == 30093868) else (q == 30154128))) else (if q < 30749977 then (if q < 30332971 then (q == 30329108) else (q == 30332971)) else (if q < 30766726 then (q == 30749977) else (q == 30766726))))) else (if q < 33659374 then (if q < 32390300 then (if q < 32059771 then (q == 31777025) else (if q < 32211457 then (q == 32059771) else (q == 32211457))) else (if q < 32807306 then (if q < 32524560 then (q == 32390300) else (q == 32524560)) else (if q < 32867566 then (q == 32807306) else (q == 32867566)))) else (if q < 35063018 then (if q < 34315483 then (if q < 34255223 then (q == 33659374) else (q == 34255223)) else (if q < 34406909 then (q == 34315483) else (q == 34406909))) else (if q < 37120347 then (if q < 36372812 then (q == 35063018) else (q == 36372812)) else (if q < 38568264 then (q == 37120347) else (q == 38568264))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 143179369 20062668 hit6) (upCost.drop 0) 6 57641287 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 3) 4 38568264 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 5) 3 32771251 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 5) 2 24990984 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 4) 3 32771251 5797013 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 3 32771251 5797013 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 3 32771251 5797013
    (by decide) (by decide) down6Chunk1 down6Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 4) 2 25249737 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 3) 3 32771251 5797013 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 3 32771251 5797013 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 3 32771251 5797013
    (by decide) (by decide) down6Chunk3 down6Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 2) 4 38568264 0 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 4 38568264 0 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 4 38568264 0
    (by decide) (by decide) down6Chunk0 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 7) 3 34816476 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 7) 2 26305896 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 6) 3 34816476 3751788 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 3 34816476 3751788 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 3 34816476 3751788
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 6) 2 26541832 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 5) 3 34816476 3751788 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 3 34816476 3751788 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 3 34816476 3751788
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 5) 2 27036209 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 4) 3 34816476 3751788 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 3 34816476 3751788 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 3 34816476 3751788
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 4) 2 27294962 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 3) 3 34816476 3751788 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 3 34816476 3751788 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 3 34816476 3751788
    (by decide) (by decide) down6Chunk13 down6Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 12) 2 29019463 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 12) 1 17904918 20663346 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 11) 2 29019463 9548801 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 29019463 9548801 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 29019463 9548801
    (by decide) (by decide) down6Chunk16 down6Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 11) 1 18204437 20363827 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 10) 2 29019463 9548801 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 29019463 9548801 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 29019463 9548801
    (by decide) (by decide) down6Chunk18 down6Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 10) 1 18695890 19872374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 9) 2 29019463 9548801 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 29019463 9548801 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 29019463 9548801
    (by decide) (by decide) down6Chunk20 down6Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 9) 1 19241226 19327038 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 8) 2 29019463 9548801 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 29019463 9548801 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 29019463 9548801
    (by decide) (by decide) down6Chunk22 down6Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 8) 1 19435632 19132632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 7) 2 29019463 9548801 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 29019463 9548801 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 29019463 9548801
    (by decide) (by decide) down6Chunk24 down6Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 7) 1 20508883 18059381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 6) 2 29019463 9548801 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 29019463 9548801 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 29019463 9548801
    (by decide) (by decide) down6Chunk26 down6Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 6) 1 20744819 17823445 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 5) 2 29019463 9548801 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 29019463 9548801 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 29019463 9548801
    (by decide) (by decide) down6Chunk28 down6Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 5) 1 21239196 17329068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 4) 2 29019463 9548801 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 29019463 9548801 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 29019463 9548801
    (by decide) (by decide) down6Chunk30 down6Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 4) 1 21497949 17070315 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 3) 2 29019463 9548801 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 29019463 9548801 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 29019463 9548801
    (by decide) (by decide) down6Chunk32 down6Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 2) 3 34816476 3751788 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 3 34816476 3751788 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 3 34816476 3751788
    (by decide) (by decide) down6Chunk15 down6Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 1) 4 38568264 0 = false := by
  change scan (hit6) (3751788 :: downCost.drop 2) 4 38568264 0 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 2) 4 38568264 0
    (by decide) (by decide) down6Chunk6 down6Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 7) 3 35575911 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 7) 2 27065331 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 6) 3 35575911 2992353 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 3 35575911 2992353 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 3 35575911 2992353
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 6) 2 27301267 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 5) 3 35575911 2992353 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 3 35575911 2992353 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 3 35575911 2992353
    (by decide) (by decide) down6Chunk39 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 6) 2 27795644 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 6) 1 19521000 19047264 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 5) 2 27795644 10772620 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 27795644 10772620 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 27795644 10772620
    (by decide) (by decide) down6Chunk42 down6Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 4) 3 35575911 2992353 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 3 35575911 2992353 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 3 35575911 2992353
    (by decide) (by decide) down6Chunk41 down6Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 9) 2 28054397 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 9) 1 18276160 20292104 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 8) 2 28054397 10513867 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 28054397 10513867 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 28054397 10513867
    (by decide) (by decide) down6Chunk46 down6Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 8) 1 18470566 20097698 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 7) 2 28054397 10513867 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 28054397 10513867 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 28054397 10513867
    (by decide) (by decide) down6Chunk48 down6Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 7) 1 19543817 19024447 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 6) 2 28054397 10513867 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 28054397 10513867 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 28054397 10513867
    (by decide) (by decide) down6Chunk50 down6Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 6) 1 19779753 18788511 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 5) 2 28054397 10513867 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 28054397 10513867 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 28054397 10513867
    (by decide) (by decide) down6Chunk52 down6Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 5) 1 20274130 18294134 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 4) 2 28054397 10513867 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 28054397 10513867 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 28054397 10513867
    (by decide) (by decide) down6Chunk54 down6Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 3) 3 35575911 2992353 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 3 35575911 2992353 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 3 35575911 2992353
    (by decide) (by decide) down6Chunk45 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 12) 2 29778898 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 12) 1 18664353 19903911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 11) 2 29778898 8789366 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 29778898 8789366 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 29778898 8789366
    (by decide) (by decide) down6Chunk58 down6Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 11) 1 18963872 19604392 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 10) 2 29778898 8789366 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 29778898 8789366 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 29778898 8789366
    (by decide) (by decide) down6Chunk60 down6Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 10) 1 19455325 19112939 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 9) 2 29778898 8789366 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 29778898 8789366 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 29778898 8789366
    (by decide) (by decide) down6Chunk62 down6Chunk63

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 9) 1 20000661 18567603 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 8) 2 29778898 8789366 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 29778898 8789366 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 29778898 8789366
    (by decide) (by decide) down6Chunk64 down6Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 8) 1 20195067 18373197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 7) 2 29778898 8789366 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 29778898 8789366 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 29778898 8789366
    (by decide) (by decide) down6Chunk66 down6Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 7) 1 21268318 17299946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 6) 2 29778898 8789366 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 29778898 8789366 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 29778898 8789366
    (by decide) (by decide) down6Chunk68 down6Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 6) 1 21504254 17064010 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 5) 2 29778898 8789366 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 29778898 8789366 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 29778898 8789366
    (by decide) (by decide) down6Chunk70 down6Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 5) 1 21998631 16569633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 4) 2 29778898 8789366 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 29778898 8789366 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 29778898 8789366
    (by decide) (by decide) down6Chunk72 down6Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 4) 1 22257384 16310880 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 3) 2 29778898 8789366 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 29778898 8789366 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 29778898 8789366
    (by decide) (by decide) down6Chunk74 down6Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 2) 3 35575911 2992353 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 3 35575911 2992353 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 3 35575911 2992353
    (by decide) (by decide) down6Chunk57 down6Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 12) 2 31824123 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 12) 1 20709578 17858686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan (hit6) (downCost.drop 11) 2 31824123 6744141 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 31824123 6744141 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 31824123 6744141
    (by decide) (by decide) down6Chunk78 down6Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan (hit6) (downCost.drop 11) 1 21009097 17559167 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan (hit6) (downCost.drop 10) 2 31824123 6744141 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 31824123 6744141 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 31824123 6744141
    (by decide) (by decide) down6Chunk80 down6Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan (hit6) (downCost.drop 10) 1 21500550 17067714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan (hit6) (downCost.drop 9) 2 31824123 6744141 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 31824123 6744141 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 31824123 6744141
    (by decide) (by decide) down6Chunk82 down6Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan (hit6) (downCost.drop 9) 1 22045886 16522378 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan (hit6) (downCost.drop 8) 2 31824123 6744141 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 31824123 6744141 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 31824123 6744141
    (by decide) (by decide) down6Chunk84 down6Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan (hit6) (downCost.drop 8) 1 22240292 16327972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan (hit6) (downCost.drop 7) 2 31824123 6744141 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 31824123 6744141 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 31824123 6744141
    (by decide) (by decide) down6Chunk86 down6Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan (hit6) (downCost.drop 7) 1 23313543 15254721 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan (hit6) (downCost.drop 6) 2 31824123 6744141 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 31824123 6744141 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 31824123 6744141
    (by decide) (by decide) down6Chunk88 down6Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan (hit6) (downCost.drop 6) 1 23549479 15018785 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan (hit6) (downCost.drop 5) 2 31824123 6744141 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 31824123 6744141 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 31824123 6744141
    (by decide) (by decide) down6Chunk90 down6Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan (hit6) (downCost.drop 5) 1 24043856 14524408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan (hit6) (downCost.drop 4) 2 31824123 6744141 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 31824123 6744141 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 31824123 6744141
    (by decide) (by decide) down6Chunk92 down6Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan (hit6) (downCost.drop 4) 1 24302609 14265655 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan (hit6) (downCost.drop 3) 2 31824123 6744141 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 31824123 6744141 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 31824123 6744141
    (by decide) (by decide) down6Chunk94 down6Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan (hit6) (downCost.drop 3) 1 26027110 12541154 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan (hit6) (downCost.drop 2) 2 31824123 6744141 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 2 31824123 6744141 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 2 31824123 6744141
    (by decide) (by decide) down6Chunk96 down6Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan (hit6) (downCost.drop 1) 3 35575911 2992353 = false := by
  change scan (hit6) (3751788 :: downCost.drop 2) 3 35575911 2992353 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 2) 3 35575911 2992353
    (by decide) (by decide) down6Chunk77 down6Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 4 38568264 0 = false := by
  change scan (hit6) (2992353 :: downCost.drop 1) 4 38568264 0 = false
  exact scan_reassemble (hit6) 2992353 (downCost.drop 1) 4 38568264 0
    (by decide) (by decide) down6Chunk36 down6Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143179369 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143179369 77703955 4 6 20062668 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([2992353,3751788,5797013,7521514] : List ℕ).toFinset downCost.toFinset 4 7521514 20062668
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := SparseExchangePoints.answer
