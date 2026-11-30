import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 142718561+78164763 := by decide +kernel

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
private def hit6 (q : ℕ) : Bool := (if q < 24490349 then (if q < 21951891 then (if q < 20697197 then (if q < 20328994 then (if q < 20177308 then (if q < 20123931 then (if q < 20123254 then (q == 20063053) else (q == 20123254)) else (if q < 20140680 then (q == 20123931) else (q == 20140680))) else (if q < 20267646 then (if q < 20194057 then (q == 20177308) else (q == 20194057)) else (if q < 20327906 then (q == 20267646) else (q == 20327906)))) else (if q < 20453783 then (if q < 20419332 then (if q < 20366668 then (q == 20328994) else (q == 20366668)) else (if q < 20437034 then (q == 20419332) else (q == 20437034))) else (if q < 20545511 then (if q < 20503974 then (q == 20453783) else (q == 20503974)) else (if q < 20605771 then (q == 20545511) else (q == 20605771))))) else (if q < 21484490 then (if q < 21022777 then (if q < 20796789 then (if q < 20736529 then (q == 20697197) else (q == 20736529)) else (if q < 20854861 then (q == 20796789) else (q == 20854861))) else (if q < 21075441 then (if q < 21039526 then (q == 21022777) else (q == 21039526)) else (if q < 21353306 then (q == 21075441) else (q == 21353306)))) else (if q < 21638788 then (if q < 21571848 then (if q < 21510970 then (q == 21484490) else (q == 21510970)) else (if q < 21588597 then (q == 21571848) else (q == 21588597))) else (if q < 21867249 then (if q < 21746828 then (q == 21638788) else (q == 21746828)) else (if q < 21898514 then (q == 21867249) else (q == 21898514)))))) else (if q < 23042432 then (if q < 22386323 then (if q < 22244706 then (if q < 22184446 then (if q < 22005603 then (q == 21951891) else (q == 22005603)) else (if q < 22234637 then (q == 22184446) else (q == 22234637))) else (if q < 22319383 then (if q < 22294897 then (q == 22244706) else (q == 22294897)) else (if q < 22336132 then (q == 22319383) else (q == 22336132)))) else (if q < 22661712 then (if q < 22523358 then (if q < 22494363 then (q == 22386323) else (q == 22494363)) else (if q < 22554623 then (q == 22523358) else (q == 22554623))) else (if q < 22797360 then (if q < 22663100 then (q == 22661712) else (q == 22663100)) else (if q < 22992241 then (q == 22797360) else (q == 22992241))))) else (if q < 23942280 then (if q < 23568299 then (if q < 23346431 then (if q < 23080106 then (q == 23042432) else (q == 23080106)) else (if q < 23410635 then (q == 23346431) else (q == 23410635))) else (if q < 23763437 then (if q < 23629177 then (q == 23568299) else (q == 23629177)) else (if q < 23834240 then (q == 23763437) else (q == 23834240)))) else (if q < 24302035 then (if q < 24093966 then (if q < 24002540 then (q == 23942280) else (q == 24002540)) else (if q < 24285286 then (q == 24093966) else (q == 24285286))) else (if q < 24419546 then (if q < 24376712 then (q == 24302035) else (q == 24376712)) else (if q < 24436295 then (q == 24419546) else (if q < 24436972 then (q == 24436295) else (q == 24436972)))))))) else (if q < 28672327 then (if q < 26318644 then (if q < 25049570 then (if q < 24719041 then (if q < 24580687 then (if q < 24528023 then (q == 24490349) else (q == 24528023)) else (if q < 24679709 then (q == 24580687) else (q == 24679709))) else (if q < 24858552 then (if q < 24750075 then (q == 24719041) else (q == 24750075)) else (if q < 25032821 then (q == 24858552) else (q == 25032821)))) else (if q < 25884889 then (if q < 25335818 then (if q < 25275558 then (q == 25049570) else (q == 25275558)) else (if q < 25824629 then (q == 25335818) else (q == 25824629))) else (if q < 26166958 then (if q < 26059869 then (q == 25884889) else (q == 26059869)) else (if q < 26301895 then (q == 26166958) else (q == 26301895))))) else (if q < 26974753 then (if q < 26547678 then (if q < 26480738 then (if q < 26476875 then (q == 26318644) else (q == 26476875)) else (if q < 26497487 then (q == 26480738) else (q == 26497487))) else (if q < 26807404 then (if q < 26632424 then (q == 26547678) else (q == 26632424)) else (if q < 26914493 then (q == 26807404) else (q == 26914493)))) else (if q < 28076478 then (if q < 27924792 then (if q < 27393147 then (q == 26974753) else (q == 27393147)) else (if q < 27942218 then (q == 27924792) else (q == 27942218))) else (if q < 28359224 then (if q < 28255321 then (q == 28076478) else (q == 28255321)) else (if q < 28538067 then (q == 28359224) else (if q < 28598327 then (q == 28538067) else (q == 28598327))))))) else (if q < 31210785 then (if q < 29807141 then (if q < 29015333 then (if q < 28732587 then (if q < 28689753 then (q == 28672327) else (q == 28689753)) else (if q < 28841064 then (q == 28732587) else (q == 28841064))) else (if q < 29345862 then (if q < 29032082 then (q == 29015333) else (q == 29032082)) else (if q < 29588599 then (q == 29345862) else (q == 29588599)))) else (if q < 30554676 then (if q < 30463250 then (if q < 30137670 then (q == 29807141) else (q == 30137670)) else (if q < 30479999 then (q == 30463250) else (q == 30479999))) else (if q < 30789916 then (if q < 30614936 then (q == 30554676) else (q == 30614936)) else (if q < 30793779 then (q == 30789916) else (q == 30793779))))) else (if q < 33328374 then (if q < 32672265 then (if q < 32237833 then (if q < 31227534 then (q == 31210785) else (q == 31227534)) else (if q < 32520579 then (q == 32237833) else (q == 32520579))) else (if q < 32985368 then (if q < 32851108 then (q == 32672265) else (q == 32851108)) else (if q < 33268114 then (q == 32985368) else (q == 33268114)))) else (if q < 34867717 then (if q < 34716031 then (if q < 34120182 then (q == 33328374) else (q == 34120182)) else (if q < 34776291 then (q == 34716031) else (q == 34776291))) else (if q < 36833620 then (if q < 35523826 then (q == 34867717) else (q == 35523826)) else (if q < 37581155 then (q == 36833620) else (if q < 39029072 then (q == 37581155) else (q == 39029072)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 142718561 20062668 hit6) (upCost.drop 0) 6 58102095 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan (hit6) (downCost.drop 3) 4 39029072 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan (hit6) (downCost.drop 5) 3 33232059 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan (hit6) (downCost.drop 5) 2 25451792 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan (hit6) (downCost.drop 4) 3 33232059 5797013 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 3 33232059 5797013 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 3 33232059 5797013
    (by decide) (by decide) down6Chunk1 down6Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan (hit6) (downCost.drop 4) 2 25710545 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan (hit6) (downCost.drop 3) 3 33232059 5797013 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 3 33232059 5797013 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 3 33232059 5797013
    (by decide) (by decide) down6Chunk3 down6Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan (hit6) (downCost.drop 2) 4 39029072 0 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 4 39029072 0 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 4 39029072 0
    (by decide) (by decide) down6Chunk0 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan (hit6) (downCost.drop 7) 3 35277284 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan (hit6) (downCost.drop 7) 2 26766704 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan (hit6) (downCost.drop 6) 3 35277284 3751788 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 3 35277284 3751788 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 3 35277284 3751788
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan (hit6) (downCost.drop 6) 2 27002640 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan (hit6) (downCost.drop 5) 3 35277284 3751788 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 3 35277284 3751788 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 3 35277284 3751788
    (by decide) (by decide) down6Chunk9 down6Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan (hit6) (downCost.drop 5) 2 27497017 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan (hit6) (downCost.drop 4) 3 35277284 3751788 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 3 35277284 3751788 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 3 35277284 3751788
    (by decide) (by decide) down6Chunk11 down6Chunk12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan (hit6) (downCost.drop 6) 2 27755770 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan (hit6) (downCost.drop 6) 1 19481126 19547946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan (hit6) (downCost.drop 5) 2 27755770 11273302 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 27755770 11273302 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 27755770 11273302
    (by decide) (by decide) down6Chunk14 down6Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan (hit6) (downCost.drop 5) 1 19975503 19053569 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan (hit6) (downCost.drop 4) 2 27755770 11273302 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 27755770 11273302 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 27755770 11273302
    (by decide) (by decide) down6Chunk16 down6Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan (hit6) (downCost.drop 3) 3 35277284 3751788 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 3 35277284 3751788 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 3 35277284 3751788
    (by decide) (by decide) down6Chunk13 down6Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan (hit6) (downCost.drop 12) 2 29480271 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan (hit6) (downCost.drop 12) 1 18365726 20663346 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan (hit6) (downCost.drop 11) 2 29480271 9548801 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 29480271 9548801 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 29480271 9548801
    (by decide) (by decide) down6Chunk20 down6Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan (hit6) (downCost.drop 11) 1 18665245 20363827 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan (hit6) (downCost.drop 10) 2 29480271 9548801 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 29480271 9548801 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 29480271 9548801
    (by decide) (by decide) down6Chunk22 down6Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan (hit6) (downCost.drop 10) 1 19156698 19872374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan (hit6) (downCost.drop 9) 2 29480271 9548801 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 29480271 9548801 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 29480271 9548801
    (by decide) (by decide) down6Chunk24 down6Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan (hit6) (downCost.drop 9) 1 19702034 19327038 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan (hit6) (downCost.drop 8) 2 29480271 9548801 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 29480271 9548801 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 29480271 9548801
    (by decide) (by decide) down6Chunk26 down6Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan (hit6) (downCost.drop 8) 1 19896440 19132632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan (hit6) (downCost.drop 7) 2 29480271 9548801 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 29480271 9548801 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 29480271 9548801
    (by decide) (by decide) down6Chunk28 down6Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan (hit6) (downCost.drop 7) 1 20969691 18059381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan (hit6) (downCost.drop 6) 2 29480271 9548801 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 29480271 9548801 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 29480271 9548801
    (by decide) (by decide) down6Chunk30 down6Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan (hit6) (downCost.drop 6) 1 21205627 17823445 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan (hit6) (downCost.drop 5) 2 29480271 9548801 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 29480271 9548801 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 29480271 9548801
    (by decide) (by decide) down6Chunk32 down6Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan (hit6) (downCost.drop 5) 1 21700004 17329068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan (hit6) (downCost.drop 4) 2 29480271 9548801 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 29480271 9548801 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 29480271 9548801
    (by decide) (by decide) down6Chunk34 down6Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan (hit6) (downCost.drop 4) 1 21958757 17070315 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan (hit6) (downCost.drop 3) 2 29480271 9548801 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 29480271 9548801 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 29480271 9548801
    (by decide) (by decide) down6Chunk36 down6Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan (hit6) (downCost.drop 2) 3 35277284 3751788 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 3 35277284 3751788 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 3 35277284 3751788
    (by decide) (by decide) down6Chunk19 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan (hit6) (downCost.drop 1) 4 39029072 0 = false := by
  change scan (hit6) (3751788 :: downCost.drop 2) 4 39029072 0 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 2) 4 39029072 0
    (by decide) (by decide) down6Chunk6 down6Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan (hit6) (downCost.drop 8) 3 36036719 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan (hit6) (downCost.drop 8) 2 26452888 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan (hit6) (downCost.drop 7) 3 36036719 2992353 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 3 36036719 2992353 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 3 36036719 2992353
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan (hit6) (downCost.drop 7) 2 27526139 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan (hit6) (downCost.drop 6) 3 36036719 2992353 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 3 36036719 2992353 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 3 36036719 2992353
    (by decide) (by decide) down6Chunk43 down6Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan (hit6) (downCost.drop 6) 2 27762075 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan (hit6) (downCost.drop 5) 3 36036719 2992353 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 3 36036719 2992353 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 3 36036719 2992353
    (by decide) (by decide) down6Chunk45 down6Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan (hit6) (downCost.drop 12) 2 28256452 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan (hit6) (downCost.drop 12) 1 17141907 21887165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan (hit6) (downCost.drop 11) 2 28256452 10772620 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 28256452 10772620 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 28256452 10772620
    (by decide) (by decide) down6Chunk48 down6Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan (hit6) (downCost.drop 11) 1 17441426 21587646 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan (hit6) (downCost.drop 10) 2 28256452 10772620 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 28256452 10772620 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 28256452 10772620
    (by decide) (by decide) down6Chunk50 down6Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan (hit6) (downCost.drop 10) 1 17932879 21096193 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan (hit6) (downCost.drop 9) 2 28256452 10772620 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 28256452 10772620 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 28256452 10772620
    (by decide) (by decide) down6Chunk52 down6Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan (hit6) (downCost.drop 9) 1 18478215 20550857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan (hit6) (downCost.drop 8) 2 28256452 10772620 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 28256452 10772620 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 28256452 10772620
    (by decide) (by decide) down6Chunk54 down6Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan (hit6) (downCost.drop 8) 1 18672621 20356451 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan (hit6) (downCost.drop 7) 2 28256452 10772620 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 28256452 10772620 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 28256452 10772620
    (by decide) (by decide) down6Chunk56 down6Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan (hit6) (downCost.drop 7) 1 19745872 19283200 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan (hit6) (downCost.drop 6) 2 28256452 10772620 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 28256452 10772620 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 28256452 10772620
    (by decide) (by decide) down6Chunk58 down6Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan (hit6) (downCost.drop 6) 1 19981808 19047264 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan (hit6) (downCost.drop 5) 2 28256452 10772620 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 28256452 10772620 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 28256452 10772620
    (by decide) (by decide) down6Chunk60 down6Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan (hit6) (downCost.drop 4) 3 36036719 2992353 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 3 36036719 2992353 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 3 36036719 2992353
    (by decide) (by decide) down6Chunk47 down6Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan (hit6) (downCost.drop 12) 2 28515205 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan (hit6) (downCost.drop 12) 1 17400660 21628412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan (hit6) (downCost.drop 11) 2 28515205 10513867 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 28515205 10513867 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 28515205 10513867
    (by decide) (by decide) down6Chunk64 down6Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan (hit6) (downCost.drop 11) 1 17700179 21328893 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan (hit6) (downCost.drop 10) 2 28515205 10513867 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 28515205 10513867 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 28515205 10513867
    (by decide) (by decide) down6Chunk66 down6Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan (hit6) (downCost.drop 10) 1 18191632 20837440 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan (hit6) (downCost.drop 9) 2 28515205 10513867 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 28515205 10513867 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 28515205 10513867
    (by decide) (by decide) down6Chunk68 down6Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan (hit6) (downCost.drop 9) 1 18736968 20292104 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan (hit6) (downCost.drop 8) 2 28515205 10513867 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 28515205 10513867 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 28515205 10513867
    (by decide) (by decide) down6Chunk70 down6Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan (hit6) (downCost.drop 8) 1 18931374 20097698 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan (hit6) (downCost.drop 7) 2 28515205 10513867 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 28515205 10513867 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 28515205 10513867
    (by decide) (by decide) down6Chunk72 down6Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan (hit6) (downCost.drop 7) 1 20004625 19024447 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan (hit6) (downCost.drop 6) 2 28515205 10513867 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 28515205 10513867 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 28515205 10513867
    (by decide) (by decide) down6Chunk74 down6Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan (hit6) (downCost.drop 6) 1 20240561 18788511 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan (hit6) (downCost.drop 5) 2 28515205 10513867 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 28515205 10513867 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 28515205 10513867
    (by decide) (by decide) down6Chunk76 down6Chunk77

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan (hit6) (downCost.drop 5) 1 20734938 18294134 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan (hit6) (downCost.drop 4) 2 28515205 10513867 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 28515205 10513867 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 28515205 10513867
    (by decide) (by decide) down6Chunk78 down6Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan (hit6) (downCost.drop 3) 3 36036719 2992353 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 3 36036719 2992353 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 3 36036719 2992353
    (by decide) (by decide) down6Chunk63 down6Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan (hit6) (downCost.drop 12) 2 30239706 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan (hit6) (downCost.drop 12) 1 19125161 19903911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan (hit6) (downCost.drop 11) 2 30239706 8789366 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 30239706 8789366 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 30239706 8789366
    (by decide) (by decide) down6Chunk82 down6Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan (hit6) (downCost.drop 11) 1 19424680 19604392 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan (hit6) (downCost.drop 10) 2 30239706 8789366 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 30239706 8789366 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 30239706 8789366
    (by decide) (by decide) down6Chunk84 down6Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan (hit6) (downCost.drop 10) 1 19916133 19112939 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan (hit6) (downCost.drop 9) 2 30239706 8789366 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 30239706 8789366 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 30239706 8789366
    (by decide) (by decide) down6Chunk86 down6Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan (hit6) (downCost.drop 9) 1 20461469 18567603 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan (hit6) (downCost.drop 8) 2 30239706 8789366 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 30239706 8789366 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 30239706 8789366
    (by decide) (by decide) down6Chunk88 down6Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan (hit6) (downCost.drop 8) 1 20655875 18373197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan (hit6) (downCost.drop 7) 2 30239706 8789366 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 30239706 8789366 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 30239706 8789366
    (by decide) (by decide) down6Chunk90 down6Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan (hit6) (downCost.drop 7) 1 21729126 17299946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan (hit6) (downCost.drop 6) 2 30239706 8789366 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 30239706 8789366 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 30239706 8789366
    (by decide) (by decide) down6Chunk92 down6Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan (hit6) (downCost.drop 6) 1 21965062 17064010 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan (hit6) (downCost.drop 5) 2 30239706 8789366 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 30239706 8789366 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 30239706 8789366
    (by decide) (by decide) down6Chunk94 down6Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan (hit6) (downCost.drop 5) 1 22459439 16569633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan (hit6) (downCost.drop 4) 2 30239706 8789366 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 30239706 8789366 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 30239706 8789366
    (by decide) (by decide) down6Chunk96 down6Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan (hit6) (downCost.drop 4) 1 22718192 16310880 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk100 : scan (hit6) (downCost.drop 3) 2 30239706 8789366 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 30239706 8789366 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 30239706 8789366
    (by decide) (by decide) down6Chunk98 down6Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk101 : scan (hit6) (downCost.drop 2) 3 36036719 2992353 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 3 36036719 2992353 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 3 36036719 2992353
    (by decide) (by decide) down6Chunk81 down6Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk102 : scan (hit6) (downCost.drop 12) 2 32284931 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk103 : scan (hit6) (downCost.drop 12) 1 21170386 17858686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk104 : scan (hit6) (downCost.drop 11) 2 32284931 6744141 = false := by
  change scan (hit6) (11114545 :: downCost.drop 12) 2 32284931 6744141 = false
  exact scan_reassemble (hit6) 11114545 (downCost.drop 12) 2 32284931 6744141
    (by decide) (by decide) down6Chunk102 down6Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk105 : scan (hit6) (downCost.drop 11) 1 21469905 17559167 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk106 : scan (hit6) (downCost.drop 10) 2 32284931 6744141 = false := by
  change scan (hit6) (10815026 :: downCost.drop 11) 2 32284931 6744141 = false
  exact scan_reassemble (hit6) 10815026 (downCost.drop 11) 2 32284931 6744141
    (by decide) (by decide) down6Chunk104 down6Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk107 : scan (hit6) (downCost.drop 10) 1 21961358 17067714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk108 : scan (hit6) (downCost.drop 9) 2 32284931 6744141 = false := by
  change scan (hit6) (10323573 :: downCost.drop 10) 2 32284931 6744141 = false
  exact scan_reassemble (hit6) 10323573 (downCost.drop 10) 2 32284931 6744141
    (by decide) (by decide) down6Chunk106 down6Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk109 : scan (hit6) (downCost.drop 9) 1 22506694 16522378 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk110 : scan (hit6) (downCost.drop 8) 2 32284931 6744141 = false := by
  change scan (hit6) (9778237 :: downCost.drop 9) 2 32284931 6744141 = false
  exact scan_reassemble (hit6) 9778237 (downCost.drop 9) 2 32284931 6744141
    (by decide) (by decide) down6Chunk108 down6Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk111 : scan (hit6) (downCost.drop 8) 1 22701100 16327972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk112 : scan (hit6) (downCost.drop 7) 2 32284931 6744141 = false := by
  change scan (hit6) (9583831 :: downCost.drop 8) 2 32284931 6744141 = false
  exact scan_reassemble (hit6) 9583831 (downCost.drop 8) 2 32284931 6744141
    (by decide) (by decide) down6Chunk110 down6Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk113 : scan (hit6) (downCost.drop 7) 1 23774351 15254721 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk114 : scan (hit6) (downCost.drop 6) 2 32284931 6744141 = false := by
  change scan (hit6) (8510580 :: downCost.drop 7) 2 32284931 6744141 = false
  exact scan_reassemble (hit6) 8510580 (downCost.drop 7) 2 32284931 6744141
    (by decide) (by decide) down6Chunk112 down6Chunk113

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk115 : scan (hit6) (downCost.drop 6) 1 24010287 15018785 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk116 : scan (hit6) (downCost.drop 5) 2 32284931 6744141 = false := by
  change scan (hit6) (8274644 :: downCost.drop 6) 2 32284931 6744141 = false
  exact scan_reassemble (hit6) 8274644 (downCost.drop 6) 2 32284931 6744141
    (by decide) (by decide) down6Chunk114 down6Chunk115

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk117 : scan (hit6) (downCost.drop 5) 1 24504664 14524408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk118 : scan (hit6) (downCost.drop 4) 2 32284931 6744141 = false := by
  change scan (hit6) (7780267 :: downCost.drop 5) 2 32284931 6744141 = false
  exact scan_reassemble (hit6) 7780267 (downCost.drop 5) 2 32284931 6744141
    (by decide) (by decide) down6Chunk116 down6Chunk117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk119 : scan (hit6) (downCost.drop 4) 1 24763417 14265655 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk120 : scan (hit6) (downCost.drop 3) 2 32284931 6744141 = false := by
  change scan (hit6) (7521514 :: downCost.drop 4) 2 32284931 6744141 = false
  exact scan_reassemble (hit6) 7521514 (downCost.drop 4) 2 32284931 6744141
    (by decide) (by decide) down6Chunk118 down6Chunk119

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk121 : scan (hit6) (downCost.drop 3) 1 26487918 12541154 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk122 : scan (hit6) (downCost.drop 2) 2 32284931 6744141 = false := by
  change scan (hit6) (5797013 :: downCost.drop 3) 2 32284931 6744141 = false
  exact scan_reassemble (hit6) 5797013 (downCost.drop 3) 2 32284931 6744141
    (by decide) (by decide) down6Chunk120 down6Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk123 : scan (hit6) (downCost.drop 1) 3 36036719 2992353 = false := by
  change scan (hit6) (3751788 :: downCost.drop 2) 3 36036719 2992353 = false
  exact scan_reassemble (hit6) 3751788 (downCost.drop 2) 3 36036719 2992353
    (by decide) (by decide) down6Chunk101 down6Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan (hit6) (downCost.drop 0) 4 39029072 0 = false := by
  change scan (hit6) (2992353 :: downCost.drop 1) 4 39029072 0 = false
  exact scan_reassemble (hit6) 2992353 (downCost.drop 1) 4 39029072 0
    (by decide) (by decide) down6Chunk40 down6Chunk123

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 142718561 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 142718561 78164763 4 6 20062668 39135691 downCost upCost queries hit6 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := SparseExchangePoints.answer
