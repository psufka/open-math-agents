import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 148362369+72520955 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 30850078 then (if q < 28177360 then (if q < 27075635 then (if q < 26698178 then (if q < 26537037 then (if q < 26402777 then (q == 26402100) else (if q < 26419526 then (q == 26402777) else (q == 26419526))) else (if q < 26607840 then (if q < 26553786 then (q == 26537037) else (q == 26553786)) else (if q < 26645514 then (q == 26607840) else (q == 26645514)))) else (if q < 26836532 then (if q < 26732629 then (if q < 26715880 then (q == 26698178) else (q == 26715880)) else (if q < 26782820 then (q == 26732629) else (q == 26782820))) else (if q < 26976043 then (if q < 26867566 then (q == 26836532) else (q == 26867566)) else (if q < 27015375 then (q == 26976043) else (q == 27015375))))) else (if q < 27393049 then (if q < 27209895 then (if q < 27150312 then (if q < 27149635 then (q == 27075635) else (q == 27149635)) else (if q < 27167061 then (q == 27150312) else (q == 27167061))) else (if q < 27318372 then (if q < 27301623 then (q == 27209895) else (q == 27301623)) else (if q < 27354287 then (q == 27318372) else (q == 27354287)))) else (if q < 27632152 then (if q < 27492641 then (if q < 27453309 then (q == 27393049) else (q == 27453309)) else (if q < 27628289 then (q == 27492641) else (q == 27628289))) else (if q < 28049158 then (if q < 27823170 then (q == 27632152) else (q == 27823170)) else (if q < 28065907 then (q == 28049158) else (q == 28065907)))))) else (if q < 29321278 then (if q < 28924895 then (if q < 28614978 then (if q < 28594366 then (if q < 28284449 then (q == 28177360) else (q == 28284449)) else (if q < 28598229 then (q == 28594366) else (q == 28598229))) else (if q < 28773209 then (if q < 28665169 then (q == 28614978) else (q == 28665169)) else (if q < 28833469 then (q == 28773209) else (q == 28833469)))) else (if q < 29092244 then (if q < 29031984 then (if q < 28940558 then (q == 28924895) else (q == 28940558)) else (if q < 29076206 then (q == 29031984) else (q == 29076206))) else (if q < 29267224 then (if q < 29250475 then (q == 29092244) else (q == 29250475)) else (if q < 29271087 then (q == 29267224) else (q == 29271087))))) else (if q < 30106487 then (if q < 29688093 then (if q < 29510638 then (if q < 29358952 then (q == 29321278) else (q == 29358952)) else (if q < 29581004 then (q == 29510638) else (q == 29581004))) else (if q < 29823741 then (if q < 29689481 then (q == 29688093) else (q == 29689481)) else (if q < 30042283 then (q == 29823741) else (q == 30042283)))) else (if q < 30698392 then (if q < 30372812 then (if q < 30166747 then (q == 30106487) else (q == 30166747)) else (if q < 30655558 then (q == 30372812) else (q == 30655558))) else (if q < 30715818 then (if q < 30715141 then (q == 30698392) else (q == 30715141)) else (if q < 30789818 then (q == 30715818) else (q == 30789818))))))) else (if q < 34355324 then (if q < 31805682 then (if q < 31328416 then (if q < 31028921 then (if q < 30958555 then (q == 30850078) else (if q < 30997887 then (q == 30958555) else (q == 30997887))) else (if q < 31149573 then (if q < 31132824 then (q == 31028921) else (q == 31132824)) else (if q < 31311667 then (q == 31149573) else (q == 31311667)))) else (if q < 31554404 then (if q < 31462676 then (if q < 31445927 then (q == 31328416) else (q == 31445927)) else (if q < 31463353 then (q == 31462676) else (q == 31463353))) else (if q < 31706090 then (if q < 31614664 then (q == 31554404) else (q == 31614664)) else (if q < 31745422 then (q == 31706090) else (q == 31745422))))) else (if q < 33193339 then (if q < 32755721 then (if q < 32580741 then (if q < 32362199 then (q == 31805682) else (q == 32362199)) else (if q < 32597490 then (q == 32580741) else (q == 32597490))) else (if q < 32911270 then (if q < 32907407 then (q == 32755721) else (q == 32907407)) else (if q < 33086250 then (q == 32911270) else (q == 33086250)))) else (if q < 33503256 then (if q < 33328276 then (if q < 33253599 then (q == 33193339) else (q == 33253599)) else (if q < 33345025 then (q == 33328276) else (q == 33345025))) else (if q < 33671993 then (if q < 33563516 then (q == 33503256) else (q == 33563516)) else (if q < 34001134 then (q == 33671993) else (q == 34001134)))))) else (if q < 36833522 then (if q < 35310928 then (if q < 34968599 then (if q < 34638070 then (if q < 34419528 then (q == 34355324) else (q == 34419528)) else (if q < 34951173 then (q == 34638070) else (q == 34951173))) else (if q < 35102859 then (if q < 35011433 then (q == 34968599) else (q == 35011433)) else (if q < 35294179 then (q == 35102859) else (q == 35294179)))) else (if q < 35758968 then (if q < 35445865 then (if q < 35385605 then (q == 35310928) else (q == 35385605)) else (if q < 35624708 then (q == 35445865) else (q == 35624708))) else (if q < 36041714 then (if q < 35867445 then (q == 35758968) else (q == 35867445)) else (if q < 36058463 then (q == 36041714) else (q == 36058463))))) else (if q < 39264214 then (if q < 37506380 then (if q < 37068762 then (if q < 36893782 then (q == 36833522) else (q == 36893782)) else (if q < 37489631 then (q == 37068762) else (q == 37489631))) else (if q < 37816297 then (if q < 37641317 then (q == 37506380) else (q == 37641317)) else (if q < 38951111 then (q == 37816297) else (q == 38951111)))) else (if q < 40354755 then (if q < 39607220 then (if q < 39546960 then (q == 39264214) else (q == 39546960)) else (if q < 39698646 then (q == 39607220) else (q == 39698646))) else (if q < 41802672 then (if q < 41146563 then (q == 40354755) else (q == 41146563)) else (if q < 43860001 then (q == 41802672) else (q == 43860001))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 148362369 26369055 hit5) (upCost.drop 0) 5 46151900 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 26) 3 43860001 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 26) 2 29888120 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 25) 3 43860001 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 26) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 26) 3 43860001 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 25) 2 29910039 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 24) 3 43860001 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 25) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 25) 3 43860001 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 24) 2 29922483 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 23) 3 43860001 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 24) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 24) 3 43860001 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 23) 2 29966449 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 22) 3 43860001 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 23) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 23) 3 43860001 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 22) 2 30001900 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 21) 3 43860001 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 22) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 22) 3 43860001 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 21) 2 30065583 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 20) 3 43860001 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 21) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 21) 3 43860001 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 20) 2 30173029 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 19) 3 43860001 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 20) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 20) 3 43860001 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 19) 2 30237742 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 18) 3 43860001 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 19) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 19) 3 43860001 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 18) 2 30273119 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 17) 3 43860001 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 18) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 18) 3 43860001 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 17) 2 30350322 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 16) 3 43860001 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 17) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 17) 3 43860001 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 16) 2 30392316 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 15) 3 43860001 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 16) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 16) 3 43860001 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 15) 2 30483521 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 14) 3 43860001 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 15) 3 43860001 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 15) 3 43860001 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 14) 2 30888093 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 13) 3 43860001 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 14) 3 43860001 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 14) 3 43860001 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 13) 2 31031240 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 12) 3 43860001 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 13) 3 43860001 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 13) 3 43860001 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 12) 2 31271971 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 11) 3 43860001 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 12) 3 43860001 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 12) 3 43860001 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 11) 2 31359578 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 10) 3 43860001 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 11) 3 43860001 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 11) 3 43860001 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 10) 2 31857842 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 9) 3 43860001 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 10) 3 43860001 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 10) 3 43860001 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 9) 2 31970347 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 8) 3 43860001 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 9) 3 43860001 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 9) 3 43860001 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 8) 2 32335712 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 7) 3 43860001 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 8) 3 43860001 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 8) 3 43860001 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 7) 2 32745456 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 6) 3 43860001 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 3 43860001 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 3 43860001 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 7) 2 33044975 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 7) 1 21930430 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 6) 2 33044975 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 33044975 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 33044975 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 5) 3 43860001 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 3 43860001 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 3 43860001 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 7) 2 33536428 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 7) 1 22421883 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 6) 2 33536428 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 33536428 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 33536428 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 6) 1 22721402 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 5) 2 33536428 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 33536428 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 33536428 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 4) 3 43860001 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 3 43860001 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 3 43860001 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 7) 2 34081764 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 7) 1 22967219 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 6) 2 34081764 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 34081764 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 34081764 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 6) 1 23266738 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 5) 2 34081764 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 34081764 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 34081764 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 5) 1 23758191 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 4) 2 34081764 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 34081764 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 34081764 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 3) 3 43860001 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 3 43860001 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 3 43860001 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 7) 2 34276170 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 7) 1 23161625 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 6) 2 34276170 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 34276170 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 34276170 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 6) 1 23461144 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 5) 2 34276170 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 34276170 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 34276170 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 5) 1 23952597 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 4) 2 34276170 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 34276170 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 34276170 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 4) 1 24497933 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 3) 2 34276170 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 34276170 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 34276170 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 2) 3 43860001 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 3 43860001 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 3 43860001 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 7) 2 35349421 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 7) 1 24234876 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 6) 2 35349421 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 35349421 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 35349421 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 6) 1 24534395 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 5) 2 35349421 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 35349421 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 35349421 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 5) 1 25025848 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 4) 2 35349421 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 35349421 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 35349421 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 4) 1 25571184 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 3) 2 35349421 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 35349421 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 35349421 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 3) 1 25765590 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 2) 2 35349421 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 2 35349421 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 2 35349421 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 1) 3 43860001 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 2) 3 43860001 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 2) 3 43860001 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 7) 2 35585357 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 7) 1 24470812 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 6) 2 35585357 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 7) 2 35585357 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 7) 2 35585357 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 6) 1 24770331 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 5) 2 35585357 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 6) 2 35585357 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 6) 2 35585357 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 5) 1 25261784 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 4) 2 35585357 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 5) 2 35585357 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 5) 2 35585357 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 4) 1 25807120 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 3) 2 35585357 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 4) 2 35585357 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 4) 2 35585357 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 3) 1 26001526 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 2) 2 35585357 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 3) 2 35585357 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 3) 2 35585357 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 2) 1 27074777 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 1) 2 35585357 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 2) 2 35585357 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 2) 2 35585357 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 43860001 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 1) 3 43860001 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 1) 3 43860001 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 148362369 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 148362369 72520955 3 5 26369055 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8274644,8510580,9583831] : List ℕ).toFinset downCost.toFinset 3 9583831 26369055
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
