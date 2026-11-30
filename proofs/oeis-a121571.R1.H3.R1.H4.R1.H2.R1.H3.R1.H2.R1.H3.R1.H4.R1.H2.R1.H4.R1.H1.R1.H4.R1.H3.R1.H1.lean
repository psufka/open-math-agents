import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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



private def downCost : List ℕ := [7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 149670095+71213229 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 28380367 then (if q < 25707649 then (if q < 24562729 then (if q < 23960237 then (if q < 23717260 then (if q < 23650320 then (if q < 23646457 then (q == 23607125) else (q == 23646457)) else (if q < 23700511 then (q == 23650320) else (q == 23700511))) else (if q < 23802006 then (if q < 23785968 then (q == 23717260) else (q == 23785968)) else (if q < 23852197 then (q == 23802006) else (if q < 23889871 then (q == 23852197) else (q == 23889871))))) else (if q < 24202974 then (if q < 24068714 then (if q < 23976986 then (q == 23960237) else (q == 23976986)) else (if q < 24128974 then (q == 24068714) else (q == 24128974))) else (if q < 24263234 then (if q < 24220400 then (q == 24202974) else (q == 24220400)) else (if q < 24378064 then (q == 24263234) else (if q < 24545980 then (q == 24378064) else (q == 24545980)))))) else (if q < 25246060 then (if q < 25034173 then (if q < 24812305 then (if q < 24752045 then (q == 24562729) else (q == 24752045)) else (if q < 24876509 then (q == 24812305) else (q == 24876509))) else (if q < 25095051 then (if q < 25094374 then (q == 25034173) else (q == 25094374)) else (if q < 25111800 then (q == 25095051) else (if q < 25229311 then (q == 25111800) else (q == 25229311))))) else (if q < 25424903 then (if q < 25337788 then (if q < 25300114 then (q == 25246060) else (q == 25300114)) else (if q < 25390452 then (q == 25337788) else (if q < 25408154 then (q == 25390452) else (q == 25408154)))) else (if q < 25528806 then (if q < 25475094 then (q == 25424903) else (q == 25475094)) else (if q < 25559840 then (q == 25528806) else (if q < 25668317 then (q == 25559840) else (q == 25668317))))))) else (if q < 26976723 then (if q < 26085323 then (if q < 25859335 then (if q < 25841909 then (if q < 25767909 then (q == 25707649) else (q == 25767909)) else (if q < 25842586 then (q == 25841909) else (q == 25842586))) else (if q < 25993897 then (if q < 25902169 then (q == 25859335) else (q == 25902169)) else (if q < 26010646 then (q == 25993897) else (if q < 26046561 then (q == 26010646) else (q == 26046561))))) else (if q < 26324426 then (if q < 26184915 then (if q < 26145583 then (q == 26085323) else (q == 26145583)) else (if q < 26320563 then (q == 26184915) else (q == 26320563))) else (if q < 26741432 then (if q < 26515444 then (q == 26324426) else (q == 26515444)) else (if q < 26758181 then (q == 26741432) else (if q < 26869634 then (q == 26758181) else (q == 26869634)))))) else (if q < 27724258 then (if q < 27357443 then (if q < 27290503 then (if q < 27286640 then (q == 26976723) else (q == 27286640)) else (if q < 27307252 then (q == 27290503) else (q == 27307252))) else (if q < 27525743 then (if q < 27465483 then (q == 27357443) else (q == 27465483)) else (if q < 27617169 then (q == 27525743) else (if q < 27632832 then (q == 27617169) else (q == 27632832))))) else (if q < 27963361 then (if q < 27784518 then (if q < 27768480 then (q == 27724258) else (q == 27768480)) else (if q < 27942749 then (q == 27784518) else (if q < 27959498 then (q == 27942749) else (q == 27959498)))) else (if q < 28051226 then (if q < 28013552 then (q == 27963361) else (q == 28013552)) else (if q < 28202912 then (q == 28051226) else (if q < 28273278 then (q == 28202912) else (q == 28273278)))))))) else (if q < 32020550 then (if q < 30003941 then (if q < 29407415 then (if q < 28798761 then (if q < 28516015 then (if q < 28381755 then (q == 28380367) else (q == 28381755)) else (if q < 28734557 then (q == 28516015) else (q == 28734557))) else (if q < 29065086 then (if q < 28859021 then (q == 28798761) else (q == 28859021)) else (if q < 29347832 then (q == 29065086) else (if q < 29390666 then (q == 29347832) else (q == 29390666))))) else (if q < 29650829 then (if q < 29482092 then (if q < 29408092 then (q == 29407415) else (q == 29408092)) else (if q < 29542352 then (q == 29482092) else (q == 29542352))) else (if q < 29721195 then (if q < 29690161 then (q == 29650829) else (q == 29690161)) else (if q < 29825098 then (q == 29721195) else (if q < 29841847 then (q == 29825098) else (q == 29841847)))))) else (if q < 30497956 then (if q < 30155627 then (if q < 30138201 then (if q < 30020690 then (q == 30003941) else (q == 30020690)) else (if q < 30154950 then (q == 30138201) else (q == 30154950))) else (if q < 30306938 then (if q < 30246678 then (q == 30155627) else (q == 30246678)) else (if q < 30398364 then (q == 30306938) else (if q < 30437696 then (q == 30398364) else (q == 30437696))))) else (if q < 31599681 then (if q < 31273015 then (if q < 31054473 then (q == 30497956) else (q == 31054473)) else (if q < 31289764 then (q == 31273015) else (if q < 31447995 then (q == 31289764) else (q == 31447995)))) else (if q < 31778524 then (if q < 31603544 then (q == 31599681) else (q == 31603544)) else (if q < 31885613 then (q == 31778524) else (if q < 31945873 then (q == 31885613) else (q == 31945873))))))) else (if q < 34559719 then (if q < 33643447 then (if q < 32364267 then (if q < 32195530 then (if q < 32037299 then (q == 32020550) else (q == 32037299)) else (if q < 32255790 then (q == 32195530) else (q == 32255790))) else (if q < 33047598 then (if q < 32693408 then (q == 32364267) else (q == 32693408)) else (if q < 33111802 then (q == 33047598) else (if q < 33330344 then (q == 33111802) else (q == 33330344))))) else (if q < 34003202 then (if q < 33703707 then (if q < 33660873 then (q == 33643447) else (q == 33660873)) else (if q < 33795133 then (q == 33703707) else (if q < 33986453 then (q == 33795133) else (q == 33986453)))) else (if q < 34138139 then (if q < 34077879 then (q == 34003202) else (q == 34077879)) else (if q < 34316982 then (q == 34138139) else (if q < 34451242 then (q == 34316982) else (q == 34451242)))))) else (if q < 36508571 then (if q < 35586056 then (if q < 34750737 then (if q < 34733988 then (q == 34559719) else (q == 34733988)) else (if q < 35525796 then (q == 34750737) else (q == 35525796))) else (if q < 36181905 then (if q < 35761036 then (q == 35586056) else (q == 35761036)) else (if q < 36198654 then (q == 36181905) else (if q < 36333591 then (q == 36198654) else (q == 36333591))))) else (if q < 38390920 then (if q < 37956488 then (if q < 37643385 then (q == 36508571) else (q == 37643385)) else (if q < 38239234 then (q == 37956488) else (if q < 38299494 then (q == 38239234) else (q == 38299494)))) else (if q < 39838837 then (if q < 39047029 then (q == 38390920) else (q == 39047029)) else (if q < 40494946 then (q == 39838837) else (if q < 42552275 then (q == 40494946) else (q == 42552275)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 149670095 23576425 hit5) (upCost.drop 0) 5 47636804 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 28) 3 42552275 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 28) 2 28580394 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 27) 3 42552275 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 28) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 28) 3 42552275 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 27) 2 28602313 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 26) 3 42552275 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 27) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 27) 3 42552275 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 26) 2 28614757 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 25) 3 42552275 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 26) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 26) 3 42552275 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 25) 2 28658723 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 24) 3 42552275 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 25) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 25) 3 42552275 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 24) 2 28694174 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 23) 3 42552275 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 24) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 24) 3 42552275 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 23) 2 28757857 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 22) 3 42552275 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 23) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 23) 3 42552275 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 22) 2 28865303 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 21) 3 42552275 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 22) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 22) 3 42552275 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 21) 2 28930016 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 20) 3 42552275 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 21) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 21) 3 42552275 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 20) 2 28965393 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 19) 3 42552275 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 20) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 20) 3 42552275 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 19) 2 29042596 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 18) 3 42552275 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 19) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 19) 3 42552275 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 18) 2 29084590 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 17) 3 42552275 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 18) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 18) 3 42552275 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 17) 2 29175795 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 16) 3 42552275 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 17) 3 42552275 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 17) 3 42552275 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 16) 2 29580367 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 15) 3 42552275 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 16) 3 42552275 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 16) 3 42552275 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 15) 2 29723514 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 14) 3 42552275 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 15) 3 42552275 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 15) 3 42552275 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 14) 2 29964245 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 13) 3 42552275 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 14) 3 42552275 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 14) 3 42552275 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 13) 2 30051852 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 12) 3 42552275 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 13) 3 42552275 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 13) 3 42552275 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 12) 2 30550116 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 11) 3 42552275 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 12) 3 42552275 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 12) 3 42552275 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 11) 2 30662621 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 10) 3 42552275 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 11) 3 42552275 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 11) 3 42552275 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 10) 2 31027986 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 9) 3 42552275 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 10) 3 42552275 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 10) 3 42552275 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 9) 2 31437730 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 8) 3 42552275 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 3 42552275 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 3 42552275 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 9) 2 31737249 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 9) 1 20622704 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 8) 2 31737249 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 31737249 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 31737249 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 3 42552275 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 3 42552275 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 3 42552275 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 2 32228702 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 9) 1 21114157 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 32228702 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 32228702 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 32228702 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 8) 1 21413676 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 2 32228702 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 32228702 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 32228702 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 6) 3 42552275 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 3 42552275 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 3 42552275 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 9) 2 32774038 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 9) 1 21659493 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 8) 2 32774038 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 32774038 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 32774038 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 8) 1 21959012 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 7) 2 32774038 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 32774038 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 32774038 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 7) 1 22450465 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 6) 2 32774038 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 32774038 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 32774038 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 5) 3 42552275 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 3 42552275 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 3 42552275 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 9) 2 32968444 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 9) 1 21853899 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 8) 2 32968444 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 32968444 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 32968444 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 8) 1 22153418 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 7) 2 32968444 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 32968444 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 32968444 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 1 22644871 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 6) 2 32968444 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 32968444 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 32968444 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 6) 1 23190207 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 5) 2 32968444 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 32968444 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 32968444 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 4) 3 42552275 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 3 42552275 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 3 42552275 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 9) 2 34041695 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 9) 1 22927150 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 8) 2 34041695 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 34041695 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 34041695 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 8) 1 23226669 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 7) 2 34041695 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 34041695 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 34041695 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 7) 1 23718122 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 6) 2 34041695 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 34041695 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 34041695 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 6) 1 24263458 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 5) 2 34041695 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 34041695 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 34041695 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 5) 1 24457864 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 4) 2 34041695 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 34041695 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 34041695 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 3) 3 42552275 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 3 42552275 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 3 42552275 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 9) 2 34277631 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 9) 1 23163086 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 34277631 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 34277631 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 34277631 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 8) 1 23462605 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 7) 2 34277631 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 34277631 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 34277631 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 7) 1 23954058 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 6) 2 34277631 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 34277631 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 34277631 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 6) 1 24499394 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 5) 2 34277631 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 34277631 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 34277631 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 5) 1 24693800 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 4) 2 34277631 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 34277631 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 34277631 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 4) 1 25767051 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 3) 2 34277631 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 34277631 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 34277631 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 2) 3 42552275 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 3 42552275 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 3 42552275 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 9) 2 34772008 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 9) 1 23657463 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 8) 2 34772008 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 34772008 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 34772008 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 8) 1 23956982 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 7) 2 34772008 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 34772008 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 34772008 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 7) 1 24448435 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 6) 2 34772008 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 34772008 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 34772008 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 6) 1 24993771 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 5) 2 34772008 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 34772008 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 34772008 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 5) 1 25188177 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 4) 2 34772008 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 34772008 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 34772008 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 4) 1 26261428 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 3) 2 34772008 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 34772008 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 34772008 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 3) 1 26497364 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 2) 2 34772008 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 34772008 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 34772008 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 1) 3 42552275 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 3 42552275 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 3 42552275 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 9) 2 35030761 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 9) 1 23916216 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 8) 2 35030761 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 35030761 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 35030761 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 8) 1 24215735 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 7) 2 35030761 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 35030761 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 35030761 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 7) 1 24707188 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 6) 2 35030761 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 35030761 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 35030761 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 6) 1 25252524 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 5) 2 35030761 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 35030761 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 35030761 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 5) 1 25446930 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 4) 2 35030761 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 35030761 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 35030761 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 4) 1 26520181 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 3) 2 35030761 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 35030761 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 35030761 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 3) 1 26756117 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 2) 2 35030761 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 35030761 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 35030761 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 2) 1 27250494 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 1) 2 35030761 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 2 35030761 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 2 35030761 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 42552275 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 1) 3 42552275 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 1) 3 42552275 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 149670095 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 149670095 71213229 3 5 23576425 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([7521514,7780267,8274644] : List ℕ).toFinset downCost.toFinset 3 8274644 23576425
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := SparseExchangePoints.answer
