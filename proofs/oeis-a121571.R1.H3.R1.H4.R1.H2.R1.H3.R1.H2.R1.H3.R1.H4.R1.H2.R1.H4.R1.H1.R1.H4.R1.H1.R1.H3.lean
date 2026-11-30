import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 148515574+72367750 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 28878779 then (if q < 26188694 then (if q < 24800978 then (if q < 24367223 then (if q < 24104885 then (if q < 23659921 then (if q < 23650236 then (q == 23599661) else (q == 23650236)) else (if q < 23711114 then (q == 23659921) else (if q < 23916177 then (q == 23711114) else (q == 23916177)))) else (if q < 24198923 then (if q < 24148732 then (q == 24104885) else (q == 24148732)) else (if q < 24208992 then (q == 24198923) else (if q < 24259183 then (q == 24208992) else (q == 24259183))))) else (if q < 24572286 then (if q < 24458649 then (if q < 24383972 then (q == 24367223) else (q == 24383972)) else (if q < 24487644 then (q == 24458649) else (if q < 24518909 then (q == 24487644) else (q == 24518909)))) else (if q < 24627386 then (if q < 24609960 then (q == 24572286) else (if q < 24625998 then (q == 24609960) else (q == 24625998))) else (if q < 24662624 then (q == 24627386) else (if q < 24761646 then (q == 24662624) else (q == 24761646)))))) else (if q < 25223235 then (if q < 24956527 then (if q < 24855032 then (if q < 24804841 then (q == 24800978) else (q == 24804841)) else (if q < 24871781 then (q == 24855032) else (if q < 24940489 then (q == 24871781) else (q == 24940489)))) else (if q < 25044392 then (if q < 25006718 then (q == 24956527) else (q == 25006718)) else (if q < 25114758 then (q == 25044392) else (if q < 25131507 then (q == 25114758) else (q == 25131507))))) else (if q < 25532585 then (if q < 25357495 then (if q < 25283495 then (q == 25223235) else (q == 25283495)) else (if q < 25374921 then (q == 25357495) else (if q < 25417755 then (q == 25374921) else (q == 25417755)))) else (if q < 25906566 then (if q < 25700501 then (q == 25532585) else (if q < 25717250 then (q == 25700501) else (q == 25717250))) else (if q < 25966826 then (q == 25906566) else (if q < 26031030 then (q == 25966826) else (q == 26031030))))))) else (if q < 27148418 then (if q < 26579424 then (if q < 26400581 then (if q < 26249572 then (if q < 26248895 then (q == 26188694) else (q == 26248895)) else (if q < 26266321 then (q == 26249572) else (if q < 26383832 then (q == 26266321) else (q == 26383832)))) else (if q < 26492309 then (if q < 26454635 then (q == 26400581) else (q == 26454635)) else (if q < 26544973 then (q == 26492309) else (if q < 26562675 then (q == 26544973) else (q == 26562675))))) else (if q < 26862170 then (if q < 26683327 then (if q < 26629615 then (q == 26579424) else (q == 26629615)) else (if q < 26714361 then (q == 26683327) else (if q < 26822838 then (q == 26714361) else (q == 26822838)))) else (if q < 26997107 then (if q < 26922430 then (q == 26862170) else (if q < 26996430 then (q == 26922430) else (q == 26996430))) else (if q < 27013856 then (q == 26997107) else (if q < 27056690 then (q == 27013856) else (q == 27056690)))))) else (if q < 27912702 then (if q < 27339436 then (if q < 27201082 then (if q < 27165167 then (q == 27148418) else (q == 27165167)) else (if q < 27239844 then (q == 27201082) else (if q < 27300104 then (q == 27239844) else (q == 27300104)))) else (if q < 27478947 then (if q < 27475084 then (q == 27339436) else (q == 27475084)) else (if q < 27669965 then (q == 27478947) else (if q < 27895953 then (q == 27669965) else (q == 27895953))))) else (if q < 28461773 then (if q < 28131244 then (if q < 28024155 then (q == 27912702) else (q == 28024155)) else (if q < 28441161 then (q == 28131244) else (if q < 28445024 then (q == 28441161) else (q == 28445024)))) else (if q < 28680264 then (if q < 28511964 then (q == 28461773) else (if q < 28620004 then (q == 28511964) else (q == 28620004))) else (if q < 28771690 then (q == 28680264) else (if q < 28787353 then (q == 28771690) else (q == 28787353)))))))) else (if q < 32754202 then (if q < 30636613 then (if q < 29534888 then (if q < 29117882 then (if q < 28939039 then (if q < 28923001 then (q == 28878779) else (q == 28923001)) else (if q < 29097270 then (q == 28939039) else (if q < 29114019 then (q == 29097270) else (q == 29114019)))) else (if q < 29205747 then (if q < 29168073 then (q == 29117882) else (q == 29168073)) else (if q < 29357433 then (q == 29205747) else (if q < 29427799 then (q == 29357433) else (q == 29427799))))) else (if q < 30013542 then (if q < 29670536 then (if q < 29536276 then (q == 29534888) else (q == 29536276)) else (if q < 29889078 then (q == 29670536) else (if q < 29953282 then (q == 29889078) else (q == 29953282)))) else (if q < 30545187 then (if q < 30219607 then (q == 30013542) else (if q < 30502353 then (q == 30219607) else (q == 30502353))) else (if q < 30561936 then (q == 30545187) else (if q < 30562613 then (q == 30561936) else (q == 30562613)))))) else (if q < 31309471 then (if q < 30979619 then (if q < 30805350 then (if q < 30696873 then (q == 30636613) else (q == 30696873)) else (if q < 30844682 then (q == 30805350) else (if q < 30875716 then (q == 30844682) else (q == 30875716)))) else (if q < 31158462 then (if q < 30996368 then (q == 30979619) else (q == 30996368)) else (if q < 31175211 then (q == 31158462) else (if q < 31292722 then (q == 31175211) else (q == 31292722))))) else (if q < 31592217 then (if q < 31401199 then (if q < 31310148 then (q == 31309471) else (q == 31310148)) else (if q < 31461459 then (q == 31401199) else (if q < 31552885 then (q == 31461459) else (q == 31552885)))) else (if q < 32427536 then (if q < 31652477 then (q == 31592217) else (if q < 32208994 then (q == 31652477) else (q == 32208994))) else (if q < 32444285 then (q == 32427536) else (if q < 32602516 then (q == 32444285) else (q == 32602516))))))) else (if q < 35292660 then (if q < 33847929 then (if q < 33175071 then (if q < 32933045 then (if q < 32758065 then (q == 32754202) else (q == 32758065)) else (if q < 33040134 then (q == 32933045) else (if q < 33100394 then (q == 33040134) else (q == 33100394)))) else (if q < 33350051 then (if q < 33191820 then (q == 33175071) else (q == 33191820)) else (if q < 33410311 then (q == 33350051) else (if q < 33518788 then (q == 33410311) else (q == 33518788))))) else (if q < 34815394 then (if q < 34266323 then (if q < 34202119 then (q == 33847929) else (q == 34202119)) else (if q < 34484865 then (q == 34266323) else (if q < 34797968 then (q == 34484865) else (q == 34797968)))) else (if q < 35140974 then (if q < 34858228 then (q == 34815394) else (if q < 34949654 then (q == 34858228) else (q == 34949654))) else (if q < 35157723 then (q == 35140974) else (if q < 35232400 then (q == 35157723) else (q == 35232400)))))) else (if q < 37488112 then (if q < 35905258 then (if q < 35605763 then (if q < 35471503 then (q == 35292660) else (q == 35471503)) else (if q < 35714240 then (q == 35605763) else (if q < 35888509 then (q == 35714240) else (q == 35888509)))) else (if q < 36915557 then (if q < 36680317 then (q == 35905258) else (if q < 36740577 then (q == 36680317) else (q == 36740577))) else (if q < 37336426 then (q == 36915557) else (if q < 37353175 then (q == 37336426) else (q == 37353175))))) else (if q < 39454015 then (if q < 38797906 then (if q < 37663092 then (q == 37488112) else (q == 37663092)) else (if q < 39111009 then (q == 38797906) else (if q < 39393755 then (q == 39111009) else (q == 39393755)))) else (if q < 40993358 then (if q < 39545441 then (q == 39454015) else (if q < 40201550 then (q == 39545441) else (q == 40201550))) else (if q < 41649467 then (q == 40993358) else (if q < 43706796 then (q == 41649467) else (q == 43706796)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 148515574 23576425 hit5) (upCost.drop 0) 5 48791325 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 28) 3 43706796 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 28) 2 29734915 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 27) 3 43706796 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 28) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 28) 3 43706796 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 27) 2 29756834 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 26) 3 43706796 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 27) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 27) 3 43706796 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 26) 2 29769278 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 25) 3 43706796 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 26) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 26) 3 43706796 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 25) 2 29813244 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 24) 3 43706796 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 25) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 25) 3 43706796 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 24) 2 29848695 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 23) 3 43706796 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 24) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 24) 3 43706796 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 23) 2 29912378 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 22) 3 43706796 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 23) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 23) 3 43706796 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 22) 2 30019824 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 21) 3 43706796 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 22) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 22) 3 43706796 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 21) 2 30084537 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 20) 3 43706796 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 21) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 21) 3 43706796 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 20) 2 30119914 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 19) 3 43706796 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 20) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 20) 3 43706796 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 19) 2 30197117 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 18) 3 43706796 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 19) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 19) 3 43706796 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 18) 2 30239111 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 17) 3 43706796 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 18) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 18) 3 43706796 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 17) 2 30330316 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 16) 3 43706796 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 17) 3 43706796 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 17) 3 43706796 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 16) 2 30734888 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 15) 3 43706796 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 16) 3 43706796 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 16) 3 43706796 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 15) 2 30878035 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 14) 3 43706796 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 15) 3 43706796 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 15) 3 43706796 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 14) 2 31118766 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 13) 3 43706796 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 14) 3 43706796 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 14) 3 43706796 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 13) 2 31206373 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 12) 3 43706796 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 13) 3 43706796 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 13) 3 43706796 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 12) 2 31704637 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 11) 3 43706796 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 12) 3 43706796 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 12) 3 43706796 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 11) 2 31817142 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 10) 3 43706796 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 11) 3 43706796 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 11) 3 43706796 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 10) 2 32182507 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 9) 3 43706796 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 10) 3 43706796 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 10) 3 43706796 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 9) 2 32592251 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 8) 3 43706796 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 3 43706796 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 3 43706796 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 9) 2 32891770 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 9) 1 21777225 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 8) 2 32891770 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 32891770 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 32891770 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 3 43706796 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 3 43706796 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 3 43706796 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 2 33383223 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 9) 1 22268678 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 33383223 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 33383223 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 33383223 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 8) 1 22568197 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 2 33383223 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 33383223 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 33383223 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 6) 3 43706796 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 3 43706796 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 3 43706796 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 9) 2 33928559 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 9) 1 22814014 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 8) 2 33928559 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 33928559 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 33928559 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 8) 1 23113533 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 7) 2 33928559 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 33928559 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 33928559 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 7) 1 23604986 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 6) 2 33928559 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 33928559 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 33928559 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 5) 3 43706796 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 3 43706796 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 3 43706796 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 9) 2 34122965 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 9) 1 23008420 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 8) 2 34122965 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 34122965 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 34122965 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 8) 1 23307939 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 7) 2 34122965 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 34122965 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 34122965 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 1 23799392 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 6) 2 34122965 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 34122965 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 34122965 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 6) 1 24344728 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 5) 2 34122965 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 34122965 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 34122965 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 4) 3 43706796 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 3 43706796 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 3 43706796 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 9) 2 35196216 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 9) 1 24081671 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 8) 2 35196216 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 35196216 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 35196216 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 8) 1 24381190 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 7) 2 35196216 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 35196216 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 35196216 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 7) 1 24872643 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 6) 2 35196216 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 35196216 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 35196216 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 6) 1 25417979 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 5) 2 35196216 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 35196216 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 35196216 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 5) 1 25612385 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 4) 2 35196216 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 35196216 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 35196216 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 3) 3 43706796 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 3 43706796 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 3 43706796 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 9) 2 35432152 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 9) 1 24317607 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 35432152 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 35432152 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 35432152 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 8) 1 24617126 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 7) 2 35432152 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 35432152 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 35432152 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 7) 1 25108579 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 6) 2 35432152 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 35432152 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 35432152 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 6) 1 25653915 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 5) 2 35432152 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 35432152 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 35432152 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 5) 1 25848321 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 4) 2 35432152 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 35432152 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 35432152 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 4) 1 26921572 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 3) 2 35432152 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 35432152 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 35432152 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 2) 3 43706796 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 3 43706796 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 3 43706796 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 9) 2 35926529 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 9) 1 24811984 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 8) 2 35926529 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 35926529 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 35926529 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 8) 1 25111503 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 7) 2 35926529 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 35926529 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 35926529 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 7) 1 25602956 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 6) 2 35926529 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 35926529 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 35926529 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 6) 1 26148292 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 5) 2 35926529 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 35926529 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 35926529 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 5) 1 26342698 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 4) 2 35926529 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 35926529 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 35926529 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 4) 1 27415949 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 3) 2 35926529 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 35926529 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 35926529 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 3) 1 27651885 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 2) 2 35926529 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 35926529 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 35926529 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 1) 3 43706796 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 3 43706796 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 3 43706796 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 9) 2 36185282 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 9) 1 25070737 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 8) 2 36185282 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 36185282 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 36185282 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 8) 1 25370256 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 7) 2 36185282 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 36185282 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 36185282 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 7) 1 25861709 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 6) 2 36185282 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 36185282 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 36185282 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 6) 1 26407045 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 5) 2 36185282 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 36185282 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 36185282 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 5) 1 26601451 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 4) 2 36185282 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 36185282 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 36185282 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 4) 1 27674702 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 3) 2 36185282 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 36185282 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 36185282 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 3) 1 27910638 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 2) 2 36185282 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 36185282 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 36185282 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 2) 1 28405015 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 1) 2 36185282 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 2 36185282 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 2 36185282 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 43706796 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 1) 3 43706796 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 1) 3 43706796 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 148515574 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 148515574 72367750 3 5 23576425 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := SparseExchangePoints.answer
