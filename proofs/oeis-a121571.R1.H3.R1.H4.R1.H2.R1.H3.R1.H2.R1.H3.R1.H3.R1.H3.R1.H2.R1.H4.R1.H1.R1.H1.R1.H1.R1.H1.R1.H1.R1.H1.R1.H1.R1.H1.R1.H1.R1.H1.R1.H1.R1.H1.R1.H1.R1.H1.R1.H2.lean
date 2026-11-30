import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 149899531+65014735 := by decide +kernel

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
private def hit4Block0 (q : ℕ) : Bool := (if q < 32755138 then (if q < 32511724 then (if q < 32398998 then (if q < 32331371 then (if q < 32290521 then (q == 32280524) else (if q < 32315333 then (q == 32290521) else (q == 32315333))) else (if q < 32373864 then (q == 32331371) else (if q < 32389001 then (q == 32373864) else (q == 32389001)))) else (if q < 32482341 then (if q < 32402720 then (q == 32398998) else (if q < 32414951 then (q == 32402720) else (q == 32414951))) else (if q < 32494146 then (q == 32482341) else (if q < 32506351 then (q == 32494146) else (q == 32506351))))) else (if q < 32646661 then (if q < 32580568 then (if q < 32512401 then (q == 32511724) else (if q < 32525852 then (q == 32512401) else (q == 32525852))) else (if q < 32593794 then (q == 32580568) else (if q < 32617278 then (q == 32593794) else (q == 32617278)))) else (if q < 32716870 then (if q < 32658339 then (q == 32646661) else (if q < 32674615 then (q == 32658339) else (q == 32674615))) else (if q < 32728054 then (q == 32716870) else (if q < 32749765 then (q == 32728054) else (q == 32749765)))))) else (if q < 32956498 then (if q < 32852569 then (if q < 32792258 then (if q < 32759229 then (q == 32755138) else (if q < 32761143 then (q == 32759229) else (q == 32761143))) else (if q < 32840338 then (q == 32792258) else (if q < 32849595 then (q == 32840338) else (q == 32849595)))) else (if q < 32890485 then (if q < 32854730 then (q == 32852569) else (if q < 32886732 then (q == 32854730) else (q == 32886732))) else (if q < 32936123 then (q == 32890485) else (if q < 32946156 then (q == 32936123) else (q == 32946156))))) else (if q < 33162486 then (if q < 33072332 then (if q < 32998962 then (q == 32956498) else (if q < 33071060 then (q == 32998962) else (q == 33071060))) else (if q < 33082329 then (q == 33072332) else (if q < 33150255 then (q == 33082329) else (q == 33150255)))) else (if q < 33249903 then (if q < 33179537 then (q == 33162486) else (if q < 33229738 then (q == 33179537) else (q == 33229738))) else (if q < 33258732 then (q == 33249903) else (if q < 33341329 then (q == 33258732) else (q == 33341329)))))))
private def hit4Block1 (q : ℕ) : Bool := (if q < 33927072 then (if q < 33602265 then (if q < 33425335 then (if q < 33405874 then (if q < 33384163 then (q == 33341670) else (if q < 33390301 then (q == 33384163) else (q == 33390301))) else (if q < 33411247 then (q == 33405874) else (if q < 33415338 then (q == 33411247) else (q == 33415338)))) else (if q < 33508678 then (if q < 33492640 then (q == 33425335) else (if q < 33501142 then (q == 33492640) else (q == 33501142))) else (if q < 33542841 then (q == 33508678) else (if q < 33590318 then (q == 33542841) else (q == 33590318))))) else (if q < 33727169 then (if q < 33676122 then (if q < 33612607 then (q == 33602265) else (if q < 33641165 then (q == 33612607) else (q == 33641165))) else (if q < 33682293 then (q == 33676122) else (if q < 33683658 then (q == 33682293) else (q == 33683658)))) else (if q < 33818595 then (if q < 33728441 then (q == 33727169) else (if q < 33738438 then (q == 33728441) else (q == 33738438))) else (if q < 33835646 then (q == 33818595) else (if q < 33842336 then (q == 33835646) else (q == 33842336)))))) else (if q < 34071447 then (if q < 33977273 then (if q < 33954945 then (if q < 33942063 then (q == 33927072) else (if q < 33954268 then (q == 33942063) else (q == 33954268))) else (if q < 33956455 then (q == 33954945) else (if q < 33971635 then (q == 33956455) else (q == 33971635)))) else (if q < 34027936 then (if q < 33997438 then (q == 33977273) else (if q < 34025299 then (q == 33997438) else (q == 34025299))) else (if q < 34037933 then (q == 34027936) else (if q < 34046410 then (q == 34037933) else (q == 34046410))))) else (if q < 34240175 then (if q < 34164787 then (if q < 34089205 then (q == 34071447) else (if q < 34162873 then (q == 34089205) else (q == 34162873))) else (if q < 34172870 then (q == 34164787) else (if q < 34197682 then (q == 34172870) else (q == 34197682)))) else (if q < 34297274 then (if q < 34256213 then (q == 34240175) else (if q < 34285069 then (q == 34256213) else (q == 34285069))) else (if q < 34338402 then (q == 34297274) else (if q < 34388700 then (q == 34338402) else (q == 34388700)))))))
private def hit4Block2 (q : ℕ) : Bool := (if q < 35330716 then (if q < 34731944 then (if q < 34610403 then (if q < 34518977 then (if q < 34431193 then (q == 34394073) else (if q < 34474704 then (q == 34431193) else (q == 34474704))) else (if q < 34583181 then (q == 34518977) else (if q < 34598172 then (q == 34583181) else (q == 34598172)))) else (if q < 34637897 then (if q < 34612564 then (q == 34610403) else (if q < 34627744 then (q == 34612564) else (q == 34627744))) else (if q < 34674607 then (q == 34637897) else (if q < 34703990 then (q == 34674607) else (q == 34703990))))) else (if q < 35032604 then (if q < 34853791 then (if q < 34772834 then (q == 34731944) else (if q < 34818472 then (q == 34772834) else (q == 34818472))) else (if q < 34897667 then (q == 34853791) else (if q < 34953409 then (q == 34897667) else (q == 34953409)))) else (if q < 35131575 then (if q < 35044809 then (q == 35032604) else (if q < 35050182 then (q == 35044809) else (q == 35050182))) else (if q < 35132252 then (q == 35131575) else (if q < 35266512 then (q == 35132252) else (q == 35266512)))))) else (if q < 35600170 then (if q < 35441492 then (if q < 35388053 then (if q < 35360099 then (q == 35330716) else (if q < 35374989 then (q == 35360099) else (q == 35374989))) else (if q < 35398999 then (q == 35388053) else (if q < 35425190 then (q == 35398999) else (q == 35425190)))) else (if q < 35474581 then (if q < 35468576 then (q == 35441492) else (if q < 35472667 then (q == 35468576) else (q == 35472667))) else (if q < 35558471 then (q == 35474581) else (if q < 35566007 then (q == 35558471) else (q == 35566007))))) else (if q < 35795767 then (if q < 35620787 then (if q < 35609518 then (q == 35600170) else (if q < 35610790 then (q == 35609518) else (q == 35610790))) else (if q < 35700944 then (q == 35620787) else (if q < 35785770 then (q == 35700944) else (q == 35785770)))) else (if q < 35879787 then (if q < 35836617 then (q == 35795767) else (if q < 35879110 then (q == 35836617) else (q == 35879110))) else (if q < 35922621 then (q == 35879787) else (if q < 36014047 then (q == 35922621) else (q == 36014047)))))))
private def hit4Block3 (q : ℕ) : Bool := (if q < 37148861 then (if q < 36480521 then (if q < 36214580 then (if q < 36128776 then (if q < 36055108 then (q == 36031098) else (if q < 36122524 then (q == 36055108) else (q == 36122524))) else (if q < 36146534 then (q == 36128776) else (if q < 36151907 then (q == 36146534) else (q == 36151907)))) else (if q < 36313542 then (if q < 36220751 then (q == 36214580) else (if q < 36222116 then (q == 36220751) else (q == 36222116))) else (if q < 36357053 then (q == 36313542) else (if q < 36395731 then (q == 36357053) else (q == 36395731))))) else (if q < 36802643 then (if q < 36576306 then (if q < 36492726 then (q == 36480521) else (if q < 36494913 then (q == 36492726) else (q == 36494913))) else (if q < 36655501 then (q == 36576306) else (if q < 36778633 then (q == 36655501) else (q == 36778633)))) else (if q < 36969651 then (if q < 36808016 then (q == 36802643) else (if q < 36911120 then (q == 36808016) else (q == 36911120))) else (if q < 37013924 then (q == 36969651) else (if q < 37107511 then (q == 37013924) else (q == 37107511)))))) else (if q < 37979950 then (if q < 37668119 then (if q < 37323841 then (if q < 37232415 then (q == 37148861) else (if q < 37242448 then (q == 37232415) else (q == 37242448))) else (if q < 37482519 then (q == 37323841) else (if q < 37594451 then (q == 37482519) else (q == 37594451)))) else (if q < 37761459 then (if q < 37670033 then (q == 37668119) else (if q < 37678116 then (q == 37670033) else (q == 37678116))) else (if q < 37804970 then (q == 37761459) else (if q < 37937457 then (q == 37804970) else (q == 37937457))))) else (if q < 38324228 then (if q < 38138628 then (if q < 38071376 then (q == 37979950) else (if q < 38088427 then (q == 38071376) else (q == 38088427))) else (if q < 38250560 then (q == 38138628) else (if q < 38278080 then (q == 38250560) else (q == 38278080)))) else (if q < 38537850 then (if q < 38334225 then (q == 38324228) else (if q < 38417568 then (q == 38334225) else (q == 38417568))) else (if q < 38550055 then (q == 38537850) else (if q < 38684992 then (q == 38550055) else (q == 38684992)))))))
private def hit4Block4 (q : ℕ) : Bool := (if q < 40307889 then (if q < 39193959 then (if q < 38835962 then (if q < 38727485 then (q == 38690365) else (if q < 38771758 then (q == 38727485) else (q == 38771758))) else (if q < 38934189 then (if q < 38865345 then (q == 38835962) else (q == 38865345)) else (if q < 39114764 then (q == 38934189) else (q == 39114764)))) else (if q < 39727362 then (if q < 39427867 then (if q < 39206190 then (q == 39193959) else (q == 39206190)) else (if q < 39519293 then (q == 39427867) else (q == 39519293))) else (if q < 40132909 then (if q < 39862299 then (q == 39727362) else (q == 39862299)) else (if q < 40175402 then (q == 40132909) else (q == 40175402))))) else (if q < 42057751 then (if q < 40747694 then (if q < 40518408 then (if q < 40474897 then (q == 40307889) else (q == 40474897)) else (if q < 40609834 then (q == 40518408) else (q == 40609834))) else (if q < 41403803 then (if q < 41310216 then (q == 40747694) else (q == 41310216)) else (if q < 41485196 then (q == 41403803) else (q == 41485196)))) else (if q < 43367545 then (if q < 42232731 then (if q < 42190238 then (q == 42057751) else (q == 42190238)) else (if q < 42846347 then (q == 42232731) else (q == 42846347))) else (if q < 44115080 then (if q < 44023654 then (q == 43367545) else (q == 44023654)) else (if q < 44771189 then (q == 44115080) else (q == 44771189))))))
private def hit4 (q : ℕ) : Bool := (if q < 34394073 then (if q < 33341670 then hit4Block0 q else hit4Block1 q) else (if q < 36031098 then hit4Block2 q else (if q < 38690365 then hit4Block3 q else hit4Block4 q)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 149899531 32253144 hit4) (upCost.drop 0) 4 32761591 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan hit4 (downCost.drop 22) 3 44771189 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan hit4 (downCost.drop 22) 2 30799308 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan hit4 (downCost.drop 21) 3 44771189 0 = false := by
  change scan hit4 (13971881 :: downCost.drop 22) 3 44771189 0 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 22) 3 44771189 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan hit4 (downCost.drop 21) 2 30821227 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan hit4 (downCost.drop 20) 3 44771189 0 = false := by
  change scan hit4 (13949962 :: downCost.drop 21) 3 44771189 0 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 21) 3 44771189 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan hit4 (downCost.drop 20) 2 30833671 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan hit4 (downCost.drop 19) 3 44771189 0 = false := by
  change scan hit4 (13937518 :: downCost.drop 20) 3 44771189 0 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 20) 3 44771189 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan hit4 (downCost.drop 19) 2 30877637 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan hit4 (downCost.drop 18) 3 44771189 0 = false := by
  change scan hit4 (13893552 :: downCost.drop 19) 3 44771189 0 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 19) 3 44771189 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan hit4 (downCost.drop 18) 2 30913088 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan hit4 (downCost.drop 17) 3 44771189 0 = false := by
  change scan hit4 (13858101 :: downCost.drop 18) 3 44771189 0 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 18) 3 44771189 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan hit4 (downCost.drop 17) 2 30976771 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan hit4 (downCost.drop 16) 3 44771189 0 = false := by
  change scan hit4 (13794418 :: downCost.drop 17) 3 44771189 0 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 17) 3 44771189 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan hit4 (downCost.drop 16) 2 31084217 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan hit4 (downCost.drop 15) 3 44771189 0 = false := by
  change scan hit4 (13686972 :: downCost.drop 16) 3 44771189 0 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 16) 3 44771189 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan hit4 (downCost.drop 15) 2 31148930 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan hit4 (downCost.drop 14) 3 44771189 0 = false := by
  change scan hit4 (13622259 :: downCost.drop 15) 3 44771189 0 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 15) 3 44771189 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan hit4 (downCost.drop 14) 2 31184307 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan hit4 (downCost.drop 13) 3 44771189 0 = false := by
  change scan hit4 (13586882 :: downCost.drop 14) 3 44771189 0 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 14) 3 44771189 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan hit4 (downCost.drop 13) 2 31261510 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan hit4 (downCost.drop 12) 3 44771189 0 = false := by
  change scan hit4 (13509679 :: downCost.drop 13) 3 44771189 0 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 13) 3 44771189 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan hit4 (downCost.drop 12) 2 31303504 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan hit4 (downCost.drop 11) 3 44771189 0 = false := by
  change scan hit4 (13467685 :: downCost.drop 12) 3 44771189 0 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 12) 3 44771189 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan hit4 (downCost.drop 11) 2 31394709 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan hit4 (downCost.drop 10) 3 44771189 0 = false := by
  change scan hit4 (13376480 :: downCost.drop 11) 3 44771189 0 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 11) 3 44771189 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan hit4 (downCost.drop 10) 2 31799281 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan hit4 (downCost.drop 9) 3 44771189 0 = false := by
  change scan hit4 (12971908 :: downCost.drop 10) 3 44771189 0 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 10) 3 44771189 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan hit4 (downCost.drop 9) 2 31942428 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan hit4 (downCost.drop 8) 3 44771189 0 = false := by
  change scan hit4 (12828761 :: downCost.drop 9) 3 44771189 0 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 9) 3 44771189 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan hit4 (downCost.drop 8) 2 32183159 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan hit4 (downCost.drop 7) 3 44771189 0 = false := by
  change scan hit4 (12588030 :: downCost.drop 8) 3 44771189 0 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 8) 3 44771189 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan hit4 (downCost.drop 7) 2 32270766 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan hit4 (downCost.drop 6) 3 44771189 0 = false := by
  change scan hit4 (12500423 :: downCost.drop 7) 3 44771189 0 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 7) 3 44771189 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan hit4 (downCost.drop 6) 2 32769030 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan hit4 (downCost.drop 5) 3 44771189 0 = false := by
  change scan hit4 (12002159 :: downCost.drop 6) 3 44771189 0 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 6) 3 44771189 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan hit4 (downCost.drop 5) 2 32881535 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan hit4 (downCost.drop 4) 3 44771189 0 = false := by
  change scan hit4 (11889654 :: downCost.drop 5) 3 44771189 0 = false
  exact scan_reassemble hit4 11889654 (downCost.drop 5) 3 44771189 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan hit4 (downCost.drop 4) 2 33246900 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan hit4 (downCost.drop 3) 3 44771189 0 = false := by
  change scan hit4 (11524289 :: downCost.drop 4) 3 44771189 0 = false
  exact scan_reassemble hit4 11524289 (downCost.drop 4) 3 44771189 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan hit4 (downCost.drop 3) 2 33656644 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan hit4 (downCost.drop 2) 3 44771189 0 = false := by
  change scan hit4 (11114545 :: downCost.drop 3) 3 44771189 0 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 3) 3 44771189 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan hit4 (downCost.drop 3) 2 33956163 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan hit4 (downCost.drop 3) 1 22841618 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan hit4 (downCost.drop 2) 2 33956163 10815026 = false := by
  change scan hit4 (11114545 :: downCost.drop 3) 2 33956163 10815026 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 3) 2 33956163 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan hit4 (downCost.drop 1) 3 44771189 0 = false := by
  change scan hit4 (10815026 :: downCost.drop 2) 3 44771189 0 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 2) 3 44771189 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan hit4 (downCost.drop 3) 2 34447616 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan hit4 (downCost.drop 3) 1 23333071 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan hit4 (downCost.drop 2) 2 34447616 10323573 = false := by
  change scan hit4 (11114545 :: downCost.drop 3) 2 34447616 10323573 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 3) 2 34447616 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan hit4 (downCost.drop 2) 1 23632590 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan hit4 (downCost.drop 1) 2 34447616 10323573 = false := by
  change scan hit4 (10815026 :: downCost.drop 2) 2 34447616 10323573 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 2) 2 34447616 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 3 44771189 0 = false := by
  change scan hit4 (10323573 :: downCost.drop 1) 3 44771189 0 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 1) 3 44771189 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 149899531 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 149899531 65014735 3 4 32253144 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10323573,10815026,11114545] : List ℕ).toFinset downCost.toFinset 3 11114545 32253144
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
