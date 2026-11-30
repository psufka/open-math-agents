import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 142718561+72195705 := by decide +kernel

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
private def hit5Block0 (q : ℕ) : Bool := (if q < 25126811 then (if q < 24987323 then (if q < 24943876 then (if q < 24922342 then (if q < 24866671 then (q == 24852450) else (if q < 24916969 then (q == 24866671) else (q == 24916969))) else (if q < 24932607 then (q == 24922342) else (if q < 24933879 then (q == 24932607) else (q == 24933879)))) else (if q < 24959803 then (if q < 24947598 then (q == 24943876) else (if q < 24959462 then (q == 24947598) else (q == 24959462))) else (if q < 24972533 then (q == 24959803) else (if q < 24977170 then (q == 24972533) else (q == 24977170))))) else (if q < 25056075 then (if q < 25033471 then (if q < 25002973 then (q == 24987323) else (if q < 25008434 then (q == 25002973) else (q == 25008434))) else (if q < 25043468 then (q == 25033471) else (if q < 25047246 then (q == 25043468) else (q == 25047246)))) else (if q < 25111450 then (if q < 25068280 then (q == 25056075) else (if q < 25104195 then (q == 25068280) else (q == 25104195))) else (if q < 25119275 then (q == 25111450) else (if q < 25126441 then (q == 25119275) else (q == 25126441)))))) else (if q < 25269114 then (if q < 25203217 then (if q < 25156013 then (if q < 25138672 then (q == 25126811) else (if q < 25140833 then (q == 25138672) else (q == 25140833))) else (if q < 25166166 then (q == 25156013) else (if q < 25202876 then (q == 25166166) else (q == 25202876)))) else (if q < 25245710 then (if q < 25212681 then (q == 25203217) else (if q < 25232259 then (q == 25212681) else (q == 25232259))) else (if q < 25247093 then (q == 25245710) else (if q < 25260213 then (q == 25247093) else (q == 25260213))))) else (if q < 25354187 then (if q < 25301103 then (if q < 25290273 then (q == 25269114) else (if q < 25300426 then (q == 25290273) else (q == 25300426))) else (if q < 25303047 then (q == 25301103) else (if q < 25346741 then (q == 25303047) else (q == 25346741)))) else (if q < 25382060 then (if q < 25360540 then (q == 25354187) else (if q < 25378197 then (q == 25360540) else (q == 25378197))) else (if q < 25383570 then (q == 25382060) else (if q < 25387661 then (q == 25383570) else (q == 25387661)))))))
private def hit5Block1 (q : ℕ) : Bool := (if q < 25599985 then (if q < 25537669 then (if q < 25451865 then (if q < 25404388 then (if q < 25398750 then (q == 25394473) else (if q < 25399608 then (q == 25398750) else (q == 25399608))) else (if q < 25409950 then (q == 25404388) else (if q < 25425936 then (q == 25409950) else (q == 25425936)))) else (if q < 25481001 then (if q < 25452414 then (q == 25451865) else (if q < 25473465 then (q == 25452414) else (q == 25473465))) else (if q < 25481678 then (q == 25481001) else (if q < 25535055 then (q == 25481678) else (q == 25535055))))) else (if q < 25574588 then (if q < 25560196 then (if q < 25543840 then (q == 25537669) else (if q < 25545205 then (q == 25543840) else (q == 25545205))) else (if q < 25560873 then (q == 25560196) else (if q < 25573078 then (q == 25560873) else (q == 25573078)))) else (if q < 25588716 then (if q < 25578451 then (q == 25574588) else (if q < 25584930 then (q == 25578451) else (q == 25584930))) else (if q < 25589768 then (q == 25588716) else (if q < 25589988 then (q == 25589768) else (q == 25589988)))))) else (if q < 25790918 then (if q < 25643432 then (if q < 25625393 then (if q < 25602542 then (q == 25599985) else (if q < 25615938 then (q == 25602542) else (q == 25615938))) else (if q < 25628642 then (q == 25625393) else (if q < 25639679 then (q == 25628642) else (q == 25639679)))) else (if q < 25712184 then (if q < 25659844 then (q == 25643432) else (if q < 25710035 then (q == 25659844) else (q == 25710035))) else (if q < 25724415 then (q == 25712184) else (if q < 25737479 then (q == 25724415) else (q == 25737479))))) else (if q < 25835276 then (if q < 25815815 then (if q < 25794781 then (q == 25790918) else (if q < 25803610 then (q == 25794781) else (q == 25803610))) else (if q < 25818002 then (q == 25815815) else (if q < 25825279 then (q == 25818002) else (q == 25825279)))) else (if q < 25868790 then (if q < 25843753 then (q == 25835276) else (if q < 25858985 then (q == 25843753) else (q == 25858985))) else (if q < 25888368 then (q == 25868790) else (if q < 25903202 then (q == 25888368) else (q == 25903202)))))))
private def hit5Block2 (q : ℕ) : Bool := (if q < 26139059 then (if q < 26018733 then (if q < 25960216 then (if q < 25927268 then (if q < 25915433 then (q == 25903258) else (if q < 25916322 then (q == 25915433) else (q == 25916322))) else (if q < 25949596 then (q == 25927268) else (if q < 25953459 then (q == 25949596) else (q == 25953459)))) else (if q < 26000936 then (if q < 25969761 then (q == 25960216) else (if q < 25996845 then (q == 25969761) else (q == 25996845))) else (if q < 26002850 then (q == 26000936) else (if q < 26016649 then (q == 26002850) else (q == 26016649))))) else (if q < 26128439 then (if q < 26050582 then (if q < 26022548 then (q == 26018733) else (if q < 26043770 then (q == 26022548) else (q == 26043770))) else (if q < 26086740 then (q == 26050582) else (if q < 26094276 then (q == 26086740) else (q == 26094276)))) else (if q < 26135196 then (if q < 26129574 then (q == 26128439) else (if q < 26131105 then (q == 26129574) else (q == 26131105))) else (if q < 26137110 then (q == 26135196) else (if q < 26137787 then (q == 26137110) else (q == 26137787)))))) else (if q < 26282590 then (if q < 26221000 then (if q < 26157485 then (if q < 26145193 then (q == 26139059) else (if q < 26149056 then (q == 26145193) else (q == 26149056))) else (if q < 26159059 then (q == 26157485) else (if q < 26199949 then (q == 26159059) else (q == 26199949)))) else (if q < 26245587 then (if q < 26228536 then (q == 26221000) else (if q < 26229213 then (q == 26228536) else (q == 26229213))) else (if q < 26272047 then (q == 26245587) else (if q < 26281502 then (q == 26272047) else (q == 26281502))))) else (if q < 26350077 then (if q < 26324036 then (if q < 26295788 then (q == 26282590) else (if q < 26314039 then (q == 26295788) else (q == 26314039))) else (if q < 26332465 then (q == 26324036) else (if q < 26343265 then (q == 26332465) else (q == 26343265)))) else (if q < 26380524 then (if q < 26364886 then (q == 26350077) else (if q < 26372928 then (q == 26364886) else (q == 26372928))) else (if q < 26387214 then (q == 26380524) else (if q < 26407379 then (q == 26387214) else (q == 26407379)))))))
private def hit5Block3 (q : ℕ) : Bool := (if q < 26600067 then (if q < 26478202 then (if q < 26450890 then (if q < 26435240 then (if q < 26425087 then (q == 26415077) else (if q < 26429069 then (q == 26425087) else (q == 26429069))) else (if q < 26436605 then (q == 26435240) else (if q < 26447027 then (q == 26436605) else (q == 26447027)))) else (if q < 26459719 then (if q < 26456351 then (q == 26450890) else (if q < 26457570 then (q == 26456351) else (q == 26457570))) else (if q < 26471950 then (q == 26459719) else (if q < 26474111 then (q == 26471950) else (q == 26474111))))) else (if q < 26564006 then (if q < 26542316 then (if q < 26481388 then (q == 26478202) else (if q < 26491385 then (q == 26481388) else (q == 26491385))) else (if q < 26555504 then (q == 26542316) else (if q < 26559367 then (q == 26555504) else (q == 26559367)))) else (if q < 26582811 then (if q < 26571542 then (q == 26564006) else (if q < 26572814 then (q == 26571542) else (q == 26572814))) else (if q < 26583377 then (q == 26582811) else (if q < 26591288 then (q == 26583377) else (q == 26591288)))))) else (if q < 26750385 then (if q < 26680176 then (if q < 26650793 then (if q < 26605705 then (q == 26600067) else (if q < 26616325 then (q == 26605705) else (q == 26616325))) else (if q < 26657045 then (q == 26650793) else (if q < 26674803 then (q == 26657045) else (q == 26674803)))) else (if q < 26742849 then (if q < 26695010 then (q == 26680176) else (if q < 26714182 then (q == 26695010) else (q == 26714182))) else (if q < 26745157 then (q == 26742849) else (if q < 26749020 then (q == 26745157) else (q == 26749020))))) else (if q < 26842152 then (if q < 26801302 then (if q < 26766268 then (q == 26750385) else (if q < 26791305 then (q == 26766268) else (q == 26791305))) else (if q < 26826114 then (q == 26801302) else (if q < 26841811 then (q == 26826114) else (q == 26841811)))) else (if q < 26885322 then (if q < 26877109 then (q == 26842152) else (if q < 26884645 then (q == 26877109) else (q == 26884645))) else (if q < 26899782 then (q == 26885322) else (if q < 26909779 then (q == 26899782) else (q == 26909779)))))))
private def hit5Block4 (q : ℕ) : Bool := (if q < 27185396 then (if q < 27043323 then (if q < 27020995 then (if q < 27004927 then (if q < 26985586 then (q == 26924000) else (if q < 26993122 then (q == 26985586) else (q == 26993122))) else (if q < 27008790 then (q == 27004927) else (if q < 27017132 then (q == 27008790) else (q == 27017132)))) else (if q < 27029037 then (if q < 27022505 then (q == 27020995) else (if q < 27023182 then (q == 27022505) else (q == 27023182))) else (if q < 27036633 then (q == 27029037) else (if q < 27037685 then (q == 27036633) else (q == 27037685))))) else (if q < 27157442 then (if q < 27091349 then (if q < 27071186 then (q == 27043323) else (if q < 27090800 then (q == 27071186) else (q == 27090800))) else (if q < 27104575 then (q == 27091349) else (if q < 27128059 then (q == 27104575) else (q == 27128059)))) else (if q < 27182775 then (if q < 27172622 then (q == 27157442) else (if q < 27176604 then (q == 27172622) else (q == 27176604))) else (if q < 27183770 then (q == 27182775) else (if q < 27184140 then (q == 27183770) else (q == 27184140)))))) else (if q < 27347602 then (if q < 27265919 then (if q < 27238835 then (if q < 27227651 then (q == 27185396) else (if q < 27228923 then (q == 27227651) else (q == 27228923))) else (if q < 27238920 then (q == 27238835) else (if q < 27260546 then (q == 27238920) else (q == 27260546)))) else (if q < 27306902 then (if q < 27270010 then (q == 27265919) else (if q < 27303039 then (q == 27270010) else (q == 27303039))) else (if q < 27330912 then (q == 27306902) else (if q < 27336285 then (q == 27330912) else (q == 27336285))))) else (if q < 27439389 then (if q < 27363350 then (if q < 27351119 then (q == 27347602) else (if q < 27360376 then (q == 27351119) else (q == 27360376))) else (if q < 27397513 then (q == 27363350) else (if q < 27401266 then (q == 27397513) else (q == 27401266)))) else (if q < 27461717 then (if q < 27442545 then (q == 27439389) else (if q < 27456937 then (q == 27442545) else (q == 27456937))) else (if q < 27467279 then (q == 27461717) else (if q < 27497920 then (q == 27467279) else (q == 27497920)))))))
private def hit5Block5 (q : ℕ) : Bool := (if q < 27916655 then (if q < 27740657 then (if q < 27635780 then (if q < 27583113 then (if q < 27542193 then (q == 27509743) else (if q < 27573649 then (q == 27542193) else (q == 27573649))) else (if q < 27592384 then (q == 27583113) else (if q < 27593110 then (q == 27592384) else (q == 27593110)))) else (if q < 27661036 then (if q < 27647317 then (q == 27635780) else (if q < 27657314 then (q == 27647317) else (q == 27657314))) else (if q < 27673267 then (q == 27661036) else (if q < 27677130 then (q == 27673267) else (q == 27677130))))) else (if q < 27784168 then (if q < 27770040 then (if q < 27760684 then (q == 27740657) else (if q < 27769513 then (q == 27760684) else (q == 27769513))) else (if q < 27770717 then (q == 27770040) else (if q < 27780382 then (q == 27770717) else (q == 27780382)))) else (if q < 27852110 then (if q < 27797994 then (q == 27784168) else (if q < 27838884 then (q == 27797994) else (q == 27838884))) else (if q < 27894944 then (q == 27852110) else (if q < 27901082 then (q == 27894944) else (q == 27901082)))))) else (if q < 28098654 then (if q < 28010788 then (if q < 27932931 then (if q < 27922028 then (q == 27916655) else (if q < 27926119 then (q == 27922028) else (q == 27926119))) else (if q < 27986370 then (q == 27932931) else (if q < 28003421 then (q == 27986370) else (q == 28003421)))) else (if q < 28017545 then (if q < 28011923 then (q == 28010788) else (if q < 28013454 then (q == 28011923) else (q == 28013454))) else (if q < 28019459 then (q == 28017545) else (if q < 28053622 then (q == 28019459) else (q == 28053622))))) else (if q < 28123388 then (if q < 28110885 then (if q < 28101099 then (q == 28098654) else (if q < 28107911 then (q == 28101099) else (q == 28107911))) else (if q < 28113046 then (q == 28110885) else (if q < 28122720 then (q == 28113046) else (q == 28122720)))) else (if q < 28193074 then (if q < 28145048 then (q == 28123388) else (if q < 28186903 then (q == 28145048) else (q == 28186903))) else (if q < 28194439 then (q == 28193074) else (if q < 28196388 then (q == 28194439) else (q == 28196388)))))))
private def hit5Block6 (q : ℕ) : Bool := (if q < 28548714 then (if q < 28339919 then (if q < 28249219 then (if q < 28214814 then (if q < 28206385 then (q == 28198302) else (if q < 28214185 then (q == 28206385) else (q == 28214185))) else (if q < 28239222 then (q == 28214814) else (if q < 28248493 then (q == 28239222) else (q == 28248493)))) else (if q < 28329376 then (if q < 28257278 then (q == 28249219) else (if q < 28289728 then (q == 28257278) else (q == 28289728))) else (if q < 28330648 then (q == 28329376) else (if q < 28333239 then (q == 28330648) else (q == 28333239))))) else (if q < 28465726 then (if q < 28437853 then (if q < 28340645 then (q == 28339919) else (if q < 28353117 then (q == 28340645) else (q == 28353117))) else (if q < 28452844 then (q == 28437853) else (if q < 28465049 then (q == 28452844) else (q == 28465049)))) else (if q < 28508219 then (if q < 28482416 then (q == 28465726) else (if q < 28488054 then (q == 28482416) else (q == 28488054))) else (if q < 28517048 then (q == 28508219) else (if q < 28538717 then (q == 28517048) else (q == 28538717)))))) else (if q < 28673654 then (if q < 28624521 then (if q < 28599645 then (if q < 28557191 then (q == 28548714) else (if q < 28582228 then (q == 28557191) else (q == 28582228))) else (if q < 28599986 then (q == 28599645) else (if q < 28616696 then (q == 28599986) else (q == 28616696)))) else (if q < 28648617 then (if q < 28632057 then (q == 28624521) else (if q < 28642479 then (q == 28632057) else (q == 28642479))) else (if q < 28666897 then (q == 28648617) else (if q < 28669563 then (q == 28666897) else (q == 28669563))))) else (if q < 28766994 then (if q < 28708463 then (if q < 28675568 then (q == 28673654) else (if q < 28683651 then (q == 28675568) else (q == 28683651))) else (if q < 28750956 then (q == 28708463) else (if q < 28759458 then (q == 28750956) else (q == 28759458)))) else (if q < 28801157 then (if q < 28778829 then (q == 28766994) else (if q < 28795519 then (q == 28778829) else (q == 28795519))) else (if q < 28806349 then (q == 28801157) else (if q < 28848634 then (q == 28806349) else (q == 28848634)))))))
private def hit5Block7 (q : ℕ) : Bool := (if q < 29148678 then (if q < 28986757 then (if q < 28909634 then (if q < 28870923 then (if q < 28852497 then (q == 28849183) else (if q < 28862494 then (q == 28852497) else (q == 28862494))) else (if q < 28899481 then (q == 28870923) else (if q < 28904854 then (q == 28899481) else (q == 28904854)))) else (if q < 28941974 then (if q < 28934438 then (q == 28909634) else (if q < 28940609 then (q == 28934438) else (q == 28940609))) else (if q < 28945837 then (q == 28941974) else (if q < 28985485 then (q == 28945837) else (q == 28985485))))) else (if q < 29095234 then (if q < 29066119 then (if q < 28996028 then (q == 28986757) else (if q < 28996754 then (q == 28996028) else (q == 28996754))) else (if q < 29078324 then (q == 29066119) else (if q < 29093962 then (q == 29078324) else (q == 29093962)))) else (if q < 29108953 then (if q < 29100652 then (q == 29095234) else (if q < 29105231 then (q == 29100652) else (q == 29105231))) else (if q < 29121184 then (q == 29108953) else (if q < 29138525 then (q == 29121184) else (q == 29138525)))))) else (if q < 29296249 then (if q < 29218634 then (if q < 29212584 then (if q < 29185388 then (q == 29148678) else (if q < 29200379 then (q == 29185388) else (q == 29200379))) else (if q < 29213261 then (q == 29212584) else (if q < 29214771 then (q == 29213261) else (q == 29214771)))) else (if q < 29255754 then (if q < 29229951 then (q == 29218634) else (if q < 29242725 then (q == 29229951) else (q == 29242725))) else (if q < 29283615 then (q == 29255754) else (if q < 29286252 then (q == 29283615) else (q == 29286252))))) else (if q < 29393614 then (if q < 29329763 then (if q < 29300027 then (q == 29296249) else (if q < 29304726 then (q == 29300027) else (q == 29304726))) else (if q < 29364231 then (q == 29329763) else (if q < 29364572 then (q == 29364231) else (q == 29364572)))) else (if q < 29455998 then (if q < 29408448 then (q == 29393614) else (if q < 29423103 then (q == 29408448) else (q == 29423103))) else (if q < 29462458 then (q == 29455998) else (if q < 29465462 then (q == 29462458) else (q == 29465462)))))))
private def hit5Block8 (q : ℕ) : Bool := (if q < 29956136 then (if q < 29734459 then (if q < 29642356 then (if q < 29555828 then (if q < 29543385 then (q == 29498491) else (if q < 29555590 then (q == 29543385) else (q == 29555590))) else (if q < 29560963 then (q == 29555828) else (if q < 29596718 then (q == 29560963) else (q == 29596718)))) else (if q < 29662731 then (if q < 29643033 then (q == 29642356) else (if q < 29652389 then (q == 29643033) else (q == 29652389))) else (if q < 29705195 then (q == 29662731) else (if q < 29722228 then (q == 29705195) else (q == 29722228))))) else (if q < 29885770 then (if q < 29856488 then (if q < 29777293 then (q == 29734459) else (if q < 29841497 then (q == 29777293) else (q == 29841497))) else (if q < 29868719 then (q == 29856488) else (if q < 29870880 then (q == 29868719) else (q == 29870880)))) else (if q < 29898834 then (if q < 29886060 then (q == 29885770) else (if q < 29896213 then (q == 29886060) else (q == 29896213))) else (if q < 29935971 then (q == 29898834) else (if q < 29952273 then (q == 29935971) else (q == 29952273)))))) else (if q < 30131568 then (if q < 30069252 then (if q < 29983448 then (if q < 29964965 then (q == 29956136) else (if q < 29979357 then (q == 29964965) else (q == 29979357))) else (if q < 29990260 then (q == 29983448) else (if q < 30047562 then (q == 29990260) else (q == 30047562)))) else (if q < 30110951 then (if q < 30076788 then (q == 30069252) else (if q < 30096534 then (q == 30076788) else (q == 30096534))) else (if q < 30112107 then (q == 30110951) else (if q < 30121571 then (q == 30112107) else (q == 30121571))))) else (if q < 30308498 then (if q < 30255631 then (if q < 30155983 then (q == 30131568) else (if q < 30211725 then (q == 30155983) else (q == 30211725))) else (if q < 30296551 then (q == 30255631) else (if q < 30306548 then (q == 30296551) else (q == 30306548)))) else (if q < 30382355 then (if q < 30318840 then (q == 30308498) else (if q < 30347398 then (q == 30318840) else (q == 30347398))) else (if q < 30389891 then (q == 30382355) else (if q < 30390568 then (q == 30389891) else (q == 30390568)))))))
private def hit5Block9 (q : ℕ) : Bool := (if q < 30824323 then (if q < 30699808 then (if q < 30646369 then (if q < 30548569 then (if q < 30524828 then (q == 30433402) else (if q < 30541879 then (q == 30524828) else (q == 30541879))) else (if q < 30633305 then (q == 30548569) else (if q < 30639557 then (q == 30633305) else (q == 30639557)))) else (if q < 30662688 then (if q < 30657315 then (q == 30646369) else (if q < 30661178 then (q == 30657315) else (q == 30661178))) else (if q < 30677868 then (q == 30662688) else (if q < 30683506 then (q == 30677868) else (q == 30683506))))) else (if q < 30732897 then (if q < 30726892 then (if q < 30703671 then (q == 30699808) else (if q < 30725361 then (q == 30703671) else (q == 30725361))) else (if q < 30730983 then (q == 30726892) else (if q < 30731532 then (q == 30730983) else (q == 30731532)))) else (if q < 30752643 then (if q < 30734169 then (q == 30732897) else (if q < 30744166 then (q == 30734169) else (q == 30744166))) else (if q < 30777680 then (q == 30752643) else (if q < 30816787 then (q == 30777680) else (q == 30816787)))))) else (if q < 31054083 then (if q < 30906512 then (if q < 30867834 then (if q < 30836158 then (q == 30824323) else (if q < 30858486 then (q == 30836158) else (q == 30858486))) else (if q < 30869106 then (q == 30867834) else (if q < 30879103 then (q == 30869106) else (q == 30879103)))) else (if q < 31003507 then (if q < 30991302 then (q == 30906512) else (if q < 31003166 then (q == 30991302) else (q == 31003166))) else (if q < 31044086 then (q == 31003507) else (if q < 31046677 then (q == 31044086) else (q == 31046677))))) else (if q < 31275963 then (if q < 31138103 then (if q < 31094933 then (q == 31054083) else (if q < 31137426 then (q == 31094933) else (q == 31137426))) else (if q < 31166282 then (q == 31138103) else (if q < 31180937 then (q == 31166282) else (q == 31180937)))) else (if q < 31318797 then (if q < 31289414 then (q == 31275963) else (if q < 31313424 then (q == 31289414) else (q == 31313424))) else (if q < 31333977 then (q == 31318797) else (if q < 31344130 then (q == 31333977) else (q == 31344130)))))))
private def hit5Block10 (q : ℕ) : Bool := (if q < 32094286 then (if q < 31659642 then (if q < 31479067 then (if q < 31421901 then (if q < 31387092 then (q == 31380840) else (if q < 31410223 then (q == 31387092) else (q == 31410223))) else (if q < 31438177 then (q == 31421901) else (if q < 31472896 then (q == 31438177) else (q == 31472896)))) else (if q < 31603900 then (if q < 31480432 then (q == 31479067) else (if q < 31524705 then (q == 31480432) else (q == 31524705))) else (if q < 31618292 then (q == 31603900) else (if q < 31654047 then (q == 31618292) else (q == 31654047))))) else (if q < 31913817 then (if q < 31753229 then (if q < 31738837 then (q == 31659642) else (if q < 31751042 then (q == 31738837) else (q == 31751042))) else (if q < 31834622 then (q == 31753229) else (if q < 31838485 then (q == 31834622) else (q == 31838485)))) else (if q < 32013465 then (if q < 31932072 then (q == 31913817) else (if q < 31993300 then (q == 31932072) else (q == 31993300))) else (if q < 32036949 then (q == 32013465) else (if q < 32066332 then (q == 32036949) else (q == 32066332)))))) else (if q < 32365827 then (if q < 32180814 then (if q < 32169436 then (if q < 32105232 then (q == 32094286) else (if q < 32147725 then (q == 32105232) else (q == 32147725))) else (if q < 32174809 then (q == 32169436) else (if q < 32178900 then (q == 32174809) else (q == 32178900)))) else (if q < 32272240 then (if q < 32188897 then (q == 32180814) else (if q < 32264704 then (q == 32188897) else (q == 32264704))) else (if q < 32306403 then (q == 32272240) else (if q < 32315751 then (q == 32306403) else (q == 32315751))))) else (if q < 32582157 then (if q < 32490731 then (if q < 32376169 then (q == 32365827) else (if q < 32407177 then (q == 32376169) else (q == 32407177))) else (if q < 32492003 then (q == 32490731) else (if q < 32502000 then (q == 32492003) else (q == 32502000)))) else (if q < 32649409 then (if q < 32586020 then (q == 32582157) else (if q < 32599208 then (q == 32586020) else (q == 32599208))) else (if q < 32718507 then (q == 32649409) else (if q < 32740835 then (q == 32718507) else (q == 32740835)))))))
private def hit5Block11 (q : ℕ) : Bool := (if q < 33391306 then (if q < 33048631 then (if q < 32852767 then (if q < 32809972 then (if q < 32761341 then (q == 32761000) else (if q < 32788861 then (q == 32761341) else (q == 32788861))) else (if q < 32835009 then (q == 32809972) else (if q < 32845006 then (q == 32835009) else (q == 32845006)))) else (if q < 32928349 then (if q < 32920813 then (q == 32852767) else (if q < 32926435 then (q == 32920813) else (q == 32926435))) else (if q < 32936432 then (q == 32928349) else (if q < 33019775 then (q == 32936432) else (q == 33019775))))) else (if q < 33238266 then (if q < 33101964 then (if q < 33060836 then (q == 33048631) else (if q < 33063286 then (q == 33060836) else (q == 33063286))) else (if q < 33195773 then (q == 33101964) else (if q < 33201146 then (q == 33195773) else (q == 33201146)))) else (if q < 33361734 then (if q < 33282539 then (q == 33238266) else (if q < 33346743 then (q == 33282539) else (q == 33346743))) else (if q < 33374616 then (q == 33361734) else (if q < 33376126 then (q == 33374616) else (q == 33376126)))))) else (if q < 33808371 then (if q < 33592541 then (if q < 33508876 then (if q < 33396944 then (q == 33391306) else (if q < 33444970 then (q == 33396944) else (q == 33444970))) else (if q < 33536396 then (q == 33508876) else (if q < 33582544 then (q == 33536396) else (q == 33582544)))) else (if q < 33704740 then (if q < 33617353 then (q == 33592541) else (if q < 33675884 then (q == 33617353) else (q == 33675884))) else (if q < 33716971 then (q == 33704740) else (if q < 33796166 then (q == 33716971) else (q == 33796166))))) else (if q < 34094278 then (if q < 33938648 then (if q < 33813744 then (q == 33808371) else (if q < 33895814 then (q == 33813744) else (q == 33895814))) else (if q < 33948681 then (q == 33938648) else (if q < 34030074 then (q == 33948681) else (q == 34030074)))) else (if q < 34188752 then (if q < 34123661 then (q == 34094278) else (if q < 34151615 then (q == 34123661) else (q == 34151615))) else (if q < 34192505 then (q == 34188752) else (if q < 34238143 then (q == 34192505) else (q == 34238143)))))))
private def hit5Block12 (q : ℕ) : Bool := (if q < 35299458 then (if q < 34844861 then (if q < 34643349 then (if q < 34452275 then (if q < 34374352 then (q == 34373080) else (if q < 34384349 then (q == 34374352) else (q == 34384349))) else (if q < 34464506 then (q == 34452275) else (if q < 34551923 then (q == 34464506) else (q == 34551923)))) else (if q < 34777609 then (if q < 34643690 then (q == 34643349) else (if q < 34686183 then (q == 34643690) else (q == 34686183))) else (if q < 34794660 then (q == 34777609) else (if q < 34818670 then (q == 34794660) else (q == 34818670))))) else (if q < 35030461 then (if q < 34984313 then (if q < 34892338 then (q == 34844861) else (if q < 34978142 then (q == 34892338) else (q == 34978142))) else (if q < 34985678 then (q == 34984313) else (if q < 35029189 then (q == 34985678) else (q == 35029189)))) else (if q < 35244083 then (if q < 35040458 then (q == 35030461) else (if q < 35120615 then (q == 35040458) else (q == 35120615))) else (if q < 35256288 then (q == 35244083) else (if q < 35258475 then (q == 35256288) else (q == 35258475)))))) else (if q < 35914584 then (if q < 35640422 then (if q < 35542195 then (if q < 35391225 then (q == 35299458) else (if q < 35433718 then (q == 35391225) else (q == 35433718))) else (if q < 35566205 then (q == 35542195) else (if q < 35571578 then (q == 35566205) else (q == 35571578)))) else (if q < 35820997 then (if q < 35733213 then (q == 35640422) else (if q < 35776724 then (q == 35733213) else (q == 35776724))) else (if q < 35900192 then (q == 35820997) else (if q < 35912423 then (q == 35900192) else (q == 35912423))))) else (if q < 36701019 then (if q < 36433595 then (if q < 35995977 then (q == 35914584) else (if q < 36006010 then (q == 35995977) else (q == 36006010))) else (if q < 36568532 then (q == 36433595) else (if q < 36662119 then (q == 36568532) else (q == 36662119)))) else (if q < 37014122 then (if q < 36743512 then (q == 36701019) else (if q < 36902190 then (q == 36743512) else (q == 36902190))) else (if q < 37087790 then (q == 37014122) else (if q < 37097787 then (q == 37087790) else (q == 37097787)))))))
private def hit5Block13 (q : ℕ) : Bool := (if q < 38625861 then (if q < 37697751 then (if q < 37357128 then (if q < 37224641 then (q == 37181130) else (if q < 37316067 then (q == 37224641) else (q == 37316067))) else (if q < 37453927 then (if q < 37448554 then (q == 37357128) else (q == 37448554)) else (if q < 37491047 then (q == 37453927) else (q == 37491047)))) else (if q < 38104663 then (if q < 37878326 then (q == 37697751) else (if q < 37957521 then (q == 37878326) else (q == 37957521))) else (if q < 38191429 then (if q < 38110036 then (q == 38104663) else (q == 38110036)) else (if q < 38534435 then (q == 38191429) else (q == 38534435))))) else (if q < 40073778 then (if q < 39281970 then (if q < 38896471 then (q == 38625861) else (if q < 38938964 then (q == 38896471) else (q == 38938964))) else (if q < 39552580 then (if q < 39373396 then (q == 39281970) else (q == 39373396)) else (if q < 40029505 then (q == 39552580) else (q == 40029505)))) else (if q < 41477422 then (if q < 40729887 then (if q < 40167365 then (q == 40073778) else (q == 40167365)) else (if q < 40821313 then (q == 40729887) else (q == 40821313))) else (if q < 42787216 then (if q < 41609909 then (q == 41477422) else (q == 41609909)) else (if q < 43534751 then (q == 42787216) else (q == 43534751))))))
private def hit5 (q : ℕ) : Bool := (if q < 28849183 then (if q < 26415077 then (if q < 25394473 then hit5Block0 q else (if q < 25903258 then hit5Block1 q else hit5Block2 q)) else (if q < 27509743 then (if q < 26924000 then hit5Block3 q else hit5Block4 q) else (if q < 28198302 then hit5Block5 q else hit5Block6 q))) else (if q < 31380840 then (if q < 29498491 then hit5Block7 q else (if q < 30433402 then hit5Block8 q else hit5Block9 q)) else (if q < 34373080 then (if q < 32761000 then hit5Block10 q else hit5Block11 q) else (if q < 37181130 then hit5Block12 q else hit5Block13 q))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 142718561 24850582 hit5) (upCost.drop 0) 5 47345123 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 5) 4 43534751 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 6) 3 35260107 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 6) 2 26749527 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 5) 3 35260107 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 35260107 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 35260107 8274644
    (by decide) (by decide) down5Chunk1 down5Chunk2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 4) 4 43534751 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 4 43534751 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 4 43534751 0
    (by decide) (by decide) down5Chunk0 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 7) 3 35754484 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 7) 2 26170653 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 6) 3 35754484 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 3 35754484 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 3 35754484 7780267
    (by decide) (by decide) down5Chunk5 down5Chunk6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 6) 2 27243904 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 5) 3 35754484 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 35754484 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 35754484 7780267
    (by decide) (by decide) down5Chunk7 down5Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 5) 2 27479840 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 4) 3 35754484 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 35754484 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 35754484 7780267
    (by decide) (by decide) down5Chunk9 down5Chunk10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 3) 4 43534751 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 4 43534751 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 4 43534751 0
    (by decide) (by decide) down5Chunk4 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 7) 3 36013237 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 7) 2 26429406 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 6) 3 36013237 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 3 36013237 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 3 36013237 7521514
    (by decide) (by decide) down5Chunk13 down5Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 6) 2 27502657 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 5) 3 36013237 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 36013237 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 36013237 7521514
    (by decide) (by decide) down5Chunk15 down5Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 5) 2 27738593 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 4) 3 36013237 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 36013237 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 36013237 7521514
    (by decide) (by decide) down5Chunk17 down5Chunk18

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 11) 2 28232970 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 11) 1 17118425 26416326 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 10) 2 28232970 15301781 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 28232970 15301781 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 28232970 15301781
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 10) 1 17417944 26116807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 9) 2 28232970 15301781 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 28232970 15301781 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 28232970 15301781
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 9) 1 17909397 25625354 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 8) 2 28232970 15301781 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 28232970 15301781 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 28232970 15301781
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 8) 1 18454733 25080018 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 7) 2 28232970 15301781 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 28232970 15301781 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 28232970 15301781
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 7) 1 18649139 24885612 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 6) 2 28232970 15301781 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 28232970 15301781 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 28232970 15301781
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 6) 1 19722390 23812361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 5) 2 28232970 15301781 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 28232970 15301781 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 28232970 15301781
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 5) 1 19958326 23576425 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 4) 2 28232970 15301781 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 28232970 15301781 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 28232970 15301781
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 3) 3 36013237 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 36013237 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 36013237 7521514
    (by decide) (by decide) down5Chunk19 down5Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 2) 4 43534751 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 4 43534751 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 4 43534751 0
    (by decide) (by decide) down5Chunk12 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 9) 3 37737738 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 9) 2 27414165 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 8) 3 37737738 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 3 37737738 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 3 37737738 5797013
    (by decide) (by decide) down5Chunk37 down5Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 8) 2 27959501 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 7) 3 37737738 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 3 37737738 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 3 37737738 5797013
    (by decide) (by decide) down5Chunk39 down5Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 11) 2 28153907 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 11) 1 17039362 26495389 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 10) 2 28153907 15380844 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 28153907 15380844 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 28153907 15380844
    (by decide) (by decide) down5Chunk42 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 10) 1 17338881 26195870 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 9) 2 28153907 15380844 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 28153907 15380844 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 28153907 15380844
    (by decide) (by decide) down5Chunk44 down5Chunk45

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 9) 1 17830334 25704417 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 8) 2 28153907 15380844 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 28153907 15380844 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 28153907 15380844
    (by decide) (by decide) down5Chunk46 down5Chunk47

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 8) 1 18375670 25159081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 7) 2 28153907 15380844 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 28153907 15380844 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 28153907 15380844
    (by decide) (by decide) down5Chunk48 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 6) 3 37737738 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 3 37737738 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 3 37737738 5797013
    (by decide) (by decide) down5Chunk41 down5Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 11) 2 29227158 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 11) 1 18112613 25422138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 10) 2 29227158 14307593 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29227158 14307593 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29227158 14307593
    (by decide) (by decide) down5Chunk52 down5Chunk53

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 10) 1 18412132 25122619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 9) 2 29227158 14307593 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 29227158 14307593 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 29227158 14307593
    (by decide) (by decide) down5Chunk54 down5Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 9) 1 18903585 24631166 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 8) 2 29227158 14307593 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 29227158 14307593 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 29227158 14307593
    (by decide) (by decide) down5Chunk56 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 8) 1 19448921 24085830 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 7) 2 29227158 14307593 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 29227158 14307593 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 29227158 14307593
    (by decide) (by decide) down5Chunk58 down5Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 7) 1 19643327 23891424 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 6) 2 29227158 14307593 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 29227158 14307593 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 29227158 14307593
    (by decide) (by decide) down5Chunk60 down5Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 5) 3 37737738 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 37737738 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 37737738 5797013
    (by decide) (by decide) down5Chunk51 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 11) 2 29463094 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 11) 1 18348549 25186202 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 10) 2 29463094 14071657 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29463094 14071657 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29463094 14071657
    (by decide) (by decide) down5Chunk64 down5Chunk65

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 10) 1 18648068 24886683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 9) 2 29463094 14071657 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 29463094 14071657 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 29463094 14071657
    (by decide) (by decide) down5Chunk66 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 9) 1 19139521 24395230 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 8) 2 29463094 14071657 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 29463094 14071657 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 29463094 14071657
    (by decide) (by decide) down5Chunk68 down5Chunk69

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 8) 1 19684857 23849894 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 7) 2 29463094 14071657 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 29463094 14071657 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 29463094 14071657
    (by decide) (by decide) down5Chunk70 down5Chunk71

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 7) 1 19879263 23655488 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 6) 2 29463094 14071657 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 29463094 14071657 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 29463094 14071657
    (by decide) (by decide) down5Chunk72 down5Chunk73

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 6) 1 20952514 22582237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 5) 2 29463094 14071657 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 29463094 14071657 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 29463094 14071657
    (by decide) (by decide) down5Chunk74 down5Chunk75

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 4) 3 37737738 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 37737738 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 37737738 5797013
    (by decide) (by decide) down5Chunk63 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 11) 2 29957471 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 11) 1 18842926 24691825 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 10) 2 29957471 13577280 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29957471 13577280 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29957471 13577280
    (by decide) (by decide) down5Chunk78 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 10) 1 19142445 24392306 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 9) 2 29957471 13577280 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 29957471 13577280 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 29957471 13577280
    (by decide) (by decide) down5Chunk80 down5Chunk81

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 9) 1 19633898 23900853 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 8) 2 29957471 13577280 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 29957471 13577280 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 29957471 13577280
    (by decide) (by decide) down5Chunk82 down5Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 8) 1 20179234 23355517 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 7) 2 29957471 13577280 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 29957471 13577280 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 29957471 13577280
    (by decide) (by decide) down5Chunk84 down5Chunk85

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 7) 1 20373640 23161111 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 6) 2 29957471 13577280 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 29957471 13577280 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 29957471 13577280
    (by decide) (by decide) down5Chunk86 down5Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 6) 1 21446891 22087860 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 5) 2 29957471 13577280 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 29957471 13577280 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 29957471 13577280
    (by decide) (by decide) down5Chunk88 down5Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 5) 1 21682827 21851924 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 4) 2 29957471 13577280 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 29957471 13577280 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 29957471 13577280
    (by decide) (by decide) down5Chunk90 down5Chunk91

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 3) 3 37737738 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 37737738 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 37737738 5797013
    (by decide) (by decide) down5Chunk77 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 11) 2 30216224 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 11) 1 19101679 24433072 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 10) 2 30216224 13318527 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 30216224 13318527 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 30216224 13318527
    (by decide) (by decide) down5Chunk94 down5Chunk95

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 10) 1 19401198 24133553 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 9) 2 30216224 13318527 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 30216224 13318527 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 30216224 13318527
    (by decide) (by decide) down5Chunk96 down5Chunk97

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 9) 1 19892651 23642100 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 8) 2 30216224 13318527 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 30216224 13318527 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 30216224 13318527
    (by decide) (by decide) down5Chunk98 down5Chunk99

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 8) 1 20437987 23096764 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 7) 2 30216224 13318527 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 30216224 13318527 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 30216224 13318527
    (by decide) (by decide) down5Chunk100 down5Chunk101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 7) 1 20632393 22902358 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 6) 2 30216224 13318527 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 30216224 13318527 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 30216224 13318527
    (by decide) (by decide) down5Chunk102 down5Chunk103

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 6) 1 21705644 21829107 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 5) 2 30216224 13318527 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 30216224 13318527 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 30216224 13318527
    (by decide) (by decide) down5Chunk104 down5Chunk105

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 5) 1 21941580 21593171 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 4) 2 30216224 13318527 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 30216224 13318527 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 30216224 13318527
    (by decide) (by decide) down5Chunk106 down5Chunk107

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 4) 1 22435957 21098794 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 3) 2 30216224 13318527 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 30216224 13318527 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 30216224 13318527
    (by decide) (by decide) down5Chunk108 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 2) 3 37737738 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 3 37737738 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 3 37737738 5797013
    (by decide) (by decide) down5Chunk93 down5Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 1) 4 43534751 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 4 43534751 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 4 43534751 0
    (by decide) (by decide) down5Chunk36 down5Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 13) 3 39782963 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 13) 2 27893309 15641442 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 12) 3 39782963 3751788 = false := by
  change scan hit5 (11889654 :: downCost.drop 13) 3 39782963 3751788 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 13) 3 39782963 3751788
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 12) 2 28258674 15276077 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 11) 3 39782963 3751788 = false := by
  change scan hit5 (11524289 :: downCost.drop 12) 3 39782963 3751788 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 12) 3 39782963 3751788
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 11) 2 28668418 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 10) 3 39782963 3751788 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 3 39782963 3751788 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 3 39782963 3751788
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 11) 2 28967937 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 11) 1 17853392 25681359 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 10) 2 28967937 14566814 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 28967937 14566814 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 28967937 14566814
    (by decide) (by decide) down5Chunk120 down5Chunk121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 9) 3 39782963 3751788 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 3 39782963 3751788 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 3 39782963 3751788
    (by decide) (by decide) down5Chunk119 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 11) 2 29459390 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 11) 1 18344845 25189906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 10) 2 29459390 14075361 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 29459390 14075361 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 29459390 14075361
    (by decide) (by decide) down5Chunk124 down5Chunk125

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 10) 1 18644364 24890387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 9) 2 29459390 14075361 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 29459390 14075361 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 29459390 14075361
    (by decide) (by decide) down5Chunk126 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 8) 3 39782963 3751788 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 3 39782963 3751788 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 3 39782963 3751788
    (by decide) (by decide) down5Chunk123 down5Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 11) 2 30004726 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 11) 1 18890181 24644570 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 10) 2 30004726 13530025 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 30004726 13530025 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 30004726 13530025
    (by decide) (by decide) down5Chunk130 down5Chunk131

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 10) 1 19189700 24345051 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 9) 2 30004726 13530025 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 30004726 13530025 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 30004726 13530025
    (by decide) (by decide) down5Chunk132 down5Chunk133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 9) 1 19681153 23853598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 8) 2 30004726 13530025 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 30004726 13530025 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 30004726 13530025
    (by decide) (by decide) down5Chunk134 down5Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 7) 3 39782963 3751788 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 3 39782963 3751788 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 3 39782963 3751788
    (by decide) (by decide) down5Chunk129 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 11) 2 30199132 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 11) 1 19084587 24450164 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 10) 2 30199132 13335619 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 30199132 13335619 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 30199132 13335619
    (by decide) (by decide) down5Chunk138 down5Chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 10) 1 19384106 24150645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 9) 2 30199132 13335619 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 30199132 13335619 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 30199132 13335619
    (by decide) (by decide) down5Chunk140 down5Chunk141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 9) 1 19875559 23659192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 8) 2 30199132 13335619 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 30199132 13335619 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 30199132 13335619
    (by decide) (by decide) down5Chunk142 down5Chunk143

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 8) 1 20420895 23113856 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan hit5 (downCost.drop 7) 2 30199132 13335619 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 30199132 13335619 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 30199132 13335619
    (by decide) (by decide) down5Chunk144 down5Chunk145

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan hit5 (downCost.drop 6) 3 39782963 3751788 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 3 39782963 3751788 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 3 39782963 3751788
    (by decide) (by decide) down5Chunk137 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan hit5 (downCost.drop 11) 2 31272383 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan hit5 (downCost.drop 11) 1 20157838 23376913 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan hit5 (downCost.drop 10) 2 31272383 12262368 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 31272383 12262368 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 31272383 12262368
    (by decide) (by decide) down5Chunk148 down5Chunk149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan hit5 (downCost.drop 10) 1 20457357 23077394 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan hit5 (downCost.drop 9) 2 31272383 12262368 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 31272383 12262368 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 31272383 12262368
    (by decide) (by decide) down5Chunk150 down5Chunk151

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan hit5 (downCost.drop 9) 1 20948810 22585941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan hit5 (downCost.drop 8) 2 31272383 12262368 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 31272383 12262368 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 31272383 12262368
    (by decide) (by decide) down5Chunk152 down5Chunk153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan hit5 (downCost.drop 8) 1 21494146 22040605 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan hit5 (downCost.drop 7) 2 31272383 12262368 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 31272383 12262368 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 31272383 12262368
    (by decide) (by decide) down5Chunk154 down5Chunk155

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan hit5 (downCost.drop 7) 1 21688552 21846199 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan hit5 (downCost.drop 6) 2 31272383 12262368 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 31272383 12262368 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 31272383 12262368
    (by decide) (by decide) down5Chunk156 down5Chunk157

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan hit5 (downCost.drop 5) 3 39782963 3751788 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 39782963 3751788 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 39782963 3751788
    (by decide) (by decide) down5Chunk147 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan hit5 (downCost.drop 11) 2 31508319 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan hit5 (downCost.drop 11) 1 20393774 23140977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan hit5 (downCost.drop 10) 2 31508319 12026432 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 31508319 12026432 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 31508319 12026432
    (by decide) (by decide) down5Chunk160 down5Chunk161

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan hit5 (downCost.drop 10) 1 20693293 22841458 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan hit5 (downCost.drop 9) 2 31508319 12026432 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 31508319 12026432 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 31508319 12026432
    (by decide) (by decide) down5Chunk162 down5Chunk163

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan hit5 (downCost.drop 9) 1 21184746 22350005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan hit5 (downCost.drop 8) 2 31508319 12026432 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 31508319 12026432 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 31508319 12026432
    (by decide) (by decide) down5Chunk164 down5Chunk165

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan hit5 (downCost.drop 8) 1 21730082 21804669 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan hit5 (downCost.drop 7) 2 31508319 12026432 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 31508319 12026432 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 31508319 12026432
    (by decide) (by decide) down5Chunk166 down5Chunk167

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan hit5 (downCost.drop 7) 1 21924488 21610263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan hit5 (downCost.drop 6) 2 31508319 12026432 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 31508319 12026432 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 31508319 12026432
    (by decide) (by decide) down5Chunk168 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan hit5 (downCost.drop 6) 1 22997739 20537012 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan hit5 (downCost.drop 5) 2 31508319 12026432 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 31508319 12026432 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 31508319 12026432
    (by decide) (by decide) down5Chunk170 down5Chunk171

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan hit5 (downCost.drop 4) 3 39782963 3751788 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 39782963 3751788 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 39782963 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan hit5 (downCost.drop 11) 2 32002696 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan hit5 (downCost.drop 11) 1 20888151 22646600 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan hit5 (downCost.drop 10) 2 32002696 11532055 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 32002696 11532055 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 32002696 11532055
    (by decide) (by decide) down5Chunk174 down5Chunk175

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan hit5 (downCost.drop 10) 1 21187670 22347081 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan hit5 (downCost.drop 9) 2 32002696 11532055 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 32002696 11532055 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 32002696 11532055
    (by decide) (by decide) down5Chunk176 down5Chunk177

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan hit5 (downCost.drop 9) 1 21679123 21855628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan hit5 (downCost.drop 8) 2 32002696 11532055 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 32002696 11532055 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 32002696 11532055
    (by decide) (by decide) down5Chunk178 down5Chunk179

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan hit5 (downCost.drop 8) 1 22224459 21310292 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan hit5 (downCost.drop 7) 2 32002696 11532055 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 32002696 11532055 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 32002696 11532055
    (by decide) (by decide) down5Chunk180 down5Chunk181

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan hit5 (downCost.drop 7) 1 22418865 21115886 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan hit5 (downCost.drop 6) 2 32002696 11532055 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 32002696 11532055 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 32002696 11532055
    (by decide) (by decide) down5Chunk182 down5Chunk183

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan hit5 (downCost.drop 6) 1 23492116 20042635 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan hit5 (downCost.drop 5) 2 32002696 11532055 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 32002696 11532055 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 32002696 11532055
    (by decide) (by decide) down5Chunk184 down5Chunk185

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan hit5 (downCost.drop 5) 1 23728052 19806699 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan hit5 (downCost.drop 4) 2 32002696 11532055 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 32002696 11532055 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 32002696 11532055
    (by decide) (by decide) down5Chunk186 down5Chunk187

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan hit5 (downCost.drop 3) 3 39782963 3751788 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 39782963 3751788 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 39782963 3751788
    (by decide) (by decide) down5Chunk173 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan hit5 (downCost.drop 11) 2 32261449 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan hit5 (downCost.drop 11) 1 21146904 22387847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan hit5 (downCost.drop 10) 2 32261449 11273302 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 32261449 11273302 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 32261449 11273302
    (by decide) (by decide) down5Chunk190 down5Chunk191

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan hit5 (downCost.drop 10) 1 21446423 22088328 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan hit5 (downCost.drop 9) 2 32261449 11273302 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 32261449 11273302 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 32261449 11273302
    (by decide) (by decide) down5Chunk192 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan hit5 (downCost.drop 9) 1 21937876 21596875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan hit5 (downCost.drop 8) 2 32261449 11273302 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 32261449 11273302 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 32261449 11273302
    (by decide) (by decide) down5Chunk194 down5Chunk195

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan hit5 (downCost.drop 8) 1 22483212 21051539 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan hit5 (downCost.drop 7) 2 32261449 11273302 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 32261449 11273302 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 32261449 11273302
    (by decide) (by decide) down5Chunk196 down5Chunk197

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan hit5 (downCost.drop 7) 1 22677618 20857133 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan hit5 (downCost.drop 6) 2 32261449 11273302 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 32261449 11273302 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 32261449 11273302
    (by decide) (by decide) down5Chunk198 down5Chunk199

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan hit5 (downCost.drop 6) 1 23750869 19783882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan hit5 (downCost.drop 5) 2 32261449 11273302 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 32261449 11273302 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 32261449 11273302
    (by decide) (by decide) down5Chunk200 down5Chunk201

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan hit5 (downCost.drop 5) 1 23986805 19547946 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan hit5 (downCost.drop 4) 2 32261449 11273302 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 32261449 11273302 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 32261449 11273302
    (by decide) (by decide) down5Chunk202 down5Chunk203

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan hit5 (downCost.drop 4) 1 24481182 19053569 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan hit5 (downCost.drop 3) 2 32261449 11273302 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 32261449 11273302 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 32261449 11273302
    (by decide) (by decide) down5Chunk204 down5Chunk205

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan hit5 (downCost.drop 2) 3 39782963 3751788 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 3 39782963 3751788 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 3 39782963 3751788
    (by decide) (by decide) down5Chunk189 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan hit5 (downCost.drop 11) 2 33985950 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan hit5 (downCost.drop 11) 1 22871405 20663346 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan hit5 (downCost.drop 10) 2 33985950 9548801 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 33985950 9548801 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 33985950 9548801
    (by decide) (by decide) down5Chunk208 down5Chunk209

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan hit5 (downCost.drop 10) 1 23170924 20363827 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan hit5 (downCost.drop 9) 2 33985950 9548801 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 33985950 9548801 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 33985950 9548801
    (by decide) (by decide) down5Chunk210 down5Chunk211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan hit5 (downCost.drop 9) 1 23662377 19872374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan hit5 (downCost.drop 8) 2 33985950 9548801 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 33985950 9548801 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 33985950 9548801
    (by decide) (by decide) down5Chunk212 down5Chunk213

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan hit5 (downCost.drop 8) 1 24207713 19327038 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan hit5 (downCost.drop 7) 2 33985950 9548801 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 33985950 9548801 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 33985950 9548801
    (by decide) (by decide) down5Chunk214 down5Chunk215

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan hit5 (downCost.drop 7) 1 24402119 19132632 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan hit5 (downCost.drop 6) 2 33985950 9548801 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 33985950 9548801 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 33985950 9548801
    (by decide) (by decide) down5Chunk216 down5Chunk217

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan hit5 (downCost.drop 6) 1 25475370 18059381 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan hit5 (downCost.drop 5) 2 33985950 9548801 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 33985950 9548801 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 33985950 9548801
    (by decide) (by decide) down5Chunk218 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan hit5 (downCost.drop 5) 1 25711306 17823445 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan hit5 (downCost.drop 4) 2 33985950 9548801 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 33985950 9548801 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 33985950 9548801
    (by decide) (by decide) down5Chunk220 down5Chunk221

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan hit5 (downCost.drop 4) 1 26205683 17329068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan hit5 (downCost.drop 3) 2 33985950 9548801 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 33985950 9548801 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 33985950 9548801
    (by decide) (by decide) down5Chunk222 down5Chunk223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan hit5 (downCost.drop 3) 1 26464436 17070315 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan hit5 (downCost.drop 2) 2 33985950 9548801 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 2 33985950 9548801 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 2 33985950 9548801
    (by decide) (by decide) down5Chunk224 down5Chunk225

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan hit5 (downCost.drop 1) 3 39782963 3751788 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 3 39782963 3751788 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 3 39782963 3751788
    (by decide) (by decide) down5Chunk207 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 4 43534751 0 = false := by
  change scan hit5 (3751788 :: downCost.drop 1) 4 43534751 0 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 1) 4 43534751 0
    (by decide) (by decide) down5Chunk112 down5Chunk227

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=4) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 142718561 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 142718561 72195705 4 5 24850582 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([3751788,5797013,7521514,7780267] : List ℕ).toFinset downCost.toFinset 4 7780267 24850582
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := SparseExchangePoints.answer
