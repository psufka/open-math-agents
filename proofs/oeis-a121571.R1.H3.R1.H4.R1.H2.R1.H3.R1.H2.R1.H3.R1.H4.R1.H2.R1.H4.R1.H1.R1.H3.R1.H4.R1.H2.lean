import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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



private def downCost : List ℕ := [7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 149418254+71465070 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29642507 then (if q < 26572404 then (if q < 25676744 then (if q < 25346892 then (if q < 25064146 then (if q < 24814570 then (if q < 24797821 then (q == 24629905) else (q == 24797821)) else (if q < 25003886 then (q == 24814570) else (q == 25003886))) else (if q < 25286014 then (if q < 25128350 then (q == 25064146) else (q == 25128350)) else (if q < 25346215 then (q == 25286014) else (q == 25346215)))) else (if q < 25551955 then (if q < 25481152 then (if q < 25363641 then (q == 25346892) else (q == 25363641)) else (if q < 25497901 then (q == 25481152) else (q == 25497901))) else (if q < 25642293 then (if q < 25589629 then (q == 25551955) else (q == 25589629)) else (if q < 25659995 then (q == 25642293) else (q == 25659995))))) else (if q < 26094427 then (if q < 25920158 then (if q < 25780647 then (if q < 25726935 then (q == 25676744) else (q == 25726935)) else (if q < 25811681 then (q == 25780647) else (q == 25811681))) else (if q < 26019750 then (if q < 25959490 then (q == 25920158) else (q == 25959490)) else (if q < 26093750 then (q == 26019750) else (q == 26093750)))) else (if q < 26262487 then (if q < 26154010 then (if q < 26111176 then (q == 26094427) else (q == 26111176)) else (if q < 26245738 then (q == 26154010) else (q == 26245738))) else (if q < 26337164 then (if q < 26298402 then (q == 26262487) else (q == 26298402)) else (if q < 26397424 then (q == 26337164) else (if q < 26436756 then (q == 26397424) else (q == 26436756))))))) else (if q < 28020321 then (if q < 27542344 then (if q < 27010022 then (if q < 26767285 then (if q < 26576267 then (q == 26572404) else (q == 26576267)) else (if q < 26993273 then (q == 26767285) else (q == 26993273))) else (if q < 27228564 then (if q < 27121475 then (q == 27010022) else (q == 27121475)) else (if q < 27538481 then (q == 27228564) else (q == 27538481)))) else (if q < 27777584 then (if q < 27609284 then (if q < 27559093 then (q == 27542344) else (q == 27559093)) else (if q < 27717324 then (q == 27609284) else (q == 27717324))) else (if q < 27884673 then (if q < 27869010 then (q == 27777584) else (q == 27869010)) else (if q < 27976099 then (q == 27884673) else (q == 27976099))))) else (if q < 28525119 then (if q < 28215202 then (if q < 28194590 then (if q < 28036359 then (q == 28020321) else (q == 28036359)) else (if q < 28211339 then (q == 28194590) else (q == 28211339))) else (if q < 28303067 then (if q < 28265393 then (q == 28215202) else (q == 28265393)) else (if q < 28454753 then (q == 28303067) else (q == 28454753)))) else (if q < 28986398 then (if q < 28633596 then (if q < 28632208 then (q == 28525119) else (q == 28632208)) else (if q < 28767856 then (q == 28633596) else (q == 28767856))) else (if q < 29110862 then (if q < 29050602 then (q == 28986398) else (q == 29050602)) else (if q < 29316927 then (q == 29110862) else (if q < 29599673 then (q == 29316927) else (q == 29599673)))))))) else (if q < 32616108 then (if q < 30558779 then (if q < 30076939 then (if q < 29794193 then (if q < 29659933 then (if q < 29659256 then (q == 29642507) else (q == 29659256)) else (if q < 29733933 then (q == 29659933) else (q == 29733933))) else (if q < 29942002 then (if q < 29902670 then (q == 29794193) else (q == 29902670)) else (if q < 29973036 then (q == 29942002) else (q == 29973036)))) else (if q < 30390042 then (if q < 30255782 then (if q < 30093688 then (q == 30076939) else (q == 30093688)) else (if q < 30272531 then (q == 30255782) else (q == 30272531))) else (if q < 30407468 then (if q < 30406791 then (q == 30390042) else (q == 30406791)) else (if q < 30498519 then (q == 30407468) else (q == 30498519))))) else (if q < 31851522 then (if q < 31306314 then (if q < 30689537 then (if q < 30650205 then (q == 30558779) else (q == 30650205)) else (if q < 30749797 then (q == 30689537) else (q == 30749797))) else (if q < 31541605 then (if q < 31524856 then (q == 31306314) else (q == 31524856)) else (if q < 31699836 then (q == 31541605) else (q == 31699836)))) else (if q < 32197714 then (if q < 32030365 then (if q < 31855385 then (q == 31851522) else (q == 31855385)) else (if q < 32137454 then (q == 32030365) else (q == 32137454))) else (if q < 32289140 then (if q < 32272391 then (q == 32197714) else (q == 32272391)) else (if q < 32447371 then (q == 32289140) else (if q < 32507631 then (q == 32447371) else (q == 32507631))))))) else (if q < 35002578 then (if q < 34046974 then (if q < 33582185 then (if q < 33299439 then (if q < 32945249 then (q == 32616108) else (q == 32945249)) else (if q < 33363643 then (q == 33299439) else (q == 33363643))) else (if q < 33912714 then (if q < 33895288 then (q == 33582185) else (q == 33895288)) else (if q < 33955548 then (q == 33912714) else (q == 33955548)))) else (if q < 34389980 then (if q < 34255043 then (if q < 34238294 then (q == 34046974) else (q == 34238294)) else (if q < 34329720 then (q == 34255043) else (q == 34329720))) else (if q < 34703083 then (if q < 34568823 then (q == 34389980) else (q == 34568823)) else (if q < 34811560 then (q == 34703083) else (if q < 34985829 then (q == 34811560) else (q == 34985829)))))) else (if q < 37895226 then (if q < 36433746 then (if q < 35837897 then (if q < 35777637 then (q == 35002578) else (q == 35777637)) else (if q < 36012877 then (q == 35837897) else (q == 36012877))) else (if q < 36585432 then (if q < 36450495 then (q == 36433746) else (q == 36450495)) else (if q < 36760412 then (q == 36585432) else (q == 36760412)))) else (if q < 38642761 then (if q < 38491075 then (if q < 38208329 then (q == 37895226) else (q == 38208329)) else (if q < 38551335 then (q == 38491075) else (q == 38551335))) else (if q < 40090678 then (if q < 39298870 then (q == 38642761) else (q == 39298870)) else (if q < 40746787 then (q == 40090678) else (if q < 42804116 then (q == 40746787) else (q == 42804116)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 149418254 24565491 hit5) (upCost.drop 0) 5 46899579 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 27) 3 42804116 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 27) 2 28832235 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 26) 3 42804116 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 27) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 27) 3 42804116 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 26) 2 28854154 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 25) 3 42804116 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 26) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 26) 3 42804116 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 25) 2 28866598 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 24) 3 42804116 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 25) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 25) 3 42804116 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 24) 2 28910564 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 23) 3 42804116 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 24) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 24) 3 42804116 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 23) 2 28946015 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 22) 3 42804116 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 23) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 23) 3 42804116 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 22) 2 29009698 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 21) 3 42804116 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 22) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 22) 3 42804116 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 21) 2 29117144 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 20) 3 42804116 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 21) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 21) 3 42804116 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 20) 2 29181857 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 19) 3 42804116 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 20) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 20) 3 42804116 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 19) 2 29217234 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 18) 3 42804116 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 19) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 19) 3 42804116 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 18) 2 29294437 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 17) 3 42804116 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 18) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 18) 3 42804116 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 17) 2 29336431 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 16) 3 42804116 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 17) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 17) 3 42804116 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 16) 2 29427636 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 15) 3 42804116 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 16) 3 42804116 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 16) 3 42804116 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 15) 2 29832208 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 14) 3 42804116 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 15) 3 42804116 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 15) 3 42804116 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 14) 2 29975355 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 13) 3 42804116 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 14) 3 42804116 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 14) 3 42804116 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 13) 2 30216086 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 12) 3 42804116 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 13) 3 42804116 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 13) 3 42804116 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 12) 2 30303693 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 11) 3 42804116 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 12) 3 42804116 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 12) 3 42804116 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 11) 2 30801957 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 10) 3 42804116 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 11) 3 42804116 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 11) 3 42804116 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 10) 2 30914462 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 9) 3 42804116 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 10) 3 42804116 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 10) 3 42804116 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 9) 2 31279827 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 8) 3 42804116 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 9) 3 42804116 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 9) 3 42804116 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 8) 2 31689571 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 7) 3 42804116 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 3 42804116 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 3 42804116 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 8) 2 31989090 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 8) 1 20874545 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 7) 2 31989090 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 31989090 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 31989090 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 6) 3 42804116 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 3 42804116 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 3 42804116 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 8) 2 32480543 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 8) 1 21365998 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 7) 2 32480543 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 32480543 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 32480543 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 7) 1 21665517 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 6) 2 32480543 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 32480543 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 32480543 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 5) 3 42804116 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 3 42804116 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 3 42804116 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 8) 2 33025879 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 8) 1 21911334 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 7) 2 33025879 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 33025879 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 33025879 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 7) 1 22210853 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 6) 2 33025879 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 33025879 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 33025879 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 6) 1 22702306 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 5) 2 33025879 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 33025879 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 33025879 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 4) 3 42804116 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 3 42804116 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 3 42804116 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 8) 2 33220285 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 8) 1 22105740 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 7) 2 33220285 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 33220285 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 33220285 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 7) 1 22405259 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 6) 2 33220285 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 33220285 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 33220285 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 6) 1 22896712 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 5) 2 33220285 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 33220285 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 33220285 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 5) 1 23442048 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 4) 2 33220285 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 33220285 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 33220285 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 3) 3 42804116 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 3 42804116 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 3 42804116 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 8) 2 34293536 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 8) 1 23178991 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 7) 2 34293536 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 34293536 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 34293536 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 7) 1 23478510 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 6) 2 34293536 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 34293536 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 34293536 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 6) 1 23969963 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 5) 2 34293536 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 34293536 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 34293536 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 5) 1 24515299 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 4) 2 34293536 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 34293536 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 34293536 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 4) 1 24709705 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 3) 2 34293536 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 34293536 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 34293536 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 2) 3 42804116 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 3 42804116 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 3 42804116 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 8) 2 34529472 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 8) 1 23414927 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 7) 2 34529472 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 34529472 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 34529472 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 7) 1 23714446 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 6) 2 34529472 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 34529472 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 34529472 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 6) 1 24205899 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 5) 2 34529472 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 34529472 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 34529472 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 5) 1 24751235 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 4) 2 34529472 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 34529472 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 34529472 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 4) 1 24945641 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 3) 2 34529472 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 34529472 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 34529472 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 3) 1 26018892 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 2) 2 34529472 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 2 34529472 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 2 34529472 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 1) 3 42804116 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 2) 3 42804116 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 2) 3 42804116 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 8) 2 35023849 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 8) 1 23909304 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 7) 2 35023849 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 8) 2 35023849 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 8) 2 35023849 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 7) 1 24208823 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 6) 2 35023849 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 7) 2 35023849 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 7) 2 35023849 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 6) 1 24700276 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 5) 2 35023849 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 6) 2 35023849 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 6) 2 35023849 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 5) 1 25245612 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 4) 2 35023849 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 5) 2 35023849 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 5) 2 35023849 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 4) 1 25440018 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 3) 2 35023849 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 4) 2 35023849 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 4) 2 35023849 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 3) 1 26513269 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 2) 2 35023849 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 3) 2 35023849 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 3) 2 35023849 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 2) 1 26749205 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 1) 2 35023849 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 2) 2 35023849 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 2) 2 35023849 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 42804116 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 1) 3 42804116 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 1) 3 42804116 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 149418254 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 149418254 71465070 3 5 24565491 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([7780267,8274644,8510580] : List ℕ).toFinset downCost.toFinset 3 8510580 24565491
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := SparseExchangePoints.answer
