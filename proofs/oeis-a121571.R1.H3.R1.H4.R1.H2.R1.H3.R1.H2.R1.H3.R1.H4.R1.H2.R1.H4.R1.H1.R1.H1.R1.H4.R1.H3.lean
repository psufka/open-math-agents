import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 145918307+74965017 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 29176691 then (if q < 25830113 then (if q < 24829199 then (if q < 24163694 then (if q < 23816811 then (if q < 23718730 then (if q < 23659147 then (q == 23584470) else (if q < 23701981 then (q == 23659147) else (q == 23701981))) else (if q < 23754645 then (if q < 23719407 then (q == 23718730) else (q == 23719407)) else (if q < 23772784 then (q == 23754645) else (q == 23772784)))) else (if q < 23963802 then (if q < 23863122 then (q == 23816811) else (if q < 23877071 then (q == 23863122) else (q == 23877071))) else (if q < 24001476 then (if q < 23988714 then (q == 23963802) else (q == 23988714)) else (if q < 24032510 then (q == 24001476) else (q == 24032510))))) else (if q < 24472920 then (if q < 24267801 then (if q < 24190174 then (q == 24163694) else (if q < 24251052 then (q == 24190174) else (q == 24251052))) else (if q < 24317992 then (if q < 24315256 then (q == 24267801) else (q == 24315256)) else (if q < 24332005 then (q == 24317992) else (q == 24332005)))) else (if q < 24624606 then (if q < 24546453 then (if q < 24489669 then (q == 24472920) else (q == 24489669)) else (if q < 24550547 then (q == 24546453) else (q == 24550547))) else (if q < 24738861 then (if q < 24684807 then (q == 24624606) else (q == 24684807)) else (if q < 24755610 then (q == 24738861) else (q == 24755610)))))) else (if q < 25340916 then (if q < 25015336 then (if q < 24913841 then (if q < 24863650 then (q == 24829199) else (if q < 24889459 then (q == 24863650) else (q == 24889459))) else (if q < 24974101 then (if q < 24923910 then (q == 24913841) else (q == 24923910)) else (if q < 24998587 then (q == 24974101) else (q == 24998587)))) else (if q < 25167324 then (if q < 25065527 then (q == 25015336) else (if q < 25107064 then (q == 25065527) else (q == 25107064))) else (if q < 25206656 then (if q < 25202562 then (q == 25167324) else (q == 25202562)) else (if q < 25298082 then (q == 25206656) else (q == 25298082))))) else (if q < 25584330 then (if q < 25411719 then (if q < 25342304 then (q == 25340916) else (if q < 25358342 then (q == 25342304) else (q == 25358342))) else (if q < 25485308 then (if q < 25449393 then (q == 25411719) else (q == 25449393)) else (if q < 25502057 then (q == 25485308) else (q == 25502057)))) else (if q < 25721636 then (if q < 25636994 then (if q < 25601079 then (q == 25584330) else (q == 25601079)) else (if q < 25671445 then (q == 25636994) else (q == 25671445))) else (if q < 25763173 then (if q < 25759310 then (q == 25721636) else (q == 25759310)) else (if q < 25779922 then (q == 25763173) else (q == 25779922))))))) else (if q < 27452299 then (if q < 26806259 then (if q < 26247503 then (if q < 26046043 then (if q < 25914859 then (q == 25830113) else (if q < 25954191 then (q == 25914859) else (q == 25954191))) else (if q < 26089839 then (if q < 26072523 then (q == 26046043) else (q == 26072523)) else (if q < 26196928 then (q == 26089839) else (q == 26196928)))) else (if q < 26513444 then (if q < 26257188 then (q == 26247503) else (if q < 26308381 then (q == 26257188) else (q == 26308381))) else (if q < 26745999 then (if q < 26702152 then (q == 26513444) else (q == 26702152)) else (if q < 26796190 then (q == 26745999) else (q == 26796190))))) else (if q < 27169553 then (if q < 26981239 then (if q < 26856450 then (q == 26806259) else (if q < 26964490 then (q == 26856450) else (q == 26964490))) else (if q < 27084911 then (if q < 27055916 then (q == 26981239) else (q == 27055916)) else (if q < 27116176 then (q == 27084911) else (q == 27116176)))) else (if q < 27259891 then (if q < 27223265 then (if q < 27207227 then (q == 27169553) else (q == 27207227)) else (if q < 27224653 then (q == 27223265) else (q == 27224653))) else (if q < 27398245 then (if q < 27358913 then (q == 27259891) else (q == 27358913)) else (if q < 27402108 then (q == 27398245) else (q == 27402108)))))) else (if q < 28297768 then (if q < 27728774 then (if q < 27553794 then (if q < 27469048 then (q == 27452299) else (if q < 27537756 then (q == 27469048) else (q == 27537756))) else (if q < 27641659 then (if q < 27603985 then (q == 27553794) else (q == 27603985)) else (if q < 27712025 then (q == 27641659) else (q == 27712025)))) else (if q < 27954762 then (if q < 27820502 then (q == 27728774) else (if q < 27880762 then (q == 27820502) else (q == 27880762))) else (if q < 28015022 then (if q < 27972188 then (q == 27954762) else (q == 27972188)) else (if q < 28129852 then (q == 28015022) else (q == 28129852))))) else (if q < 28846839 then (if q < 28564093 then (if q < 28314517 then (q == 28297768) else (if q < 28503833 then (q == 28314517) else (q == 28503833))) else (if q < 28785961 then (if q < 28628297 then (q == 28564093) else (q == 28628297)) else (if q < 28846162 then (q == 28785961) else (q == 28846162)))) else (if q < 29051902 then (if q < 28981099 then (if q < 28863588 then (q == 28846839) else (q == 28863588)) else (if q < 28997848 then (q == 28981099) else (q == 28997848))) else (if q < 29142240 then (if q < 29089576 then (q == 29051902) else (q == 29089576)) else (if q < 29159942 then (q == 29142240) else (q == 29159942)))))))) else (if q < 33576886 then (if q < 31277531 then (if q < 29837111 then (if q < 29593697 then (if q < 29311628 then (if q < 29226882 then (q == 29176691) else (if q < 29280594 then (q == 29226882) else (q == 29280594))) else (if q < 29459437 then (if q < 29420105 then (q == 29311628) else (q == 29420105)) else (if q < 29519697 then (q == 29459437) else (q == 29519697)))) else (if q < 29653957 then (if q < 29594374 then (q == 29593697) else (if q < 29611123 then (q == 29594374) else (q == 29611123))) else (if q < 29762434 then (if q < 29745685 then (q == 29653957) else (q == 29745685)) else (if q < 29798349 then (q == 29762434) else (q == 29798349))))) else (if q < 30509969 then (if q < 30072351 then (if q < 29897371 then (q == 29837111) else (if q < 29936703 then (q == 29897371) else (q == 29936703))) else (if q < 30267232 then (if q < 30076214 then (q == 30072351) else (q == 30076214)) else (if q < 30493220 then (q == 30267232) else (q == 30493220)))) else (if q < 31042291 then (if q < 30728511 then (if q < 30621422 then (q == 30509969) else (q == 30621422)) else (if q < 31038428 then (q == 30728511) else (q == 31038428))) else (if q < 31109231 then (if q < 31059040 then (q == 31042291) else (q == 31059040)) else (if q < 31217271 then (q == 31109231) else (q == 31217271)))))) else (if q < 32133543 then (if q < 31711286 then (if q < 31476046 then (if q < 31368957 then (q == 31277531) else (if q < 31384620 then (q == 31368957) else (q == 31384620))) else (if q < 31536306 then (if q < 31520268 then (q == 31476046) else (q == 31520268)) else (if q < 31694537 then (q == 31536306) else (q == 31694537)))) else (if q < 31803014 then (if q < 31715149 then (q == 31711286) else (if q < 31765340 then (q == 31715149) else (q == 31765340))) else (if q < 32025066 then (if q < 31954700 then (q == 31803014) else (q == 31954700)) else (if q < 32132155 then (q == 32025066) else (q == 32132155))))) else (if q < 33142454 then (if q < 32550549 then (if q < 32267803 then (q == 32133543) else (if q < 32486345 then (q == 32267803) else (q == 32486345))) else (if q < 32816874 then (if q < 32610809 then (q == 32550549) else (q == 32610809)) else (if q < 33099620 then (q == 32816874) else (q == 33099620)))) else (if q < 33294140 then (if q < 33159880 then (if q < 33159203 then (q == 33142454) else (q == 33159203)) else (if q < 33233880 then (q == 33159880) else (q == 33233880))) else (if q < 33441949 then (if q < 33402617 then (q == 33294140) else (q == 33402617)) else (if q < 33472983 then (q == 33441949) else (q == 33472983))))))) else (if q < 37082132 then (if q < 35041552 then (if q < 33998466 then (if q < 33772478 then (if q < 33593635 then (q == 33576886) else (if q < 33755729 then (q == 33593635) else (q == 33755729))) else (if q < 33906738 then (if q < 33889989 then (q == 33772478) else (q == 33889989)) else (if q < 33907415 then (q == 33906738) else (q == 33907415)))) else (if q < 34189484 then (if q < 34058726 then (q == 33998466) else (if q < 34150152 then (q == 34058726) else (q == 34150152))) else (if q < 34806261 then (if q < 34249744 then (q == 34189484) else (q == 34249744)) else (if q < 35024803 then (q == 34806261) else (q == 35024803))))) else (if q < 35772338 then (if q < 35355332 then (if q < 35199783 then (q == 35041552) else (if q < 35351469 then (q == 35199783) else (q == 35351469))) else (if q < 35637401 then (if q < 35530312 then (q == 35355332) else (q == 35530312)) else (if q < 35697661 then (q == 35637401) else (q == 35697661)))) else (if q < 36116055 then (if q < 35947318 then (if q < 35789087 then (q == 35772338) else (q == 35789087)) else (if q < 36007578 then (q == 35947318) else (q == 36007578))) else (if q < 36799386 then (if q < 36445196 then (q == 36116055) else (q == 36445196)) else (if q < 36863590 then (q == 36799386) else (q == 36863590)))))) else (if q < 39337844 then (if q < 37829667 then (if q < 37455495 then (if q < 37395235 then (q == 37082132) else (if q < 37412661 then (q == 37395235) else (q == 37412661))) else (if q < 37738241 then (if q < 37546921 then (q == 37455495) else (q == 37546921)) else (if q < 37754990 then (q == 37738241) else (q == 37754990)))) else (if q < 38311507 then (if q < 38068770 then (if q < 37889927 then (q == 37829667) else (q == 37889927)) else (if q < 38203030 then (q == 38068770) else (q == 38203030))) else (if q < 38502525 then (if q < 38485776 then (q == 38311507) else (q == 38485776)) else (if q < 39277584 then (q == 38502525) else (q == 39277584))))) else (if q < 41708276 then (if q < 39950442 then (if q < 39512824 then (q == 39337844) else (if q < 39933693 then (q == 39512824) else (q == 39933693))) else (if q < 40260359 then (if q < 40085379 then (q == 39950442) else (q == 40085379)) else (if q < 41395173 then (q == 40260359) else (q == 41395173)))) else (if q < 42798817 then (if q < 42051282 then (if q < 41991022 then (q == 41708276) else (q == 41991022)) else (if q < 42142708 then (q == 42051282) else (q == 42142708))) else (if q < 44246734 then (if q < 43590625 then (q == 42798817) else (q == 43590625)) else (if q < 46304063 then (q == 44246734) else (q == 46304063)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 145918307 23576425 hit5) (upCost.drop 0) 5 51388592 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 28) 3 46304063 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 28) 2 32332182 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 27) 3 46304063 0 = false := by
  change scan (hit5) (13971881 :: downCost.drop 28) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13971881 (downCost.drop 28) 3 46304063 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 27) 2 32354101 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 26) 3 46304063 0 = false := by
  change scan (hit5) (13949962 :: downCost.drop 27) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13949962 (downCost.drop 27) 3 46304063 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 26) 2 32366545 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 25) 3 46304063 0 = false := by
  change scan (hit5) (13937518 :: downCost.drop 26) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13937518 (downCost.drop 26) 3 46304063 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 25) 2 32410511 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 24) 3 46304063 0 = false := by
  change scan (hit5) (13893552 :: downCost.drop 25) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13893552 (downCost.drop 25) 3 46304063 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 24) 2 32445962 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 23) 3 46304063 0 = false := by
  change scan (hit5) (13858101 :: downCost.drop 24) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13858101 (downCost.drop 24) 3 46304063 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 23) 2 32509645 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 22) 3 46304063 0 = false := by
  change scan (hit5) (13794418 :: downCost.drop 23) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13794418 (downCost.drop 23) 3 46304063 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 22) 2 32617091 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 21) 3 46304063 0 = false := by
  change scan (hit5) (13686972 :: downCost.drop 22) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13686972 (downCost.drop 22) 3 46304063 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 21) 2 32681804 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 20) 3 46304063 0 = false := by
  change scan (hit5) (13622259 :: downCost.drop 21) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13622259 (downCost.drop 21) 3 46304063 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 20) 2 32717181 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 19) 3 46304063 0 = false := by
  change scan (hit5) (13586882 :: downCost.drop 20) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13586882 (downCost.drop 20) 3 46304063 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 19) 2 32794384 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 18) 3 46304063 0 = false := by
  change scan (hit5) (13509679 :: downCost.drop 19) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13509679 (downCost.drop 19) 3 46304063 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 18) 2 32836378 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 17) 3 46304063 0 = false := by
  change scan (hit5) (13467685 :: downCost.drop 18) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13467685 (downCost.drop 18) 3 46304063 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 17) 2 32927583 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 16) 3 46304063 0 = false := by
  change scan (hit5) (13376480 :: downCost.drop 17) 3 46304063 0 = false
  exact scan_reassemble (hit5) 13376480 (downCost.drop 17) 3 46304063 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 16) 2 33332155 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 15) 3 46304063 0 = false := by
  change scan (hit5) (12971908 :: downCost.drop 16) 3 46304063 0 = false
  exact scan_reassemble (hit5) 12971908 (downCost.drop 16) 3 46304063 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 15) 2 33475302 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 14) 3 46304063 0 = false := by
  change scan (hit5) (12828761 :: downCost.drop 15) 3 46304063 0 = false
  exact scan_reassemble (hit5) 12828761 (downCost.drop 15) 3 46304063 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 14) 2 33716033 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 13) 3 46304063 0 = false := by
  change scan (hit5) (12588030 :: downCost.drop 14) 3 46304063 0 = false
  exact scan_reassemble (hit5) 12588030 (downCost.drop 14) 3 46304063 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 13) 2 33803640 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 12) 3 46304063 0 = false := by
  change scan (hit5) (12500423 :: downCost.drop 13) 3 46304063 0 = false
  exact scan_reassemble (hit5) 12500423 (downCost.drop 13) 3 46304063 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 12) 2 34301904 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 11) 3 46304063 0 = false := by
  change scan (hit5) (12002159 :: downCost.drop 12) 3 46304063 0 = false
  exact scan_reassemble (hit5) 12002159 (downCost.drop 12) 3 46304063 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 11) 2 34414409 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 10) 3 46304063 0 = false := by
  change scan (hit5) (11889654 :: downCost.drop 11) 3 46304063 0 = false
  exact scan_reassemble (hit5) 11889654 (downCost.drop 11) 3 46304063 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 10) 2 34779774 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 9) 3 46304063 0 = false := by
  change scan (hit5) (11524289 :: downCost.drop 10) 3 46304063 0 = false
  exact scan_reassemble (hit5) 11524289 (downCost.drop 10) 3 46304063 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 9) 2 35189518 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 8) 3 46304063 0 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 3 46304063 0 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 3 46304063 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 9) 2 35489037 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 9) 1 24374492 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 8) 2 35489037 10815026 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 35489037 10815026 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 35489037 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 7) 3 46304063 0 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 3 46304063 0 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 3 46304063 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 9) 2 35980490 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 9) 1 24865945 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 8) 2 35980490 10323573 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 35980490 10323573 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 35980490 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 8) 1 25165464 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 7) 2 35980490 10323573 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 35980490 10323573 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 35980490 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 6) 3 46304063 0 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 3 46304063 0 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 3 46304063 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 9) 2 36525826 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 9) 1 25411281 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 8) 2 36525826 9778237 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 36525826 9778237 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 36525826 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 8) 1 25710800 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 7) 2 36525826 9778237 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 36525826 9778237 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 36525826 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 7) 1 26202253 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 6) 2 36525826 9778237 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 36525826 9778237 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 36525826 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 5) 3 46304063 0 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 3 46304063 0 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 3 46304063 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 9) 2 36720232 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 9) 1 25605687 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 8) 2 36720232 9583831 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 36720232 9583831 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 36720232 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 8) 1 25905206 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 7) 2 36720232 9583831 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 36720232 9583831 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 36720232 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 7) 1 26396659 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 6) 2 36720232 9583831 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 36720232 9583831 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 36720232 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 6) 1 26941995 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 5) 2 36720232 9583831 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 36720232 9583831 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 36720232 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 4) 3 46304063 0 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 3 46304063 0 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 3 46304063 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 9) 2 37793483 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 9) 1 26678938 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 8) 2 37793483 8510580 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 37793483 8510580 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 37793483 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 8) 1 26978457 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 7) 2 37793483 8510580 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 37793483 8510580 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 37793483 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 7) 1 27469910 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 6) 2 37793483 8510580 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 37793483 8510580 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 37793483 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 6) 1 28015246 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 5) 2 37793483 8510580 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 37793483 8510580 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 37793483 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 5) 1 28209652 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 4) 2 37793483 8510580 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 37793483 8510580 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 37793483 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 3) 3 46304063 0 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 3 46304063 0 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 3 46304063 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 9) 2 38029419 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 9) 1 26914874 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 8) 2 38029419 8274644 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 38029419 8274644 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 38029419 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 8) 1 27214393 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 7) 2 38029419 8274644 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 38029419 8274644 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 38029419 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 7) 1 27705846 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 6) 2 38029419 8274644 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 38029419 8274644 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 38029419 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 6) 1 28251182 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 5) 2 38029419 8274644 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 38029419 8274644 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 38029419 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 5) 1 28445588 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 4) 2 38029419 8274644 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 38029419 8274644 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 38029419 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 4) 1 29518839 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 3) 2 38029419 8274644 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 38029419 8274644 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 38029419 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 2) 3 46304063 0 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 3 46304063 0 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 3 46304063 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 9) 2 38523796 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 9) 1 27409251 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 8) 2 38523796 7780267 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 38523796 7780267 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 38523796 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 8) 1 27708770 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 7) 2 38523796 7780267 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 38523796 7780267 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 38523796 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 7) 1 28200223 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 6) 2 38523796 7780267 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 38523796 7780267 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 38523796 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 6) 1 28745559 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 5) 2 38523796 7780267 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 38523796 7780267 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 38523796 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 5) 1 28939965 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 4) 2 38523796 7780267 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 38523796 7780267 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 38523796 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 4) 1 30013216 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 3) 2 38523796 7780267 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 38523796 7780267 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 38523796 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 3) 1 30249152 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 2) 2 38523796 7780267 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 38523796 7780267 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 38523796 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 1) 3 46304063 0 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 3 46304063 0 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 3 46304063 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 9) 2 38782549 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 9) 1 27668004 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 8) 2 38782549 7521514 = false := by
  change scan (hit5) (11114545 :: downCost.drop 9) 2 38782549 7521514 = false
  exact scan_reassemble (hit5) 11114545 (downCost.drop 9) 2 38782549 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 8) 1 27967523 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 7) 2 38782549 7521514 = false := by
  change scan (hit5) (10815026 :: downCost.drop 8) 2 38782549 7521514 = false
  exact scan_reassemble (hit5) 10815026 (downCost.drop 8) 2 38782549 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 7) 1 28458976 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 6) 2 38782549 7521514 = false := by
  change scan (hit5) (10323573 :: downCost.drop 7) 2 38782549 7521514 = false
  exact scan_reassemble (hit5) 10323573 (downCost.drop 7) 2 38782549 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 6) 1 29004312 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 5) 2 38782549 7521514 = false := by
  change scan (hit5) (9778237 :: downCost.drop 6) 2 38782549 7521514 = false
  exact scan_reassemble (hit5) 9778237 (downCost.drop 6) 2 38782549 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 5) 1 29198718 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 4) 2 38782549 7521514 = false := by
  change scan (hit5) (9583831 :: downCost.drop 5) 2 38782549 7521514 = false
  exact scan_reassemble (hit5) 9583831 (downCost.drop 5) 2 38782549 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 4) 1 30271969 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 3) 2 38782549 7521514 = false := by
  change scan (hit5) (8510580 :: downCost.drop 4) 2 38782549 7521514 = false
  exact scan_reassemble (hit5) 8510580 (downCost.drop 4) 2 38782549 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 3) 1 30507905 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 2) 2 38782549 7521514 = false := by
  change scan (hit5) (8274644 :: downCost.drop 3) 2 38782549 7521514 = false
  exact scan_reassemble (hit5) 8274644 (downCost.drop 3) 2 38782549 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 2) 1 31002282 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 1) 2 38782549 7521514 = false := by
  change scan (hit5) (7780267 :: downCost.drop 2) 2 38782549 7521514 = false
  exact scan_reassemble (hit5) 7780267 (downCost.drop 2) 2 38782549 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 46304063 0 = false := by
  change scan (hit5) (7521514 :: downCost.drop 1) 3 46304063 0 = false
  exact scan_reassemble (hit5) 7521514 (downCost.drop 1) 3 46304063 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 145918307 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 145918307 74965017 3 5 23576425 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := SparseExchangePoints.answer
