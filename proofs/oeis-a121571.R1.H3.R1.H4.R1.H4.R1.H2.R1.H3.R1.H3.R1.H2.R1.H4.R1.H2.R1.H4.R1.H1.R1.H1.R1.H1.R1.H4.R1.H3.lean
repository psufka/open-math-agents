import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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



private def downCost : List ℕ := [11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 249910431+97111052 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 31324880 then (if q < 26139128 then (if q < 24120705 then (if q < 23295786 then (if q < 22897227 then (if q < 22607185 then (if q < 22548251 then (if q < 22478243 then (q == 22477665) else (if q < 22486855 then (q == 22478243) else (q == 22486855))) else (if q < 22567595 then (q == 22548251) else (if q < 22588665 then (q == 22567595) else (q == 22588665)))) else (if q < 22740486 then (if q < 22656953 then (q == 22607185) else (if q < 22674895 then (q == 22656953) else (q == 22674895))) else (if q < 22820385 then (if q < 22743096 then (q == 22740486) else (q == 22743096)) else (if q < 22823287 then (q == 22820385) else (q == 22823287))))) else (if q < 23057361 then (if q < 22940326 then (if q < 22903356 then (q == 22897227) else (if q < 22913194 then (q == 22903356) else (q == 22913194))) else (if q < 22990483 then (if q < 22940543 then (q == 22940326) else (q == 22940543)) else (if q < 23041212 then (q == 22990483) else (q == 23041212)))) else (if q < 23125688 then (if q < 23058004 then (q == 23057361) else (if q < 23107739 then (q == 23058004) else (q == 23107739))) else (if q < 23169004 then (if q < 23160392 then (q == 23125688) else (q == 23160392)) else (if q < 23224557 then (q == 23169004) else (q == 23224557)))))) else (if q < 23688078 then (if q < 23560639 then (if q < 23425245 then (if q < 23336200 then (q == 23295786) else (if q < 23373170 then (q == 23336200) else (q == 23373170))) else (if q < 23490631 then (if q < 23489988 then (q == 23425245) else (q == 23489988)) else (if q < 23493533 then (q == 23490631) else (q == 23493533)))) else (if q < 23622475 then (if q < 23570822 then (q == 23560639) else (if q < 23579376 then (q == 23570822) else (q == 23579376))) else (if q < 23669341 then (if q < 23660729 then (q == 23622475) else (q == 23660729)) else (if q < 23687861 then (q == 23669341) else (q == 23687861))))) else (if q < 23944319 then (if q < 23804896 then (if q < 23755776 then (q == 23688078) else (if q < 23789671 then (q == 23755776) else (q == 23789671))) else (if q < 23922972 then (if q < 23835675 then (q == 23804896) else (q == 23835675)) else (if q < 23925582 then (q == 23922972) else (q == 23925582)))) else (if q < 24012003 then (if q < 24002871 then (q == 23944319) else (if q < 24009062 then (q == 24002871) else (q == 24009062))) else (if q < 24061137 then (if q < 24053600 then (q == 24012003) else (q == 24053600)) else (if q < 24079713 then (q == 24061137) else (q == 24079713))))))) else (if q < 25251914 then (if q < 24672474 then (if q < 24354749 then (if q < 24237523 then (if q < 24122812 then (q == 24120705) else (if q < 24172780 then (q == 24122812) else (q == 24172780))) else (if q < 24308174 then (if q < 24258367 then (q == 24237523) else (q == 24258367)) else (if q < 24345144 then (q == 24308174) else (q == 24345144)))) else (if q < 24503311 then (if q < 24370010 then (q == 24354749) else (if q < 24502412 then (q == 24370010) else (q == 24502412))) else (if q < 24555656 then (if q < 24505921 then (q == 24503311) else (q == 24505921)) else (if q < 24583210 then (q == 24555656) else (q == 24583210))))) else (if q < 25021450 then (if q < 24691211 then (if q < 24673117 then (q == 24672474) else (if q < 24690994 then (q == 24673117) else (q == 24690994))) else (if q < 24787376 then (if q < 24693821 then (q == 24691211) else (q == 24693821)) else (if q < 24870347 then (q == 24787376) else (q == 24870347)))) else (if q < 25092679 then (if q < 25024352 then (q == 25021450) else (if q < 25027293 then (q == 25024352) else (q == 25027293))) else (if q < 25191548 then (if q < 25135995 then (q == 25092679) else (q == 25135995)) else (if q < 25194489 then (q == 25191548) else (q == 25194489)))))) else (if q < 25703599 then (if q < 25456979 then (if q < 25303191 then (if q < 25252813 then (q == 25251914) else (if q < 25270755 then (q == 25252813) else (q == 25270755))) else (if q < 25420009 then (if q < 25392236 then (q == 25303191) else (q == 25392236)) else (if q < 25441356 then (q == 25420009) else (q == 25441356)))) else (if q < 25527630 then (if q < 25469525 then (q == 25456979) else (if q < 25509054 then (q == 25469525) else (q == 25509054))) else (if q < 25684898 then (if q < 25663185 then (q == 25527630) else (q == 25663185)) else (if q < 25703382 then (q == 25684898) else (q == 25703382))))) else (if q < 25950329 then (if q < 25774828 then (if q < 25706284 then (q == 25703599) else (if q < 25771887 then (q == 25706284) else (q == 25771887))) else (if q < 25873480 then (if q < 25802666 then (q == 25774828) else (q == 25802666)) else (if q < 25945627 then (q == 25873480) else (q == 25945627)))) else (if q < 26020591 then (if q < 25969862 then (q == 25950329) else (if q < 25999449 then (q == 25969862) else (q == 25999449))) else (if q < 26036740 then (if q < 26028128 then (q == 26020591) else (q == 26028128)) else (if q < 26095812 then (q == 26036740) else (q == 26095812)))))))) else (if q < 28401391 then (if q < 27219804 then (if q < 26697864 then (if q < 26453819 then (if q < 26204514 then (if q < 26139771 then (q == 26139128) else (if q < 26203936 then (q == 26139771) else (q == 26203936))) else (if q < 26275165 then (if q < 26256589 then (q == 26204514) else (q == 26256589)) else (if q < 26434400 then (q == 26275165) else (q == 26434400)))) else (if q < 26578684 then (if q < 26469367 then (q == 26453819) else (if q < 26550201 then (q == 26469367) else (q == 26550201))) else (if q < 26639465 then (if q < 26586221 then (q == 26578684) else (q == 26586221)) else (if q < 26675573 then (q == 26639465) else (q == 26675573))))) else (if q < 27108200 then (if q < 26885868 then (if q < 26718672 then (q == 26697864) else (if q < 26784275 then (q == 26718672) else (q == 26784275))) else (if q < 26889273 then (if q < 26886663 then (q == 26885868) else (q == 26886663)) else (if q < 27040516 then (q == 26889273) else (q == 27040516)))) else (if q < 27151516 then (if q < 27111102 then (q == 27108200) else (if q < 27132815 then (q == 27111102) else (q == 27132815))) else (if q < 27216902 then (if q < 27181935 then (q == 27151516) else (q == 27181935)) else (if q < 27218905 then (q == 27216902) else (q == 27218905)))))) else (if q < 27787408 then (if q < 27553334 then (if q < 27387000 then (if q < 27237746 then (q == 27219804) else (if q < 27278298 then (q == 27237746) else (q == 27278298))) else (if q < 27466207 then (if q < 27447366 then (q == 27387000) else (q == 27447366)) else (if q < 27476045 then (q == 27466207) else (q == 27476045)))) else (if q < 27670373 then (if q < 27598609 then (q == 27553334) else (if q < 27651853 then (q == 27598609) else (q == 27651853))) else (if q < 27761170 then (if q < 27670590 then (q == 27670373) else (q == 27670590)) else (if q < 27768707 then (q == 27761170) else (q == 27768707))))) else (if q < 28223580 then (if q < 27899051 then (if q < 27858637 then (q == 27787408) else (if q < 27880350 then (q == 27858637) else (q == 27880350))) else (if q < 28034138 then (if q < 27966440 then (q == 27899051) else (q == 27966440)) else (if q < 28123490 then (q == 28034138) else (q == 28123490)))) else (if q < 28232192 then (if q < 28228683 then (q == 28223580) else (if q < 28231293 then (q == 28228683) else (q == 28231293))) else (if q < 28352522 then (if q < 28290686 then (q == 28232192) else (q == 28290686)) else (if q < 28399388 then (q == 28352522) else (q == 28399388))))))) else (if q < 29866042 then (if q < 29118507 then (if q < 28781095 then (if q < 28565722 then (if q < 28485823 then (q == 28401391) else (if q < 28488433 then (q == 28485823) else (q == 28488433))) else (if q < 28642564 then (if q < 28629852 then (q == 28565722) else (q == 28629852)) else (if q < 28685663 then (q == 28642564) else (q == 28685663)))) else (if q < 28871025 then (if q < 28781673 then (q == 28781095) else (if q < 28852859 then (q == 28781673) else (q == 28852859))) else (if q < 29046526 then (if q < 28978828 then (q == 28871025) else (q == 28978828)) else (if q < 29075191 then (q == 29046526) else (q == 29075191))))) else (if q < 29414357 then (if q < 29235325 then (if q < 29148926 then (q == 29118507) else (if q < 29216624 then (q == 29148926) else (q == 29216624))) else (if q < 29411169 then (if q < 29235968 then (q == 29235325) else (q == 29235968)) else (if q < 29413779 then (q == 29411169) else (q == 29413779)))) else (if q < 29676600 then (if q < 29433198 then (q == 29414357) else (if q < 29565600 then (q == 29433198) else (q == 29565600))) else (if q < 29757340 then (if q < 29754399 then (q == 29676600) else (q == 29754399)) else (if q < 29794061 then (q == 29757340) else (q == 29794061)))))) else (if q < 30532713 then (if q < 30247749 then (if q < 29982860 then (if q < 29964159 then (q == 29866042) else (if q < 29981961 then (q == 29964159) else (q == 29981961))) else (if q < 30161314 then (if q < 30090481 then (q == 29982860) else (q == 30090481)) else (if q < 30229012 then (q == 30161314) else (q == 30229012)))) else (if q < 30315102 then (if q < 30257677 then (q == 30247749) else (if q < 30312492 then (q == 30257677) else (q == 30312492))) else (if q < 30426745 then (if q < 30424135 then (q == 30315102) else (q == 30424135)) else (if q < 30436331 then (q == 30426745) else (q == 30436331))))) else (if q < 30976547 then (if q < 30748086 then (if q < 30596843 then (q == 30532713) else (if q < 30680376 then (q == 30596843) else (q == 30680376))) else (if q < 30838016 then (if q < 30766787 then (q == 30748086) else (q == 30766787)) else (if q < 30859086 then (q == 30838016) else (q == 30859086)))) else (if q < 31062637 then (if q < 30997251 then (q == 30976547) else (if q < 31013517 then (q == 30997251) else (q == 31013517))) else (if q < 31164447 then (if q < 31090806 then (q == 31062637) else (q == 31090806)) else (if q < 31202316 then (q == 31164447) else (q == 31202316))))))))) else (if q < 38685330 then (if q < 34409257 then (if q < 32772797 then (if q < 31949851 then (if q < 31695666 then (if q < 31494978 then (if q < 31429878 then (q == 31324880) else (if q < 31448719 then (q == 31429878) else (q == 31448719))) else (if q < 31606621 then (if q < 31497588 then (q == 31494978) else (q == 31497588)) else (if q < 31609231 then (q == 31606621) else (q == 31609231)))) else (if q < 31761052 then (if q < 31744786 then (q == 31695666) else (if q < 31760409 then (q == 31744786) else (q == 31760409))) else (if q < 31862862 then (if q < 31841149 then (q == 31761052) else (q == 31841149)) else (if q < 31948952 then (q == 31862862) else (q == 31948952))))) else (if q < 32331558 then (if q < 32214704 then (if q < 32177413 then (q == 31949851) else (if q < 32196003 then (q == 32177413) else (q == 32196003))) else (if q < 32273292 then (if q < 32245123 then (q == 32214704) else (q == 32245123)) else (if q < 32324021 then (q == 32273292) else (q == 32324021)))) else (if q < 32507944 then (if q < 32443201 then (q == 32331558) else (if q < 32507366 then (q == 32443201) else (q == 32507366))) else (if q < 32612364 then (if q < 32510554 then (q == 32507944) else (q == 32510554)) else (if q < 32764185 then (q == 32612364) else (q == 32764185)))))) else (if q < 33520332 then (if q < 33131438 then (if q < 32943538 then (if q < 32853537 then (q == 32772797) else (if q < 32942895 then (q == 32853537) else (q == 32942895))) else (if q < 32962239 then (if q < 32961340 then (q == 32943538) else (q == 32961340)) else (if q < 32964242 then (q == 32962239) else (q == 32964242)))) else (if q < 33343946 then (if q < 33192703 then (q == 33131438) else (if q < 33291871 then (q == 33192703) else (q == 33291871))) else (if q < 33396869 then (if q < 33359899 then (q == 33343946) else (q == 33359899)) else (if q < 33415710 then (q == 33396869) else (q == 33415710))))) else (if q < 33955283 then (if q < 33711777 then (if q < 33690430 then (q == 33520332) else (if q < 33693040 then (q == 33690430) else (q == 33693040))) else (if q < 33779475 then (if q < 33776573 then (q == 33711777) else (q == 33776573)) else (if q < 33946671 then (q == 33779475) else (q == 33946671)))) else (if q < 33976630 then (if q < 33973803 then (q == 33955283) else (if q < 33974020 then (q == 33973803) else (q == 33974020))) else (if q < 34144404 then (if q < 34143826 then (q == 33976630) else (q == 34143826)) else (if q < 34406647 then (q == 34144404) else (q == 34406647))))))) else (if q < 36172082 then (if q < 35310937 then (if q < 34791863 then (if q < 34579355 then (if q < 34474357 then (q == 34409257) else (if q < 34527010 then (q == 34474357) else (q == 34527010))) else (if q < 34724165 then (if q < 34702818 then (q == 34579355) else (q == 34702818)) else (if q < 34739788 then (q == 34724165) else (q == 34739788)))) else (if q < 35045149 then (if q < 34820528 then (q == 34791863) else (if q < 34959059 then (q == 34820528) else (q == 34959059))) else (if q < 35156792 then (if q < 35156289 then (q == 35045149) else (q == 35156289)) else (if q < 35159694 then (q == 35156792) else (q == 35159694))))) else (if q < 35591743 then (if q < 35421937 then (if q < 35326890 then (q == 35310937) else (if q < 35378621 then (q == 35326890) else (q == 35378621))) else (if q < 35539398 then (if q < 35487323 then (q == 35421937) else (q == 35487323)) else (if q < 35589133 then (q == 35539398) else (q == 35589133)))) else (if q < 35922274 then (if q < 35727298 then (q == 35591743) else (if q < 35743564 then (q == 35727298) else (q == 35743564))) else (if q < 36060439 then (if q < 36057829 then (q == 35922274) else (q == 36057829)) else (if q < 36169472 then (q == 36060439) else (q == 36169472)))))) else (if q < 37240601 then (if q < 36669809 then (if q < 36425713 then (if q < 36227635 then (q == 36172082) else (if q < 36339278 then (q == 36227635) else (q == 36339278))) else (if q < 36493066 then (if q < 36490456 then (q == 36425713) else (q == 36490456)) else (if q < 36561107 then (q == 36493066) else (q == 36561107)))) else (if q < 36836143 then (if q < 36758854 then (q == 36669809) else (if q < 36807974 then (q == 36758854) else (q == 36807974))) else (if q < 37070217 then (if q < 36926050 then (q == 36836143) else (q == 36926050)) else (if q < 37175215 then (q == 37070217) else (q == 37175215))))) else (if q < 37922750 then (if q < 37506389 then (if q < 37502844 then (q == 37240601) else (if q < 37505746 then (q == 37502844) else (q == 37505746))) else (if q < 37675552 then (if q < 37672942 then (q == 37506389) else (q == 37672942)) else (if q < 37694289 then (q == 37675552) else (q == 37694289)))) else (if q < 38255891 then (if q < 38252382 then (q == 37922750) else (if q < 38253281 then (q == 38252382) else (q == 38253281))) else (if q < 38509522 then (if q < 38423087 then (q == 38255891) else (q == 38423087)) else (if q < 38518134 then (q == 38509522) else (q == 38518134)))))))) else (if q < 45445636 then (if q < 41630320 then (if q < 40447256 then (if q < 39469835 then (if q < 39142206 then (if q < 38706677 then (q == 38685330) else (if q < 39037208 then (q == 38706677) else (q == 39037208))) else (if q < 39265669 then (if q < 39264770 then (q == 39142206) else (q == 39264770)) else (if q < 39434868 then (q == 39265669) else (q == 39434868)))) else (if q < 39719140 then (if q < 39521910 then (q == 39469835) else (if q < 39700299 then (q == 39521910) else (q == 39700299))) else (if q < 40151984 then (if q < 39889741 then (q == 39719140) else (q == 39889741)) else (if q < 40154594 then (q == 40151984) else (q == 40154594))))) else (if q < 40902129 then (if q < 40652321 then (if q < 40447834 then (q == 40447256) else (if q < 40485125 then (q == 40447834) else (q == 40485125))) else (if q < 40790486 then (if q < 40712687 then (q == 40652321) else (q == 40712687)) else (if q < 40882785 then (q == 40790486) else (q == 40882785)))) else (if q < 41232660 then (if q < 41123958 then (q == 40902129) else (if q < 41231761 then (q == 41123958) else (q == 41231761))) else (if q < 41460222 then (if q < 41348579 then (q == 41232660) else (q == 41348579)) else (if q < 41488901 then (q == 41460222) else (q == 41488901)))))) else (if q < 43427213 then (if q < 42642708 then (if q < 42235793 then (if q < 41895173 then (q == 41630320) else (if q < 42046994 then (q == 41895173) else (q == 42046994))) else (if q < 42414247 then (if q < 42238403 then (q == 42235793) else (q == 42238403)) else (if q < 42531065 then (q == 42414247) else (q == 42531065)))) else (if q < 42985938 then (if q < 42679678 then (q == 42642708) else (if q < 42796496 then (q == 42679678) else (q == 42796496))) else (if q < 43248181 then (if q < 43229480 then (q == 42985938) else (q == 43229480)) else (if q < 43315570 then (q == 43248181) else (q == 43315570))))) else (if q < 44498056 then (if q < 43978982 then (if q < 43544031 then (q == 43427213) else (if q < 43862164 then (q == 43544031) else (q == 43862164))) else (if q < 44327958 then (if q < 43997719 then (q == 43978982) else (q == 43997719)) else (if q < 44430346 then (q == 44327958) else (q == 44430346)))) else (if q < 44763487 then (if q < 44609699 then (q == 44498056) else (if q < 44726517 then (q == 44609699) else (q == 44726517))) else (if q < 45215172 then (if q < 45010107 then (q == 44763487) else (q == 45010107)) else (if q < 45442734 then (q == 45215172) else (q == 45442734))))))) else (if q < 49493534 then (if q < 46977098 then (if q < 46193171 then (if q < 45612832 then (if q < 45510444 then (q == 45445636) else (if q < 45511022 then (q == 45510444) else (q == 45511022))) else (if q < 45775875 then (if q < 45773265 then (q == 45612832) else (q == 45773265)) else (if q < 45945973 then (q == 45775875) else (q == 45945973)))) else (if q < 46625220 then (if q < 46458024 then (q == 46193171) else (if q < 46523410 then (q == 46458024) else (q == 46523410))) else (if q < 46955751 then (if q < 46693508 then (q == 46625220) else (q == 46693508)) else (if q < 46958361 then (q == 46955751) else (q == 46958361))))) else (if q < 48425015 then (if q < 47409725 then (if q < 47093916 then (q == 46977098) else (if q < 47205559 then (q == 47093916) else (q == 47205559))) else (if q < 47705896 then (if q < 47526543 then (q == 47409725) else (q == 47526543)) else (if q < 47792331 then (q == 47705896) else (q == 47792331)))) else (if q < 48709029 then (if q < 48541833 then (q == 48425015) else (if q < 48592211 then (q == 48541833) else (q == 48592211))) else (if q < 49172550 then (if q < 49060907 then (q == 48709029) else (q == 49060907)) else (if q < 49289368 then (q == 49172550) else (q == 49289368)))))) else (if q < 53713155 then (if q < 51256359 then (if q < 50505922 then (if q < 50073295 then (q == 49493534) else (if q < 50175683 then (q == 50073295) else (q == 50175683))) else (if q < 50676020 then (if q < 50508824 then (q == 50505922) else (q == 50508824)) else (if q < 51188071 then (q == 50676020) else (q == 51188071)))) else (if q < 51688408 then (if q < 51518602 then (q == 51256359) else (if q < 51521212 then (q == 51518602) else (q == 51521212))) else (if q < 53155062 then (if q < 52268747 then (q == 51688408) else (q == 52268747)) else (if q < 53271880 then (q == 53155062) else (q == 53271880))))) else (if q < 57991838 then (if q < 55796964 then (if q < 54895641 then (q == 53713155) else (if q < 55238871 then (q == 54895641) else (q == 55238871))) else (if q < 56809352 then (if q < 56251259 then (q == 55796964) else (q == 56251259)) else (if q < 56979450 then (q == 56809352) else (q == 56979450)))) else (if q < 59958829 then (if q < 58776343 then (q == 57991838) else (if q < 59458492 then (q == 58776343) else (q == 59458492))) else (if q < 62554689 then (if q < 61542301 then (q == 59958829) else (q == 61542301)) else (if q < 64521680 then (q == 62554689) else (q == 64521680))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 249910431 22424436 hit5) (upCost.drop 0) 5 74686616 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 13) 2 64521680 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 13) 1 44989727 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 12) 2 64521680 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 13) 2 64521680 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 13) 2 64521680 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 12) 1 45289246 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 11) 2 64521680 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 12) 2 64521680 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 12) 2 64521680 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 11) 1 45780699 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 10) 2 64521680 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 11) 2 64521680 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 11) 2 64521680 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 10) 1 46326035 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 9) 2 64521680 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 10) 2 64521680 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 10) 2 64521680 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 9) 1 46520441 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 8) 2 64521680 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 9) 2 64521680 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 9) 2 64521680 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 8) 1 47593692 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 7) 2 64521680 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 8) 2 64521680 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 8) 2 64521680 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 7) 1 47829628 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 6) 2 64521680 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 7) 2 64521680 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 7) 2 64521680 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 6) 1 48324005 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 5) 2 64521680 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 6) 2 64521680 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 6) 2 64521680 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 5) 1 48582758 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 4) 2 64521680 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 5) 2 64521680 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 5) 2 64521680 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 4) 1 50307259 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 3) 2 64521680 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 4) 2 64521680 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 4) 2 64521680 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 3) 1 52352484 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 2) 2 64521680 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 3) 2 64521680 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 3) 2 64521680 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 2) 1 53111919 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 1) 2 64521680 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 2) 2 64521680 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 2) 2 64521680 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 1) 1 53507005 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 64521680 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 1) 2 64521680 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 1) 2 64521680 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 249910431 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 249910431 97111052 2 5 22424436 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([11014675,11409761] : List ℕ).toFinset downCost.toFinset 2 11409761 22424436
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293,14538723] : List ℕ).toFinset upCost.toFinset 5 14538723 32589372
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := SparseExchangePoints.answer
