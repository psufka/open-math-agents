import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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



private def downCost : List ℕ := [10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
private def upCost : List ℕ := [2057329,3505246,4252781,8235293,14538723,16505714,17518102,19601911,27541801,31268072,37936445,39341263,42224260,46736382,53114776,58180409,63496485,67183676,72935269,81029235,85264088,94122302,105950351,108419965,121306536,123993936,132282514,138000373,146872428,159268018,165714979,169002032,175705131,196873300,211898142,219693617,235866323,244249890,257205767,284527650,289268889,334452447,350551855,378586923,396149027,414281686,420454805,439367244,472225897,492764328,513935738,521135758,543171188,565869837,581377226,589244881,638077506,680956732,689777063,707666310,735129395,763360027,772943249,832296244,852799549,884243361,927477187,983672343,1030394197,1091062896,1141455514,1180357871,1220227359,1247352158,1302931448,1345798233,1374948134]
private def queries : List ℕ := [322421973,323544330,326724050,326833484,326864294,327126751,329594216,329747681]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 243357760+86389921 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 41279086 then (if q < 36756447 then (if q < 34505738 then (if q < 33637173 then (if q < 33097325 then (if q < 32853246 then (if q < 32746422 then (if q < 32673856 then (if q < 32671634 then (q == 32663966) else (q == 32671634)) else (if q < 32743812 then (q == 32673856) else (q == 32743812))) else (if q < 32782634 then (if q < 32773935 then (q == 32746422) else (q == 32773935)) else (if q < 32825099 then (q == 32782634) else (q == 32825099)))) else (if q < 32900095 then (if q < 32884056 then (if q < 32855856 then (q == 32853246) else (q == 32855856)) else (if q < 32886666 then (q == 32884056) else (q == 32886666))) else (if q < 32936099 then (if q < 32925178 then (q == 32900095) else (q == 32925178)) else (if q < 33008665 then (q == 32936099) else (if q < 33053560 then (q == 33008665) else (q == 33053560)))))) else (if q < 33411366 then (if q < 33149123 then (if q < 33146513 then (if q < 33118099 then (q == 33097325) else (q == 33118099)) else (if q < 33148909 then (q == 33146513) else (q == 33148909))) else (if q < 33250738 then (if q < 33183040 then (q == 33149123) else (q == 33183040)) else (if q < 33250790 then (q == 33250738) else (if q < 33299858 then (q == 33250790) else (q == 33299858))))) else (if q < 33530169 then (if q < 33421136 then (if q < 33418526 then (q == 33411366) else (q == 33418526)) else (if q < 33527739 then (q == 33421136) else (q == 33527739))) else (if q < 33557862 then (if q < 33532779 then (q == 33530169) else (q == 33532779)) else (if q < 33571991 then (q == 33557862) else (if q < 33574601 then (q == 33571991) else (q == 33574601))))))) else (if q < 34016775 then (if q < 33786323 then (if q < 33686244 then (if q < 33674680 then (if q < 33667983 then (q == 33637173) else (q == 33667983)) else (if q < 33683634 then (q == 33674680) else (q == 33683634))) else (if q < 33756200 then (if q < 33754608 then (q == 33686244) else (q == 33754608)) else (if q < 33758203 then (q == 33756200) else (q == 33758203)))) else (if q < 33896444 then (if q < 33865634 then (if q < 33863310 then (q == 33786323) else (q == 33863310)) else (if q < 33867637 then (q == 33865634) else (q == 33867637))) else (if q < 33908073 then (if q < 33898447 then (q == 33896444) else (q == 33898447)) else (if q < 33930440 then (q == 33908073) else (if q < 33998273 then (q == 33930440) else (q == 33998273)))))) else (if q < 34305397 then (if q < 34168671 then (if q < 34158901 then (if q < 34119551 then (q == 34016775) else (q == 34119551)) else (if q < 34160904 then (q == 34158901) else (q == 34160904))) else (if q < 34196840 then (if q < 34186173 then (q == 34168671) else (q == 34186173)) else (if q < 34209671 then (q == 34196840) else (if q < 34273016 then (q == 34209671) else (q == 34273016))))) else (if q < 34350305 then (if q < 34322136 then (if q < 34319105 then (q == 34305397) else (q == 34319105)) else (if q < 34349915 then (q == 34322136) else (q == 34349915))) else (if q < 34422215 then (if q < 34373095 then (q == 34350305) else (q == 34373095)) else (if q < 34430914 then (q == 34422215) else (if q < 34502143 then (q == 34430914) else (q == 34502143)))))))) else (if q < 35658370 then (if q < 35020551 then (if q < 34747775 then (if q < 34615172 then (if q < 34584379 then (if q < 34519314 then (q == 34505738) else (q == 34519314)) else (if q < 34612372 then (q == 34584379) else (q == 34612372))) else (if q < 34645982 then (if q < 34630957 then (q == 34615172) else (q == 34630957)) else (if q < 34655608 then (q == 34645982) else (q == 34655608)))) else (if q < 34880025 then (if q < 34866443 then (if q < 34770591 then (q == 34747775) else (q == 34770591)) else (if q < 34867086 then (q == 34866443) else (q == 34867086))) else (if q < 34910835 then (if q < 34908439 then (q == 34880025) else (q == 34908439)) else (if q < 34975656 then (q == 34910835) else (if q < 35019908 then (q == 34975656) else (q == 35019908)))))) else (if q < 35518126 then (if q < 35173292 then (if q < 35115900 then (if q < 35085090 then (q == 35020551) else (q == 35085090)) else (if q < 35120630 then (q == 35115900) else (q == 35120630))) else (if q < 35266849 then (if q < 35198561 then (q == 35173292) else (q == 35198561)) else (if q < 35308530 then (q == 35266849) else (if q < 35378357 then (q == 35308530) else (q == 35378357))))) else (if q < 35614489 then (if q < 35531702 then (if q < 35529092 then (q == 35518126) else (q == 35529092)) else (if q < 35613978 then (q == 35531702) else (q == 35613978))) else (if q < 35627560 then (if q < 35616588 then (q == 35614489) else (q == 35616588)) else (if q < 35634090 then (q == 35627560) else (if q < 35641671 then (q == 35634090) else (q == 35641671))))))) else (if q < 36125892 then (if q < 35870132 then (if q < 35754733 then (if q < 35723923 then (if q < 35723191 then (q == 35658370) else (q == 35723191)) else (if q < 35753314 then (q == 35723923) else (q == 35753314))) else (if q < 35770053 then (if q < 35767443 then (q == 35754733) else (q == 35767443)) else (if q < 35832625 then (q == 35770053) else (if q < 35863435 then (q == 35832625) else (q == 35863435))))) else (if q < 36017190 then (if q < 35920827 then (if q < 35878831 then (q == 35870132) else (q == 35878831)) else (if q < 35953655 then (q == 35920827) else (q == 35953655))) else (if q < 36063089 then (if q < 36032296 then (q == 36017190) else (q == 36032296)) else (if q < 36093899 then (q == 36063089) else (if q < 36104898 then (q == 36093899) else (q == 36104898)))))) else (if q < 36507599 then (if q < 36320918 then (if q < 36245142 then (if q < 36214332 then (q == 36125892) else (q == 36214332)) else (if q < 36279237 then (q == 36245142) else (q == 36279237))) else (if q < 36381625 then (if q < 36356356 then (q == 36320918) else (q == 36356356)) else (if q < 36389206 then (q == 36381625) else (if q < 36397905 then (q == 36389206) else (q == 36397905))))) else (if q < 36646478 then (if q < 36626366 then (if q < 36551370 then (q == 36507599) else (q == 36551370)) else (if q < 36628369 then (q == 36626366) else (q == 36628369))) else (if q < 36654059 then (if q < 36651449 then (q == 36646478) else (q == 36651449)) else (if q < 36714766 then (q == 36654059) else (if q < 36737582 then (q == 36714766) else (q == 36737582))))))))) else (if q < 38933034 then (if q < 37742179 then (if q < 37282370 then (if q < 36977009 then (if q < 36854400 then (if q < 36781834 then (if q < 36779831 then (q == 36756447) else (q == 36779831)) else (if q < 36847016 then (q == 36781834) else (q == 36847016))) else (if q < 36963834 then (if q < 36877826 then (q == 36854400) else (q == 36877826)) else (if q < 36966043 then (q == 36963834) else (q == 36966043)))) else (if q < 37106287 then (if q < 37075477 then (if q < 36994644 then (q == 36977009) else (q == 36994644)) else (if q < 37079837 then (q == 37075477) else (q == 37079837))) else (if q < 37165552 then (if q < 37140283 then (q == 37106287) else (q == 37140283)) else (if q < 37233302 then (q == 37165552) else (if q < 37257101 then (q == 37233302) else (q == 37257101)))))) else (if q < 37594551 then (if q < 37401594 then (if q < 37375904 then (if q < 37368744 then (q == 37282370) else (q == 37368744)) else (if q < 37394013 then (q == 37375904) else (q == 37394013))) else (if q < 37503982 then (if q < 37485117 then (q == 37401594) else (q == 37485117)) else (if q < 37529369 then (q == 37503982) else (if q < 37552815 then (q == 37529369) else (q == 37552815))))) else (if q < 37662249 then (if q < 37625361 then (if q < 37601935 then (q == 37594551) else (q == 37601935)) else (if q < 37640757 then (q == 37625361) else (q == 37640757))) else (if q < 37711369 then (if q < 37693059 then (q == 37662249) else (q == 37693059)) else (if q < 37724544 then (q == 37711369) else (if q < 37727154 then (q == 37724544) else (q == 37727154))))))) else (if q < 38484655 then (if q < 37999287 then (if q < 37845822 then (if q < 37794222 then (if q < 37768835 then (q == 37742179) else (q == 37768835)) else (if q < 37837123 then (q == 37794222) else (q == 37837123))) else (if q < 37955516 then (if q < 37887818 then (q == 37845822) else (q == 37887818)) else (if q < 37980785 then (q == 37955516) else (q == 37980785)))) else (if q < 38300350 then (if q < 38099366 then (if q < 38004636 then (q == 37999287) else (q == 38004636)) else (if q < 38287909 then (q == 38099366) else (q == 38287909))) else (if q < 38404727 then (if q < 38388292 then (q == 38300350) else (q == 38388292)) else (if q < 38409784 then (q == 38404727) else (if q < 38440594 then (q == 38409784) else (q == 38440594)))))) else (if q < 38703051 then (if q < 38593357 then (if q < 38516370 then (if q < 38488250 then (q == 38484655) else (q == 38488250)) else (if q < 38541757 then (q == 38516370) else (q == 38541757))) else (if q < 38613469 then (if q < 38597684 then (q == 38593357) else (q == 38597684)) else (if q < 38628494 then (q == 38613469) else (if q < 38638120 then (q == 38628494) else (q == 38638120))))) else (if q < 38823821 then (if q < 38746822 then (if q < 38730287 then (q == 38703051) else (q == 38730287)) else (if q < 38821391 then (q == 38746822) else (q == 38821391))) else (if q < 38849511 then (if q < 38846901 then (q == 38823821) else (q == 38846901)) else (if q < 38890951 then (q == 38849511) else (if q < 38930825 then (q == 38890951) else (q == 38930825)))))))) else (if q < 39943213 then (if q < 39500638 then (if q < 39128529 then (if q < 39042468 then (if q < 38975064 then (if q < 38961635 then (q == 38933034) else (q == 38961635)) else (if q < 38977286 then (q == 38975064) else (q == 38977286))) else (if q < 39073278 then (if q < 39049852 then (q == 39042468) else (q == 39049852)) else (if q < 39103142 then (q == 39073278) else (q == 39103142)))) else (if q < 39249361 then (if q < 39190096 then (if q < 39159286 then (q == 39128529) else (q == 39159286)) else (if q < 39224092 then (q == 39190096) else (q == 39224092))) else (if q < 39361004 then (if q < 39335735 then (q == 39249361) else (q == 39335735)) else (if q < 39452553 then (q == 39361004) else (if q < 39477822 then (q == 39452553) else (q == 39477822)))))) else (if q < 39761213 then (if q < 39640882 then (if q < 39607748 then (if q < 39568926 then (q == 39500638) else (q == 39568926)) else (if q < 39610072 then (q == 39607748) else (q == 39610072))) else (if q < 39709170 then (if q < 39678360 then (q == 39640882) else (q == 39678360)) else (if q < 39724566 then (q == 39709170) else (if q < 39735826 then (q == 39724566) else (q == 39735826))))) else (if q < 39852644 then (if q < 39833779 then (if q < 39831169 then (q == 39761213) else (q == 39831169)) else (if q < 39836209 then (q == 39833779) else (q == 39836209))) else (if q < 39903339 then (if q < 39878031 then (q == 39852644) else (q == 39878031)) else (if q < 39936167 then (q == 39903339) else (if q < 39940603 then (q == 39936167) else (q == 39940603))))))) else (if q < 40581314 then (if q < 40261749 then (if q < 39989674 then (if q < 39971627 then (if q < 39971413 then (q == 39943213) else (q == 39971413)) else (if q < 39974023 then (q == 39971627) else (q == 39974023))) else (if q < 40076411 then (if q < 40045601 then (q == 39989674) else (q == 40045601)) else (if q < 40233870 then (q == 40076411) else (if q < 40236480 then (q == 40233870) else (q == 40236480))))) else (if q < 40422981 then (if q < 40355283 then (if q < 40338868 then (q == 40261749) else (q == 40338868)) else (if q < 40371718 then (q == 40355283) else (q == 40371718))) else (if q < 40483361 then (if q < 40472101 then (q == 40422981) else (q == 40472101)) else (if q < 40508748 then (q == 40483361) else (if q < 40576446 then (q == 40508748) else (q == 40576446)))))) else (if q < 40948555 then (if q < 40690748 then (if q < 40625566 then (if q < 40600179 then (q == 40581314) else (q == 40600179)) else (if q < 40683702 then (q == 40625566) else (q == 40683702))) else (if q < 40721558 then (if q < 40697278 then (q == 40690748) else (q == 40697278)) else (if q < 40793136 then (q == 40721558) else (if q < 40823946 then (q == 40793136) else (q == 40823946))))) else (if q < 41086403 then (if q < 41016843 then (if q < 40984015 then (q == 40948555) else (q == 40984015)) else (if q < 41057989 then (q == 41016843) else (q == 41057989))) else (if q < 41126277 then (if q < 41088799 then (q == 41086403) else (q == 41088799)) else (if q < 41157087 then (q == 41126277) else (if q < 41170516 then (q == 41157087) else (q == 41170516)))))))))) else (if q < 46868712 then (if q < 43579558 then (if q < 42138665 then (if q < 41696090 then (if q < 41444813 then (if q < 41384106 then (if q < 41351256 then (if q < 41323981 then (q == 41279086) else (q == 41323981)) else (if q < 41358416 then (q == 41351256) else (q == 41358416))) else (if q < 41419330 then (if q < 41388520 then (q == 41384106) else (q == 41388520)) else (if q < 41419544 then (q == 41419330) else (q == 41419544)))) else (if q < 41584447 then (if q < 41511881 then (if q < 41467629 then (q == 41444813) else (q == 41467629)) else (if q < 41577063 then (q == 41511881) else (q == 41577063))) else (if q < 41681787 then (if q < 41607873 then (q == 41584447) else (q == 41607873)) else (if q < 41691557 then (q == 41681787) else (if q < 41693881 then (q == 41691557) else (q == 41693881)))))) else (if q < 41870330 then (if q < 41803200 then (if q < 41709666 then (if q < 41707056 then (q == 41696090) else (q == 41707056)) else (if q < 41724691 then (q == 41709666) else (q == 41724691))) else (if q < 41819635 then (if q < 41805524 then (q == 41803200) else (q == 41805524)) else (if q < 41836334 then (q == 41819635) else (if q < 41845022 then (q == 41836334) else (q == 41845022))))) else (if q < 42026621 then (if q < 41956665 then (if q < 41920018 then (q == 41870330) else (q == 41920018)) else (if q < 41987148 then (q == 41956665) else (q == 41987148))) else (if q < 42073483 then (if q < 42029231 then (q == 42026621) else (q == 42029231)) else (if q < 42098791 then (q == 42073483) else (if q < 42136055 then (q == 42098791) else (q == 42136055))))))) else (if q < 42806333 then (if q < 42431932 then (if q < 42370804 then (if q < 42169475 then (if q < 42166865 then (q == 42138665) else (q == 42166865)) else (if q < 42282862 then (q == 42169475) else (q == 42282862))) else (if q < 42423106 then (if q < 42392296 then (q == 42370804) else (q == 42392296)) else (if q < 42429322 then (q == 42423106) else (q == 42429322)))) else (if q < 42567170 then (if q < 42457201 then (if q < 42439092 then (q == 42431932) else (q == 42439092)) else (if q < 42524269 then (q == 42457201) else (q == 42524269))) else (if q < 42685563 then (if q < 42592557 then (q == 42567170) else (q == 42592557)) else (if q < 42701335 then (q == 42685563) else (if q < 42703945 then (q == 42701335) else (q == 42703945)))))) else (if q < 43055790 then (if q < 42857410 then (if q < 42832023 then (if q < 42829413 then (q == 42806333) else (q == 42829413)) else (if q < 42854800 then (q == 42832023) else (q == 42854800))) else (if q < 42959798 then (if q < 42915546 then (q == 42857410) else (q == 42915546)) else (if q < 43024980 then (q == 42959798) else (if q < 43032364 then (q == 43024980) else (q == 43032364))))) else (if q < 43435065 then (if q < 43172608 then (if q < 43141798 then (q == 43055790) else (q == 43141798)) else (if q < 43318247 then (q == 43172608) else (q == 43318247))) else (if q < 43468982 then (if q < 43451480 then (q == 43435065) else (q == 43451480)) else (if q < 43551438 then (q == 43468982) else (if q < 43553868 then (q == 43551438) else (q == 43553868)))))))) else (if q < 45050252 then (if q < 44149252 then (if q < 43803325 then (if q < 43691682 then (if q < 43660872 then (if q < 43604945 then (q == 43579558) else (q == 43604945)) else (if q < 43663081 then (q == 43660872) else (q == 43663081))) else (if q < 43772515 then (if q < 43707333 then (q == 43691682) else (q == 43707333)) else (if q < 43779899 then (q == 43772515) else (q == 43779899)))) else (if q < 43920143 then (if q < 43887009 then (if q < 43818721 then (q == 43803325) else (q == 43818721)) else (if q < 43889333 then (q == 43887009) else (q == 43889333))) else (if q < 43972186 then (if q < 43954139 then (q == 43920143) else (q == 43954139)) else (if q < 44040474 then (q == 43972186) else (if q < 44065782 then (q == 44040474) else (q == 44065782)))))) else (if q < 44608078 then (if q < 44454613 then (if q < 44302717 then (if q < 44182600 then (q == 44149252) else (q == 44182600)) else (if q < 44337795 then (q == 44302717) else (q == 44337795))) else (if q < 44563826 then (if q < 44491260 then (q == 44454613) else (q == 44491260)) else (if q < 44566256 then (q == 44563826) else (if q < 44591339 then (q == 44566256) else (q == 44591339))))) else (if q < 44896787 then (if q < 44704070 then (if q < 44673260 then (q == 44608078) else (q == 44673260)) else (if q < 44719721 then (q == 44704070) else (q == 44719721))) else (if q < 44916899 then (if q < 44899397 then (q == 44896787) else (q == 44899397)) else (if q < 44966527 then (q == 44916899) else (if q < 44999355 then (q == 44966527) else (q == 44999355))))))) else (if q < 46055995 then (if q < 45746890 then (if q < 45153028 then (if q < 45108789 then (if q < 45052862 then (q == 45050252) else (q == 45052862)) else (if q < 45139599 then (q == 45108789) else (q == 45139599))) else (if q < 45402056 then (if q < 45306493 then (q == 45153028) else (q == 45306493)) else (if q < 45552791 then (q == 45402056) else (if q < 45664434 then (q == 45552791) else (q == 45664434))))) else (if q < 45902530 then (if q < 45856324 then (if q < 45785712 then (q == 45746890) else (q == 45785712)) else (if q < 45887134 then (q == 45856324) else (q == 45887134))) else (if q < 46009133 then (if q < 45939177 then (q == 45902530) else (q == 45939177)) else (if q < 46011743 then (q == 46009133) else (if q < 46039256 then (q == 46011743) else (q == 46039256)))))) else (if q < 46533247 then (if q < 46149591 then (if q < 46121177 then (if q < 46118567 then (q == 46055995) else (q == 46118567)) else (if q < 46149377 then (q == 46121177) else (q == 46149377))) else (if q < 46411834 then (if q < 46151987 then (q == 46149591) else (q == 46151987)) else (if q < 46414444 then (q == 46411834) else (if q < 46421604 then (q == 46414444) else (q == 46421604))))) else (if q < 46675148 then (if q < 46575069 then (if q < 46565179 then (q == 46533247) else (q == 46565179)) else (if q < 46650065 then (q == 46575069) else (q == 46650065))) else (if q < 46759278 then (if q < 46686712 then (q == 46675148) else (q == 46686712)) else (if q < 46786791 then (q == 46759278) else (if q < 46803530 then (q == 46786791) else (q == 46803530))))))))) else (if q < 52834247 then (if q < 49882988 then (if q < 48617056 then (if q < 47771059 then (if q < 47433992 then (if q < 47000708 then (if q < 46899522 then (q == 46868712) else (q == 46899522)) else (if q < 47161979 then (q == 47000708) else (q == 47161979))) else (if q < 47687536 then (if q < 47587457 then (q == 47433992) else (q == 47587457)) else (if q < 47748243 then (q == 47687536) else (q == 47748243)))) else (if q < 48013096 then (if q < 47880493 then (if q < 47869521 then (q == 47771059) else (q == 47869521)) else (if q < 47911303 then (q == 47880493) else (q == 47911303))) else (if q < 48123065 then (if q < 48022986 then (q == 48013096) else (q == 48022986)) else (if q < 48173760 then (q == 48123065) else (if q < 48532170 then (q == 48173760) else (q == 48532170)))))) else (if q < 49218976 then (if q < 48879299 then (if q < 48770521 then (if q < 48760631 then (q == 48617056) else (q == 48760631)) else (if q < 48870600 then (q == 48770521) else (q == 48870600))) else (if q < 49032764 then (if q < 48881909 then (q == 48879299) else (q == 48881909)) else (if q < 49035374 then (q == 49032764) else (if q < 49135453 then (q == 49035374) else (q == 49135453))))) else (if q < 49629444 then (if q < 49359220 then (if q < 49328410 then (q == 49218976) else (q == 49328410)) else (if q < 49621677 then (q == 49359220) else (q == 49621677))) else (if q < 49654527 then (if q < 49646946 then (q == 49629444) else (q == 49646946)) else (if q < 49782909 then (q == 49654527) else (if q < 49854868 then (q == 49782909) else (q == 49854868))))))) else (if q < 51302785 then (if q < 50641225 then (if q < 49995112 then (if q < 49966511 then (if q < 49964302 then (q == 49882988) else (q == 49964302)) else (if q < 49980087 then (q == 49966511) else (q == 49980087))) else (if q < 50106755 then (if q < 50075945 then (q == 49995112) else (q == 50075945)) else (if q < 50257569 then (q == 50106755) else (if q < 50369212 then (q == 50257569) else (q == 50369212))))) else (if q < 50867256 then (if q < 50769303 then (if q < 50727622 then (q == 50641225) else (q == 50727622)) else (if q < 50794690 then (q == 50769303) else (q == 50794690))) else (if q < 51007500 then (if q < 50976690 then (q == 50867256) else (q == 50976690)) else (if q < 51102444 then (q == 51007500) else (if q < 51269957 then (q == 51102444) else (q == 51269957)))))) else (if q < 52190564 then (if q < 51730755 then (if q < 51443029 then (if q < 51412219 then (q == 51302785) else (q == 51412219)) else (if q < 51705486 then (q == 51443029) else (q == 51705486))) else (if q < 52050320 then (if q < 51849979 then (q == 51730755) else (q == 51849979)) else (if q < 52089142 then (q == 52050320) else (if q < 52159754 then (q == 52089142) else (q == 52159754))))) else (if q < 52453021 then (if q < 52315173 then (if q < 52242607 then (q == 52190564) else (q == 52242607)) else (if q < 52424607 then (q == 52315173) else (q == 52424607))) else (if q < 52717874 then (if q < 52455417 then (q == 52453021) else (q == 52455417)) else (if q < 52725034 then (q == 52717874) else (if q < 52743143 then (q == 52725034) else (q == 52743143)))))))) else (if q < 55832491 then (if q < 54089267 then (if q < 53172142 then (if q < 52943681 then (if q < 52853112 then (if q < 52836677 then (q == 52834247) else (q == 52836677)) else (if q < 52878499 then (q == 52853112) else (q == 52878499))) else (if q < 52990142 then (if q < 52974491 then (q == 52943681) else (q == 52974491)) else (if q < 53062708 then (q == 52990142) else (q == 53062708)))) else (if q < 53737422 then (if q < 53236948 then (if q < 53202952 then (q == 53172142) else (q == 53202952)) else (if q < 53465409 then (q == 53236948) else (q == 53465409))) else (if q < 53890887 then (if q < 53865500 then (q == 53737422) else (q == 53865500)) else (if q < 53949023 then (q == 53890887) else (if q < 54058457 then (q == 53949023) else (q == 54058457)))))) else (if q < 54920486 then (if q < 54351724 then (if q < 54282164 then (if q < 54172951 then (q == 54089267) else (q == 54172951)) else (if q < 54326416 then (q == 54282164) else (q == 54326416))) else (if q < 54422408 then (if q < 54391598 then (q == 54351724) else (q == 54391598)) else (if q < 54684865 then (q == 54422408) else (if q < 54710134 then (q == 54684865) else (q == 54710134))))) else (if q < 55169943 then (if q < 55073951 then (if q < 55029699 then (q == 54920486) else (q == 55029699)) else (if q < 55139133 then (q == 55073951) else (q == 55139133))) else (if q < 55338804 then (if q < 55185339 then (q == 55169943) else (q == 55185339)) else (if q < 55432400 then (q == 55338804) else (if q < 55704413 then (q == 55432400) else (q == 55704413))))))) else (if q < 58902998 then (if q < 56972654 then (if q < 56086339 then (if q < 55932874 then (if q < 55857878 then (q == 55832491) else (q == 55857878)) else (if q < 56032832 then (q == 55932874) else (q == 56032832))) else (if q < 56173076 then (if q < 56142266 then (q == 56086339) else (q == 56142266)) else (if q < 56435533 then (q == 56173076) else (if q < 56819189 then (q == 56435533) else (q == 56819189))))) else (if q < 57185464 then (if q < 57152330 then (if q < 57045220 then (q == 56972654) else (q == 57045220)) else (if q < 57154654 then (q == 57152330) else (q == 57154654))) else (if q < 57447921 then (if q < 57305795 then (q == 57185464) else (q == 57305795)) else (if q < 57899865 then (q == 57447921) else (if q < 58053330 then (q == 57899865) else (q == 58053330)))))) else (if q < 61882377 then (if q < 59152455 then (if q < 59056463 then (if q < 59012211 then (q == 58902998) else (q == 59012211)) else (if q < 59121645 then (q == 59056463) else (q == 59121645))) else (if q < 59915386 then (if q < 59414912 then (q == 59152455) else (q == 59414912)) else (if q < 60068851 then (q == 59915386) else (if q < 61013564 then (q == 60068851) else (q == 61013564))))) else (if q < 65425075 then (if q < 62135921 then (if q < 62035842 then (q == 61882377) else (q == 62035842)) else (if q < 65315641 then (q == 62135921) else (q == 65315641))) else (if q < 65718342 then (if q < 65455885 then (q == 65425075) else (q == 65455885)) else (if q < 68185807 then (q == 65718342) else (if q < 68339272 then (q == 68185807) else (q == 68339272)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 243357760 32617290 hit4) (upCost.drop 0) 4 53772631 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 33) 3 68339272 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 33) 2 45949983 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 32) 3 68339272 0 = false := by
  change scan (hit4) (22389289 :: downCost.drop 33) 3 68339272 0 = false
  exact scan_reassemble (hit4) 22389289 (downCost.drop 33) 3 68339272 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 32) 2 45971902 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 31) 3 68339272 0 = false := by
  change scan (hit4) (22367370 :: downCost.drop 32) 3 68339272 0 = false
  exact scan_reassemble (hit4) 22367370 (downCost.drop 32) 3 68339272 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 31) 2 45984346 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 30) 3 68339272 0 = false := by
  change scan (hit4) (22354926 :: downCost.drop 31) 3 68339272 0 = false
  exact scan_reassemble (hit4) 22354926 (downCost.drop 31) 3 68339272 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 30) 2 46028312 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 29) 3 68339272 0 = false := by
  change scan (hit4) (22310960 :: downCost.drop 30) 3 68339272 0 = false
  exact scan_reassemble (hit4) 22310960 (downCost.drop 30) 3 68339272 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 29) 2 46063763 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 28) 3 68339272 0 = false := by
  change scan (hit4) (22275509 :: downCost.drop 29) 3 68339272 0 = false
  exact scan_reassemble (hit4) 22275509 (downCost.drop 29) 3 68339272 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 28) 2 46127446 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 27) 3 68339272 0 = false := by
  change scan (hit4) (22211826 :: downCost.drop 28) 3 68339272 0 = false
  exact scan_reassemble (hit4) 22211826 (downCost.drop 28) 3 68339272 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 27) 2 46234892 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 26) 3 68339272 0 = false := by
  change scan (hit4) (22104380 :: downCost.drop 27) 3 68339272 0 = false
  exact scan_reassemble (hit4) 22104380 (downCost.drop 27) 3 68339272 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 26) 2 46299605 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 25) 3 68339272 0 = false := by
  change scan (hit4) (22039667 :: downCost.drop 26) 3 68339272 0 = false
  exact scan_reassemble (hit4) 22039667 (downCost.drop 26) 3 68339272 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 25) 2 46334982 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 24) 3 68339272 0 = false := by
  change scan (hit4) (22004290 :: downCost.drop 25) 3 68339272 0 = false
  exact scan_reassemble (hit4) 22004290 (downCost.drop 25) 3 68339272 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 24) 2 46412185 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 23) 3 68339272 0 = false := by
  change scan (hit4) (21927087 :: downCost.drop 24) 3 68339272 0 = false
  exact scan_reassemble (hit4) 21927087 (downCost.drop 24) 3 68339272 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 23) 2 46454179 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 22) 3 68339272 0 = false := by
  change scan (hit4) (21885093 :: downCost.drop 23) 3 68339272 0 = false
  exact scan_reassemble (hit4) 21885093 (downCost.drop 23) 3 68339272 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 22) 2 46545384 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 21) 3 68339272 0 = false := by
  change scan (hit4) (21793888 :: downCost.drop 22) 3 68339272 0 = false
  exact scan_reassemble (hit4) 21793888 (downCost.drop 22) 3 68339272 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 21) 2 46949956 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 20) 3 68339272 0 = false := by
  change scan (hit4) (21389316 :: downCost.drop 21) 3 68339272 0 = false
  exact scan_reassemble (hit4) 21389316 (downCost.drop 21) 3 68339272 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 20) 2 47093103 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 19) 3 68339272 0 = false := by
  change scan (hit4) (21246169 :: downCost.drop 20) 3 68339272 0 = false
  exact scan_reassemble (hit4) 21246169 (downCost.drop 20) 3 68339272 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 19) 2 47333834 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 18) 3 68339272 0 = false := by
  change scan (hit4) (21005438 :: downCost.drop 19) 3 68339272 0 = false
  exact scan_reassemble (hit4) 21005438 (downCost.drop 19) 3 68339272 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 18) 2 47421441 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 17) 3 68339272 0 = false := by
  change scan (hit4) (20917831 :: downCost.drop 18) 3 68339272 0 = false
  exact scan_reassemble (hit4) 20917831 (downCost.drop 18) 3 68339272 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 17) 2 47919705 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 16) 3 68339272 0 = false := by
  change scan (hit4) (20419567 :: downCost.drop 17) 3 68339272 0 = false
  exact scan_reassemble (hit4) 20419567 (downCost.drop 17) 3 68339272 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 16) 2 48032210 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 15) 3 68339272 0 = false := by
  change scan (hit4) (20307062 :: downCost.drop 16) 3 68339272 0 = false
  exact scan_reassemble (hit4) 20307062 (downCost.drop 16) 3 68339272 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 15) 2 48397575 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 14) 3 68339272 0 = false := by
  change scan (hit4) (19941697 :: downCost.drop 15) 3 68339272 0 = false
  exact scan_reassemble (hit4) 19941697 (downCost.drop 15) 3 68339272 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 14) 2 48807319 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 13) 3 68339272 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 3 68339272 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 3 68339272 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 14) 2 49106838 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 14) 1 29574885 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 13) 2 49106838 19232434 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 49106838 19232434 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 49106838 19232434
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 12) 3 68339272 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 3 68339272 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 3 68339272 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 14) 2 49598291 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 14) 1 30066338 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 13) 2 49598291 18740981 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 49598291 18740981 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 49598291 18740981
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 13) 1 30365857 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 12) 2 49598291 18740981 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 49598291 18740981 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 49598291 18740981
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 11) 3 68339272 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 3 68339272 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 3 68339272 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 14) 2 50143627 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 14) 1 30611674 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 13) 2 50143627 18195645 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 50143627 18195645 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 50143627 18195645
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 13) 1 30911193 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 12) 2 50143627 18195645 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 50143627 18195645 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 50143627 18195645
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 12) 1 31402646 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 11) 2 50143627 18195645 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 50143627 18195645 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 50143627 18195645
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 10) 3 68339272 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 3 68339272 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 3 68339272 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 14) 2 50338033 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 14) 1 30806080 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 13) 2 50338033 18001239 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 50338033 18001239 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 50338033 18001239
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 13) 1 31105599 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 12) 2 50338033 18001239 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 50338033 18001239 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 50338033 18001239
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 12) 1 31597052 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 11) 2 50338033 18001239 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 50338033 18001239 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 50338033 18001239
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 11) 1 32142388 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 10) 2 50338033 18001239 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 50338033 18001239 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 50338033 18001239
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 9) 3 68339272 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 3 68339272 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 3 68339272 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 14) 2 51411284 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 14) 1 31879331 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 13) 2 51411284 16927988 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 51411284 16927988 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 51411284 16927988
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 13) 1 32178850 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 12) 2 51411284 16927988 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 51411284 16927988 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 51411284 16927988
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 12) 1 32670303 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 11) 2 51411284 16927988 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 51411284 16927988 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 51411284 16927988
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 11) 1 33215639 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 10) 2 51411284 16927988 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 51411284 16927988 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 51411284 16927988
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 10) 1 33410045 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 9) 2 51411284 16927988 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 51411284 16927988 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 51411284 16927988
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 8) 3 68339272 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 3 68339272 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 3 68339272 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 14) 2 51647220 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 14) 1 32115267 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 13) 2 51647220 16692052 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 51647220 16692052 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 51647220 16692052
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 13) 1 32414786 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 12) 2 51647220 16692052 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 51647220 16692052 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 51647220 16692052
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 12) 1 32906239 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 11) 2 51647220 16692052 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 51647220 16692052 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 51647220 16692052
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 11) 1 33451575 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 10) 2 51647220 16692052 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 51647220 16692052 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 51647220 16692052
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 10) 1 33645981 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 9) 2 51647220 16692052 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 51647220 16692052 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 51647220 16692052
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 9) 1 34719232 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 8) 2 51647220 16692052 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 51647220 16692052 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 51647220 16692052
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 7) 3 68339272 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 3 68339272 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 3 68339272 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 14) 2 52141597 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 14) 1 32609644 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 13) 2 52141597 16197675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 52141597 16197675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 52141597 16197675
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 13) 1 32909163 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 12) 2 52141597 16197675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 52141597 16197675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 52141597 16197675
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 12) 1 33400616 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 11) 2 52141597 16197675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 52141597 16197675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 52141597 16197675
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 11) 1 33945952 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 10) 2 52141597 16197675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 52141597 16197675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 52141597 16197675
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 10) 1 34140358 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 9) 2 52141597 16197675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 52141597 16197675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 52141597 16197675
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 9) 1 35213609 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 8) 2 52141597 16197675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 52141597 16197675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 52141597 16197675
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 8) 1 35449545 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 7) 2 52141597 16197675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 52141597 16197675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 52141597 16197675
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan (hit4) (downCost.drop 6) 3 68339272 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 3 68339272 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 3 68339272 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan (hit4) (downCost.drop 14) 2 52400350 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan (hit4) (downCost.drop 14) 1 32868397 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan (hit4) (downCost.drop 13) 2 52400350 15938922 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 52400350 15938922 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 52400350 15938922
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan (hit4) (downCost.drop 13) 1 33167916 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan (hit4) (downCost.drop 12) 2 52400350 15938922 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 52400350 15938922 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 52400350 15938922
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan (hit4) (downCost.drop 12) 1 33659369 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan (hit4) (downCost.drop 11) 2 52400350 15938922 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 52400350 15938922 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 52400350 15938922
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan (hit4) (downCost.drop 11) 1 34204705 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan (hit4) (downCost.drop 10) 2 52400350 15938922 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 52400350 15938922 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 52400350 15938922
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan (hit4) (downCost.drop 10) 1 34399111 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan (hit4) (downCost.drop 9) 2 52400350 15938922 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 52400350 15938922 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 52400350 15938922
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan (hit4) (downCost.drop 9) 1 35472362 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan (hit4) (downCost.drop 8) 2 52400350 15938922 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 52400350 15938922 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 52400350 15938922
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan (hit4) (downCost.drop 8) 1 35708298 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan (hit4) (downCost.drop 7) 2 52400350 15938922 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 52400350 15938922 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 52400350 15938922
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan (hit4) (downCost.drop 7) 1 36202675 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan (hit4) (downCost.drop 6) 2 52400350 15938922 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 52400350 15938922 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 52400350 15938922
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk128 : scan (hit4) (downCost.drop 5) 3 68339272 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 3 68339272 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 3 68339272 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk129 : scan (hit4) (downCost.drop 14) 2 54124851 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk130 : scan (hit4) (downCost.drop 14) 1 34592898 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk131 : scan (hit4) (downCost.drop 13) 2 54124851 14214421 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 54124851 14214421 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 54124851 14214421
    (by decide) (by decide) down4Chunk129 down4Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk132 : scan (hit4) (downCost.drop 13) 1 34892417 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk133 : scan (hit4) (downCost.drop 12) 2 54124851 14214421 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 54124851 14214421 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 54124851 14214421
    (by decide) (by decide) down4Chunk131 down4Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk134 : scan (hit4) (downCost.drop 12) 1 35383870 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk135 : scan (hit4) (downCost.drop 11) 2 54124851 14214421 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 54124851 14214421 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 54124851 14214421
    (by decide) (by decide) down4Chunk133 down4Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk136 : scan (hit4) (downCost.drop 11) 1 35929206 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk137 : scan (hit4) (downCost.drop 10) 2 54124851 14214421 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 54124851 14214421 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 54124851 14214421
    (by decide) (by decide) down4Chunk135 down4Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk138 : scan (hit4) (downCost.drop 10) 1 36123612 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk139 : scan (hit4) (downCost.drop 9) 2 54124851 14214421 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 54124851 14214421 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 54124851 14214421
    (by decide) (by decide) down4Chunk137 down4Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk140 : scan (hit4) (downCost.drop 9) 1 37196863 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk141 : scan (hit4) (downCost.drop 8) 2 54124851 14214421 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 54124851 14214421 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 54124851 14214421
    (by decide) (by decide) down4Chunk139 down4Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk142 : scan (hit4) (downCost.drop 8) 1 37432799 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk143 : scan (hit4) (downCost.drop 7) 2 54124851 14214421 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 54124851 14214421 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 54124851 14214421
    (by decide) (by decide) down4Chunk141 down4Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk144 : scan (hit4) (downCost.drop 7) 1 37927176 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk145 : scan (hit4) (downCost.drop 6) 2 54124851 14214421 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 54124851 14214421 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 54124851 14214421
    (by decide) (by decide) down4Chunk143 down4Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk146 : scan (hit4) (downCost.drop 6) 1 38185929 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk147 : scan (hit4) (downCost.drop 5) 2 54124851 14214421 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 54124851 14214421 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 54124851 14214421
    (by decide) (by decide) down4Chunk145 down4Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk148 : scan (hit4) (downCost.drop 4) 3 68339272 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 3 68339272 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 3 68339272 0
    (by decide) (by decide) down4Chunk128 down4Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk149 : scan (hit4) (downCost.drop 14) 2 56170076 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk150 : scan (hit4) (downCost.drop 14) 1 36638123 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk151 : scan (hit4) (downCost.drop 13) 2 56170076 12169196 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 56170076 12169196 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 56170076 12169196
    (by decide) (by decide) down4Chunk149 down4Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk152 : scan (hit4) (downCost.drop 13) 1 36937642 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk153 : scan (hit4) (downCost.drop 12) 2 56170076 12169196 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 56170076 12169196 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 56170076 12169196
    (by decide) (by decide) down4Chunk151 down4Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk154 : scan (hit4) (downCost.drop 12) 1 37429095 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk155 : scan (hit4) (downCost.drop 11) 2 56170076 12169196 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 56170076 12169196 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 56170076 12169196
    (by decide) (by decide) down4Chunk153 down4Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk156 : scan (hit4) (downCost.drop 11) 1 37974431 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk157 : scan (hit4) (downCost.drop 10) 2 56170076 12169196 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 56170076 12169196 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 56170076 12169196
    (by decide) (by decide) down4Chunk155 down4Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk158 : scan (hit4) (downCost.drop 10) 1 38168837 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk159 : scan (hit4) (downCost.drop 9) 2 56170076 12169196 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 56170076 12169196 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 56170076 12169196
    (by decide) (by decide) down4Chunk157 down4Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk160 : scan (hit4) (downCost.drop 9) 1 39242088 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk161 : scan (hit4) (downCost.drop 8) 2 56170076 12169196 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 56170076 12169196 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 56170076 12169196
    (by decide) (by decide) down4Chunk159 down4Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk162 : scan (hit4) (downCost.drop 8) 1 39478024 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk163 : scan (hit4) (downCost.drop 7) 2 56170076 12169196 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 56170076 12169196 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 56170076 12169196
    (by decide) (by decide) down4Chunk161 down4Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk164 : scan (hit4) (downCost.drop 7) 1 39972401 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk165 : scan (hit4) (downCost.drop 6) 2 56170076 12169196 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 56170076 12169196 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 56170076 12169196
    (by decide) (by decide) down4Chunk163 down4Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk166 : scan (hit4) (downCost.drop 6) 1 40231154 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk167 : scan (hit4) (downCost.drop 5) 2 56170076 12169196 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 56170076 12169196 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 56170076 12169196
    (by decide) (by decide) down4Chunk165 down4Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk168 : scan (hit4) (downCost.drop 5) 1 41955655 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk169 : scan (hit4) (downCost.drop 4) 2 56170076 12169196 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 56170076 12169196 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 56170076 12169196
    (by decide) (by decide) down4Chunk167 down4Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk170 : scan (hit4) (downCost.drop 3) 3 68339272 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 3 68339272 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 3 68339272 0
    (by decide) (by decide) down4Chunk148 down4Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk171 : scan (hit4) (downCost.drop 14) 2 56929511 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk172 : scan (hit4) (downCost.drop 14) 1 37397558 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk173 : scan (hit4) (downCost.drop 13) 2 56929511 11409761 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 56929511 11409761 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 56929511 11409761
    (by decide) (by decide) down4Chunk171 down4Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk174 : scan (hit4) (downCost.drop 13) 1 37697077 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk175 : scan (hit4) (downCost.drop 12) 2 56929511 11409761 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 56929511 11409761 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 56929511 11409761
    (by decide) (by decide) down4Chunk173 down4Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk176 : scan (hit4) (downCost.drop 12) 1 38188530 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk177 : scan (hit4) (downCost.drop 11) 2 56929511 11409761 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 56929511 11409761 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 56929511 11409761
    (by decide) (by decide) down4Chunk175 down4Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk178 : scan (hit4) (downCost.drop 11) 1 38733866 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk179 : scan (hit4) (downCost.drop 10) 2 56929511 11409761 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 56929511 11409761 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 56929511 11409761
    (by decide) (by decide) down4Chunk177 down4Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk180 : scan (hit4) (downCost.drop 10) 1 38928272 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk181 : scan (hit4) (downCost.drop 9) 2 56929511 11409761 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 56929511 11409761 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 56929511 11409761
    (by decide) (by decide) down4Chunk179 down4Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk182 : scan (hit4) (downCost.drop 9) 1 40001523 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk183 : scan (hit4) (downCost.drop 8) 2 56929511 11409761 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 56929511 11409761 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 56929511 11409761
    (by decide) (by decide) down4Chunk181 down4Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk184 : scan (hit4) (downCost.drop 8) 1 40237459 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk185 : scan (hit4) (downCost.drop 7) 2 56929511 11409761 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 56929511 11409761 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 56929511 11409761
    (by decide) (by decide) down4Chunk183 down4Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk186 : scan (hit4) (downCost.drop 7) 1 40731836 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk187 : scan (hit4) (downCost.drop 6) 2 56929511 11409761 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 56929511 11409761 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 56929511 11409761
    (by decide) (by decide) down4Chunk185 down4Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk188 : scan (hit4) (downCost.drop 6) 1 40990589 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk189 : scan (hit4) (downCost.drop 5) 2 56929511 11409761 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 56929511 11409761 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 56929511 11409761
    (by decide) (by decide) down4Chunk187 down4Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk190 : scan (hit4) (downCost.drop 5) 1 42715090 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk191 : scan (hit4) (downCost.drop 4) 2 56929511 11409761 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 56929511 11409761 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 56929511 11409761
    (by decide) (by decide) down4Chunk189 down4Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk192 : scan (hit4) (downCost.drop 4) 1 44760315 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk193 : scan (hit4) (downCost.drop 3) 2 56929511 11409761 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 56929511 11409761 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 56929511 11409761
    (by decide) (by decide) down4Chunk191 down4Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk194 : scan (hit4) (downCost.drop 2) 3 68339272 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 3 68339272 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 3 68339272 0
    (by decide) (by decide) down4Chunk170 down4Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk195 : scan (hit4) (downCost.drop 14) 2 57324597 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk196 : scan (hit4) (downCost.drop 14) 1 37792644 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk197 : scan (hit4) (downCost.drop 13) 2 57324597 11014675 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 57324597 11014675
    (by decide) (by decide) down4Chunk195 down4Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk198 : scan (hit4) (downCost.drop 13) 1 38092163 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk199 : scan (hit4) (downCost.drop 12) 2 57324597 11014675 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 57324597 11014675
    (by decide) (by decide) down4Chunk197 down4Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk200 : scan (hit4) (downCost.drop 12) 1 38583616 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk201 : scan (hit4) (downCost.drop 11) 2 57324597 11014675 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 57324597 11014675
    (by decide) (by decide) down4Chunk199 down4Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk202 : scan (hit4) (downCost.drop 11) 1 39128952 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk203 : scan (hit4) (downCost.drop 10) 2 57324597 11014675 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 57324597 11014675
    (by decide) (by decide) down4Chunk201 down4Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk204 : scan (hit4) (downCost.drop 10) 1 39323358 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk205 : scan (hit4) (downCost.drop 9) 2 57324597 11014675 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 57324597 11014675
    (by decide) (by decide) down4Chunk203 down4Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk206 : scan (hit4) (downCost.drop 9) 1 40396609 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk207 : scan (hit4) (downCost.drop 8) 2 57324597 11014675 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 57324597 11014675
    (by decide) (by decide) down4Chunk205 down4Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk208 : scan (hit4) (downCost.drop 8) 1 40632545 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk209 : scan (hit4) (downCost.drop 7) 2 57324597 11014675 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 57324597 11014675
    (by decide) (by decide) down4Chunk207 down4Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk210 : scan (hit4) (downCost.drop 7) 1 41126922 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk211 : scan (hit4) (downCost.drop 6) 2 57324597 11014675 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 57324597 11014675
    (by decide) (by decide) down4Chunk209 down4Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk212 : scan (hit4) (downCost.drop 6) 1 41385675 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk213 : scan (hit4) (downCost.drop 5) 2 57324597 11014675 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 57324597 11014675
    (by decide) (by decide) down4Chunk211 down4Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk214 : scan (hit4) (downCost.drop 5) 1 43110176 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk215 : scan (hit4) (downCost.drop 4) 2 57324597 11014675 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 57324597 11014675
    (by decide) (by decide) down4Chunk213 down4Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk216 : scan (hit4) (downCost.drop 4) 1 45155401 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk217 : scan (hit4) (downCost.drop 3) 2 57324597 11014675 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 57324597 11014675
    (by decide) (by decide) down4Chunk215 down4Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk218 : scan (hit4) (downCost.drop 3) 1 45914836 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk219 : scan (hit4) (downCost.drop 2) 2 57324597 11014675 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 57324597 11014675 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 57324597 11014675
    (by decide) (by decide) down4Chunk217 down4Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk220 : scan (hit4) (downCost.drop 1) 3 68339272 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 3 68339272 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 3 68339272 0
    (by decide) (by decide) down4Chunk194 down4Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk221 : scan (hit4) (downCost.drop 14) 2 58146418 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk222 : scan (hit4) (downCost.drop 14) 1 38614465 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk223 : scan (hit4) (downCost.drop 13) 2 58146418 10192854 = false := by
  change scan (hit4) (19531953 :: downCost.drop 14) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 14) 2 58146418 10192854
    (by decide) (by decide) down4Chunk221 down4Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk224 : scan (hit4) (downCost.drop 13) 1 38913984 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk225 : scan (hit4) (downCost.drop 12) 2 58146418 10192854 = false := by
  change scan (hit4) (19232434 :: downCost.drop 13) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 13) 2 58146418 10192854
    (by decide) (by decide) down4Chunk223 down4Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk226 : scan (hit4) (downCost.drop 12) 1 39405437 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk227 : scan (hit4) (downCost.drop 11) 2 58146418 10192854 = false := by
  change scan (hit4) (18740981 :: downCost.drop 12) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 12) 2 58146418 10192854
    (by decide) (by decide) down4Chunk225 down4Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk228 : scan (hit4) (downCost.drop 11) 1 39950773 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk229 : scan (hit4) (downCost.drop 10) 2 58146418 10192854 = false := by
  change scan (hit4) (18195645 :: downCost.drop 11) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 11) 2 58146418 10192854
    (by decide) (by decide) down4Chunk227 down4Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk230 : scan (hit4) (downCost.drop 10) 1 40145179 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk231 : scan (hit4) (downCost.drop 9) 2 58146418 10192854 = false := by
  change scan (hit4) (18001239 :: downCost.drop 10) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 10) 2 58146418 10192854
    (by decide) (by decide) down4Chunk229 down4Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk232 : scan (hit4) (downCost.drop 9) 1 41218430 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk233 : scan (hit4) (downCost.drop 8) 2 58146418 10192854 = false := by
  change scan (hit4) (16927988 :: downCost.drop 9) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 9) 2 58146418 10192854
    (by decide) (by decide) down4Chunk231 down4Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk234 : scan (hit4) (downCost.drop 8) 1 41454366 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk235 : scan (hit4) (downCost.drop 7) 2 58146418 10192854 = false := by
  change scan (hit4) (16692052 :: downCost.drop 8) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 8) 2 58146418 10192854
    (by decide) (by decide) down4Chunk233 down4Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk236 : scan (hit4) (downCost.drop 7) 1 41948743 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk237 : scan (hit4) (downCost.drop 6) 2 58146418 10192854 = false := by
  change scan (hit4) (16197675 :: downCost.drop 7) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 7) 2 58146418 10192854
    (by decide) (by decide) down4Chunk235 down4Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk238 : scan (hit4) (downCost.drop 6) 1 42207496 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk239 : scan (hit4) (downCost.drop 5) 2 58146418 10192854 = false := by
  change scan (hit4) (15938922 :: downCost.drop 6) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 6) 2 58146418 10192854
    (by decide) (by decide) down4Chunk237 down4Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk240 : scan (hit4) (downCost.drop 5) 1 43931997 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk241 : scan (hit4) (downCost.drop 4) 2 58146418 10192854 = false := by
  change scan (hit4) (14214421 :: downCost.drop 5) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 5) 2 58146418 10192854
    (by decide) (by decide) down4Chunk239 down4Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk242 : scan (hit4) (downCost.drop 4) 1 45977222 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk243 : scan (hit4) (downCost.drop 3) 2 58146418 10192854 = false := by
  change scan (hit4) (12169196 :: downCost.drop 4) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 4) 2 58146418 10192854
    (by decide) (by decide) down4Chunk241 down4Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk244 : scan (hit4) (downCost.drop 3) 1 46736657 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk245 : scan (hit4) (downCost.drop 2) 2 58146418 10192854 = false := by
  change scan (hit4) (11409761 :: downCost.drop 3) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 3) 2 58146418 10192854
    (by decide) (by decide) down4Chunk243 down4Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk246 : scan (hit4) (downCost.drop 2) 1 47131743 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk247 : scan (hit4) (downCost.drop 1) 2 58146418 10192854 = false := by
  change scan (hit4) (11014675 :: downCost.drop 2) 2 58146418 10192854 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 2) 2 58146418 10192854
    (by decide) (by decide) down4Chunk245 down4Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 68339272 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 1) 3 68339272 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 1) 3 68339272 0
    (by decide) (by decide) down4Chunk220 down4Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 243357760 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 243357760 86389921 3 4 32617290 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([10192854,11014675,11409761] : List ℕ).toFinset downCost.toFinset 3 11409761 32617290
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2057329,3505246,4252781,8235293] : List ℕ).toFinset upCost.toFinset 4 8235293 18050649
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := SparseExchangePoints.answer
