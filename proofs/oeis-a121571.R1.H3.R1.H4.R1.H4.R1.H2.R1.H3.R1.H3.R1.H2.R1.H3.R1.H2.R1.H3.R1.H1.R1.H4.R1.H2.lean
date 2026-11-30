import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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



private def downCost : List ℕ := [8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 247478876+82268805 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 28932444 then (if q < 23562118 then (if q < 21251683 then (if q < 20068619 then (if q < 19504818 then (if q < 19267622 then (if q < 19164512 then (if q < 19121413 then (if q < 19113625 then (if q < 19099330 then (q == 19092748) else (q == 19099330)) else (if q < 19121162 then (q == 19113625) else (q == 19121162))) else (if q < 19152223 then (if q < 19123558 then (q == 19121413) else (q == 19123558)) else (if q < 19155043 then (q == 19152223) else (q == 19155043)))) else (if q < 19195322 then (if q < 19167874 then (if q < 19164933 then (q == 19164512) else (q == 19164933)) else (if q < 19185208 then (q == 19167874) else (q == 19185208))) else (if q < 19240440 then (if q < 19195712 then (q == 19195322) else (q == 19195712)) else (if q < 19260041 then (q == 19240440) else (if q < 19265012 then (q == 19260041) else (q == 19265012)))))) else (if q < 19385638 then (if q < 19347550 then (if q < 19295791 then (if q < 19276321 then (q == 19267622) else (q == 19276321)) else (if q < 19338673 then (q == 19295791) else (q == 19338673))) else (if q < 19351145 then (if q < 19349874 then (q == 19347550) else (q == 19349874)) else (if q < 19380684 then (q == 19351145) else (q == 19380684)))) else (if q < 19429786 then (if q < 19411284 then (if q < 19386015 then (q == 19385638) else (q == 19386015)) else (if q < 19414680 then (q == 19411284) else (q == 19414680))) else (if q < 19460579 then (if q < 19457779 then (q == 19429786) else (q == 19457779)) else (if q < 19491389 then (q == 19460579) else (if q < 19501015 then (q == 19491389) else (q == 19501015))))))) else (if q < 19789782 then (if q < 19632896 then (if q < 19539103 then (if q < 19521253 then (if q < 19513716 then (q == 19504818) else (q == 19513716)) else (if q < 19529865 then (q == 19521253) else (q == 19529865))) else (if q < 19608514 then (if q < 19590572 then (q == 19539103) else (q == 19590572)) else (if q < 19613388 then (q == 19608514) else (q == 19613388)))) else (if q < 19722822 then (if q < 19658283 then (if q < 19643141 then (q == 19632896) else (q == 19643141)) else (if q < 19693400 then (q == 19658283) else (q == 19693400))) else (if q < 19753632 then (if q < 19730849 then (q == 19722822) else (q == 19730849)) else (if q < 19753846 then (q == 19753632) else (if q < 19779115 then (q == 19753846) else (q == 19779115)))))) else (if q < 19942857 then (if q < 19846865 then (if q < 19840283 then (if q < 19802613 then (q == 19789782) else (q == 19802613)) else (if q < 19846813 then (q == 19840283) else (q == 19846813))) else (if q < 19912047 then (if q < 19871093 then (q == 19846865) else (q == 19871093)) else (if q < 19915154 then (q == 19912047) else (q == 19915154)))) else (if q < 20016089 then (if q < 19958253 then (if q < 19943247 then (q == 19942857) else (q == 19943247)) else (if q < 19966037 then (q == 19958253) else (q == 19966037))) else (if q < 20041358 then (if q < 20023856 then (q == 20016089) else (q == 20023856)) else (if q < 20043326 then (q == 20041358) else (if q < 20043968 then (q == 20043326) else (q == 20043968)))))))) else (if q < 20705788 then (if q < 20459385 then (if q < 20275812 then (if q < 20166378 then (if q < 20133550 then (if q < 20111718 then (q == 20068619) else (q == 20111718)) else (if q < 20153937 then (q == 20133550) else (q == 20153937))) else (if q < 20205314 then (if q < 20177321 then (q == 20166378) else (q == 20177321)) else (if q < 20254320 then (q == 20205314) else (q == 20254320)))) else (if q < 20360923 then (if q < 20306622 then (if q < 20277400 then (q == 20275812) else (q == 20277400)) else (if q < 20350683 then (q == 20306622) else (q == 20350683))) else (if q < 20374499 then (if q < 20363533 then (q == 20360923) else (q == 20363533)) else (if q < 20382398 then (q == 20374499) else (if q < 20407785 then (q == 20382398) else (q == 20407785)))))) else (if q < 20533641 then (if q < 20477327 then (if q < 20470357 then (if q < 20459896 then (q == 20459385) else (q == 20459896)) else (if q < 20472967 then (q == 20470357) else (q == 20472967))) else (if q < 20503777 then (if q < 20501167 then (q == 20477327) else (q == 20501167)) else (if q < 20504148 then (q == 20503777) else (q == 20504148)))) else (if q < 20600140 then (if q < 20569330 then (if q < 20569079 then (q == 20533641) else (q == 20569079)) else (if q < 20594348 then (q == 20569330) else (q == 20594348))) else (if q < 20612850 then (if q < 20602960 then (q == 20600140) else (q == 20602960)) else (if q < 20617164 then (q == 20612850) else (if q < 20630792 then (q == 20617164) else (q == 20630792))))))) else (if q < 20987020 then (if q < 20833555 then (if q < 20757408 then (if q < 20726598 then (if q < 20712929 then (q == 20705788) else (q == 20712929)) else (if q < 20730871 then (q == 20726598) else (q == 20730871))) else (if q < 20766234 then (if q < 20763624 then (q == 20757408) else (q == 20763624)) else (if q < 20791503 then (q == 20766234) else (q == 20791503)))) else (if q < 20862597 then (if q < 20859201 then (if q < 20841092 then (q == 20833555) else (q == 20841092)) else (if q < 20859253 then (q == 20859201) else (q == 20859253))) else (if q < 20950305 then (if q < 20901472 then (q == 20862597) else (q == 20901472)) else (if q < 20952735 then (q == 20950305) else (if q < 20969170 then (q == 20952735) else (q == 20969170)))))) else (if q < 21106200 then (if q < 21027594 then (if q < 21013332 then (if q < 20994557 then (q == 20987020) else (q == 20994557)) else (if q < 21019865 then (q == 21013332) else (q == 21019865))) else (if q < 21059739 then (if q < 21056431 then (q == 21027594) else (q == 21056431)) else (if q < 21090549 then (q == 21059739) else (if q < 21098218 then (q == 21090549) else (q == 21098218))))) else (if q < 21166325 then (if q < 21137028 then (if q < 21122034 then (q == 21106200) else (q == 21122034)) else (if q < 21163715 then (q == 21137028) else (q == 21163715))) else (if q < 21178766 then (if q < 21167838 then (q == 21166325) else (q == 21167838)) else (if q < 21207431 then (q == 21178766) else (if q < 21227032 then (q == 21207431) else (q == 21227032))))))))) else (if q < 22461249 then (if q < 21838084 then (if q < 21581467 then (if q < 21378275 then (if q < 21347675 then (if q < 21316865 then (if q < 21288200 then (q == 21251683) else (q == 21288200)) else (if q < 21319010 then (q == 21316865) else (q == 21319010))) else (if q < 21363071 then (if q < 21353006 then (q == 21347675) else (q == 21353006)) else (if q < 21366666 then (q == 21363071) else (q == 21366666)))) else (if q < 21489275 then (if q < 21471773 then (if q < 21430295 then (q == 21378275) else (q == 21430295)) else (if q < 21476100 then (q == 21471773) else (q == 21476100))) else (if q < 21506910 then (if q < 21496856 then (q == 21489275) else (q == 21496856)) else (if q < 21516536 then (q == 21506910) else (if q < 21581090 then (q == 21516536) else (q == 21581090)))))) else (if q < 21725317 then (if q < 21625238 then (if q < 21606736 then (if q < 21588627 then (q == 21581467) else (q == 21588627)) else (if q < 21610132 then (q == 21606736) else (q == 21610132))) else (if q < 21697840 then (if q < 21697197 then (q == 21625238) else (q == 21697197)) else (if q < 21716705 then (q == 21697840) else (q == 21716705)))) else (if q < 21803966 then (if q < 21742092 then (if q < 21734555 then (q == 21725317) else (q == 21734555)) else (if q < 21769367 then (q == 21742092) else (q == 21769367))) else (if q < 21807274 then (if q < 21806631 then (q == 21803966) else (q == 21806631)) else (if q < 21808840 then (q == 21807274) else (if q < 21837441 then (q == 21808840) else (q == 21837441))))))) else (if q < 22127777 then (if q < 22006945 then (if q < 21918274 then (if q < 21882145 then (if q < 21853480 then (q == 21838084) else (q == 21853480)) else (if q < 21913860 then (q == 21882145) else (q == 21913860))) else (if q < 21949084 then (if q < 21925244 then (q == 21918274) else (q == 21925244)) else (if q < 21981558 then (q == 21949084) else (q == 21981558)))) else (if q < 22099898 then (if q < 22065081 then (if q < 22035610 then (q == 22006945) else (q == 22035610)) else (if q < 22078709 then (q == 22065081) else (q == 22078709))) else (if q < 22110606 then (if q < 22100541 then (q == 22099898) else (q == 22100541)) else (if q < 22114201 then (q == 22110606) else (if q < 22125167 then (q == 22114201) else (q == 22125167)))))) else (if q < 22236810 then (if q < 22205325 then (if q < 22174515 then (if q < 22135689 then (q == 22127777) else (q == 22135689)) else (if q < 22178788 then (q == 22174515) else (q == 22178788))) else (if q < 22221311 then (if q < 22211541 then (q == 22205325) else (q == 22211541)) else (if q < 22223635 then (q == 22221311) else (q == 22223635)))) else (if q < 22264071 then (if q < 22244391 then (if q < 22239420 then (q == 22236810) else (q == 22239420)) else (if q < 22254445 then (q == 22244391) else (q == 22254445))) else (if q < 22374776 then (if q < 22349389 then (q == 22264071) else (q == 22349389)) else (if q < 22444732 then (q == 22374776) else (if q < 22447342 then (q == 22444732) else (q == 22447342)))))))) else (if q < 22878212 then (if q < 22693436 then (if q < 22569951 then (if q < 22500632 then (if q < 22475511 then (if q < 22467782 then (q == 22461249) else (q == 22467782)) else (if q < 22483554 then (q == 22475511) else (q == 22483554))) else (if q < 22554166 then (if q < 22516902 then (q == 22500632) else (q == 22516902)) else (if q < 22556776 then (q == 22554166) else (q == 22556776)))) else (if q < 22601015 then (if q < 22584976 then (if q < 22584945 then (q == 22569951) else (q == 22584945)) else (if q < 22587586 then (q == 22584976) else (q == 22587586))) else (if q < 22615755 then (if q < 22611632 then (q == 22601015) else (q == 22611632)) else (if q < 22637019 then (q == 22615755) else (if q < 22672779 then (q == 22637019) else (q == 22672779)))))) else (if q < 22819019 then (if q < 22754480 then (if q < 22709585 then (if q < 22700973 then (q == 22693436) else (q == 22700973)) else (if q < 22729093 then (q == 22709585) else (q == 22729093))) else (if q < 22810407 then (if q < 22802870 then (q == 22754480) else (q == 22802870)) else (if q < 22812616 then (q == 22810407) else (q == 22812616)))) else (if q < 22841217 then (if q < 22826244 then (if q < 22826192 then (q == 22819019) else (q == 22826192)) else (if q < 22833680 then (q == 22826244) else (q == 22833680))) else (if q < 22849829 then (if q < 22847433 then (q == 22841217) else (q == 22847433)) else (if q < 22850043 then (q == 22849829) else (if q < 22875312 then (q == 22850043) else (q == 22875312))))))) else (if q < 23247524 then (if q < 23112286 then (if q < 22952860 then (if q < 22922050 then (if q < 22903481 then (q == 22878212) else (q == 22903481)) else (if q < 22926323 then (q == 22922050) else (q == 22926323))) else (if q < 23096137 then (if q < 23036544 then (q == 22952860) else (q == 23036544)) else (if q < 23103674 then (q == 23096137) else (q == 23103674)))) else (if q < 23208784 then (if q < 23145757 then (if q < 23137555 then (q == 23112286) else (q == 23137555)) else (if q < 23190009 then (q == 23145757) else (q == 23190009))) else (if q < 23223046 then (if q < 23215317 then (q == 23208784) else (q == 23215317)) else (if q < 23231089 then (q == 23223046) else (if q < 23233699 then (q == 23231089) else (q == 23233699)))))) else (if q < 23363290 then (if q < 23330062 then (if q < 23255191 then (if q < 23250134 then (q == 23247524) else (q == 23250134)) else (if q < 23286001 then (q == 23255191) else (q == 23286001))) else (if q < 23333657 then (if q < 23332480 then (q == 23330062) else (q == 23332480)) else (if q < 23359167 then (q == 23333657) else (if q < 23361777 then (q == 23359167) else (q == 23361777))))) else (if q < 23457120 then (if q < 23387164 then (if q < 23384554 then (q == 23363290) else (q == 23384554)) else (if q < 23443091 then (q == 23387164) else (q == 23443091))) else (if q < 23483527 then (if q < 23473901 then (q == 23457120) else (q == 23473901)) else (if q < 23487330 then (q == 23483527) else (if q < 23548458 then (q == 23487330) else (q == 23548458)))))))))) else (if q < 26018247 then (if q < 24786010 then (if q < 24148890 then (if q < 23892649 then (if q < 23671552 then (if q < 23583606 then (if q < 23573084 then (if q < 23566554 then (q == 23562118) else (q == 23566554)) else (if q < 23573727 then (q == 23573084) else (q == 23573727))) else (if q < 23625747 then (if q < 23597364 then (q == 23583606) else (q == 23597364)) else (if q < 23640795 then (q == 23625747) else (q == 23640795)))) else (if q < 23736358 then (if q < 23702362 then (if q < 23692308 then (q == 23671552) else (q == 23692308)) else (if q < 23713361 then (q == 23702362) else (q == 23713361))) else (if q < 23822795 then (if q < 23820471 then (q == 23736358) else (q == 23820471)) else (if q < 23853605 then (q == 23822795) else (if q < 23859821 then (q == 23853605) else (q == 23859821)))))) else (if q < 24020025 then (if q < 23964819 then (if q < 23910591 then (if q < 23897760 then (q == 23892649) else (q == 23897760)) else (if q < 23948549 then (q == 23910591) else (q == 23948549))) else (if q < 23997669 then (if q < 23973936 then (q == 23964819) else (q == 23973936)) else (if q < 24002083 then (q == 23997669) else (q == 24002083)))) else (if q < 24050835 then (if q < 24032893 then (if q < 24025838 then (q == 24020025) else (q == 24025838)) else (if q < 24048932 then (q == 24032893) else (q == 24048932))) else (if q < 24077597 then (if q < 24051225 then (q == 24050835) else (q == 24051225)) else (if q < 24081192 then (q == 24077597) else (if q < 24116062 then (q == 24081192) else (q == 24116062))))))) else (if q < 24452869 then (if q < 24289134 then (if q < 24231062 then (if q < 24202397 then (if q < 24190626 then (q == 24148890) else (q == 24190626)) else (if q < 24221436 then (q == 24202397) else (q == 24221436))) else (if q < 24258324 then (if q < 24236832 then (q == 24231062) else (q == 24236832)) else (if q < 24259912 then (q == 24258324) else (q == 24259912)))) else (if q < 24323229 then (if q < 24313292 then (if q < 24295350 then (q == 24289134) else (q == 24295350)) else (if q < 24320619 then (q == 24313292) else (q == 24320619))) else (if q < 24343435 then (if q < 24331141 then (q == 24323229) else (q == 24331141)) else (if q < 24346045 then (q == 24343435) else (if q < 24390297 then (q == 24346045) else (q == 24390297)))))) else (if q < 24585472 then (if q < 24486289 then (if q < 24483679 then (if q < 24455479 then (q == 24452869) else (q == 24455479)) else (if q < 24483893 then (q == 24483679) else (q == 24483893))) else (if q < 24567363 then (if q < 24551591 then (q == 24486289) else (q == 24551591)) else (if q < 24568006 then (q == 24567363) else (q == 24568006)))) else (if q < 24696084 then (if q < 24679006 then (if q < 24676576 then (q == 24585472) else (q == 24676576)) else (if q < 24695441 then (q == 24679006) else (q == 24695441))) else (if q < 24721471 then (if q < 24720828 then (q == 24696084) else (q == 24720828)) else (if q < 24746136 then (q == 24721471) else (if q < 24748746 then (q == 24746136) else (q == 24748746)))))))) else (if q < 25455653 then (if q < 25203014 then (if q < 25014471 then (if q < 24905037 then (if q < 24832471 then (if q < 24816820 then (q == 24786010) else (q == 24816820)) else (if q < 24896425 then (q == 24832471) else (q == 24896425))) else (if q < 24984367 then (if q < 24935247 then (q == 24905037) else (q == 24935247)) else (if q < 25005859 then (q == 24984367) else (q == 25005859)))) else (if q < 25088712 then (if q < 25045281 then (if q < 25036669 then (q == 25014471) else (q == 25036669)) else (if q < 25079277 then (q == 25045281) else (q == 25079277))) else (if q < 25104546 then (if q < 25093580 then (q == 25088712) else (q == 25093580)) else (if q < 25137832 then (q == 25104546) else (if q < 25161278 then (q == 25137832) else (q == 25161278)))))) else (if q < 25317508 then (if q < 25301522 then (if q < 25270712 then (if q < 25233824 then (q == 25203014) else (q == 25233824)) else (if q < 25299126 then (q == 25270712) else (q == 25299126))) else (if q < 25314898 then (if q < 25307738 then (q == 25301522) else (q == 25307738)) else (if q < 25315409 then (q == 25314898) else (q == 25315409)))) else (if q < 25358508 then (if q < 25335010 then (if q < 25333007 then (q == 25317508) else (q == 25333007)) else (if q < 25345677 then (q == 25335010) else (q == 25345677))) else (if q < 25424843 then (if q < 25424111 then (q == 25358508) else (q == 25424111)) else (if q < 25442976 then (q == 25424843) else (if q < 25445586 then (q == 25442976) else (q == 25445586))))))) else (if q < 25682782 then (if q < 25533545 then (if q < 25496281 then (if q < 25468363 then (if q < 25467942 then (q == 25455653) else (q == 25467942)) else (if q < 25470973 then (q == 25468363) else (q == 25470973))) else (if q < 25499142 then (if q < 25498752 then (q == 25496281) else (q == 25498752)) else (if q < 25529109 then (q == 25499142) else (q == 25529109)))) else (if q < 25571139 then (if q < 25563979 then (if q < 25563602 then (q == 25533545) else (q == 25563602)) else (if q < 25564355 then (q == 25563979) else (q == 25564355))) else (if q < 25638543 then (if q < 25579751 then (q == 25571139) else (q == 25579751)) else (if q < 25669353 then (q == 25638543) else (if q < 25680352 then (q == 25669353) else (q == 25680352)))))) else (if q < 25791352 then (if q < 25724604 then (if q < 25717067 then (if q < 25707829 then (q == 25682782) else (q == 25707829)) else (if q < 25718110 then (q == 25717067) else (q == 25718110))) else (if q < 25761209 then (if q < 25733216 then (q == 25724604) else (q == 25733216)) else (if q < 25786478 then (q == 25761209) else (if q < 25789786 then (q == 25786478) else (q == 25789786))))) else (if q < 25900786 then (if q < 25826812 then (if q < 25820596 then (q == 25791352) else (q == 25820596)) else (if q < 25836247 then (q == 25826812) else (q == 25836247))) else (if q < 25931596 then (if q < 25908813 then (q == 25900786) else (q == 25908813)) else (if q < 25931810 then (q == 25931596) else (if q < 26015923 then (q == 25931810) else (q == 26015923))))))))) else (if q < 27274729 then (if q < 26650931 then (if q < 26427244 then (if q < 26203823 then (if q < 26093212 then (if q < 26082545 then (if q < 26049057 then (q == 26018247) else (q == 26049057)) else (if q < 26083053 then (q == 26082545) else (q == 26083053))) else (if q < 26169388 then (if q < 26106043 then (q == 26093212) else (q == 26106043)) else (if q < 26194053 then (q == 26169388) else (q == 26194053)))) else (if q < 26246677 then (if q < 26226903 then (if q < 26215477 then (q == 26203823) else (q == 26215477)) else (if q < 26246287 then (q == 26226903) else (q == 26246287))) else (if q < 26327286 then (if q < 26311514 then (q == 26246677) else (q == 26311514)) else (if q < 26347398 then (q == 26327286) else (if q < 26357288 then (q == 26347398) else (q == 26357288)))))) else (if q < 26538887 then (if q < 26457367 then (if q < 26432284 then (if q < 26429854 then (q == 26427244) else (q == 26429854)) else (if q < 26455364 then (q == 26432284) else (q == 26455364))) else (if q < 26508744 then (if q < 26480751 then (q == 26457367) else (q == 26480751)) else (if q < 26536678 then (q == 26508744) else (q == 26536678)))) else (if q < 26567488 then (if q < 26541497 then (if q < 26539288 then (q == 26538887) else (q == 26539288)) else (if q < 26552463 then (q == 26541497) else (q == 26552463))) else (if q < 26583527 then (if q < 26570098 then (q == 26567488) else (q == 26570098)) else (if q < 26585749 then (q == 26583527) else (if q < 26648321 then (q == 26585749) else (q == 26648321))))))) else (if q < 26951358 then (if q < 26832555 then (if q < 26762815 then (if q < 26681741 then (if q < 26679131 then (q == 26650931) else (q == 26679131)) else (if q < 26736992 then (q == 26681741) else (q == 26736992))) else (if q < 26780757 then (if q < 26763326 then (q == 26762815) else (q == 26763326)) else (if q < 26829945 then (q == 26780757) else (q == 26829945)))) else (if q < 26908835 then (if q < 26872760 then (if q < 26872028 then (q == 26832555) else (q == 26872028)) else (if q < 26903570 then (q == 26872760) else (q == 26903570))) else (if q < 26934222 then (if q < 26916280 then (q == 26908835) else (q == 26916280)) else (if q < 26941588 then (q == 26934222) else (if q < 26944198 then (q == 26941588) else (q == 26944198)))))) else (if q < 27172521 then (if q < 27094933 then (if q < 27012272 then (if q < 26981462 then (q == 26951358) else (q == 26981462)) else (if q < 27019056 then (q == 27012272) else (q == 27019056))) else (if q < 27128269 then (if q < 27104823 then (q == 27094933) else (q == 27104823)) else (if q < 27166027 then (q == 27128269) else (q == 27166027)))) else (if q < 27205558 then (if q < 27191296 then (if q < 27177389 then (q == 27172521) else (q == 27177389)) else (if q < 27204902 then (q == 27191296) else (q == 27204902))) else (if q < 27216211 then (if q < 27213601 then (q == 27205558) else (q == 27213601)) else (if q < 27237703 then (q == 27216211) else (if q < 27268513 then (q == 27237703) else (q == 27268513)))))))) else (if q < 28015405 then (if q < 27608259 then (if q < 27439632 then (if q < 27317633 then (if q < 27299998 then (if q < 27286823 then (q == 27274729) else (q == 27286823)) else (if q < 27314992 then (q == 27299998) else (q == 27314992))) else (if q < 27367066 then (if q < 27345802 then (q == 27317633) else (q == 27345802)) else (if q < 27369676 then (q == 27367066) else (q == 27369676)))) else (if q < 27530970 then (if q < 27510861 then (if q < 27469755 then (q == 27439632) else (q == 27469755)) else (if q < 27530462 then (q == 27510861) else (q == 27530462))) else (if q < 27549066 then (if q < 27546742 then (q == 27530970) else (q == 27546742)) else (if q < 27579876 then (q == 27549066) else (if q < 27580090 then (q == 27579876) else (q == 27580090)))))) else (if q < 27842333 then (if q < 27681705 then (if q < 27651105 then (if q < 27620295 then (q == 27608259) else (q == 27620295)) else (if q < 27674820 then (q == 27651105) else (q == 27674820))) else (if q < 27766591 then (if q < 27700207 then (q == 27681705) else (q == 27700207)) else (if q < 27775203 then (q == 27766591) else (q == 27775203)))) else (if q < 27920056 then (if q < 27875804 then (if q < 27875161 then (q == 27842333) else (q == 27875161)) else (if q < 27913562 then (q == 27875804) else (q == 27913562))) else (if q < 27963746 then (if q < 27928668 then (q == 27920056) else (q == 27928668)) else (if q < 27984595 then (q == 27963746) else (if q < 27985238 then (q == 27984595) else (q == 27985238))))))) else (if q < 28431207 then (if q < 28277862 then (if q < 28184909 then (if q < 28031444 then (if q < 28016048 then (q == 28015405) else (q == 28016048)) else (if q < 28117211 then (q == 28031444) else (q == 28117211))) else (if q < 28217290 then (if q < 28185575 then (q == 28184909) else (q == 28185575)) else (if q < 28228674 then (q == 28217290) else (q == 28228674)))) else (if q < 28314389 then (if q < 28294277 then (if q < 28278505 then (q == 28277862) else (q == 28278505)) else (if q < 28313653 then (q == 28294277) else (q == 28313653))) else (if q < 28382139 then (if q < 28339040 then (q == 28314389) else (q == 28339040)) else (if q < 28399275 then (q == 28382139) else (if q < 28422355 then (q == 28399275) else (q == 28422355)))))) else (if q < 28703983 then (if q < 28552740 then (if q < 28542850 then (if q < 28447742 then (q == 28431207) else (q == 28447742)) else (if q < 28550518 then (q == 28542850) else (q == 28550518))) else (if q < 28625306 then (if q < 28622696 then (q == 28552740) else (q == 28622696)) else (if q < 28652819 then (q == 28625306) else (if q < 28661518 then (q == 28652819) else (q == 28661518))))) else (if q < 28765550 then (if q < 28734740 then (if q < 28732130 then (q == 28703983) else (q == 28732130)) else (if q < 28762940 then (q == 28734740) else (q == 28762940))) else (if q < 28804062 then (if q < 28778979 then (q == 28765550) else (q == 28778979)) else (if q < 28814983 then (q == 28804062) else (if q < 28887549 then (q == 28814983) else (q == 28887549))))))))))) else (if q < 37323697 then (if q < 32985171 then (if q < 30789719 then (if q < 29809324 then (if q < 29450875 then (if q < 29129674 then (if q < 29027793 then (if q < 28996983 then (if q < 28976209 then (q == 28932444) else (q == 28976209)) else (if q < 29025397 then (q == 28996983) else (q == 29025397))) else (if q < 29061924 then (if q < 29028007 then (q == 29027793) else (q == 29028007)) else (if q < 29129622 then (q == 29061924) else (q == 29129622)))) else (if q < 29300020 then (if q < 29290250 then (if q < 29178742 then (q == 29129674) else (q == 29178742)) else (if q < 29297410 then (q == 29290250) else (q == 29297410))) else (if q < 29409053 then (if q < 29406623 then (q == 29300020) else (q == 29406623)) else (if q < 29411663 then (q == 29409053) else (if q < 29436746 then (q == 29411663) else (q == 29436746)))))) else (if q < 29635084 then (if q < 29553564 then (if q < 29516057 then (if q < 29453485 then (q == 29450875) else (q == 29453485)) else (if q < 29546867 then (q == 29516057) else (q == 29546867))) else (if q < 29565128 then (if q < 29562518 then (q == 29553564) else (q == 29562518)) else (if q < 29633492 then (q == 29565128) else (q == 29633492)))) else (if q < 29744518 then (if q < 29665207 then (if q < 29637087 then (q == 29635084) else (q == 29637087)) else (if q < 29742194 then (q == 29665207) else (q == 29742194))) else (if q < 29775328 then (if q < 29746521 then (q == 29744518) else (q == 29746521)) else (if q < 29777331 then (q == 29775328) else (if q < 29786957 then (q == 29777331) else (q == 29786957))))))) else (if q < 30301099 then (if q < 30075724 then (if q < 30037785 then (if q < 29895659 then (if q < 29877157 then (q == 29809324) else (q == 29877157)) else (if q < 29998435 then (q == 29895659) else (q == 29998435))) else (if q < 30047555 then (if q < 30039788 then (q == 30037785) else (q == 30039788)) else (if q < 30065057 then (q == 30047555) else (q == 30065057)))) else (if q < 30197989 then (if q < 30151900 then (if q < 30088555 then (q == 30075724) else (q == 30088555)) else (if q < 30184281 then (q == 30151900) else (q == 30184281))) else (if q < 30228799 then (if q < 30201020 then (q == 30197989) else (q == 30201020)) else (if q < 30229189 then (q == 30228799) else (if q < 30251979 then (q == 30229189) else (q == 30251979)))))) else (if q < 30509841 then (if q < 30398198 then (if q < 30381027 then (if q < 30309798 then (q == 30301099) else (q == 30309798)) else (if q < 30384622 then (q == 30381027) else (q == 30384622))) else (if q < 30491256 then (if q < 30463263 then (q == 30398198) else (q == 30463263)) else (if q < 30494056 then (q == 30491256) else (q == 30494056)))) else (if q < 30649475 then (if q < 30534492 then (if q < 30524866 then (q == 30509841) else (q == 30524866)) else (if q < 30626659 then (q == 30534492) else (q == 30626659))) else (if q < 30745970 then (if q < 30745327 then (q == 30649475) else (q == 30745327)) else (if q < 30758909 then (q == 30745970) else (if q < 30787323 then (q == 30758909) else (q == 30787323)))))))) else (if q < 31896074 then (if q < 31495472 then (if q < 31077445 then (if q < 30963974 then (if q < 30898792 then (if q < 30854540 then (q == 30789719) else (q == 30854540)) else (if q < 30899435 then (q == 30898792) else (q == 30899435))) else (if q < 30999514 then (if q < 30994784 then (q == 30963974) else (q == 30994784)) else (if q < 31052176 then (q == 30999514) else (q == 31052176)))) else (if q < 31397010 then (if q < 31187414 then (if q < 31145733 then (q == 31077445) else (q == 31145733)) else (if q < 31257241 then (q == 31187414) else (q == 31257241))) else (if q < 31410586 then (if q < 31407976 then (q == 31397010) else (q == 31407976)) else (if q < 31492862 then (q == 31410586) else (if q < 31493373 then (q == 31492862) else (q == 31493373)))))) else (if q < 31633617 then (if q < 31537254 then (if q < 31512974 then (if q < 31506444 then (q == 31495472) else (q == 31506444)) else (if q < 31520555 then (q == 31512974) else (q == 31520555))) else (if q < 31602807 then (if q < 31602075 then (q == 31537254) else (q == 31602075)) else (if q < 31632198 then (q == 31602807) else (q == 31632198)))) else (if q < 31742319 then (if q < 31648937 then (if q < 31646327 then (q == 31633617) else (q == 31646327)) else (if q < 31711509 then (q == 31648937) else (q == 31711509))) else (if q < 31757715 then (if q < 31749016 then (q == 31742319) else (q == 31749016)) else (if q < 31799711 then (q == 31757715) else (if q < 31832539 then (q == 31799711) else (q == 31832539))))))) else (if q < 32507253 then (if q < 32158121 then (if q < 31983782 then (if q < 31941973 then (if q < 31911180 then (q == 31896074) else (q == 31911180)) else (if q < 31972783 then (q == 31941973) else (q == 31972783))) else (if q < 32093216 then (if q < 32004776 then (q == 31983782) else (q == 32004776)) else (if q < 32124026 then (q == 32093216) else (q == 32124026)))) else (if q < 32268090 then (if q < 32235240 then (if q < 32199802 then (q == 32158121) else (q == 32199802)) else (if q < 32260509 then (q == 32235240) else (q == 32260509))) else (if q < 32386483 then (if q < 32276789 then (q == 32268090) else (q == 32276789)) else (if q < 32430254 then (q == 32386483) else (if q < 32505250 then (q == 32430254) else (q == 32505250)))))) else (if q < 32725900 then (if q < 32593650 then (if q < 32530333 then (if q < 32525362 then (q == 32507253) else (q == 32525362)) else (if q < 32532943 then (q == 32530333) else (q == 32532943))) else (if q < 32635331 then (if q < 32616466 then (q == 32593650) else (q == 32616466)) else (if q < 32658715 then (q == 32635331) else (if q < 32660718 then (q == 32658715) else (q == 32660718))))) else (if q < 32844927 then (if q < 32756710 then (if q < 32733284 then (q == 32725900) else (q == 32733284)) else (if q < 32842718 then (q == 32756710) else (q == 32842718))) else (if q < 32873528 then (if q < 32855893 then (q == 32844927) else (q == 32855893)) else (if q < 32954361 then (q == 32873528) else (if q < 32958721 then (q == 32954361) else (q == 32958721))))))))) else (if q < 35068980 then (if q < 34166793 then (if q < 33519641 then (if q < 33272897 then (if q < 33135985 then (if q < 33044436 then (if q < 33019167 then (q == 32985171) else (q == 33019167)) else (if q < 33112186 then (q == 33044436) else (q == 33112186))) else (if q < 33247628 then (if q < 33161254 then (q == 33135985) else (q == 33161254)) else (if q < 33254788 then (q == 33247628) else (q == 33254788)))) else (if q < 33408253 then (if q < 33364001 then (if q < 33280478 then (q == 33272897) else (q == 33280478)) else (if q < 33382866 then (q == 33364001) else (q == 33382866))) else (if q < 33473435 then (if q < 33431699 then (q == 33408253) else (q == 33431699)) else (if q < 33480819 then (q == 33473435) else (if q < 33504245 then (q == 33480819) else (q == 33504245)))))) else (if q < 33673106 then (if q < 33603428 then (if q < 33571943 then (if q < 33541133 then (q == 33519641) else (q == 33541133)) else (if q < 33590253 then (q == 33571943) else (q == 33590253))) else (if q < 33621063 then (if q < 33606038 then (q == 33603428) else (q == 33606038)) else (if q < 33647719 then (q == 33621063) else (q == 33647719)))) else (if q < 33834400 then (if q < 33724706 then (if q < 33716007 then (q == 33673106) else (q == 33716007)) else (if q < 33766702 then (q == 33724706) else (q == 33766702))) else (if q < 33878171 then (if q < 33859669 then (q == 33834400) else (q == 33859669)) else (if q < 33883520 then (q == 33878171) else (if q < 33978250 then (q == 33883520) else (q == 33978250))))))) else (if q < 34625706 then (if q < 34395254 then (if q < 34288668 then (if q < 34267176 then (if q < 34179234 then (q == 34166793) else (q == 34179234)) else (if q < 34283611 then (q == 34267176) else (q == 34283611))) else (if q < 34363539 then (if q < 34319478 then (q == 34288668) else (q == 34319478)) else (if q < 34367134 then (q == 34363539) else (q == 34367134)))) else (if q < 34492353 then (if q < 34472241 then (if q < 34420641 then (q == 34395254) else (q == 34420641)) else (if q < 34476568 then (q == 34472241) else (q == 34476568))) else (if q < 34517004 then (if q < 34507378 then (q == 34492353) else (q == 34507378)) else (if q < 34581935 then (q == 34517004) else (if q < 34609171 then (q == 34581935) else (q == 34609171)))))) else (if q < 34840519 then (if q < 34728395 then (if q < 34702705 then (if q < 34700275 then (q == 34625706) else (q == 34700275)) else (if q < 34725785 then (q == 34702705) else (q == 34725785))) else (if q < 34809709 then (if q < 34769835 then (q == 34728395) else (q == 34769835)) else (if q < 34811918 then (q == 34809709) else (q == 34811918)))) else (if q < 34928736 then (if q < 34856170 then (if q < 34853948 then (q == 34840519) else (q == 34853948)) else (if q < 34921352 then (q == 34856170) else (q == 34921352))) else (if q < 34982026 then (if q < 34952162 then (q == 34928736) else (q == 34952162)) else (if q < 35007413 then (q == 34982026) else (if q < 35038170 then (q == 35007413) else (q == 35038170)))))))) else (if q < 36140633 then (if q < 35710053 then (if q < 35447810 then (if q < 35239888 then (if q < 35128245 then (if q < 35102976 then (q == 35068980) else (q == 35102976)) else (if q < 35214619 then (q == 35128245) else (q == 35214619))) else (if q < 35356706 then (if q < 35331437 then (q == 35239888) else (q == 35331437)) else (if q < 35379522 then (q == 35356706) else (q == 35379522)))) else (if q < 35557244 then (if q < 35488956 then (if q < 35486632 then (q == 35447810) else (q == 35486632)) else (if q < 35519766 then (q == 35488956) else (q == 35519766))) else (if q < 35603450 then (if q < 35588054 then (q == 35557244) else (q == 35588054)) else (if q < 35614710 then (q == 35603450) else (if q < 35640097 then (q == 35614710) else (q == 35640097)))))) else (if q < 35822097 then (if q < 35756915 then (if q < 35715093 then (if q < 35712663 then (q == 35710053) else (q == 35712663)) else (if q < 35731528 then (q == 35715093) else (q == 35731528))) else (if q < 35815051 then (if q < 35782223 then (q == 35756915) else (q == 35782223)) else (if q < 35819487 then (q == 35815051) else (q == 35819487)))) else (if q < 35868558 then (if q < 35850511 then (if q < 35850297 then (q == 35822097) else (q == 35850297)) else (if q < 35852907 then (q == 35850511) else (q == 35852907))) else (if q < 35955295 then (if q < 35924485 then (q == 35868558) else (q == 35924485)) else (if q < 36112754 then (q == 35955295) else (if q < 36115364 then (q == 36112754) else (q == 36115364))))))) else (if q < 36702830 then (if q < 36455330 then (if q < 36301865 then (if q < 36234167 then (if q < 36217752 then (q == 36140633) else (q == 36217752)) else (if q < 36250602 then (q == 36234167) else (q == 36250602))) else (if q < 36362245 then (if q < 36350985 then (q == 36301865) else (q == 36350985)) else (if q < 36387632 then (q == 36362245) else (q == 36387632)))) else (if q < 36562586 then (if q < 36479063 then (if q < 36460198 then (q == 36455330) else (q == 36460198)) else (if q < 36504450 then (q == 36479063) else (q == 36504450))) else (if q < 36576162 then (if q < 36569632 then (q == 36562586) else (q == 36569632)) else (if q < 36600442 then (q == 36576162) else (if q < 36672020 then (q == 36600442) else (q == 36672020)))))) else (if q < 37049400 then (if q < 36936873 then (if q < 36862899 then (if q < 36827439 then (q == 36702830) else (q == 36827439)) else (if q < 36895727 then (q == 36862899) else (q == 36895727))) else (if q < 36967683 then (if q < 36965287 then (q == 36936873) else (q == 36965287)) else (if q < 37005161 then (q == 36967683) else (if q < 37035971 then (q == 37005161) else (q == 37035971))))) else (if q < 37237300 then (if q < 37202865 then (if q < 37157970 then (q == 37049400) else (q == 37157970)) else (if q < 37230140 then (q == 37202865) else (q == 37230140))) else (if q < 37267404 then (if q < 37262990 then (q == 37237300) else (q == 37262990)) else (if q < 37298214 then (q == 37267404) else (if q < 37298428 then (q == 37298214) else (q == 37298428)))))))))) else (if q < 43312876 then (if q < 39651399 then (if q < 38308206 then (if q < 37723906 then (if q < 37572765 then (if q < 37463331 then (if q < 37390765 then (if q < 37346513 then (q == 37323697) else (q == 37346513)) else (if q < 37455947 then (q == 37390765) else (q == 37455947))) else (if q < 37560671 then (if q < 37486757 then (q == 37463331) else (q == 37486757)) else (if q < 37570441 then (q == 37560671) else (q == 37570441)))) else (if q < 37603575 then (if q < 37585940 then (if q < 37574974 then (q == 37572765) else (q == 37574974)) else (if q < 37588550 then (q == 37585940) else (q == 37588550))) else (if q < 37684408 then (if q < 37682084 then (q == 37603575) else (q == 37682084)) else (if q < 37698519 then (q == 37684408) else (if q < 37715218 then (q == 37698519) else (q == 37715218)))))) else (if q < 37977675 then (if q < 37866032 then (if q < 37798902 then (if q < 37749214 then (q == 37723906) else (q == 37749214)) else (if q < 37835549 then (q == 37798902) else (q == 37835549))) else (if q < 37908115 then (if q < 37905505 then (q == 37866032) else (q == 37905505)) else (if q < 37952367 then (q == 37908115) else (q == 37952367)))) else (if q < 38048359 then (if q < 38017549 then (if q < 38014939 then (q == 37977675) else (q == 38014939)) else (if q < 38045749 then (q == 38017549) else (q == 38045749))) else (if q < 38249688 then (if q < 38161746 then (q == 38048359) else (q == 38161746)) else (if q < 38271180 then (q == 38249688) else (if q < 38301990 then (q == 38271180) else (q == 38301990))))))) else (if q < 38903864 then (if q < 38580219 then (if q < 38403153 then (if q < 38317976 then (if q < 38310816 then (q == 38308206) else (q == 38310816)) else (if q < 38336085 then (q == 38317976) else (q == 38336085))) else (if q < 38471441 then (if q < 38446054 then (q == 38403153) else (q == 38446054)) else (if q < 38564447 then (q == 38471441) else (q == 38564447)))) else (if q < 38710907 then (if q < 38685217 then (if q < 38582829 then (q == 38580219) else (q == 38582829)) else (if q < 38708297 then (q == 38685217) else (q == 38708297))) else (if q < 38736294 then (if q < 38733684 then (q == 38710907) else (q == 38733684)) else (if q < 38794430 then (q == 38736294) else (if q < 38838682 then (q == 38794430) else (q == 38838682)))))) else (if q < 39347866 then (if q < 39051492 then (if q < 38934674 then (if q < 38911248 then (q == 38903864) else (q == 38911248)) else (if q < 39020682 then (q == 38934674) else (q == 39020682))) else (if q < 39313949 then (if q < 39197131 then (q == 39051492) else (q == 39197131)) else (if q < 39330364 then (q == 39313949) else (q == 39330364)))) else (if q < 39483829 then (if q < 39432752 then (if q < 39430322 then (q == 39347866) else (q == 39430322)) else (if q < 39458442 then (q == 39432752) else (q == 39458442))) else (if q < 39541965 then (if q < 39539756 then (q == 39483829) else (q == 39539756)) else (if q < 39570566 then (q == 39541965) else (if q < 39586217 then (q == 39570566) else (q == 39586217)))))))) else (if q < 41185377 then (if q < 40442710 then (if q < 39851070 then (if q < 39765893 then (if q < 39682209 then (if q < 39658783 then (q == 39651399) else (q == 39658783)) else (if q < 39697605 then (q == 39682209) else (q == 39697605))) else (if q < 39799027 then (if q < 39768217 then (q == 39765893) else (q == 39768217)) else (if q < 39833023 then (q == 39799027) else (q == 39833023)))) else (if q < 40061484 then (if q < 39944666 then (if q < 39919358 then (q == 39851070) else (q == 39919358)) else (if q < 40028136 then (q == 39944666) else (q == 40028136))) else (if q < 40216679 then (if q < 40181601 then (q == 40061484) else (q == 40181601)) else (if q < 40333497 then (q == 40216679) else (if q < 40370144 then (q == 40333497) else (q == 40370144)))))) else (if q < 40778281 then (if q < 40552144 then (if q < 40470223 then (if q < 40445140 then (q == 40442710) else (q == 40445140)) else (if q < 40486962 then (q == 40470223) else (q == 40486962))) else (if q < 40598605 then (if q < 40582954 then (q == 40552144) else (q == 40582954)) else (if q < 40775671 then (q == 40598605) else (q == 40775671)))) else (if q < 40929136 then (if q < 40845411 then (if q < 40795783 then (q == 40778281) else (q == 40795783)) else (if q < 40878239 then (q == 40845411) else (q == 40878239))) else (if q < 40987673 then (if q < 40931746 then (q == 40929136) else (q == 40931746)) else (if q < 41018483 then (q == 40987673) else (if q < 41031912 then (q == 41018483) else (q == 41031912))))))) else (if q < 42028475 then (if q < 41781414 then (if q < 41625774 then (if q < 41431675 then (if q < 41280940 then (q == 41185377) else (q == 41280940)) else (if q < 41543318 then (q == 41431675) else (q == 41543318))) else (if q < 41735208 then (if q < 41664596 then (q == 41625774) else (q == 41664596)) else (if q < 41766018 then (q == 41735208) else (q == 41766018)))) else (if q < 41918140 then (if q < 41888017 then (if q < 41818061 then (q == 41781414) else (q == 41818061)) else (if q < 41890627 then (q == 41888017) else (q == 41890627))) else (if q < 41997451 then (if q < 41934879 then (q == 41918140) else (q == 41934879)) else (if q < 42000061 then (q == 41997451) else (if q < 42028261 then (q == 42000061) else (q == 42028261)))))) else (if q < 42554032 then (if q < 42300488 then (if q < 42290718 then (if q < 42030871 then (q == 42028475) else (q == 42030871)) else (if q < 42293328 then (q == 42290718) else (q == 42293328))) else (if q < 42444063 then (if q < 42412131 then (q == 42300488) else (q == 42412131)) else (if q < 42453953 then (q == 42444063) else (if q < 42528949 then (q == 42453953) else (q == 42528949))))) else (if q < 42682414 then (if q < 42638162 then (if q < 42565596 then (q == 42554032) else (q == 42565596)) else (if q < 42665675 then (q == 42638162) else (q == 42665675))) else (if q < 42778406 then (if q < 42747596 then (q == 42682414) else (q == 42747596)) else (if q < 42879592 then (q == 42778406) else (if q < 43040863 then (q == 42879592) else (q == 43040863))))))))) else (if q < 48731996 then (if q < 45858971 then (if q < 44758183 then (if q < 43891980 then (if q < 43649943 then (if q < 43566420 then (if q < 43466341 then (q == 43312876) else (q == 43466341)) else (if q < 43627127 then (q == 43566420) else (q == 43627127))) else (if q < 43759377 then (if q < 43748405 then (q == 43649943) else (q == 43748405)) else (if q < 43790187 then (q == 43759377) else (q == 43790187)))) else (if q < 44411054 then (if q < 44001949 then (if q < 43901870 then (q == 43891980) else (q == 43901870)) else (if q < 44052644 then (q == 44001949) else (q == 44052644))) else (if q < 44639515 then (if q < 44495940 then (q == 44411054) else (q == 44495940)) else (if q < 44649405 then (q == 44639515) else (if q < 44749484 then (q == 44649405) else (q == 44749484)))))) else (if q < 45500561 then (if q < 45014337 then (if q < 44911648 then (if q < 44760793 then (q == 44758183) else (q == 44760793)) else (if q < 44914258 then (q == 44911648) else (q == 44914258))) else (if q < 45207294 then (if q < 45097860 then (q == 45014337) else (q == 45097860)) else (if q < 45238104 then (q == 45207294) else (q == 45238104)))) else (if q < 45661793 then (if q < 45525830 then (if q < 45508328 then (q == 45500561) else (q == 45508328)) else (if q < 45533411 then (q == 45525830) else (q == 45533411))) else (if q < 45761872 then (if q < 45733752 then (q == 45661793) else (q == 45733752)) else (if q < 45843186 then (q == 45761872) else (if q < 45845395 then (q == 45843186) else (q == 45845395))))))) else (if q < 47321913 then (if q < 46648187 then (if q < 46136453 then (if q < 45954829 then (if q < 45873996 then (q == 45858971) else (q == 45873996)) else (if q < 45985639 then (q == 45954829) else (q == 45985639))) else (if q < 46520109 then (if q < 46248096 then (q == 46136453) else (q == 46248096)) else (if q < 46606506 then (q == 46520109) else (q == 46606506)))) else (if q < 46886384 then (if q < 46746140 then (if q < 46673574 then (q == 46648187) else (q == 46673574)) else (if q < 46855574 then (q == 46746140) else (q == 46855574))) else (if q < 47148841 then (if q < 46981328 then (q == 46886384) else (q == 46981328)) else (if q < 47181669 then (q == 47148841) else (if q < 47291103 then (q == 47181669) else (q == 47291103)))))) else (if q < 48194057 then (if q < 47929204 then (if q < 47609639 then (if q < 47584370 then (q == 47321913) else (q == 47584370)) else (if q < 47728863 then (q == 47609639) else (q == 47728863))) else (if q < 48038638 then (if q < 47968026 then (q == 47929204) else (q == 47968026)) else (if q < 48069448 then (q == 48038638) else (if q < 48121491 then (q == 48069448) else (q == 48121491))))) else (if q < 48596758 then (if q < 48331905 then (if q < 48303491 then (q == 48194057) else (q == 48303491)) else (if q < 48334301 then (q == 48331905) else (q == 48334301))) else (if q < 48622027 then (if q < 48603918 then (q == 48596758) else (q == 48603918)) else (if q < 48713131 then (q == 48622027) else (if q < 48715561 then (q == 48713131) else (q == 48715561)))))))) else (if q < 51736762 then (if q < 50161048 then (if q < 49115832 then (if q < 48869026 then (if q < 48822565 then (if q < 48757383 then (q == 48731996) else (q == 48757383)) else (if q < 48853375 then (q == 48822565) else (q == 48853375))) else (if q < 49051026 then (if q < 48941592 then (q == 48869026) else (q == 48941592)) else (if q < 49081836 then (q == 49051026) else (q == 49081836)))) else (if q < 49769771 then (if q < 49616306 then (if q < 49344293 then (q == 49115832) else (q == 49344293)) else (if q < 49744384 then (q == 49616306) else (q == 49744384))) else (if q < 49937341 then (if q < 49827907 then (q == 49769771) else (q == 49827907)) else (if q < 49968151 then (q == 49937341) else (if q < 50051835 then (q == 49968151) else (q == 50051835)))))) else (if q < 50908583 then (if q < 50301292 then (if q < 50230608 then (if q < 50205300 then (q == 50161048) else (q == 50205300)) else (if q < 50270482 then (q == 50230608) else (q == 50270482))) else (if q < 50589018 then (if q < 50563749 then (q == 50301292) else (q == 50563749)) else (if q < 50799370 then (q == 50589018) else (q == 50799370)))) else (if q < 51064223 then (if q < 51018017 then (if q < 50952835 then (q == 50908583) else (q == 50952835)) else (if q < 51048827 then (q == 51018017) else (q == 51048827))) else (if q < 51311284 then (if q < 51217688 then (q == 51064223) else (q == 51217688)) else (if q < 51583297 then (q == 51311284) else (if q < 51711375 then (q == 51583297) else (q == 51711375))))))) else (if q < 54781882 then (if q < 52851538 then (if q < 52021150 then (if q < 51911716 then (if q < 51811758 then (q == 51736762) else (q == 51811758)) else (if q < 51965223 then (q == 51911716) else (q == 51965223))) else (if q < 52314417 then (if q < 52051960 then (q == 52021150) else (q == 52051960)) else (if q < 52698073 then (q == 52314417) else (q == 52698073)))) else (if q < 53064348 then (if q < 53031214 then (if q < 52924104 then (q == 52851538) else (q == 52924104)) else (if q < 53033538 then (q == 53031214) else (q == 53033538))) else (if q < 53326805 then (if q < 53184679 then (q == 53064348) else (q == 53184679)) else (if q < 53778749 then (q == 53326805) else (if q < 53932214 then (q == 53778749) else (q == 53932214)))))) else (if q < 57761261 then (if q < 55031339 then (if q < 54935347 then (if q < 54891095 then (q == 54781882) else (q == 54891095)) else (if q < 55000529 then (q == 54935347) else (q == 55000529))) else (if q < 55794270 then (if q < 55293796 then (q == 55031339) else (q == 55293796)) else (if q < 55947735 then (q == 55794270) else (if q < 56892448 then (q == 55947735) else (q == 56892448))))) else (if q < 61303959 then (if q < 58014805 then (if q < 57914726 then (q == 57761261) else (q == 57914726)) else (if q < 61194525 then (q == 58014805) else (q == 61194525))) else (if q < 61597226 then (if q < 61334769 then (q == 61303959) else (q == 61334769)) else (if q < 64064691 then (q == 61597226) else (if q < 64218156 then (q == 64064691) else (q == 64218156))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 247478876 19071070 hit4) (upCost.drop 0) 4 63197735 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 15) 2 64218156 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 15) 1 44686203 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 14) 2 64218156 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 15) 2 64218156 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 15) 2 64218156 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 14) 1 44985722 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 13) 2 64218156 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 14) 2 64218156 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 14) 2 64218156 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 13) 1 45477175 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 12) 2 64218156 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 13) 2 64218156 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 13) 2 64218156 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 12) 1 46022511 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 11) 2 64218156 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 12) 2 64218156 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 12) 2 64218156 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 11) 1 46216917 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 10) 2 64218156 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 11) 2 64218156 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 11) 2 64218156 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 10) 1 47290168 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 9) 2 64218156 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 10) 2 64218156 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 10) 2 64218156 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 9) 1 47526104 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 8) 2 64218156 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 9) 2 64218156 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 9) 2 64218156 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 8) 1 48020481 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 7) 2 64218156 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 8) 2 64218156 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 8) 2 64218156 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 7) 1 48279234 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 6) 2 64218156 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 7) 2 64218156 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 7) 2 64218156 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 6) 1 50003735 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 5) 2 64218156 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 6) 2 64218156 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 6) 2 64218156 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 5) 1 52048960 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 4) 2 64218156 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 5) 2 64218156 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 5) 2 64218156 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 4) 1 52808395 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 3) 2 64218156 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 4) 2 64218156 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 4) 2 64218156 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 3) 1 53203481 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 2) 2 64218156 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 3) 2 64218156 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 3) 2 64218156 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 2) 1 54025302 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 1) 2 64218156 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 2) 2 64218156 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 2) 2 64218156 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 1) 1 55339940 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 64218156 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 1) 2 64218156 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 1) 2 64218156 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247478876 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247478876 82268805 2 4 19071070 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8878216,10192854] : List ℕ).toFinset downCost.toFinset 2 10192854 19071070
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := SparseExchangePoints.answer
