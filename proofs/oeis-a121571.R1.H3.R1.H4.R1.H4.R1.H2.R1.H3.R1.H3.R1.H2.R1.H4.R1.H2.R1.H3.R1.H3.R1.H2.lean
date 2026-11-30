import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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



private def downCost : List ℕ := [8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 247535153+99486330 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 30571735 then (if q < 23290877 then (if q < 20020145 then (if q < 18557928 then (if q < 17902441 then (if q < 17569083 then (if q < 17412032 then (if q < 17399391 then (if q < 17374163 then (if q < 17322102 then (q == 17305619) else (q == 17322102)) else (if q < 17377766 then (q == 17374163) else (q == 17377766))) else (if q < 17402579 then (if q < 17402001 then (q == 17399391) else (q == 17402001)) else (if q < 17411133 then (q == 17402579) else (q == 17411133)))) else (if q < 17477709 then (if q < 17450120 then (if q < 17417262 then (q == 17412032) else (q == 17417262)) else (if q < 17452730 then (q == 17450120) else (q == 17452730))) else (if q < 17544962 then (if q < 17527951 then (q == 17477709) else (q == 17527951)) else (if q < 17545540 then (q == 17544962) else (if q < 17550563 then (q == 17545540) else (q == 17550563)))))) else (if q < 17707304 then (if q < 17636653 then (if q < 17571910 then (if q < 17569300 then (q == 17569083) else (q == 17569300)) else (if q < 17629126 then (q == 17571910) else (q == 17629126))) else (if q < 17649199 then (if q < 17639594 then (q == 17636653) else (q == 17639594)) else (if q < 17664822 then (q == 17649199) else (if q < 17704694 then (q == 17664822) else (q == 17704694))))) else (if q < 17769140 then (if q < 17747793 then (if q < 17745970 then (q == 17707304) else (q == 17745970)) else (if q < 17757251 then (q == 17747793) else (q == 17757251))) else (if q < 17809692 then (if q < 17793739 then (q == 17769140) else (q == 17793739)) else (if q < 17810393 then (q == 17809692) else (if q < 17885958 then (q == 17810393) else (q == 17885958))))))) else (if q < 18180921 then (if q < 18010823 then (if q < 17970125 then (if q < 17936336 then (if q < 17924447 then (q == 17902441) else (q == 17924447)) else (if q < 17960935 then (q == 17936336) else (q == 17960935))) else (if q < 17980491 then (if q < 17979730 then (q == 17970125) else (q == 17979730)) else (if q < 17982340 then (q == 17980491) else (if q < 18004034 then (q == 17982340) else (q == 18004034))))) else (if q < 18090124 then (if q < 18069637 then (if q < 18053154 then (q == 18010823) else (q == 18053154)) else (if q < 18084728 then (q == 18069637) else (q == 18084728))) else (if q < 18130003 then (if q < 18125301 then (q == 18090124) else (q == 18125301)) else (if q < 18149536 then (q == 18130003) else (if q < 18158668 then (q == 18149536) else (q == 18158668)))))) else (if q < 18318585 then (if q < 18226366 then (if q < 18201767 then (if q < 18200265 then (q == 18180921) else (q == 18200265)) else (if q < 18225244 then (q == 18201767) else (q == 18225244))) else (if q < 18275486 then (if q < 18235971 then (q == 18226366) else (q == 18235971)) else (if q < 18292564 then (q == 18275486) else (if q < 18300101 then (q == 18292564) else (q == 18300101))))) else (if q < 18412357 then (if q < 18329467 then (if q < 18318802 then (q == 18318585) else (q == 18318802)) else (if q < 18335068 then (q == 18329467) else (q == 18335068))) else (if q < 18490097 then (if q < 18414967 then (q == 18412357) else (q == 18414967)) else (if q < 18504786 then (q == 18490097) else (if q < 18541274 then (q == 18504786) else (q == 18541274)))))))) else (if q < 19341154 then (if q < 18928456 then (if q < 18758358 then (if q < 18593619 then (if q < 18584373 then (if q < 18560830 then (q == 18557928) else (q == 18560830)) else (if q < 18585065 then (q == 18584373) else (q == 18585065))) else (if q < 18710437 then (if q < 18635794 then (q == 18593619) else (q == 18635794)) else (if q < 18728026 then (q == 18710437) else (if q < 18751569 then (q == 18728026) else (q == 18751569))))) else (if q < 18837659 then (if q < 18819139 then (if q < 18772273 then (q == 18758358) else (q == 18772273)) else (if q < 18822080 then (q == 18819139) else (q == 18822080))) else (if q < 18868655 then (if q < 18847308 then (q == 18837659) else (q == 18847308)) else (if q < 18898037 then (q == 18868655) else (if q < 18905574 then (q == 18898037) else (q == 18905574)))))) else (if q < 19102512 then (if q < 19009171 then (if q < 18985473 then (if q < 18973901 then (q == 18928456) else (q == 18973901)) else (if q < 18992879 then (q == 18985473) else (q == 18992879))) else (if q < 19017217 then (if q < 19011616 then (q == 19009171) else (q == 19011616)) else (if q < 19097116 then (q == 19017217) else (if q < 19099902 then (q == 19097116) else (q == 19099902))))) else (if q < 19193887 then (if q < 19173958 then (if q < 19152611 then (q == 19102512) else (q == 19152611)) else (if q < 19193309 then (q == 19173958) else (q == 19193309))) else (if q < 19272610 then (if q < 19237632 then (q == 19193887) else (q == 19237632)) else (if q < 19290776 then (q == 19272610) else (if q < 19312489 then (q == 19290776) else (q == 19312489))))))) else (if q < 19644673 then (if q < 19511953 then (if q < 19426748 then (if q < 19384253 then (if q < 19344757 then (q == 19341154) else (q == 19344757)) else (if q < 19408852 then (q == 19384253) else (q == 19408852))) else (if q < 19457972 then (if q < 19427647 then (q == 19426748) else (q == 19427647)) else (if q < 19494942 then (q == 19457972) else (if q < 19501071 then (q == 19494942) else (q == 19501071))))) else (if q < 19573218 then (if q < 19519808 then (if q < 19517554 then (q == 19511953) else (q == 19517554)) else (if q < 19567264 then (q == 19519808) else (q == 19567264))) else (if q < 19597453 then (if q < 19594843 then (q == 19573218) else (q == 19594843)) else (if q < 19606585 then (q == 19597453) else (if q < 19616190 then (q == 19606585) else (q == 19616190)))))) else (if q < 19777384 then (if q < 19655719 then (if q < 19648182 then (if q < 19645572 then (q == 19644673) else (q == 19645572)) else (if q < 19653109 then (q == 19648182) else (q == 19653109))) else (if q < 19723403 then (if q < 19683888 then (q == 19655719) else (q == 19683888)) else (if q < 19733008 then (q == 19723403) else (if q < 19740414 then (q == 19733008) else (q == 19740414))))) else (if q < 19917962 then (if q < 19850047 then (if q < 19784661 then (q == 19777384) else (q == 19784661)) else (if q < 19852949 then (q == 19850047) else (q == 19852949))) else (if q < 19977814 then (if q < 19940844 then (q == 19917962) else (q == 19940844)) else (if q < 19989191 then (q == 19977814) else (if q < 19996525 then (q == 19989191) else (q == 19996525))))))))) else (if q < 21689816 then (if q < 20924626 then (if q < 20459533 then (if q < 20242477 then (if q < 20156387 then (if q < 20096994 then (if q < 20092292 then (q == 20020145) else (q == 20092292)) else (if q < 20115192 then (q == 20096994) else (q == 20115192))) else (if q < 20177091 then (if q < 20174283 then (q == 20156387) else (q == 20174283)) else (if q < 20206275 then (q == 20177091) else (if q < 20213812 then (q == 20206275) else (q == 20213812))))) else (if q < 20285793 then (if q < 20284998 then (if q < 20282388 then (q == 20242477) else (q == 20282388)) else (if q < 20285576 then (q == 20284998) else (q == 20285576))) else (if q < 20429152 then (if q < 20376373 then (q == 20285793) else (q == 20376373)) else (if q < 20431423 then (q == 20429152) else (if q < 20457088 then (q == 20431423) else (q == 20457088)))))) else (if q < 20677428 then (if q < 20532196 then (if q < 20507330 then (if q < 20504720 then (q == 20459533) else (q == 20504720)) else (if q < 20524919 then (q == 20507330) else (q == 20524919))) else (if q < 20609234 then (if q < 20547819 then (q == 20532196) else (q == 20547819)) else (if q < 20659963 then (q == 20609234) else (if q < 20665497 then (q == 20659963) else (q == 20665497))))) else (if q < 20827159 then (if q < 20749750 then (if q < 20725349 then (q == 20677428) else (q == 20725349)) else (if q < 20789071 then (q == 20749750) else (q == 20789071))) else (if q < 20862727 then (if q < 20843886 then (q == 20827159) else (q == 20843886)) else (if q < 20865337 then (q == 20862727) else (if q < 20905889 then (q == 20865337) else (q == 20905889))))))) else (if q < 21257767 then (if q < 21100127 then (if q < 21015181 then (if q < 20959870 then (if q < 20952464 then (q == 20924626) else (q == 20952464)) else (if q < 20967725 then (q == 20959870) else (q == 20967725))) else (if q < 21064107 then (if q < 21032533 then (q == 21015181) else (q == 21032533)) else (if q < 21092590 then (q == 21064107) else (if q < 21095425 then (q == 21092590) else (q == 21095425))))) else (if q < 21180925 then (if q < 21118968 then (if q < 21101026 then (q == 21100127) else (q == 21101026)) else (if q < 21160300 then (q == 21118968) else (q == 21160300))) else (if q < 21204623 then (if q < 21189479 then (q == 21180925) else (q == 21189479)) else (if q < 21207068 then (q == 21204623) else (if q < 21254865 then (q == 21207068) else (q == 21254865)))))) else (if q < 21424963 then (if q < 21298181 then (if q < 21295354 then (if q < 21279480 then (q == 21257767) else (q == 21279480)) else (if q < 21297964 then (q == 21295354) else (q == 21297964))) else (if q < 21388761 then (if q < 21356769 then (q == 21298181) else (q == 21356769)) else (if q < 21396298 then (q == 21388761) else (if q < 21407498 then (q == 21396298) else (q == 21407498))))) else (if q < 21520010 then (if q < 21468062 then (if q < 21444442 then (q == 21424963) else (q == 21444442)) else (if q < 21510557 then (q == 21468062) else (q == 21510557))) else (if q < 21611638 then (if q < 21540209 then (q == 21520010) else (q == 21540209)) else (if q < 21622200 then (q == 21611638) else (if q < 21687206 then (q == 21622200) else (q == 21687206)))))))) else (if q < 22443046 then (if q < 21980113 then (if q < 21847662 then (if q < 21728482 then (if q < 21699999 then (if q < 21690394 then (q == 21689816) else (q == 21690394)) else (if q < 21707405 then (q == 21699999) else (q == 21707405))) else (if q < 21751652 then (if q < 21730305 then (q == 21728482) else (q == 21730305)) else (if q < 21762716 then (q == 21751652) else (if q < 21840125 then (q == 21762716) else (q == 21840125))))) else (if q < 21907835 then (if q < 21868470 then (if q < 21856274 then (q == 21847662) else (q == 21856274)) else (if q < 21884953 then (q == 21868470) else (q == 21884953))) else (if q < 21952637 then (if q < 21937014 then (q == 21907835) else (q == 21937014)) else (if q < 21962242 then (q == 21952637) else (if q < 21964852 then (q == 21962242) else (q == 21964852)))))) else (if q < 22258092 then (if q < 22113414 then (if q < 22107813 then (if q < 22026372 then (q == 21980113) else (q == 22026372)) else (if q < 22112515 then (q == 22107813) else (q == 22112515))) else (if q < 22180803 then (if q < 22173266 then (q == 22113414) else (q == 22173266)) else (if q < 22191977 then (q == 22180803) else (if q < 22197667 then (q == 22191977) else (q == 22197667))))) else (if q < 22282613 then (if q < 22270155 then (if q < 22267545 then (q == 22258092) else (q == 22267545)) else (if q < 22275076 then (q == 22270155) else (q == 22275076))) else (if q < 22310644 then (if q < 22309745 then (q == 22282613) else (q == 22309745)) else (if q < 22372543 then (q == 22310644) else (if q < 22437351 then (q == 22372543) else (q == 22437351))))))) else (if q < 22855415 then (if q < 22616005 then (if q < 22499187 then (if q < 22480450 then (if q < 22477840 then (q == 22443046) else (q == 22477840)) else (if q < 22487298 then (q == 22480450) else (q == 22487298))) else (if q < 22523786 then (if q < 22522945 then (q == 22499187) else (q == 22522945)) else (if q < 22543342 then (q == 22523786) else (if q < 22566885 then (q == 22543342) else (q == 22566885))))) else (if q < 22702782 then (if q < 22693043 then (if q < 22632488 then (q == 22616005) else (q == 22632488)) else (if q < 22700172 then (q == 22693043) else (q == 22700172))) else (if q < 22740870 then (if q < 22712387 then (q == 22702782) else (q == 22712387)) else (if q < 22743772 then (q == 22740870) else (if q < 22804686 then (q == 22743772) else (q == 22804686)))))) else (if q < 23057280 then (if q < 22910968 then (if q < 22862952 then (if q < 22860050 then (q == 22855415) else (q == 22860050)) else (if q < 22872880 then (q == 22862952) else (q == 22872880))) else (if q < 23022611 then (if q < 22945202 then (q == 22910968) else (q == 22945202)) else (if q < 23030148 then (q == 23022611) else (if q < 23038760 then (q == 23030148) else (q == 23038760))))) else (if q < 23176399 then (if q < 23147916 then (if q < 23135123 then (q == 23057280) else (q == 23135123)) else (if q < 23156470 then (q == 23147916) else (q == 23156470))) else (if q < 23193191 then (if q < 23190581 then (q == 23176399) else (q == 23190581)) else (if q < 23270480 then (q == 23193191) else (if q < 23273288 then (q == 23270480) else (q == 23273288)))))))))) else (if q < 26845464 then (if q < 25141089 then (if q < 24156795 then (if q < 23756160 then (if q < 23440578 then (if q < 23355752 then (if q < 23295579 then (if q < 23295001 then (q == 23290877) else (q == 23295001)) else (if q < 23314420 then (q == 23295579) else (q == 23314420))) else (if q < 23381990 then (if q < 23363289 then (q == 23355752) else (q == 23363289)) else (if q < 23384931 then (q == 23381990) else (if q < 23410159 then (q == 23384931) else (q == 23410159))))) else (if q < 23625532 then (if q < 23492231 then (if q < 23491307 then (q == 23440578) else (q == 23491307)) else (if q < 23555730 then (q == 23492231) else (q == 23555730))) else (if q < 23706009 then (if q < 23705431 then (q == 23625532) else (q == 23705431)) else (if q < 23714563 then (q == 23706009) else (if q < 23715462 then (q == 23714563) else (q == 23715462)))))) else (if q < 23940083 then (if q < 23882658 then (if q < 23835461 then (if q < 23823265 then (q == 23756160) else (q == 23823265)) else (if q < 23875340 then (q == 23835461) else (q == 23875340))) else (if q < 23904005 then (if q < 23885268 then (q == 23882658) else (q == 23885268)) else (if q < 23923356 then (q == 23904005) else (if q < 23923934 then (q == 23923356) else (q == 23923934))))) else (if q < 24042536 then (if q < 23971703 then (if q < 23947104 then (q == 23940083) else (q == 23947104)) else (if q < 24020823 then (q == 23971703) else (q == 24020823))) else (if q < 24074804 then (if q < 24063922 then (q == 24042536) else (q == 24063922)) else (if q < 24079506 then (q == 24074804) else (if q < 24080405 then (q == 24079506) else (q == 24080405))))))) else (if q < 24582996 then (if q < 24373067 then (if q < 24196324 then (if q < 24160304 then (if q < 24157694 then (q == 24156795) else (q == 24157694)) else (if q < 24188787 then (q == 24160304) else (q == 24188787))) else (if q < 24303265 then (if q < 24239766 then (q == 24196324) else (q == 24239766)) else (if q < 24307967 then (q == 24303265) else (if q < 24358885 then (q == 24307967) else (q == 24358885))))) else (if q < 24462098 then (if q < 24393554 then (if q < 24375677 then (q == 24373067) else (q == 24375677)) else (if q < 24452966 then (q == 24393554) else (q == 24452966))) else (if q < 24489936 then (if q < 24478065 then (q == 24462098) else (q == 24478065)) else (if q < 24503695 then (q == 24489936) else (if q < 24505197 then (q == 24503695) else (q == 24505197)))))) else (if q < 24847849 then (if q < 24718397 then (if q < 24638498 then (if q < 24632897 then (q == 24582996) else (q == 24632897)) else (if q < 24707861 then (q == 24638498) else (q == 24707861))) else (if q < 24826398 then (if q < 24719238 then (q == 24718397) else (q == 24719238)) else (if q < 24827041 then (q == 24826398) else (if q < 24845239 then (q == 24827041) else (q == 24845239))))) else (if q < 24939224 then (if q < 24897049 then (if q < 24888495 then (q == 24847849) else (q == 24888495)) else (if q < 24936322 then (q == 24897049) else (q == 24936322))) else (if q < 25005751 then (if q < 24943859 then (q == 24939224) else (q == 24943859)) else (if q < 25106420 then (q == 25005751) else (if q < 25122569 then (q == 25106420) else (q == 25122569)))))))) else (if q < 25959149 then (if q < 25595384 then (if q < 25378810 then (if q < 25261992 then (if q < 25237471 then (if q < 25172085 then (q == 25141089) else (q == 25172085)) else (if q < 25240279 then (q == 25237471) else (q == 25240279))) else (if q < 25339281 then (if q < 25312601 then (q == 25261992) else (q == 25312601)) else (if q < 25351922 then (q == 25339281) else (if q < 25371273 then (q == 25351922) else (q == 25371273))))) else (if q < 25490453 then (if q < 25405942 then (if q < 25390010 then (q == 25378810) else (q == 25390010)) else (if q < 25468740 then (q == 25405942) else (q == 25468740))) else (if q < 25573933 then (if q < 25522721 then (q == 25490453) else (q == 25522721)) else (if q < 25576040 then (q == 25573933) else (if q < 25576543 then (q == 25576040) else (q == 25576543)))))) else (if q < 25820984 then (if q < 25687683 then (if q < 25644584 then (if q < 25604712 then (q == 25595384) else (q == 25604712)) else (if q < 25672422 then (q == 25644584) else (q == 25672422))) else (if q < 25745228 then (if q < 25723151 then (q == 25687683) else (q == 25723151)) else (if q < 25798372 then (q == 25745228) else (if q < 25815383 then (q == 25798372) else (q == 25815383))))) else (if q < 25900883 then (if q < 25842331 then (if q < 25838786 then (q == 25820984) else (q == 25838786)) else (if q < 25890347 then (q == 25842331) else (q == 25890347))) else (if q < 25910015 then (if q < 25907074 then (q == 25900883) else (q == 25907074)) else (if q < 25919620 then (q == 25910015) else (if q < 25951612 then (q == 25919620) else (q == 25951612))))))) else (if q < 26323575 then (if q < 26155778 then (if q < 26030913 then (if q < 26008884 then (if q < 25987814 then (q == 25959149) else (q == 25987814)) else (if q < 26009527 then (q == 26008884) else (q == 26009527))) else (if q < 26118808 then (if q < 26080814 then (q == 26030913) else (q == 26080814)) else (if q < 26126345 then (q == 26118808) else (if q < 26153477 then (q == 26126345) else (q == 26153477))))) else (if q < 26250057 then (if q < 26174489 then (if q < 26163315 then (q == 26155778) else (q == 26163315)) else (if q < 26240604 then (q == 26174489) else (q == 26240604))) else (if q < 26270256 then (if q < 26252667 then (q == 26250057) else (q == 26252667)) else (if q < 26274958 then (q == 26270256) else (if q < 26293156 then (q == 26274958) else (q == 26293156)))))) else (if q < 26589223 then (if q < 26470686 then (if q < 26391776 then (if q < 26352247 then (q == 26323575) else (q == 26352247)) else (if q < 26419957 then (q == 26391776) else (q == 26419957))) else (if q < 26586321 then (if q < 26545907 then (q == 26470686) else (q == 26545907)) else (if q < 26588428 then (q == 26586321) else (if q < 26589006 then (q == 26588428) else (q == 26589006))))) else (if q < 26760518 then (if q < 26756419 then (if q < 26685388 then (q == 26589223) else (q == 26685388)) else (if q < 26759029 then (q == 26756419) else (q == 26759029))) else (if q < 26810760 then (if q < 26787198 then (q == 26760518) else (q == 26787198)) else (if q < 26828349 then (q == 26810760) else (if q < 26837927 then (q == 26828349) else (q == 26837927))))))))) else (if q < 28553312 then (if q < 27688521 then (if q < 27263300 then (if q < 27039792 then (if q < 26927714 then (if q < 26910850 then (if q < 26903313 then (q == 26845464) else (q == 26903313)) else (if q < 26919462 then (q == 26910850) else (q == 26919462))) else (if q < 27000202 then (if q < 26980858 then (q == 26927714) else (q == 26980858)) else (if q < 27021272 then (q == 27000202) else (if q < 27021850 then (q == 27021272) else (q == 27021850))))) else (if q < 27092501 then (if q < 27043301 then (if q < 27040691 then (q == 27039792) else (q == 27040691)) else (if q < 27089560 then (q == 27043301) else (q == 27089560))) else (if q < 27175703 then (if q < 27173093 then (q == 27092501) else (q == 27173093)) else (if q < 27252992 then (q == 27175703) else (if q < 27255894 then (q == 27252992) else (q == 27255894)))))) else (if q < 27473819 then (if q < 27367537 then (if q < 27338264 then (if q < 27335963 then (q == 27263300) else (q == 27335963)) else (if q < 27345801 then (q == 27338264) else (q == 27345801))) else (if q < 27423090 then (if q < 27372933 then (q == 27367537) else (q == 27372933)) else (if q < 27435731 then (q == 27423090) else (if q < 27457444 then (q == 27435731) else (q == 27457444))))) else (if q < 27574262 then (if q < 27534733 then (if q < 27508053 then (q == 27473819) else (q == 27508053)) else (if q < 27558295 then (q == 27534733) else (q == 27558295))) else (if q < 27592999 then (if q < 27585462 then (q == 27574262) else (q == 27585462)) else (if q < 27601394 then (q == 27592999) else (if q < 27601611 then (q == 27601394) else (q == 27601611))))))) else (if q < 28085799 then (if q < 27922595 then (if q < 27771492 then (if q < 27728393 then (if q < 27697974 then (q == 27688521) else (q == 27697974)) else (if q < 27768807 then (q == 27728393) else (q == 27768807))) else (if q < 27857852 then (if q < 27805777 then (q == 27771492) else (q == 27805777)) else (if q < 27867874 then (q == 27857852) else (if q < 27918603 then (q == 27867874) else (q == 27918603))))) else (if q < 27993824 then (if q < 27926140 then (if q < 27923238 then (q == 27922595) else (q == 27923238)) else (if q < 27993246 then (q == 27926140) else (q == 27993246))) else (if q < 28010835 then (if q < 28003429 then (q == 27993824) else (q == 28003429)) else (if q < 28034238 then (q == 28010835) else (if q < 28055082 then (q == 28034238) else (q == 28055082)))))) else (if q < 28358189 then (if q < 28188383 then (if q < 28101948 then (if q < 28093336 then (q == 28085799) else (q == 28093336)) else (if q < 28120468 then (q == 28101948) else (q == 28120468))) else (if q < 28222278 then (if q < 28204336 then (q == 28188383) else (q == 28204336)) else (if q < 28268282 then (q == 28222278) else (if q < 28355579 then (q == 28268282) else (q == 28355579))))) else (if q < 28444610 then (if q < 28435478 then (if q < 28358767 then (q == 28358189) else (q == 28358767)) else (if q < 28436056 then (q == 28435478) else (q == 28436056))) else (if q < 28448119 then (if q < 28445509 then (q == 28444610) else (q == 28445509)) else (if q < 28486207 then (q == 28448119) else (if q < 28487709 then (q == 28486207) else (q == 28487709)))))))) else (if q < 29627096 then (if q < 29105081 then (if q < 28802617 then (if q < 28670130 then (if q < 28605387 then (if q < 28555419 then (q == 28553312) else (q == 28555419)) else (if q < 28621010 then (q == 28605387) else (q == 28621010))) else (if q < 28740781 then (if q < 28700909 then (q == 28670130) else (q == 28700909)) else (if q < 28777751 then (q == 28740781) else (if q < 28783880 then (q == 28777751) else (q == 28783880))))) else (if q < 28938528 then (if q < 28921736 then (if q < 28871007 then (q == 28802617) else (q == 28871007)) else (if q < 28935918 then (q == 28921736) else (q == 28935918))) else (if q < 29006212 then (if q < 28988263 then (q == 28938528) else (q == 28988263)) else (if q < 29015817 then (q == 29006212) else (if q < 29040916 then (q == 29015817) else (q == 29040916)))))) else (if q < 29371155 then (if q < 29216724 then (if q < 29123601 then (if q < 29105724 then (q == 29105081) else (q == 29105724)) else (if q < 29176310 then (q == 29123601) else (q == 29176310))) else (if q < 29235244 then (if q < 29219983 then (q == 29216724) else (q == 29219983)) else (if q < 29302954 then (q == 29235244) else (if q < 29368545 then (q == 29302954) else (q == 29368545))))) else (if q < 29525286 then (if q < 29451346 then (if q < 29448444 then (q == 29371155) else (q == 29448444)) else (if q < 29459900 then (q == 29451346) else (q == 29459900))) else (if q < 29568385 then (if q < 29541253 then (q == 29525286) else (q == 29541253)) else (if q < 29568602 then (q == 29568385) else (if q < 29618542 then (q == 29568602) else (q == 29618542))))))) else (if q < 30135989 then (if q < 29889586 then (if q < 29735798 then (if q < 29670195 then (if q < 29669271 then (q == 29627096) else (q == 29669271)) else (if q < 29685420 then (q == 29670195) else (q == 29685420))) else (if q < 29824843 then (if q < 29803496 then (q == 29735798) else (q == 29803496)) else (if q < 29852616 then (q == 29824843) else (if q < 29883395 then (q == 29852616) else (q == 29883395))))) else (if q < 29941661 then (if q < 29902132 then (if q < 29892527 then (q == 29889586) else (q == 29892527)) else (if q < 29934124 then (q == 29902132) else (q == 29934124))) else (if q < 30001229 then (if q < 29960237 then (q == 29941661) else (q == 29960237)) else (if q < 30053304 then (q == 30001229) else (if q < 30118047 then (q == 30053304) else (q == 30118047)))))) else (if q < 30383835 then (if q < 30235273 then (if q < 30188698 then (if q < 30138891 then (q == 30135989) else (q == 30138891)) else (if q < 30207435 then (q == 30188698) else (q == 30207435))) else (if q < 30306087 then (if q < 30250534 then (q == 30235273) else (q == 30250534)) else (if q < 30378234 then (q == 30306087) else (if q < 30382936 then (q == 30378234) else (q == 30382936))))) else (if q < 30463734 then (if q < 30417730 then (if q < 30402469 then (q == 30383835) else (q == 30402469)) else (if q < 30453198 then (q == 30417730) else (q == 30453198))) else (if q < 30551031 then (if q < 30528419 then (q == 30463734) else (q == 30528419)) else (if q < 30553641 then (q == 30551031) else (if q < 30571518 then (q == 30553641) else (q == 30571518))))))))))) else (if q < 41358657 then (if q < 35270623 then (if q < 32656187 then (if q < 31655352 then (if q < 31130471 then (if q < 30750871 then (if q < 30640062 then (if q < 30630930 then (if q < 30572378 then (q == 30571735) else (q == 30572378)) else (if q < 30637121 then (q == 30630930) else (q == 30637121))) else (if q < 30681659 then (if q < 30667900 then (q == 30640062) else (q == 30667900)) else (if q < 30689196 then (q == 30681659) else (if q < 30707772 then (q == 30689196) else (q == 30707772))))) else (if q < 30973203 then (if q < 30886426 then (if q < 30810861 then (q == 30750871) else (q == 30810861)) else (if q < 30901974 then (q == 30886426) else (q == 30901974))) else (if q < 31011291 then (if q < 30982808 then (q == 30973203) else (q == 30982808)) else (if q < 31072072 then (q == 31011291) else (if q < 31075013 then (q == 31072072) else (q == 31075013)))))) else (if q < 31415435 then (if q < 31318475 then (if q < 31183715 then (if q < 31151279 then (q == 31130471) else (q == 31151279)) else (if q < 31300533 then (q == 31183715) else (q == 31300533))) else (if q < 31319270 then (if q < 31319053 then (q == 31318475) else (q == 31319053)) else (if q < 31321880 then (q == 31319270) else (if q < 31350049 then (q == 31321880) else (q == 31350049))))) else (if q < 31565422 then (if q < 31540807 then (if q < 31490565 then (q == 31415435) else (q == 31490565)) else (if q < 31543709 then (q == 31540807) else (q == 31543709))) else (if q < 31584123 then (if q < 31583906 then (q == 31565422) else (q == 31583906)) else (if q < 31649509 then (q == 31584123) else (if q < 31652411 then (q == 31649509) else (q == 31652411))))))) else (if q < 32102980 then (if q < 31901115 then (if q < 31822548 then (if q < 31754004 then (if q < 31710905 then (q == 31655352) else (q == 31710905)) else (if q < 31819607 then (q == 31754004) else (q == 31819607))) else (if q < 31850386 then (if q < 31826151 then (q == 31822548) else (q == 31826151)) else (if q < 31879973 then (q == 31850386) else (if q < 31898814 then (q == 31879973) else (q == 31898814))))) else (if q < 31993347 then (if q < 31976336 then (if q < 31908652 then (q == 31901115) else (q == 31908652)) else (if q < 31985941 then (q == 31976336) else (q == 31985941))) else (if q < 32084460 then (if q < 32020295 then (q == 31993347) else (q == 32020295)) else (if q < 32085038 then (q == 32084460) else (if q < 32097584 then (q == 32085038) else (q == 32097584)))))) else (if q < 32430725 then (if q < 32291244 then (if q < 32155689 then (if q < 32137113 then (q == 32102980) else (q == 32137113)) else (if q < 32193777 then (q == 32155689) else (q == 32193777))) else (if q < 32331441 then (if q < 32312957 then (q == 32291244) else (q == 32312957)) else (if q < 32331658 then (q == 32331441) else (if q < 32334343 then (q == 32331658) else (q == 32334343))))) else (if q < 32556097 then (if q < 32466745 then (if q < 32459208 then (q == 32430725) else (q == 32459208)) else (if q < 32501539 then (q == 32466745) else (q == 32501539))) else (if q < 32578388 then (if q < 32573686 then (q == 32556097) else (q == 32573686)) else (if q < 32597921 then (q == 32578388) else (if q < 32648650 then (q == 32597921) else (q == 32648650)))))))) else (if q < 33846964 then (if q < 33267524 then (if q < 32921040 then (if q < 32766392 then (if q < 32723293 then (if q < 32664799 then (q == 32656187) else (q == 32664799)) else (if q < 32723871 then (q == 32723293) else (q == 32723871))) else (if q < 32785129 then (if q < 32767187 then (q == 32766392) else (q == 32767187)) else (if q < 32831995 then (q == 32785129) else (if q < 32918430 then (q == 32831995) else (q == 32918430))))) else (if q < 33097426 then (if q < 32998329 then (if q < 32988724 then (q == 32921040) else (q == 32988724)) else (if q < 33062459 then (q == 32998329) else (q == 33062459))) else (if q < 33158822 then (if q < 33118270 then (q == 33097426) else (q == 33118270)) else (if q < 33206743 then (q == 33158822) else (if q < 33214280 then (q == 33206743) else (q == 33214280)))))) else (if q < 33551114 then (if q < 33433858 then (if q < 33303632 then (if q < 33285466 then (q == 33267524) else (q == 33285466)) else (if q < 33346731 then (q == 33303632) else (q == 33346731))) else (if q < 33507798 then (if q < 33479133 then (q == 33433858) else (q == 33479133)) else (if q < 33513927 then (q == 33507798) else (if q < 33550897 then (q == 33513927) else (q == 33550897))))) else (if q < 33668575 then (if q < 33649231 then (if q < 33641694 then (q == 33551114) else (q == 33641694)) else (if q < 33667932 then (q == 33649231) else (q == 33667932))) else (if q < 33739161 then (if q < 33736259 then (q == 33668575) else (q == 33736259)) else (if q < 33760874 then (q == 33739161) else (if q < 33779575 then (q == 33760874) else (q == 33779575))))))) else (if q < 34523088 then (if q < 34233046 then (if q < 34109207 then (if q < 33906357 then (if q < 33865805 then (q == 33846964) else (q == 33865805)) else (if q < 34104104 then (q == 33906357) else (q == 34104104))) else (if q < 34181393 then (if q < 34171210 then (q == 34109207) else (q == 34171210)) else (if q < 34189947 then (q == 34181393) else (if q < 34226668 then (q == 34189947) else (q == 34226668))))) else (if q < 34366347 then (if q < 34298432 then (if q < 34279912 then (q == 34233046) else (q == 34279912)) else (if q < 34298649 then (q == 34298432) else (q == 34298649))) else (if q < 34396766 then (if q < 34389229 then (q == 34366347) else (q == 34389229)) else (if q < 34415467 then (q == 34396766) else (if q < 34446246 then (q == 34415467) else (q == 34446246)))))) else (if q < 34918745 then (if q < 34733383 then (if q < 34662197 then (if q < 34661619 then (q == 34523088) else (q == 34661619)) else (if q < 34690284 then (q == 34662197) else (q == 34690284))) else (if q < 34856742 then (if q < 34751549 then (q == 34733383) else (q == 34751549)) else (if q < 34859352 then (q == 34856742) else (if q < 34868938 then (q == 34859352) else (q == 34868938))))) else (if q < 35029450 then (if q < 34965320 then (if q < 34955715 then (q == 34918745) else (q == 34955715)) else (if q < 34980581 then (q == 34965320) else (q == 34980581))) else (if q < 35113882 then (if q < 35112983 then (q == 35029450) else (q == 35112983)) else (if q < 35116492 then (q == 35113882) else (if q < 35193781 then (q == 35116492) else (q == 35193781))))))))) else (if q < 38209180 then (if q < 36756628 then (if q < 36128273 then (if q < 35674585 then (if q < 35446124 then (if q < 35313722 then (if q < 35291693 then (q == 35270623) else (q == 35291693)) else (if q < 35409154 then (q == 35313722) else (q == 35409154))) else (if q < 35523413 then (if q < 35480918 then (q == 35446124) else (q == 35480918)) else (if q < 35634923 then (q == 35523413) else (if q < 35637864 then (q == 35634923) else (q == 35637864))))) else (if q < 35862485 then (if q < 35746566 then (if q < 35703250 then (q == 35674585) else (q == 35703250)) else (if q < 35844683 then (q == 35746566) else (q == 35844683))) else (if q < 35881326 then (if q < 35863384 then (q == 35862485) else (q == 35863384)) else (if q < 36039228 then (q == 35881326) else (if q < 36041838 then (q == 36039228) else (q == 36041838)))))) else (if q < 36385399 then (if q < 36273756 then (if q < 36193016 then (if q < 36138201 then (q == 36128273) else (q == 36138201)) else (if q < 36193659 then (q == 36193016) else (q == 36193659))) else (if q < 36304659 then (if q < 36295469 then (q == 36273756) else (q == 36295469)) else (if q < 36316855 then (q == 36304659) else (if q < 36382458 then (q == 36316855) else (q == 36382458))))) else (if q < 36610020 then (if q < 36556198 then (if q < 36413237 then (q == 36385399) else (q == 36413237)) else (if q < 36560900 then (q == 36556198) else (q == 36560900))) else (if q < 36647311 then (if q < 36628610 then (q == 36610020) else (q == 36628610)) else (if q < 36705899 then (q == 36647311) else (if q < 36718540 then (q == 36705899) else (q == 36718540))))))) else (if q < 37394846 then (if q < 37160772 then (if q < 36940551 then (if q < 36875808 then (if q < 36857071 then (q == 36756628) else (q == 36857071)) else (if q < 36885736 then (q == 36875808) else (q == 36885736))) else (if q < 36971330 then (if q < 36943161 then (q == 36940551) else (q == 36943161)) else (if q < 37044971 then (q == 36971330) else (if q < 37064390 then (q == 37044971) else (q == 37064390))))) else (if q < 37286144 then (if q < 37196792 then (if q < 37189255 then (q == 37160772) else (q == 37189255)) else (if q < 37205404 then (q == 37196792) else (q == 37205404))) else (if q < 37329243 then (if q < 37308435 then (q == 37286144) else (q == 37308435)) else (if q < 37375502 then (q == 37329243) else (if q < 37376145 then (q == 37375502) else (q == 37376145)))))) else (if q < 37830375 then (if q < 37718865 then (if q < 37625310 then (if q < 37487145 then (q == 37394846) else (q == 37487145)) else (if q < 37641576 then (q == 37625310) else (q == 37641576))) else (if q < 37743386 then (if q < 37721673 then (q == 37718865) else (q == 37721673)) else (if q < 37792506 then (q == 37743386) else (if q < 37829476 then (q == 37792506) else (q == 37829476))))) else (if q < 38076778 then (if q < 37952939 then (if q < 37848317 then (q == 37830375) else (q == 37848317)) else (if q < 38057937 then (q == 37952939) else (q == 38057937))) else (if q < 38125647 then (if q < 38123037 then (q == 38076778) else (q == 38123037)) else (if q < 38153816 then (q == 38125647) else (if q < 38204545 then (q == 38153816) else (q == 38204545)))))))) else (if q < 39759497 then (if q < 38952080 then (if q < 38490921 then (if q < 38379278 then (if q < 38323725 then (if q < 38212082 then (q == 38209180) else (q == 38212082)) else (if q < 38371741 then (q == 38323725) else (q == 38371741))) else (if q < 38388468 then (if q < 38387890 then (q == 38379278) else (q == 38387890)) else (if q < 38406410 then (q == 38388468) else (if q < 38469208 then (q == 38406410) else (q == 38469208))))) else (if q < 38824062 then (if q < 38644709 then (if q < 38577011 then (q == 38490921) else (q == 38577011)) else (if q < 38734061 then (q == 38644709) else (q == 38734061))) else (if q < 38841864 then (if q < 38839254 then (q == 38824062) else (q == 38839254)) else (if q < 38842763 then (q == 38841864) else (if q < 38901351 then (q == 38842763) else (q == 38901351)))))) else (if q < 39391666 then (if q < 39172395 then (if q < 39011962 then (if q < 38959617 then (q == 38952080) else (q == 38959617)) else (if q < 39135425 then (q == 39011962) else (q == 39135425))) else (if q < 39240423 then (if q < 39224470 then (q == 39172395) else (q == 39224470)) else (if q < 39253135 then (q == 39240423) else (if q < 39296234 then (q == 39253135) else (q == 39296234))))) else (if q < 39570954 then (if q < 39400856 then (if q < 39392244 then (q == 39391666) else (q == 39392244)) else (if q < 39481596 then (q == 39400856) else (q == 39481596))) else (if q < 39589399 then (if q < 39588896 then (q == 39570954) else (q == 39588896)) else (if q < 39592301 then (q == 39589399) else (if q < 39657097 then (q == 39592301) else (q == 39657097))))))) else (if q < 40601862 then (if q < 40024928 then (if q < 39854544 then (if q < 39827195 then (if q < 39811228 then (q == 39759497) else (q == 39811228)) else (if q < 39854327 then (q == 39827195) else (q == 39854327))) else (if q < 39972005 then (if q < 39919930 then (q == 39854544) else (q == 39919930)) else (if q < 40021740 then (q == 39972005) else (if q < 40024350 then (q == 40021740) else (q == 40024350))))) else (if q < 40354881 then (if q < 40176171 then (if q < 40043769 then (q == 40024928) else (q == 40043769)) else (if q < 40287171 then (q == 40176171) else (q == 40287171))) else (if q < 40407534 then (if q < 40404632 then (q == 40354881) else (q == 40404632)) else (if q < 40574730 then (q == 40407534) else (if q < 40583342 then (q == 40574730) else (q == 40583342)))))) else (if q < 40993714 then (if q < 40771885 then (if q < 40604689 then (if q < 40602079 then (q == 40601862) else (q == 40602079)) else (if q < 40701052 then (q == 40604689) else (q == 40701052))) else (if q < 40858320 then (if q < 40839583 then (q == 40771885) else (q == 40839583)) else (if q < 40923063 then (q == 40858320) else (if q < 40925673 then (q == 40923063) else (q == 40925673))))) else (if q < 41102416 then (if q < 41036813 then (if q < 41034706 then (q == 40993714) else (q == 41034706)) else (if q < 41037316 then (q == 41036813) else (q == 41037316))) else (if q < 41207414 then (if q < 41191461 then (q == 41102416) else (q == 41191461)) else (if q < 41259145 then (q == 41207414) else (if q < 41268750 then (q == 41259145) else (q == 41268750)))))))))) else (if q < 50956017 then (if q < 45402434 then (if q < 43117937 then (if q < 42217192 then (if q < 41701377 then (if q < 41469657 then (if q < 41419922 then (if q < 41367847 then (q == 41358657) else (q == 41367847)) else (if q < 41448587 then (q == 41419922) else (q == 41448587))) else (if q < 41607822 then (if q < 41587118 then (q == 41469657) else (q == 41587118)) else (if q < 41624088 then (q == 41607822) else (if q < 41673208 then (q == 41624088) else (q == 41673208))))) else (if q < 41938996 then (if q < 41935451 then (if q < 41784348 then (q == 41701377) else (q == 41784348)) else (if q < 41938353 then (q == 41935451) else (q == 41938353))) else (if q < 42049996 then (if q < 42006680 then (q == 41938996) else (q == 42006680)) else (if q < 42105549 then (q == 42049996) else (if q < 42108159 then (q == 42105549) else (q == 42108159)))))) else (if q < 42688498 then (if q < 42370980 then (if q < 42306237 then (if q < 42219802 then (q == 42217192) else (q == 42219802)) else (if q < 42355357 then (q == 42306237) else (q == 42355357))) else (if q < 42441631 then (if q < 42371623 then (q == 42370980) else (q == 42371623)) else (if q < 42550333 then (q == 42441631) else (if q < 42685888 then (q == 42550333) else (q == 42685888))))) else (if q < 42883863 then (if q < 42806574 then (if q < 42716667 then (q == 42688498) else (q == 42716667)) else (if q < 42855694 then (q == 42806574) else (q == 42855694))) else (if q < 42942129 then (if q < 42934592 then (q == 42883863) else (q == 42934592)) else (if q < 42950741 then (q == 42942129) else (if q < 43053772 then (q == 42950741) else (q == 43053772))))))) else (if q < 44301001 then (if q < 43574813 then (if q < 43383368 then (if q < 43121125 then (if q < 43118515 then (q == 43117937) else (q == 43118515)) else (if q < 43189166 then (q == 43121125) else (q == 43189166))) else (if q < 43464202 then (if q < 43386913 then (q == 43383368) else (q == 43386913)) else (if q < 43553466 then (q == 43464202) else (if q < 43554109 then (q == 43553466) else (q == 43554109))))) else (if q < 43954517 then (if q < 43803274 then (if q < 43698276 then (q == 43574813) else (q == 43698276)) else (if q < 43902442 then (q == 43803274) else (q == 43902442))) else (if q < 44132906 then (if q < 44130903 then (q == 43954517) else (q == 44130903)) else (if q < 44133805 then (q == 44132906) else (if q < 44151747 then (q == 44133805) else (q == 44151747)))))) else (if q < 44917732 then (if q < 44565854 then (if q < 44322348 then (if q < 44303611 then (q == 44301001) else (q == 44303611)) else (if q < 44390046 then (q == 44322348) else (q == 44390046))) else (if q < 44584591 then (if q < 44584374 then (q == 44565854) else (q == 44584374)) else (if q < 44587201 then (q == 44584591) else (if q < 44880441 then (q == 44587201) else (q == 44880441))))) else (if q < 45146193 then (if q < 45137581 then (if q < 45084928 then (q == 44917732) else (q == 45084928)) else (if q < 45145294 then (q == 45137581) else (q == 45145294))) else (if q < 45315392 then (if q < 45313389 then (q == 45146193) else (q == 45313389)) else (if q < 45334736 then (q == 45315392) else (if q < 45350359 then (q == 45334736) else (q == 45350359)))))))) else (if q < 47752017 then (if q < 46668400 then (if q < 46032508 then (if q < 45766860 then (if q < 45599664 then (if q < 45556565 then (q == 45402434) else (q == 45556565)) else (if q < 45665267 then (q == 45599664) else (q == 45665267))) else (if q < 45892829 then (if q < 45770265 then (q == 45766860) else (q == 45770265)) else (if q < 45921508 then (q == 45892829) else (if q < 45989192 then (q == 45921508) else (q == 45989192))))) else (if q < 46327780 then (if q < 46097894 then (if q < 46062927 then (q == 46032508) else (q == 46062927)) else (if q < 46149969 then (q == 46097894) else (q == 46149969))) else (if q < 46347199 then (if q < 46328358 then (q == 46327780) else (q == 46328358)) else (if q < 46479601 then (q == 46347199) else (if q < 46532845 then (q == 46479601) else (q == 46532845)))))) else (if q < 47229103 then (if q < 47004482 then (if q < 46780043 then (if q < 46671010 then (q == 46668400) else (q == 46671010)) else (if q < 46782653 then (q == 46780043) else (q == 46782653))) else (if q < 47112285 then (if q < 47075315 then (q == 47004482) else (q == 47075315)) else (if q < 47113184 then (q == 47112285) else (if q < 47171678 then (q == 47113184) else (q == 47171678))))) else (if q < 47418545 then (if q < 47340746 then (if q < 47280380 then (q == 47229103) else (q == 47280380)) else (if q < 47369425 then (q == 47340746) else (q == 47369425))) else (if q < 47510844 then (if q < 47446714 then (q == 47418545) else (q == 47446714)) else (if q < 47662087 then (q == 47510844) else (if q < 47680788 then (q == 47662087) else (q == 47680788))))))) else (if q < 49307737 then (if q < 48675053 then (if q < 48116317 then (if q < 47927518 then (if q < 47859820 then (q == 47752017) else (q == 47859820)) else (if q < 47976638 then (q == 47927518) else (q == 47976638))) else (if q < 48294771 then (if q < 48116960 then (q == 48116317) else (q == 48116960)) else (if q < 48411589 then (q == 48294771) else (if q < 48523232 then (q == 48411589) else (q == 48523232))))) else (if q < 49042306 then (if q < 48863852 then (if q < 48862953 then (q == 48675053) else (q == 48862953)) else (if q < 48866462 then (q == 48863852) else (q == 48866462))) else (if q < 49128705 then (if q < 49110004 then (q == 49042306) else (q == 49110004)) else (if q < 49159124 then (q == 49128705) else (if q < 49196094 then (q == 49159124) else (q == 49196094)))))) else (if q < 50205872 then (if q < 49875341 then (if q < 49647779 then (if q < 49424555 then (q == 49307737) else (q == 49424555)) else (if q < 49857539 then (q == 49647779) else (q == 49857539))) else (if q < 49878243 then (if q < 49876240 then (q == 49875341) else (q == 49876240)) else (if q < 49943629 then (q == 49878243) else (if q < 50045439 then (q == 49943629) else (q == 50045439))))) else (if q < 50378580 then (if q < 50310870 then (if q < 50208482 then (q == 50205872) else (q == 50208482)) else (if q < 50329711 then (q == 50310870) else (q == 50329711))) else (if q < 50607041 then (if q < 50490223 then (q == 50378580) else (q == 50490223)) else (if q < 50625778 then (q == 50607041) else (if q < 50890631 then (q == 50625778) else (q == 50890631))))))))) else (if q < 57399126 then (if q < 53586420 then (if q < 52138503 then (if q < 51493356 then (if q < 51126115 then (if q < 51058405 then (if q < 51057827 then (q == 50956017) else (q == 51057827)) else (if q < 51095696 then (q == 51058405) else (q == 51095696))) else (if q < 51388358 then (if q < 51323258 then (q == 51126115) else (q == 51323258)) else (if q < 51390968 then (q == 51388358) else (if q < 51391546 then (q == 51390968) else (q == 51391546))))) else (if q < 51842332 then (if q < 51653789 then (if q < 51638166 then (q == 51493356) else (q == 51638166)) else (if q < 51734529 then (q == 51653789) else (q == 51734529))) else (if q < 51959150 then (if q < 51843231 then (q == 51842332) else (q == 51843231)) else (if q < 52070793 then (q == 51959150) else (if q < 52073695 then (q == 52070793) else (q == 52073695)))))) else (if q < 52857622 then (if q < 52403934 then (if q < 52240891 then (if q < 52224938 then (q == 52138503) else (q == 52224938)) else (if q < 52401324 then (q == 52240891) else (q == 52401324))) else (if q < 52574032 then (if q < 52505744 then (q == 52403934) else (q == 52505744)) else (if q < 52657565 then (q == 52574032) else (if q < 52836275 then (q == 52657565) else (q == 52836275))))) else (if q < 53141636 then (if q < 53024818 then (if q < 52974440 then (q == 52857622) else (q == 52974440)) else (if q < 53086083 then (q == 53024818) else (q == 53086083))) else (if q < 53290249 then (if q < 53253279 then (q == 53141636) else (q == 53253279)) else (if q < 53407067 then (q == 53290249) else (if q < 53583810 then (q == 53407067) else (q == 53583810))))))) else (if q < 55337088 then (if q < 54472735 then (if q < 53840051 then (if q < 53672855 then (if q < 53605157 then (q == 53586420) else (q == 53605157)) else (if q < 53721975 then (q == 53672855) else (q == 53721975))) else (if q < 54037784 then (if q < 53926141 then (q == 53840051) else (q == 53926141)) else (if q < 54154602 then (q == 54037784) else (if q < 54420390 then (q == 54154602) else (q == 54420390))))) else (if q < 54941431 then (if q < 54608290 then (if q < 54589553 then (q == 54472735) else (q == 54589553)) else (if q < 54938529 then (q == 54608290) else (q == 54938529))) else (if q < 55108627 then (if q < 55053074 then (q == 54941431) else (q == 55053074)) else (if q < 55169892 then (q == 55108627) else (if q < 55220270 then (q == 55169892) else (q == 55220270)))))) else (if q < 56383836 then (if q < 55951209 then (if q < 55620678 then (if q < 55374058 then (q == 55337088) else (q == 55374058)) else (if q < 55688966 then (q == 55620678) else (q == 55688966))) else (if q < 56056207 then (if q < 55953819 then (q == 55951209) else (q == 55953819)) else (if q < 56121015 then (q == 56056207) else (if q < 56121593 then (q == 56121015) else (q == 56121593))))) else (if q < 56803742 then (if q < 56556544 then (if q < 56386446 then (q == 56383836) else (q == 56386446)) else (if q < 56701354 then (q == 56556544) else (q == 56701354))) else (if q < 57133981 then (if q < 57068595 then (q == 56803742) else (q == 57068595)) else (if q < 57136883 then (q == 57133981) else (if q < 57304079 then (q == 57136883) else (q == 57304079)))))))) else (if q < 63437411 then (if q < 60229571 then (if q < 58316467 then (if q < 57704487 then (if q < 57568932 then (if q < 57566322 then (q == 57399126) else (q == 57566322)) else (if q < 57587669 then (q == 57568932) else (q == 57587669))) else (if q < 58145762 then (if q < 57816130 then (q == 57704487) else (q == 57816130)) else (if q < 58146661 then (q == 58145762) else (if q < 58149271 then (q == 58146661) else (q == 58149271))))) else (if q < 59328248 then (if q < 59035586 then (if q < 58402902 then (q == 58316467) else (q == 58402902)) else (if q < 59152404 then (q == 59035586) else (q == 59152404))) else (if q < 59671478 then (if q < 59593679 then (q == 59328248) else (q == 59593679)) else (if q < 59783121 then (q == 59671478) else (if q < 59899939 then (q == 59783121) else (q == 59899939)))))) else (if q < 61866930 then (if q < 61119395 then (if q < 60683866 then (if q < 60341214 then (q == 60229571) else (q == 60341214)) else (if q < 60776165 then (q == 60683866) else (q == 60776165))) else (if q < 61412057 then (if q < 61241959 then (q == 61119395) else (q == 61241959)) else (if q < 61523700 then (q == 61412057) else (if q < 61677488 then (q == 61523700) else (q == 61677488))))) else (if q < 62425023 then (if q < 62131783 then (if q < 62129173 then (q == 61866930) else (q == 62129173)) else (if q < 62424445 then (q == 62131783) else (q == 62424445))) else (if q < 62859974 then (if q < 62689876 then (q == 62425023) else (q == 62689876)) else (if q < 62879318 then (q == 62859974) else (if q < 63208950 then (q == 62879318) else (q == 63208950))))))) else (if q < 67422825 then (if q < 65404402 then (if q < 64323726 then (if q < 63872362 then (if q < 63607509 then (q == 63437411) else (q == 63607509)) else (if q < 63891099 then (q == 63872362) else (q == 63891099))) else (if q < 64619897 then (if q < 64391436 then (q == 64323726) else (q == 64391436)) else (if q < 64656867 then (q == 64619897) else (if q < 65339016 then (q == 64656867) else (q == 65339016))))) else (if q < 66086551 then (if q < 65839353 then (if q < 65506212 then (q == 65404402) else (q == 65506212)) else (if q < 65974908 then (q == 65839353) else (q == 65974908))) else (if q < 66586888 then (if q < 66407535 then (q == 66086551) else (q == 66407535)) else (if q < 66987296 then (q == 66586888) else (if q < 67419923 then (q == 66987296) else (q == 67419923)))))) else (if q < 70402204 then (if q < 68602409 then (if q < 68170360 then (if q < 67590021 then (q == 67422825) else (q == 67590021)) else (if q < 68435213 then (q == 68170360) else (q == 68435213))) else (if q < 69182748 then (if q < 68954287 then (q == 68602409) else (q == 68954287)) else (if q < 69386914 then (q == 69182748) else (if q < 70069063 then (q == 69386914) else (q == 70069063))))) else (if q < 73165260 then (if q < 71149739 then (if q < 70569400 then (q == 70402204) else (q == 70569400)) else (if q < 72152872 then (q == 71149739) else (q == 72152872))) else (if q < 75690344 then (if q < 75132251 then (q == 73165260) else (q == 75132251)) else (if q < 76872830 then (q == 75690344) else (if q < 81435681 then (q == 76872830) else (q == 81435681))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 247535153 17295624 hit4) (upCost.drop 0) 4 82190706 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 16) 2 81435681 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 16) 1 61903728 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 15) 2 81435681 0 = false := by
  change scan (hit4) (19531953 :: downCost.drop 16) 2 81435681 0 = false
  exact scan_reassemble (hit4) 19531953 (downCost.drop 16) 2 81435681 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 15) 1 62203247 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 14) 2 81435681 0 = false := by
  change scan (hit4) (19232434 :: downCost.drop 15) 2 81435681 0 = false
  exact scan_reassemble (hit4) 19232434 (downCost.drop 15) 2 81435681 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 14) 1 62694700 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 13) 2 81435681 0 = false := by
  change scan (hit4) (18740981 :: downCost.drop 14) 2 81435681 0 = false
  exact scan_reassemble (hit4) 18740981 (downCost.drop 14) 2 81435681 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 13) 1 63240036 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 12) 2 81435681 0 = false := by
  change scan (hit4) (18195645 :: downCost.drop 13) 2 81435681 0 = false
  exact scan_reassemble (hit4) 18195645 (downCost.drop 13) 2 81435681 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 12) 1 63434442 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 11) 2 81435681 0 = false := by
  change scan (hit4) (18001239 :: downCost.drop 12) 2 81435681 0 = false
  exact scan_reassemble (hit4) 18001239 (downCost.drop 12) 2 81435681 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 11) 1 64507693 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 10) 2 81435681 0 = false := by
  change scan (hit4) (16927988 :: downCost.drop 11) 2 81435681 0 = false
  exact scan_reassemble (hit4) 16927988 (downCost.drop 11) 2 81435681 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 10) 1 64743629 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 9) 2 81435681 0 = false := by
  change scan (hit4) (16692052 :: downCost.drop 10) 2 81435681 0 = false
  exact scan_reassemble (hit4) 16692052 (downCost.drop 10) 2 81435681 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 9) 1 65238006 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 8) 2 81435681 0 = false := by
  change scan (hit4) (16197675 :: downCost.drop 9) 2 81435681 0 = false
  exact scan_reassemble (hit4) 16197675 (downCost.drop 9) 2 81435681 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 8) 1 65496759 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 7) 2 81435681 0 = false := by
  change scan (hit4) (15938922 :: downCost.drop 8) 2 81435681 0 = false
  exact scan_reassemble (hit4) 15938922 (downCost.drop 8) 2 81435681 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 7) 1 67221260 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 6) 2 81435681 0 = false := by
  change scan (hit4) (14214421 :: downCost.drop 7) 2 81435681 0 = false
  exact scan_reassemble (hit4) 14214421 (downCost.drop 7) 2 81435681 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 6) 1 69266485 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 5) 2 81435681 0 = false := by
  change scan (hit4) (12169196 :: downCost.drop 6) 2 81435681 0 = false
  exact scan_reassemble (hit4) 12169196 (downCost.drop 6) 2 81435681 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 5) 1 70025920 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 4) 2 81435681 0 = false := by
  change scan (hit4) (11409761 :: downCost.drop 5) 2 81435681 0 = false
  exact scan_reassemble (hit4) 11409761 (downCost.drop 5) 2 81435681 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 4) 1 70421006 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 3) 2 81435681 0 = false := by
  change scan (hit4) (11014675 :: downCost.drop 4) 2 81435681 0 = false
  exact scan_reassemble (hit4) 11014675 (downCost.drop 4) 2 81435681 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 3) 1 71242827 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 2) 2 81435681 0 = false := by
  change scan (hit4) (10192854 :: downCost.drop 3) 2 81435681 0 = false
  exact scan_reassemble (hit4) 10192854 (downCost.drop 3) 2 81435681 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 2) 1 72557465 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 1) 2 81435681 0 = false := by
  change scan (hit4) (8878216 :: downCost.drop 2) 2 81435681 0 = false
  exact scan_reassemble (hit4) 8878216 (downCost.drop 2) 2 81435681 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 1) 1 73018273 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 2 81435681 0 = false := by
  change scan (hit4) (8417408 :: downCost.drop 1) 2 81435681 0 = false
  exact scan_reassemble (hit4) 8417408 (downCost.drop 1) 2 81435681 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 247535153 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 247535153 99486330 2 4 17295624 18050649 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8417408,8878216] : List ℕ).toFinset downCost.toFinset 2 8878216 17295624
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := SparseExchangePoints.answer
