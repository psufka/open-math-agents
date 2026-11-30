import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def queries : List ℕ := [341276146,342458632,347021483]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 241599926+105421557 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 38990881 then (if q < 33838135 then (if q < 31871144 then (if q < 30899170 then (if q < 30467121 then (if q < 30348584 then (if q < 30201473 then (if q < 30127955 then (q == 30118502) else (if q < 30130565 then (q == 30127955) else (q == 30130565))) else (if q < 30287833 then (if q < 30235758 then (q == 30201473) else (q == 30235758)) else (if q < 30297855 then (q == 30287833) else (q == 30297855)))) else (if q < 30423227 then (if q < 30352576 then (q == 30348584) else (if q < 30356121 then (q == 30352576) else (q == 30356121))) else (if q < 30464219 then (if q < 30423805 then (q == 30423227) else (q == 30423805)) else (if q < 30466326 then (q == 30464219) else (q == 30466326))))) else (if q < 30688658 then (if q < 30618364 then (if q < 30485063 then (q == 30467121) else (if q < 30531929 then (q == 30485063) else (q == 30531929))) else (if q < 30634317 then (if q < 30620974 then (q == 30618364) else (q == 30620974)) else (if q < 30636927 then (q == 30634317) else (q == 30636927)))) else (if q < 30788748 then (if q < 30723362 then (if q < 30698263 then (q == 30688658) else (q == 30698263)) else (if q < 30788170 then (q == 30723362) else (q == 30788170))) else (if q < 30858756 then (if q < 30797360 then (q == 30788748) else (q == 30797360)) else (if q < 30878100 then (q == 30858756) else (q == 30878100)))))) else (if q < 31351717 then (if q < 31133792 then (if q < 30985400 then (if q < 30917690 then (q == 30899170) else (if q < 30967458 then (q == 30917690) else (q == 30967458))) else (if q < 31053601 then (if q < 31050991 then (q == 30985400) else (q == 31050991)) else (if q < 31130890 then (q == 31053601) else (q == 31130890)))) else (if q < 31223699 then (if q < 31207732 then (q == 31133792) else (if q < 31213861 then (q == 31207732) else (q == 31213861))) else (if q < 31251048 then (if q < 31250831 then (q == 31223699) else (q == 31250831)) else (if q < 31300988 then (q == 31251048) else (q == 31300988))))) else (if q < 31535062 then (if q < 31418244 then (if q < 31367866 then (q == 31351717) else (if q < 31368509 then (q == 31367866) else (q == 31368509))) else (if q < 31470897 then (if q < 31436193 then (q == 31418244) else (q == 31436193)) else (if q < 31479509 then (q == 31470897) else (q == 31479509)))) else (if q < 31735750 then (if q < 31646705 then (if q < 31606291 then (q == 31535062) else (q == 31606291)) else (if q < 31683675 then (q == 31646705) else (q == 31683675))) else (if q < 31801136 then (if q < 31800493 then (q == 31735750) else (q == 31800493)) else (if q < 31804038 then (q == 31801136) else (q == 31804038))))))) else (if q < 32680515 then (if q < 32254824 then (if q < 31998583 then (if q < 31932980 then (if q < 31881327 then (q == 31871144) else (if q < 31889881 then (q == 31881327) else (q == 31889881))) else (if q < 31979846 then (if q < 31971234 then (q == 31932980) else (q == 31971234)) else (if q < 31998366 then (q == 31979846) else (q == 31998366)))) else (if q < 32115401 then (if q < 32066281 then (q == 31998583) else (if q < 32100176 then (q == 32066281) else (q == 32100176))) else (if q < 32233477 then (if q < 32146180 then (q == 32115401) else (q == 32146180)) else (if q < 32236087 then (q == 32233477) else (q == 32236087))))) else (if q < 32431210 then (if q < 32322508 then (if q < 32313376 then (q == 32254824) else (if q < 32319567 then (q == 32313376) else (q == 32319567))) else (if q < 32371642 then (if q < 32364105 then (q == 32322508) else (q == 32364105)) else (if q < 32390218 then (q == 32371642) else (q == 32390218)))) else (if q < 32568872 then (if q < 32483285 then (if q < 32433317 then (q == 32431210) else (q == 32433317)) else (if q < 32548028 then (q == 32483285) else (q == 32548028))) else (if q < 32655649 then (if q < 32618679 then (q == 32568872) else (q == 32618679)) else (if q < 32665254 then (q == 32655649) else (q == 32665254)))))) else (if q < 33337798 then (if q < 32983622 then (if q < 32816426 then (if q < 32812917 then (q == 32680515) else (if q < 32813816 then (q == 32812917) else (q == 32813816))) else (if q < 32893715 then (if q < 32866161 then (q == 32816426) else (q == 32866161)) else (if q < 32982979 then (q == 32893715) else (q == 32982979)))) else (if q < 33097881 then (if q < 33001716 then (if q < 33001499 then (q == 32983622) else (q == 33001499)) else (if q < 33004326 then (q == 33001716) else (q == 33004326))) else (if q < 33331955 then (if q < 33180852 then (q == 33097881) else (q == 33180852)) else (if q < 33334857 then (q == 33331955) else (q == 33334857))))) else (if q < 33581260 then (if q < 33502053 then (if q < 33403184 then (q == 33337798) else (if q < 33446500 then (q == 33403184) else (q == 33446500))) else (if q < 33562419 then (if q < 33504994 then (q == 33502053) else (q == 33504994)) else (if q < 33563318 then (q == 33562419) else (q == 33563318)))) else (if q < 33751861 then (if q < 33702741 then (if q < 33613696 then (q == 33581260) else (q == 33613696)) else (if q < 33730514 then (q == 33702741) else (q == 33730514))) else (if q < 33780030 then (if q < 33767484 then (q == 33751861) else (q == 33767484)) else (if q < 33819559 then (q == 33780030) else (q == 33819559)))))))) else (if q < 36079212 then (if q < 34896726 then (if q < 34331096 then (if q < 34085333 then (if q < 34013887 then (if q < 33973690 then (q == 33838135) else (if q < 33995403 then (q == 33973690) else (q == 33995403))) else (if q < 34016789 then (if q < 34014104 then (q == 34013887) else (q == 34014104)) else (if q < 34082392 then (q == 34016789) else (q == 34082392)))) else (if q < 34256132 then (if q < 34113171 then (q == 34085333) else (if q < 34183985 then (q == 34113171) else (q == 34183985))) else (if q < 34280367 then (if q < 34260834 then (q == 34256132) else (q == 34260834)) else (if q < 34309954 then (q == 34280367) else (q == 34309954))))) else (if q < 34515019 then (if q < 34406317 then (if q < 34338633 then (q == 34331096) else (if q < 34347245 then (q == 34338633) else (q == 34347245))) else (if q < 34450276 then (if q < 34449633 then (q == 34406317) else (q == 34449633)) else (if q < 34514441 then (q == 34450276) else (q == 34514441)))) else (if q < 34764324 then (if q < 34585670 then (if q < 34567094 then (q == 34515019) else (q == 34567094)) else (if q < 34744905 then (q == 34585670) else (q == 34744905))) else (if q < 34860706 then (if q < 34779872 then (q == 34764324) else (q == 34779872)) else (if q < 34889189 then (q == 34860706) else (q == 34889189)))))) else (if q < 35527407 then (if q < 35197168 then (if q < 35008369 then (if q < 34949970 then (q == 34896726) else (if q < 34986078 then (q == 34949970) else (q == 34986078))) else (if q < 35094780 then (if q < 35029177 then (q == 35008369) else (q == 35029177)) else (if q < 35196373 then (q == 35094780) else (q == 35196373)))) else (if q < 35421607 then (if q < 35351021 then (if q < 35199778 then (q == 35197168) else (q == 35199778)) else (if q < 35418705 then (q == 35351021) else (q == 35418705))) else (if q < 35462021 then (if q < 35443320 then (q == 35421607) else (q == 35443320)) else (if q < 35492440 then (q == 35462021) else (q == 35492440))))) else (if q < 35776712 then (if q < 35548251 then (if q < 35529410 then (q == 35527407) else (if q < 35530309 then (q == 35529410) else (q == 35530309))) else (if q < 35697505 then (if q < 35588803 then (q == 35548251) else (q == 35588803)) else (if q < 35757871 then (q == 35697505) else (q == 35757871)))) else (if q < 35962358 then (if q < 35863839 then (if q < 35786550 then (q == 35776712) else (q == 35786550)) else (if q < 35909114 then (q == 35863839) else (q == 35909114))) else (if q < 35981095 then (if q < 35980878 then (q == 35962358) else (q == 35980878)) else (if q < 36071675 then (q == 35981095) else (q == 36071675))))))) else (if q < 37429012 then (if q < 36709893 then (if q < 36433995 then (if q < 36190855 then (if q < 36097913 then (q == 36079212) else (if q < 36169142 then (q == 36097913) else (q == 36169142))) else (if q < 36276945 then (if q < 36209556 then (q == 36190855) else (q == 36209556)) else (if q < 36344643 then (q == 36276945) else (q == 36344643)))) else (if q < 36541798 then (if q < 36534085 then (q == 36433995) else (if q < 36539188 then (q == 36534085) else (q == 36539188))) else (if q < 36601191 then (if q < 36542697 then (q == 36541798) else (q == 36542697)) else (if q < 36663027 then (q == 36601191) else (q == 36663027))))) else (if q < 36996168 then (if q < 36798938 then (if q < 36711896 then (q == 36709893) else (if q < 36796328 then (q == 36711896) else (q == 36796328))) else (if q < 36940357 then (if q < 36876227 then (q == 36798938) else (q == 36876227)) else (if q < 36953069 then (q == 36940357) else (q == 36953069)))) else (if q < 37181530 then (if q < 37092178 then (if q < 37091600 then (q == 36996168) else (q == 37091600)) else (if q < 37163364 then (q == 37092178) else (q == 37163364))) else (if q < 37357031 then (if q < 37289333 then (q == 37181530) else (q == 37289333)) else (if q < 37385696 then (q == 37357031) else (q == 37385696)))))) else (if q < 38274664 then (if q < 37724862 then (if q < 37545830 then (if q < 37459431 then (q == 37429012) else (if q < 37527129 then (q == 37459431) else (q == 37527129))) else (if q < 37721674 then (if q < 37546473 then (q == 37545830) else (q == 37546473)) else (if q < 37724284 then (q == 37721674) else (q == 37724284)))) else (if q < 38064904 then (if q < 37876105 then (if q < 37743703 then (q == 37724862) else (q == 37743703)) else (if q < 37987105 then (q == 37876105) else (q == 37987105))) else (if q < 38104566 then (if q < 38067845 then (q == 38064904) else (q == 38067845)) else (if q < 38176547 then (q == 38104566) else (q == 38176547))))) else (if q < 38568182 then (if q < 38400986 then (if q < 38292466 then (q == 38274664) else (if q < 38293365 then (q == 38292466) else (q == 38293365))) else (if q < 38539517 then (if q < 38471819 then (q == 38400986) else (q == 38471819)) else (if q < 38558254 then (q == 38539517) else (q == 38558254)))) else (if q < 38737250 then (if q < 38625607 then (if q < 38622997 then (q == 38568182) else (q == 38622997)) else (if q < 38734640 then (q == 38625607) else (q == 38734640))) else (if q < 38843218 then (if q < 38746836 then (q == 38737250) else (q == 38746836)) else (if q < 38907348 then (q == 38843218) else (q == 38907348))))))))) else (if q < 46562887 then (if q < 42089980 then (if q < 40525209 then (if q < 39759224 then (if q < 39324022 then (if q < 39148521 then (if q < 39058591 then (q == 38990881) else (if q < 39077292 then (q == 39058591) else (q == 39077292))) else (if q < 39287052 then (if q < 39169591 then (q == 39148521) else (q == 39169591)) else (if q < 39307756 then (q == 39287052) else (q == 39307756)))) else (if q < 39474952 then (if q < 39373142 then (q == 39324022) else (if q < 39401311 then (q == 39373142) else (q == 39401311))) else (if q < 39635385 then (if q < 39512821 then (q == 39474952) else (q == 39512821)) else (if q < 39740383 then (q == 39635385) else (q == 39740383))))) else (if q < 40070914 then (if q < 39917126 then (if q < 39805483 then (q == 39759224) else (if q < 39808093 then (q == 39805483) else (q == 39808093))) else (if q < 40006171 then (if q < 39919736 then (q == 39917126) else (q == 39919736)) else (if q < 40055291 then (q == 40006171) else (q == 40055291)))) else (if q < 40259457 then (if q < 40151654 then (if q < 40071557 then (q == 40070914) else (q == 40071557)) else (if q < 40173367 then (q == 40151654) else (q == 40173367))) else (if q < 40487918 then (if q < 40260356 then (q == 40259457) else (q == 40260356)) else (if q < 40506508 then (q == 40487918) else (q == 40506508)))))) else (if q < 41271845 then (if q < 40818449 then (if q < 40634526 then (if q < 40555628 then (q == 40525209) else (if q < 40583797 then (q == 40555628) else (q == 40583797))) else (if q < 40753706 then (if q < 40642063 then (q == 40634526) else (q == 40642063)) else (if q < 40817871 then (q == 40753706) else (q == 40817871)))) else (if q < 41083302 then (if q < 40922869 then (if q < 40821059 then (q == 40818449) else (q == 40821059)) else (if q < 41074690 then (q == 40922869) else (q == 41074690))) else (if q < 41253400 then (if q < 41164042 then (q == 41083302) else (q == 41164042)) else (if q < 41254043 then (q == 41253400) else (q == 41254043))))) else (if q < 41670404 then (if q < 41441943 then (if q < 41272744 then (q == 41271845) else (if q < 41274747 then (q == 41272744) else (q == 41274747))) else (if q < 41602376 then (if q < 41503208 then (q == 41441943) else (q == 41503208)) else (if q < 41654451 then (q == 41602376) else (q == 41654451)))) else (if q < 42000935 then (if q < 41726215 then (if q < 41707374 then (q == 41670404) else (q == 41707374)) else (if q < 41830837 then (q == 41726215) else (q == 41830837))) else (if q < 42022282 then (if q < 42003545 then (q == 42000935) else (q == 42003545)) else (if q < 42087078 then (q == 42022282) else (q == 42087078))))))) else (if q < 43899638 then (if q < 43034670 then (if q < 42454909 then (if q < 42284308 then (if q < 42257176 then (q == 42089980) else (if q < 42265788 then (q == 42257176) else (q == 42265788))) else (if q < 42287135 then (if q < 42284525 then (q == 42284308) else (q == 42284525)) else (if q < 42454331 then (q == 42287135) else (q == 42454331)))) else (if q < 42784862 then (if q < 42717152 then (q == 42454909) else (if q < 42719762 then (q == 42717152) else (q == 42719762))) else (if q < 42889860 then (if q < 42837515 then (q == 42784862) else (q == 42837515)) else (if q < 43013323 then (q == 42889860) else (q == 43013323))))) else (if q < 43467297 then (if q < 43131033 then (if q < 43050293 then (q == 43034670) else (if q < 43102368 then (q == 43050293) else (q == 43102368))) else (if q < 43355654 then (if q < 43269564 then (q == 43131033) else (q == 43269564)) else (if q < 43466794 then (q == 43355654) else (q == 43466794)))) else (if q < 43689126 then (if q < 43621442 then (if q < 43470199 then (q == 43467297) else (q == 43470199)) else (if q < 43637395 then (q == 43621442) else (q == 43637395))) else (if q < 43797828 then (if q < 43732442 then (q == 43689126) else (q == 43732442)) else (if q < 43849903 then (q == 43797828) else (q == 43849903)))))) else (if q < 44980314 then (if q < 44479977 then (if q < 44054069 then (if q < 43902248 then (q == 43899638) else (if q < 44037803 then (q == 43902248) else (q == 44037803))) else (if q < 44368334 then (if q < 44232779 then (q == 44054069) else (q == 44232779)) else (if q < 44370944 then (q == 44368334) else (q == 44370944)))) else (if q < 44736218 then (if q < 44538140 then (if q < 44482587 then (q == 44479977) else (q == 44482587)) else (if q < 44649783 then (q == 44538140) else (q == 44649783))) else (if q < 44803571 then (if q < 44800961 then (q == 44736218) else (q == 44800961)) else (if q < 44871612 then (q == 44803571) else (q == 44871612))))) else (if q < 45551106 then (if q < 45146648 then (if q < 45069359 then (q == 44980314) else (if q < 45118479 then (q == 45069359) else (q == 45118479))) else (if q < 45380722 then (if q < 45236555 then (q == 45146648) else (q == 45236555)) else (if q < 45485720 then (q == 45380722) else (q == 45485720)))) else (if q < 45983447 then (if q < 45816251 then (if q < 45813349 then (q == 45551106) else (q == 45813349)) else (if q < 45816894 then (q == 45816251) else (q == 45816894))) else (if q < 46004794 then (if q < 45986057 then (q == 45983447) else (q == 45986057)) else (if q < 46233255 then (q == 46004794) else (q == 46233255)))))))) else (if q < 53320612 then (if q < 49542266 then (if q < 47832415 then (if q < 47017182 then (if q < 46733592 then (if q < 46563786 then (q == 46562887) else (if q < 46566396 then (q == 46563786) else (q == 46566396))) else (if q < 46828639 then (if q < 46820027 then (q == 46733592) else (q == 46820027)) else (if q < 46995835 then (q == 46828639) else (q == 46995835)))) else (if q < 47575275 then (if q < 47347713 then (q == 47017182) else (if q < 47452711 then (q == 47347713) else (q == 47452711))) else (if q < 47745373 then (if q < 47576174 then (q == 47575275) else (q == 47576174)) else (if q < 47780340 then (q == 47745373) else (q == 47780340))))) else (if q < 48758339 then (if q < 48200246 then (if q < 48010804 then (q == 47832415) else (if q < 48029645 then (q == 48010804) else (q == 48029645))) else (if q < 48465099 then (if q < 48462489 then (q == 48200246) else (q == 48462489)) else (if q < 48757761 then (q == 48465099) else (q == 48757761)))) else (if q < 49100991 then (if q < 48962826 then (if q < 48795630 then (q == 48758339) else (q == 48795630)) else (if q < 49023192 then (q == 48962826) else (q == 49023192))) else (if q < 49212634 then (if q < 49193290 then (q == 49100991) else (q == 49193290)) else (if q < 49434463 then (q == 49212634) else (q == 49434463)))))) else (if q < 51296443 then (if q < 50357499 then (if q < 49770727 then (if q < 49543165 then (q == 49542266) else (if q < 49659084 then (q == 49543165) else (q == 49659084))) else (if q < 49940825 then (if q < 49799406 then (q == 49770727) else (q == 49799406)) else (if q < 50205678 then (q == 49940825) else (q == 50205678)))) else (if q < 50841570 then (if q < 50548908 then (if q < 50546298 then (q == 50357499) else (q == 50546298)) else (if q < 50724752 then (q == 50548908) else (q == 50724752))) else (if q < 50990183 then (if q < 50953213 then (q == 50841570) else (q == 50953213)) else (if q < 51107001 then (q == 50990183) else (q == 51107001))))) else (if q < 52289487 then (if q < 51626075 then (if q < 51539985 then (q == 51296443) else (if q < 51558686 then (q == 51539985) else (q == 51558686))) else (if q < 51854536 then (if q < 51737718 then (q == 51626075) else (q == 51737718)) else (if q < 52172669 then (q == 51854536) else (q == 52172669)))) else (if q < 52808561 then (if q < 52638463 then (if q < 52308224 then (q == 52289487) else (q == 52308224)) else (if q < 52740851 then (q == 52638463) else (q == 52740851))) else (if q < 53037022 then (if q < 52920204 then (q == 52808561) else (q == 52920204)) else (if q < 53073992 then (q == 53037022) else (q == 53073992))))))) else (if q < 57483055 then (if q < 55004013 then (if q < 54083770 then (if q < 53756141 then (if q < 53525677 then (q == 53320612) else (if q < 53753239 then (q == 53525677) else (q == 53753239))) else (if q < 53821527 then (if q < 53820949 then (q == 53756141) else (q == 53820949)) else (if q < 53923337 then (q == 53821527) else (q == 53923337)))) else (if q < 54503676 then (if q < 54086380 then (q == 54083770) else (if q < 54256478 then (q == 54086380) else (q == 54256478))) else (if q < 54833915 then (if q < 54768529 then (q == 54503676) else (q == 54768529)) else (if q < 54935725 then (q == 54833915) else (q == 54935725))))) else (if q < 55837048 then (if q < 55287603 then (if q < 55266256 then (q == 55004013) else (if q < 55268866 then (q == 55266256) else (q == 55268866))) else (if q < 55516064 then (if q < 55404421 then (q == 55287603) else (q == 55404421)) else (if q < 55720230 then (q == 55516064) else (q == 55720230)))) else (if q < 56852338 then (if q < 56102836 then (if q < 56016401 then (q == 55837048) else (q == 56016401)) else (if q < 56735520 then (q == 56102836) else (q == 56735520))) else (if q < 57019534 then (if q < 56902716 then (q == 56852338) else (q == 56902716)) else (if q < 57371412 then (q == 57019534) else (q == 57371412)))))) else (if q < 61582385 then (if q < 58986525 then (if q < 58383800 then (if q < 57599873 then (q == 57483055) else (if q < 57804039 then (q == 57599873) else (q == 57804039))) else (if q < 58816427 then (if q < 58486188 then (q == 58383800) else (q == 58486188)) else (if q < 58819329 then (q == 58816427) else (q == 58819329)))) else (if q < 59831717 then (if q < 59566864 then (if q < 59498576 then (q == 58986525) else (q == 59498576)) else (if q < 59829107 then (q == 59566864) else (q == 59829107))) else (if q < 60579252 then (if q < 59998913 then (q == 59831717) else (q == 59998913)) else (if q < 61465567 then (q == 60579252) else (q == 61465567))))) else (if q < 65289955 then (if q < 63549376 then (if q < 62023660 then (q == 61582385) else (if q < 63206146 then (q == 62023660) else (q == 63206146))) else (if q < 64561764 then (if q < 64107469 then (q == 63549376) else (q == 64107469)) else (if q < 65119857 then (q == 64561764) else (q == 65119857)))) else (if q < 68269334 then (if q < 67086848 then (if q < 66302343 then (q == 65289955) else (q == 66302343)) else (if q < 67768997 then (q == 67086848) else (q == 67768997))) else (if q < 70865194 then (if q < 69852806 then (q == 68269334) else (q == 69852806)) else (if q < 72832185 then (q == 70865194) else (q == 72832185))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 241599926 30085745 hit5) (upCost.drop 0) 5 75335812 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 34) 3 72832185 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 34) 2 50442896 22389289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 33) 3 72832185 0 = false := by
  change scan (hit5) (22389289 :: downCost.drop 34) 3 72832185 0 = false
  exact scan_reassemble (hit5) 22389289 (downCost.drop 34) 3 72832185 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 33) 2 50464815 22367370 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 32) 3 72832185 0 = false := by
  change scan (hit5) (22367370 :: downCost.drop 33) 3 72832185 0 = false
  exact scan_reassemble (hit5) 22367370 (downCost.drop 33) 3 72832185 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 32) 2 50477259 22354926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 31) 3 72832185 0 = false := by
  change scan (hit5) (22354926 :: downCost.drop 32) 3 72832185 0 = false
  exact scan_reassemble (hit5) 22354926 (downCost.drop 32) 3 72832185 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 31) 2 50521225 22310960 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 30) 3 72832185 0 = false := by
  change scan (hit5) (22310960 :: downCost.drop 31) 3 72832185 0 = false
  exact scan_reassemble (hit5) 22310960 (downCost.drop 31) 3 72832185 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 30) 2 50556676 22275509 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 29) 3 72832185 0 = false := by
  change scan (hit5) (22275509 :: downCost.drop 30) 3 72832185 0 = false
  exact scan_reassemble (hit5) 22275509 (downCost.drop 30) 3 72832185 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 29) 2 50620359 22211826 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 28) 3 72832185 0 = false := by
  change scan (hit5) (22211826 :: downCost.drop 29) 3 72832185 0 = false
  exact scan_reassemble (hit5) 22211826 (downCost.drop 29) 3 72832185 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 28) 2 50727805 22104380 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 27) 3 72832185 0 = false := by
  change scan (hit5) (22104380 :: downCost.drop 28) 3 72832185 0 = false
  exact scan_reassemble (hit5) 22104380 (downCost.drop 28) 3 72832185 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 27) 2 50792518 22039667 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 26) 3 72832185 0 = false := by
  change scan (hit5) (22039667 :: downCost.drop 27) 3 72832185 0 = false
  exact scan_reassemble (hit5) 22039667 (downCost.drop 27) 3 72832185 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 26) 2 50827895 22004290 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 25) 3 72832185 0 = false := by
  change scan (hit5) (22004290 :: downCost.drop 26) 3 72832185 0 = false
  exact scan_reassemble (hit5) 22004290 (downCost.drop 26) 3 72832185 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 25) 2 50905098 21927087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 24) 3 72832185 0 = false := by
  change scan (hit5) (21927087 :: downCost.drop 25) 3 72832185 0 = false
  exact scan_reassemble (hit5) 21927087 (downCost.drop 25) 3 72832185 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 24) 2 50947092 21885093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 23) 3 72832185 0 = false := by
  change scan (hit5) (21885093 :: downCost.drop 24) 3 72832185 0 = false
  exact scan_reassemble (hit5) 21885093 (downCost.drop 24) 3 72832185 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 23) 2 51038297 21793888 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 22) 3 72832185 0 = false := by
  change scan (hit5) (21793888 :: downCost.drop 23) 3 72832185 0 = false
  exact scan_reassemble (hit5) 21793888 (downCost.drop 23) 3 72832185 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 22) 2 51442869 21389316 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 21) 3 72832185 0 = false := by
  change scan (hit5) (21389316 :: downCost.drop 22) 3 72832185 0 = false
  exact scan_reassemble (hit5) 21389316 (downCost.drop 22) 3 72832185 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 21) 2 51586016 21246169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 20) 3 72832185 0 = false := by
  change scan (hit5) (21246169 :: downCost.drop 21) 3 72832185 0 = false
  exact scan_reassemble (hit5) 21246169 (downCost.drop 21) 3 72832185 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 20) 2 51826747 21005438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 19) 3 72832185 0 = false := by
  change scan (hit5) (21005438 :: downCost.drop 20) 3 72832185 0 = false
  exact scan_reassemble (hit5) 21005438 (downCost.drop 20) 3 72832185 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 19) 2 51914354 20917831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 18) 3 72832185 0 = false := by
  change scan (hit5) (20917831 :: downCost.drop 19) 3 72832185 0 = false
  exact scan_reassemble (hit5) 20917831 (downCost.drop 19) 3 72832185 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 18) 2 52412618 20419567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan (hit5) (downCost.drop 17) 3 72832185 0 = false := by
  change scan (hit5) (20419567 :: downCost.drop 18) 3 72832185 0 = false
  exact scan_reassemble (hit5) 20419567 (downCost.drop 18) 3 72832185 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan (hit5) (downCost.drop 17) 2 52525123 20307062 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan (hit5) (downCost.drop 16) 3 72832185 0 = false := by
  change scan (hit5) (20307062 :: downCost.drop 17) 3 72832185 0 = false
  exact scan_reassemble (hit5) 20307062 (downCost.drop 17) 3 72832185 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan (hit5) (downCost.drop 16) 2 52890488 19941697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan (hit5) (downCost.drop 15) 3 72832185 0 = false := by
  change scan (hit5) (19941697 :: downCost.drop 16) 3 72832185 0 = false
  exact scan_reassemble (hit5) 19941697 (downCost.drop 16) 3 72832185 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan (hit5) (downCost.drop 15) 2 53300232 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan (hit5) (downCost.drop 14) 3 72832185 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 3 72832185 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 3 72832185 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan (hit5) (downCost.drop 15) 2 53599751 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan (hit5) (downCost.drop 15) 1 34067798 38764387 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan (hit5) (downCost.drop 14) 2 53599751 19232434 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 53599751 19232434 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 53599751 19232434
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan (hit5) (downCost.drop 13) 3 72832185 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 3 72832185 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 3 72832185 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan (hit5) (downCost.drop 15) 2 54091204 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan (hit5) (downCost.drop 15) 1 34559251 38272934 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan (hit5) (downCost.drop 14) 2 54091204 18740981 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 54091204 18740981 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 54091204 18740981
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan (hit5) (downCost.drop 14) 1 34858770 37973415 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan (hit5) (downCost.drop 13) 2 54091204 18740981 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 54091204 18740981 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 54091204 18740981
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan (hit5) (downCost.drop 12) 3 72832185 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 3 72832185 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 3 72832185 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan (hit5) (downCost.drop 15) 2 54636540 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan (hit5) (downCost.drop 15) 1 35104587 37727598 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan (hit5) (downCost.drop 14) 2 54636540 18195645 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 54636540 18195645 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 54636540 18195645
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan (hit5) (downCost.drop 14) 1 35404106 37428079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan (hit5) (downCost.drop 13) 2 54636540 18195645 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 54636540 18195645 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 54636540 18195645
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan (hit5) (downCost.drop 13) 1 35895559 36936626 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan (hit5) (downCost.drop 12) 2 54636540 18195645 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 54636540 18195645 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 54636540 18195645
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan (hit5) (downCost.drop 11) 3 72832185 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 3 72832185 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 3 72832185 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan (hit5) (downCost.drop 15) 2 54830946 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan (hit5) (downCost.drop 15) 1 35298993 37533192 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan (hit5) (downCost.drop 14) 2 54830946 18001239 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 54830946 18001239 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 54830946 18001239
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan (hit5) (downCost.drop 14) 1 35598512 37233673 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan (hit5) (downCost.drop 13) 2 54830946 18001239 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 54830946 18001239 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 54830946 18001239
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan (hit5) (downCost.drop 13) 1 36089965 36742220 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan (hit5) (downCost.drop 12) 2 54830946 18001239 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 54830946 18001239 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 54830946 18001239
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan (hit5) (downCost.drop 12) 1 36635301 36196884 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan (hit5) (downCost.drop 11) 2 54830946 18001239 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 54830946 18001239 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 54830946 18001239
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan (hit5) (downCost.drop 10) 3 72832185 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 3 72832185 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 3 72832185 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan (hit5) (downCost.drop 15) 2 55904197 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan (hit5) (downCost.drop 15) 1 36372244 36459941 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan (hit5) (downCost.drop 14) 2 55904197 16927988 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 55904197 16927988 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 55904197 16927988
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan (hit5) (downCost.drop 14) 1 36671763 36160422 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan (hit5) (downCost.drop 13) 2 55904197 16927988 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 55904197 16927988 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 55904197 16927988
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan (hit5) (downCost.drop 13) 1 37163216 35668969 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan (hit5) (downCost.drop 12) 2 55904197 16927988 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 55904197 16927988 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 55904197 16927988
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan (hit5) (downCost.drop 12) 1 37708552 35123633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan (hit5) (downCost.drop 11) 2 55904197 16927988 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 55904197 16927988 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 55904197 16927988
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan (hit5) (downCost.drop 11) 1 37902958 34929227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan (hit5) (downCost.drop 10) 2 55904197 16927988 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 55904197 16927988 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 55904197 16927988
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan (hit5) (downCost.drop 9) 3 72832185 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 3 72832185 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 3 72832185 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan (hit5) (downCost.drop 15) 2 56140133 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan (hit5) (downCost.drop 15) 1 36608180 36224005 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan (hit5) (downCost.drop 14) 2 56140133 16692052 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 56140133 16692052 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 56140133 16692052
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan (hit5) (downCost.drop 14) 1 36907699 35924486 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan (hit5) (downCost.drop 13) 2 56140133 16692052 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 56140133 16692052 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 56140133 16692052
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan (hit5) (downCost.drop 13) 1 37399152 35433033 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan (hit5) (downCost.drop 12) 2 56140133 16692052 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 56140133 16692052 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 56140133 16692052
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan (hit5) (downCost.drop 12) 1 37944488 34887697 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan (hit5) (downCost.drop 11) 2 56140133 16692052 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 56140133 16692052 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 56140133 16692052
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan (hit5) (downCost.drop 11) 1 38138894 34693291 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan (hit5) (downCost.drop 10) 2 56140133 16692052 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 56140133 16692052 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 56140133 16692052
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan (hit5) (downCost.drop 10) 1 39212145 33620040 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan (hit5) (downCost.drop 9) 2 56140133 16692052 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 56140133 16692052 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 56140133 16692052
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan (hit5) (downCost.drop 8) 3 72832185 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 3 72832185 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 3 72832185 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan (hit5) (downCost.drop 15) 2 56634510 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan (hit5) (downCost.drop 15) 1 37102557 35729628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan (hit5) (downCost.drop 14) 2 56634510 16197675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 56634510 16197675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 56634510 16197675
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan (hit5) (downCost.drop 14) 1 37402076 35430109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan (hit5) (downCost.drop 13) 2 56634510 16197675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 56634510 16197675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 56634510 16197675
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan (hit5) (downCost.drop 13) 1 37893529 34938656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan (hit5) (downCost.drop 12) 2 56634510 16197675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 56634510 16197675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 56634510 16197675
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan (hit5) (downCost.drop 12) 1 38438865 34393320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan (hit5) (downCost.drop 11) 2 56634510 16197675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 56634510 16197675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 56634510 16197675
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan (hit5) (downCost.drop 11) 1 38633271 34198914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan (hit5) (downCost.drop 10) 2 56634510 16197675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 56634510 16197675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 56634510 16197675
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan (hit5) (downCost.drop 10) 1 39706522 33125663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan (hit5) (downCost.drop 9) 2 56634510 16197675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 56634510 16197675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 56634510 16197675
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan (hit5) (downCost.drop 9) 1 39942458 32889727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan (hit5) (downCost.drop 8) 2 56634510 16197675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 56634510 16197675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 56634510 16197675
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan (hit5) (downCost.drop 7) 3 72832185 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 3 72832185 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 3 72832185 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan (hit5) (downCost.drop 15) 2 56893263 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan (hit5) (downCost.drop 15) 1 37361310 35470875 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan (hit5) (downCost.drop 14) 2 56893263 15938922 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 56893263 15938922 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 56893263 15938922
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan (hit5) (downCost.drop 14) 1 37660829 35171356 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan (hit5) (downCost.drop 13) 2 56893263 15938922 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 56893263 15938922 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 56893263 15938922
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan (hit5) (downCost.drop 13) 1 38152282 34679903 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan (hit5) (downCost.drop 12) 2 56893263 15938922 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 56893263 15938922 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 56893263 15938922
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan (hit5) (downCost.drop 12) 1 38697618 34134567 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan (hit5) (downCost.drop 11) 2 56893263 15938922 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 56893263 15938922 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 56893263 15938922
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan (hit5) (downCost.drop 11) 1 38892024 33940161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan (hit5) (downCost.drop 10) 2 56893263 15938922 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 56893263 15938922 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 56893263 15938922
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan (hit5) (downCost.drop 10) 1 39965275 32866910 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan (hit5) (downCost.drop 9) 2 56893263 15938922 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 56893263 15938922 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 56893263 15938922
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan (hit5) (downCost.drop 9) 1 40201211 32630974 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan (hit5) (downCost.drop 8) 2 56893263 15938922 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 56893263 15938922 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 56893263 15938922
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan (hit5) (downCost.drop 8) 1 40695588 32136597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan (hit5) (downCost.drop 7) 2 56893263 15938922 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 56893263 15938922 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 56893263 15938922
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan (hit5) (downCost.drop 6) 3 72832185 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 3 72832185 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 3 72832185 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan (hit5) (downCost.drop 15) 2 58617764 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan (hit5) (downCost.drop 15) 1 39085811 33746374 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan (hit5) (downCost.drop 14) 2 58617764 14214421 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 58617764 14214421 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 58617764 14214421
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan (hit5) (downCost.drop 14) 1 39385330 33446855 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan (hit5) (downCost.drop 13) 2 58617764 14214421 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 58617764 14214421 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 58617764 14214421
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan (hit5) (downCost.drop 13) 1 39876783 32955402 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan (hit5) (downCost.drop 12) 2 58617764 14214421 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 58617764 14214421 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 58617764 14214421
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan (hit5) (downCost.drop 12) 1 40422119 32410066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan (hit5) (downCost.drop 11) 2 58617764 14214421 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 58617764 14214421 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 58617764 14214421
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan (hit5) (downCost.drop 11) 1 40616525 32215660 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan (hit5) (downCost.drop 10) 2 58617764 14214421 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 58617764 14214421 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 58617764 14214421
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan (hit5) (downCost.drop 10) 1 41689776 31142409 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan (hit5) (downCost.drop 9) 2 58617764 14214421 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 58617764 14214421 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 58617764 14214421
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan (hit5) (downCost.drop 9) 1 41925712 30906473 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan (hit5) (downCost.drop 8) 2 58617764 14214421 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 58617764 14214421 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 58617764 14214421
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan (hit5) (downCost.drop 8) 1 42420089 30412096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan (hit5) (downCost.drop 7) 2 58617764 14214421 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 58617764 14214421 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 58617764 14214421
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan (hit5) (downCost.drop 7) 1 42678842 30153343 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan (hit5) (downCost.drop 6) 2 58617764 14214421 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 58617764 14214421 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 58617764 14214421
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan (hit5) (downCost.drop 5) 3 72832185 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 3 72832185 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 3 72832185 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan (hit5) (downCost.drop 15) 2 60662989 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan (hit5) (downCost.drop 15) 1 41131036 31701149 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan (hit5) (downCost.drop 14) 2 60662989 12169196 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 60662989 12169196 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 60662989 12169196
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan (hit5) (downCost.drop 14) 1 41430555 31401630 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan (hit5) (downCost.drop 13) 2 60662989 12169196 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 60662989 12169196 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 60662989 12169196
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan (hit5) (downCost.drop 13) 1 41922008 30910177 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan (hit5) (downCost.drop 12) 2 60662989 12169196 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 60662989 12169196 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 60662989 12169196
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan (hit5) (downCost.drop 12) 1 42467344 30364841 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan (hit5) (downCost.drop 11) 2 60662989 12169196 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 60662989 12169196 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 60662989 12169196
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan (hit5) (downCost.drop 11) 1 42661750 30170435 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan (hit5) (downCost.drop 10) 2 60662989 12169196 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 60662989 12169196 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 60662989 12169196
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan (hit5) (downCost.drop 10) 1 43735001 29097184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan (hit5) (downCost.drop 9) 2 60662989 12169196 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 60662989 12169196 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 60662989 12169196
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan (hit5) (downCost.drop 9) 1 43970937 28861248 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan (hit5) (downCost.drop 8) 2 60662989 12169196 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 60662989 12169196 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 60662989 12169196
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan (hit5) (downCost.drop 8) 1 44465314 28366871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan (hit5) (downCost.drop 7) 2 60662989 12169196 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 60662989 12169196 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 60662989 12169196
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan (hit5) (downCost.drop 7) 1 44724067 28108118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan (hit5) (downCost.drop 6) 2 60662989 12169196 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 60662989 12169196 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 60662989 12169196
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan (hit5) (downCost.drop 6) 1 46448568 26383617 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan (hit5) (downCost.drop 5) 2 60662989 12169196 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 60662989 12169196 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 60662989 12169196
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan (hit5) (downCost.drop 4) 3 72832185 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 3 72832185 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 3 72832185 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan (hit5) (downCost.drop 15) 2 61422424 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan (hit5) (downCost.drop 15) 1 41890471 30941714 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan (hit5) (downCost.drop 14) 2 61422424 11409761 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 61422424 11409761 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 61422424 11409761
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan (hit5) (downCost.drop 14) 1 42189990 30642195 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan (hit5) (downCost.drop 13) 2 61422424 11409761 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 61422424 11409761 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 61422424 11409761
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan (hit5) (downCost.drop 13) 1 42681443 30150742 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan (hit5) (downCost.drop 12) 2 61422424 11409761 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 61422424 11409761 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 61422424 11409761
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan (hit5) (downCost.drop 12) 1 43226779 29605406 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan (hit5) (downCost.drop 11) 2 61422424 11409761 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 61422424 11409761 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 61422424 11409761
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan (hit5) (downCost.drop 11) 1 43421185 29411000 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan (hit5) (downCost.drop 10) 2 61422424 11409761 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 61422424 11409761 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 61422424 11409761
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan (hit5) (downCost.drop 10) 1 44494436 28337749 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan (hit5) (downCost.drop 9) 2 61422424 11409761 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 61422424 11409761 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 61422424 11409761
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan (hit5) (downCost.drop 9) 1 44730372 28101813 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan (hit5) (downCost.drop 8) 2 61422424 11409761 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 61422424 11409761 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 61422424 11409761
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan (hit5) (downCost.drop 8) 1 45224749 27607436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan (hit5) (downCost.drop 7) 2 61422424 11409761 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 61422424 11409761 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 61422424 11409761
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan (hit5) (downCost.drop 7) 1 45483502 27348683 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan (hit5) (downCost.drop 6) 2 61422424 11409761 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 61422424 11409761 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 61422424 11409761
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan (hit5) (downCost.drop 6) 1 47208003 25624182 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan (hit5) (downCost.drop 5) 2 61422424 11409761 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 61422424 11409761 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 61422424 11409761
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan (hit5) (downCost.drop 5) 1 49253228 23578957 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan (hit5) (downCost.drop 4) 2 61422424 11409761 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 61422424 11409761 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 61422424 11409761
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk194 : scan (hit5) (downCost.drop 3) 3 72832185 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 3 72832185 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 3 72832185 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk195 : scan (hit5) (downCost.drop 15) 2 61817510 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk196 : scan (hit5) (downCost.drop 15) 1 42285557 30546628 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk197 : scan (hit5) (downCost.drop 14) 2 61817510 11014675 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 61817510 11014675
    (by decide) (by decide) down5Chunk195 down5Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk198 : scan (hit5) (downCost.drop 14) 1 42585076 30247109 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk199 : scan (hit5) (downCost.drop 13) 2 61817510 11014675 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 61817510 11014675
    (by decide) (by decide) down5Chunk197 down5Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk200 : scan (hit5) (downCost.drop 13) 1 43076529 29755656 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk201 : scan (hit5) (downCost.drop 12) 2 61817510 11014675 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 61817510 11014675
    (by decide) (by decide) down5Chunk199 down5Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk202 : scan (hit5) (downCost.drop 12) 1 43621865 29210320 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk203 : scan (hit5) (downCost.drop 11) 2 61817510 11014675 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 61817510 11014675
    (by decide) (by decide) down5Chunk201 down5Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk204 : scan (hit5) (downCost.drop 11) 1 43816271 29015914 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk205 : scan (hit5) (downCost.drop 10) 2 61817510 11014675 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 61817510 11014675
    (by decide) (by decide) down5Chunk203 down5Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk206 : scan (hit5) (downCost.drop 10) 1 44889522 27942663 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk207 : scan (hit5) (downCost.drop 9) 2 61817510 11014675 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 61817510 11014675
    (by decide) (by decide) down5Chunk205 down5Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk208 : scan (hit5) (downCost.drop 9) 1 45125458 27706727 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk209 : scan (hit5) (downCost.drop 8) 2 61817510 11014675 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 61817510 11014675
    (by decide) (by decide) down5Chunk207 down5Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk210 : scan (hit5) (downCost.drop 8) 1 45619835 27212350 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk211 : scan (hit5) (downCost.drop 7) 2 61817510 11014675 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 61817510 11014675
    (by decide) (by decide) down5Chunk209 down5Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk212 : scan (hit5) (downCost.drop 7) 1 45878588 26953597 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk213 : scan (hit5) (downCost.drop 6) 2 61817510 11014675 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 61817510 11014675
    (by decide) (by decide) down5Chunk211 down5Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk214 : scan (hit5) (downCost.drop 6) 1 47603089 25229096 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk215 : scan (hit5) (downCost.drop 5) 2 61817510 11014675 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 61817510 11014675
    (by decide) (by decide) down5Chunk213 down5Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk216 : scan (hit5) (downCost.drop 5) 1 49648314 23183871 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk217 : scan (hit5) (downCost.drop 4) 2 61817510 11014675 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 61817510 11014675
    (by decide) (by decide) down5Chunk215 down5Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk218 : scan (hit5) (downCost.drop 4) 1 50407749 22424436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk219 : scan (hit5) (downCost.drop 3) 2 61817510 11014675 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 61817510 11014675 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 61817510 11014675
    (by decide) (by decide) down5Chunk217 down5Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk220 : scan (hit5) (downCost.drop 2) 3 72832185 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 3 72832185 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 3 72832185 0
    (by decide) (by decide) down5Chunk194 down5Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk221 : scan (hit5) (downCost.drop 15) 2 62639331 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk222 : scan (hit5) (downCost.drop 15) 1 43107378 29724807 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk223 : scan (hit5) (downCost.drop 14) 2 62639331 10192854 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 62639331 10192854
    (by decide) (by decide) down5Chunk221 down5Chunk222

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk224 : scan (hit5) (downCost.drop 14) 1 43406897 29425288 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk225 : scan (hit5) (downCost.drop 13) 2 62639331 10192854 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 62639331 10192854
    (by decide) (by decide) down5Chunk223 down5Chunk224

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk226 : scan (hit5) (downCost.drop 13) 1 43898350 28933835 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk227 : scan (hit5) (downCost.drop 12) 2 62639331 10192854 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 62639331 10192854
    (by decide) (by decide) down5Chunk225 down5Chunk226

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk228 : scan (hit5) (downCost.drop 12) 1 44443686 28388499 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk229 : scan (hit5) (downCost.drop 11) 2 62639331 10192854 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 62639331 10192854
    (by decide) (by decide) down5Chunk227 down5Chunk228

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk230 : scan (hit5) (downCost.drop 11) 1 44638092 28194093 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk231 : scan (hit5) (downCost.drop 10) 2 62639331 10192854 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 62639331 10192854
    (by decide) (by decide) down5Chunk229 down5Chunk230

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk232 : scan (hit5) (downCost.drop 10) 1 45711343 27120842 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk233 : scan (hit5) (downCost.drop 9) 2 62639331 10192854 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 62639331 10192854
    (by decide) (by decide) down5Chunk231 down5Chunk232

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk234 : scan (hit5) (downCost.drop 9) 1 45947279 26884906 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk235 : scan (hit5) (downCost.drop 8) 2 62639331 10192854 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 62639331 10192854
    (by decide) (by decide) down5Chunk233 down5Chunk234

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk236 : scan (hit5) (downCost.drop 8) 1 46441656 26390529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk237 : scan (hit5) (downCost.drop 7) 2 62639331 10192854 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 62639331 10192854
    (by decide) (by decide) down5Chunk235 down5Chunk236

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk238 : scan (hit5) (downCost.drop 7) 1 46700409 26131776 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk239 : scan (hit5) (downCost.drop 6) 2 62639331 10192854 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 62639331 10192854
    (by decide) (by decide) down5Chunk237 down5Chunk238

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk240 : scan (hit5) (downCost.drop 6) 1 48424910 24407275 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk241 : scan (hit5) (downCost.drop 5) 2 62639331 10192854 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 62639331 10192854
    (by decide) (by decide) down5Chunk239 down5Chunk240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk242 : scan (hit5) (downCost.drop 5) 1 50470135 22362050 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk243 : scan (hit5) (downCost.drop 4) 2 62639331 10192854 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 62639331 10192854
    (by decide) (by decide) down5Chunk241 down5Chunk242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk244 : scan (hit5) (downCost.drop 4) 1 51229570 21602615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk245 : scan (hit5) (downCost.drop 3) 2 62639331 10192854 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 62639331 10192854
    (by decide) (by decide) down5Chunk243 down5Chunk244

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk246 : scan (hit5) (downCost.drop 3) 1 51624656 21207529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk247 : scan (hit5) (downCost.drop 2) 2 62639331 10192854 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 62639331 10192854 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 62639331 10192854
    (by decide) (by decide) down5Chunk245 down5Chunk246

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk248 : scan (hit5) (downCost.drop 1) 3 72832185 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 3 72832185 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 3 72832185 0
    (by decide) (by decide) down5Chunk220 down5Chunk247

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk249 : scan (hit5) (downCost.drop 15) 2 63953969 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk250 : scan (hit5) (downCost.drop 15) 1 44422016 28410169 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk251 : scan (hit5) (downCost.drop 14) 2 63953969 8878216 = false := by
  change scan (hit5) (19531953 :: downCost.drop 15) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 15) 2 63953969 8878216
    (by decide) (by decide) down5Chunk249 down5Chunk250

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk252 : scan (hit5) (downCost.drop 14) 1 44721535 28110650 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk253 : scan (hit5) (downCost.drop 13) 2 63953969 8878216 = false := by
  change scan (hit5) (19232434 :: downCost.drop 14) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 14) 2 63953969 8878216
    (by decide) (by decide) down5Chunk251 down5Chunk252

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk254 : scan (hit5) (downCost.drop 13) 1 45212988 27619197 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk255 : scan (hit5) (downCost.drop 12) 2 63953969 8878216 = false := by
  change scan (hit5) (18740981 :: downCost.drop 13) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 13) 2 63953969 8878216
    (by decide) (by decide) down5Chunk253 down5Chunk254

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk256 : scan (hit5) (downCost.drop 12) 1 45758324 27073861 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk257 : scan (hit5) (downCost.drop 11) 2 63953969 8878216 = false := by
  change scan (hit5) (18195645 :: downCost.drop 12) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 12) 2 63953969 8878216
    (by decide) (by decide) down5Chunk255 down5Chunk256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk258 : scan (hit5) (downCost.drop 11) 1 45952730 26879455 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk259 : scan (hit5) (downCost.drop 10) 2 63953969 8878216 = false := by
  change scan (hit5) (18001239 :: downCost.drop 11) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 11) 2 63953969 8878216
    (by decide) (by decide) down5Chunk257 down5Chunk258

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk260 : scan (hit5) (downCost.drop 10) 1 47025981 25806204 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk261 : scan (hit5) (downCost.drop 9) 2 63953969 8878216 = false := by
  change scan (hit5) (16927988 :: downCost.drop 10) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 10) 2 63953969 8878216
    (by decide) (by decide) down5Chunk259 down5Chunk260

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk262 : scan (hit5) (downCost.drop 9) 1 47261917 25570268 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk263 : scan (hit5) (downCost.drop 8) 2 63953969 8878216 = false := by
  change scan (hit5) (16692052 :: downCost.drop 9) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 9) 2 63953969 8878216
    (by decide) (by decide) down5Chunk261 down5Chunk262

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk264 : scan (hit5) (downCost.drop 8) 1 47756294 25075891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk265 : scan (hit5) (downCost.drop 7) 2 63953969 8878216 = false := by
  change scan (hit5) (16197675 :: downCost.drop 8) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 8) 2 63953969 8878216
    (by decide) (by decide) down5Chunk263 down5Chunk264

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk266 : scan (hit5) (downCost.drop 7) 1 48015047 24817138 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk267 : scan (hit5) (downCost.drop 6) 2 63953969 8878216 = false := by
  change scan (hit5) (15938922 :: downCost.drop 7) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 7) 2 63953969 8878216
    (by decide) (by decide) down5Chunk265 down5Chunk266

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk268 : scan (hit5) (downCost.drop 6) 1 49739548 23092637 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk269 : scan (hit5) (downCost.drop 5) 2 63953969 8878216 = false := by
  change scan (hit5) (14214421 :: downCost.drop 6) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 6) 2 63953969 8878216
    (by decide) (by decide) down5Chunk267 down5Chunk268

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk270 : scan (hit5) (downCost.drop 5) 1 51784773 21047412 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk271 : scan (hit5) (downCost.drop 4) 2 63953969 8878216 = false := by
  change scan (hit5) (12169196 :: downCost.drop 5) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 5) 2 63953969 8878216
    (by decide) (by decide) down5Chunk269 down5Chunk270

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk272 : scan (hit5) (downCost.drop 4) 1 52544208 20287977 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk273 : scan (hit5) (downCost.drop 3) 2 63953969 8878216 = false := by
  change scan (hit5) (11409761 :: downCost.drop 4) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 4) 2 63953969 8878216
    (by decide) (by decide) down5Chunk271 down5Chunk272

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk274 : scan (hit5) (downCost.drop 3) 1 52939294 19892891 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk275 : scan (hit5) (downCost.drop 2) 2 63953969 8878216 = false := by
  change scan (hit5) (11014675 :: downCost.drop 3) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 3) 2 63953969 8878216
    (by decide) (by decide) down5Chunk273 down5Chunk274

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk276 : scan (hit5) (downCost.drop 2) 1 53761115 19071070 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk277 : scan (hit5) (downCost.drop 1) 2 63953969 8878216 = false := by
  change scan (hit5) (10192854 :: downCost.drop 2) 2 63953969 8878216 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 2) 2 63953969 8878216
    (by decide) (by decide) down5Chunk275 down5Chunk276

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 3 72832185 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 1) 3 72832185 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 1) 3 72832185 0
    (by decide) (by decide) down5Chunk248 down5Chunk277

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 241599926 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 241599926 105421557 3 5 30085745 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([8878216,10192854,11014675] : List ℕ).toFinset downCost.toFinset 3 11014675 30085745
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := SparseExchangePoints.answer
