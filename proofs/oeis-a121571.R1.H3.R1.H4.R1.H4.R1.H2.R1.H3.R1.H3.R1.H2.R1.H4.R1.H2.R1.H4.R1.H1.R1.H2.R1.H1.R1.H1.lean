import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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



private def downCost : List ℕ := [5935227,8417408,8878216,10192854,11014675,11409761,12169196,14214421,15938922,16197675,16692052,16927988,18001239,18195645,18740981,19232434,19531953,19941697,20307062,20419567,20917831,21005438,21246169,21389316,21793888,21885093,21927087,22004290,22039667,22104380,22211826,22275509,22310960,22354926,22367370,22389289,22415561,22422763,22440375,22452920,22459007,22461478,22465443,22469404,22470305,22472086,22472709,22472904,22473133,22473191,22473242]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 246552327+100469156 := by decide +kernel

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
private def hit5 (q : ℕ) : Bool := (if q < 24764283 then (if q < 18922022 then (if q < 16383154 then (if q < 15290875 then (if q < 14860947 then (if q < 14595195 then (if q < 14447532 then (if q < 14379244 then (if q < 14366698 then (q == 14359171) else (if q < 14369639 then (q == 14366698) else (q == 14369639))) else (if q < 14437349 then (if q < 14434739 then (q == 14379244) else (q == 14434739)) else (if q < 14437927 then (q == 14437349) else (q == 14437927)))) else (if q < 14478341 then (if q < 14476015 then (if q < 14454938 then (q == 14447532) else (q == 14454938)) else (if q < 14477838 then (q == 14476015) else (q == 14477838))) else (if q < 14539737 then (if q < 14499185 then (q == 14478341) else (q == 14499185)) else (if q < 14587658 then (q == 14539737) else (q == 14587658))))) else (if q < 14709775 then (if q < 14648439 then (if q < 14616003 then (q == 14595195) else (if q < 14632486 then (q == 14616003) else (q == 14632486))) else (if q < 14684547 then (if q < 14666381 then (q == 14648439) else (q == 14666381)) else (if q < 14700170 then (q == 14684547) else (q == 14700170)))) else (if q < 14799682 then (if q < 14727646 then (if q < 14712385 then (q == 14709775) else (q == 14712385)) else (if q < 14783199 then (q == 14727646) else (q == 14783199))) else (if q < 14855346 then (if q < 14814773 then (q == 14799682) else (q == 14814773)) else (if q < 14860048 then (q == 14855346) else (q == 14860048)))))) else (if q < 15049490 then (if q < 14931812 then (if q < 14888713 then (if q < 14879581 then (q == 14860947) else (if q < 14880159 then (q == 14879581) else (q == 14880159))) else (if q < 14894842 then (if q < 14889612 then (q == 14888713) else (q == 14889612)) else (if q < 14930310 then (q == 14894842) else (q == 14930310)))) else (if q < 15028143 then (if q < 15005531 then (if q < 14955289 then (q == 14931812) else (q == 14955289)) else (if q < 15022609 then (q == 15005531) else (q == 15022609))) else (if q < 15048630 then (if q < 15030146 then (q == 15028143) else (q == 15030146)) else (if q < 15048847 then (q == 15048630) else (q == 15048847))))) else (if q < 15184884 then (if q < 15117174 then (if q < 15065113 then (q == 15049490) else (if q < 15114233 then (q == 15065113) else (q == 15114233))) else (if q < 15142402 then (if q < 15120076 then (q == 15117174) else (q == 15120076)) else (if q < 15145012 then (q == 15142402) else (q == 15145012)))) else (if q < 15246720 then (if q < 15227983 then (if q < 15225373 then (q == 15184884) else (q == 15225373)) else (if q < 15234831 then (q == 15227983) else (q == 15234831))) else (if q < 15287272 then (if q < 15271319 then (q == 15246720) else (q == 15271319)) else (if q < 15287973 then (q == 15287272) else (q == 15287973))))))) else (if q < 15882656 then (if q < 15562308 then (if q < 15450315 then (if q < 15363538 then (if q < 15314418 then (q == 15290875) else (if q < 15315110 then (q == 15314418) else (q == 15315110))) else (if q < 15380021 then (if q < 15365839 then (q == 15363538) else (q == 15365839)) else (if q < 15447705 then (q == 15380021) else (q == 15447705)))) else (if q < 15485019 then (if q < 15459920 then (if q < 15458071 then (q == 15450315) else (q == 15458071)) else (if q < 15481614 then (q == 15459920) else (q == 15481614))) else (if q < 15549184 then (if q < 15488403 then (q == 15485019) else (q == 15488403)) else (if q < 15552125 then (q == 15549184) else (q == 15552125))))) else (if q < 15703946 then (if q < 15620413 then (if q < 15567704 then (q == 15562308) else (if q < 15607583 then (q == 15567704) else (q == 15607583))) else (if q < 15660827 then (if q < 15658501 then (q == 15620413) else (q == 15658501)) else (if q < 15679347 then (q == 15660827) else (q == 15679347)))) else (if q < 15796165 then (if q < 15770144 then (if q < 15747262 then (q == 15703946) else (q == 15747262)) else (if q < 15777681 then (q == 15770144) else (q == 15777681))) else (if q < 15812648 then (if q < 15796382 then (q == 15796165) else (q == 15796382)) else (if q < 15827161 then (q == 15812648) else (q == 15827161)))))) else (if q < 16129523 then (if q < 16038410 then (if q < 15904003 then (if q < 15892547 then (q == 15882656) else (if q < 15895449 then (q == 15892547) else (q == 15895449))) else (if q < 15967677 then (if q < 15923932 then (q == 15904003) else (q == 15923932)) else (if q < 16020821 then (q == 15967677) else (q == 16020821)))) else (if q < 16062645 then (if q < 16043112 then (if q < 16042534 then (q == 16038410) else (q == 16042534)) else (if q < 16061953 then (q == 16043112) else (q == 16061953))) else (if q < 16113374 then (if q < 16071199 then (q == 16062645) else (q == 16071199)) else (if q < 16114298 then (q == 16113374) else (q == 16114298))))) else (if q < 16299660 then (if q < 16231116 then (if q < 16157692 then (if q < 16132464 then (q == 16129523) else (q == 16132464)) else (if q < 16188017 then (q == 16157692) else (q == 16188017))) else (if q < 16249853 then (if q < 16247599 then (q == 16231116) else (q == 16247599)) else (if q < 16296719 then (q == 16249853) else (q == 16296719)))) else (if q < 16336630 then (if q < 16324888 then (if q < 16303263 then (q == 16299660) else (q == 16303263)) else (if q < 16327498 then (q == 16324888) else (q == 16327498))) else (if q < 16375617 then (if q < 16346235 then (q == 16336630) else (q == 16346235)) else (if q < 16378227 then (q == 16375617) else (q == 16378227)))))))) else (if q < 17683855 then (if q < 16936320 then (if q < 16671467 then (if q < 16562150 then (if q < 16463053 then (if q < 16385764 then (q == 16383154) else (if q < 16453448 then (q == 16385764) else (q == 16453448))) else (if q < 16494797 then (if q < 16470459 then (q == 16463053) else (q == 16470459)) else (if q < 16497407 then (q == 16494797) else (q == 16497407)))) else (if q < 16630191 then (if q < 16580092 then (if q < 16574696 then (q == 16562150) else (q == 16574696)) else (if q < 16582994 then (q == 16580092) else (q == 16582994))) else (if q < 16651538 then (if q < 16632801 then (q == 16630191) else (q == 16632801)) else (if q < 16670889 then (q == 16651538) else (q == 16670889))))) else (if q < 16822337 then (if q < 16750190 then (if q < 16694637 then (q == 16671467) else (if q < 16719236 then (q == 16694637) else (q == 16719236))) else (if q < 16790069 then (if q < 16768356 then (q == 16750190) else (q == 16768356)) else (if q < 16811455 then (q == 16790069) else (q == 16811455)))) else (if q < 16886432 then (if q < 16827938 then (if q < 16827039 then (q == 16822337) else (q == 16827039)) else (if q < 16861833 then (q == 16827938) else (q == 16861833))) else (if q < 16905227 then (if q < 16904328 then (q == 16886432) else (q == 16904328)) else (if q < 16907837 then (q == 16905227) else (q == 16907837)))))) else (if q < 17200983 then (if q < 17050798 then (if q < 16978651 then (if q < 16943857 then (q == 16936320) else (if q < 16972522 then (q == 16943857) else (q == 16972522))) else (if q < 17015621 then (if q < 16995134 then (q == 16978651) else (q == 16995134)) else (if q < 17015838 then (q == 17015621) else (q == 17015838)))) else (if q < 17106418 then (if q < 17075033 then (if q < 17055500 then (q == 17050798) else (q == 17055500)) else (if q < 17084165 then (q == 17075033) else (q == 17084165))) else (if q < 17133299 then (if q < 17125762 then (q == 17106418) else (q == 17125762)) else (if q < 17161468 then (q == 17133299) else (q == 17161468))))) else (if q < 17466771 then (if q < 17262241 then (if q < 17244299 then (if q < 17225598 then (q == 17200983) else (q == 17225598)) else (if q < 17254964 then (q == 17244299) else (q == 17254964))) else (if q < 17395542 then (if q < 17330529 then (q == 17262241) else (q == 17330529)) else (if q < 17455394 then (q == 17395542) else (q == 17455394)))) else (if q < 17592772 then (if q < 17573931 then (if q < 17519116 then (q == 17466771) else (q == 17519116)) else (if q < 17574574 then (q == 17573931) else (q == 17574574))) else (if q < 17635934 then (if q < 17595382 then (q == 17592772) else (q == 17595382)) else (if q < 17654671 then (q == 17635934) else (q == 17654671))))))) else (if q < 18321466 then (if q < 18009525 then (if q < 17794152 then (if q < 17744636 then (if q < 17691392 then (q == 17683855) else (if q < 17697770 then (q == 17691392) else (q == 17697770))) else (if q < 17763156 then (if q < 17762578 then (q == 17744636) else (q == 17762578)) else (if q < 17763373 then (q == 17763156) else (q == 17763373)))) else (if q < 17934668 then (if q < 17853953 then (if q < 17831071 then (q == 17794152) else (q == 17831071)) else (if q < 17910970 then (q == 17853953) else (q == 17910970))) else (if q < 17984910 then (if q < 17937113 then (q == 17934668) else (q == 17937113)) else (if q < 17987812 then (q == 17984910) else (q == 17987812))))) else (if q < 18126343 then (if q < 18028226 then (if q < 18025399 then (q == 18009525) else (if q < 18028009 then (q == 18025399) else (q == 18028009))) else (if q < 18099455 then (if q < 18086814 then (q == 18028226) else (q == 18086814)) else (if q < 18118806 then (q == 18099455) else (q == 18118806)))) else (if q < 18216273 then (if q < 18155008 then (if q < 18137543 then (q == 18126343) else (q == 18137543)) else (if q < 18198107 then (q == 18155008) else (q == 18198107))) else (if q < 18266651 then (if q < 18237986 then (q == 18216273) else (q == 18237986)) else (if q < 18270254 then (q == 18266651) else (q == 18270254)))))) else (if q < 18586319 then (if q < 18437450 then (if q < 18352245 then (if q < 18324076 then (q == 18321466) else (if q < 18342917 then (q == 18324076) else (q == 18342917))) else (if q < 18420439 then (if q < 18383469 then (q == 18352245) else (q == 18383469)) else (if q < 18430044 then (q == 18420439) else (q == 18430044)))) else (if q < 18570170 then (if q < 18492761 then (if q < 18445305 then (q == 18437450) else (q == 18445305)) else (if q < 18541687 then (q == 18492761) else (q == 18541687))) else (if q < 18578606 then (if q < 18577707 then (q == 18570170) else (q == 18577707)) else (if q < 18581216 then (q == 18578606) else (q == 18581216))))) else (if q < 18775544 then (if q < 18710158 then (if q < 18658505 then (if q < 18637880 then (q == 18586319) else (q == 18637880)) else (if q < 18667059 then (q == 18658505) else (q == 18667059))) else (if q < 18756417 then (if q < 18735347 then (q == 18710158) else (q == 18735347)) else (if q < 18757060 then (q == 18756417) else (q == 18757060)))) else (if q < 18866341 then (if q < 18778446 then (if q < 18775761 then (q == 18775544) else (q == 18775761)) else (if q < 18843459 then (q == 18778446) else (q == 18843459))) else (if q < 18903311 then (if q < 18873878 then (q == 18866341) else (q == 18873878)) else (if q < 18910848 then (q == 18903311) else (q == 18910848))))))))) else (if q < 21669269 then (if q < 20223678 then (if q < 19592997 then (if q < 19211290 then (if q < 19040689 then (if q < 18997590 then (if q < 18945642 then (q == 18922022) else (if q < 18988137 then (q == 18945642) else (q == 18988137))) else (if q < 19017789 then (if q < 19000200 then (q == 18997590) else (q == 19000200)) else (if q < 19022491 then (q == 19017789) else (q == 19022491)))) else (if q < 19167396 then (if q < 19102588 then (if q < 19099780 then (q == 19040689) else (q == 19099780)) else (if q < 19139309 then (q == 19102588) else (q == 19139309))) else (if q < 19207885 then (if q < 19167974 then (q == 19167396) else (q == 19167974)) else (if q < 19210495 then (q == 19207885) else (q == 19210495))))) else (if q < 19442432 then (if q < 19346050 then (if q < 19229232 then (q == 19211290) else (if q < 19333854 then (q == 19229232) else (q == 19333854))) else (if q < 19430217 then (if q < 19362533 then (q == 19346050) else (q == 19362533)) else (if q < 19432827 then (q == 19430217) else (q == 19432827)))) else (if q < 19534731 then (if q < 19503952 then (if q < 19457693 then (q == 19442432) else (q == 19457693)) else (if q < 19506562 then (q == 19503952) else (q == 19506562))) else (if q < 19590095 then (if q < 19585460 then (q == 19534731) else (q == 19585460)) else (if q < 19590994 then (q == 19590095) else (q == 19590994)))))) else (if q < 19920626 then (if q < 19760193 then (if q < 19658383 then (if q < 19602925 then (q == 19592997) else (if q < 19650846 then (q == 19602925) else (q == 19650846))) else (if q < 19747735 then (if q < 19675247 then (q == 19658383) else (q == 19675247)) else (if q < 19752656 then (q == 19747735) else (q == 19752656)))) else (if q < 19788224 then (if q < 19769383 then (if q < 19768805 then (q == 19760193) else (q == 19768805)) else (if q < 19787325 then (q == 19769383) else (q == 19787325))) else (if q < 19850123 then (if q < 19790834 then (q == 19788224) else (q == 19790834)) else (if q < 19877961 then (q == 19850123) else (q == 19877961))))) else (if q < 20093334 then (if q < 20020922 then (if q < 19958030 then (if q < 19923236 then (q == 19920626) else (q == 19923236)) else (if q < 20000525 then (q == 19958030) else (q == 20000525))) else (if q < 20044465 then (if q < 20025624 then (q == 20020922) else (q == 20025624)) else (if q < 20085797 then (q == 20044465) else (q == 20085797)))) else (if q < 20180362 then (if q < 20114976 then (if q < 20112035 then (q == 20093334) else (q == 20112035)) else (if q < 20170623 then (q == 20114976) else (q == 20170623))) else (if q < 20204977 then (if q < 20183264 then (q == 20180362) else (q == 20183264)) else (if q < 20221352 then (q == 20204977) else (q == 20221352))))))) else (if q < 20890349 then (if q < 20653979 then (if q < 20445507 then (if q < 20332995 then (if q < 20282266 then (q == 20223678) else (if q < 20321795 then (q == 20282266) else (q == 20321795))) else (if q < 20350460 then (if q < 20340532 then (q == 20332995) else (q == 20340532)) else (if q < 20436054 then (q == 20350460) else (q == 20436054)))) else (if q < 20612703 then (if q < 20553310 then (if q < 20516340 then (q == 20445507) else (q == 20516340)) else (if q < 20605385 then (q == 20553310) else (q == 20605385))) else (if q < 20625496 then (if q < 20615313 then (q == 20612703) else (q == 20615313)) else (if q < 20634050 then (q == 20625496) else (q == 20634050))))) else (if q < 20781771 then (if q < 20677149 then (if q < 20670128 then (q == 20653979) else (if q < 20670771 then (q == 20670128) else (q == 20670771))) else (if q < 20772581 then (if q < 20750868 then (q == 20677149) else (q == 20750868)) else (if q < 20773159 then (q == 20772581) else (q == 20773159)))) else (if q < 20840869 then (if q < 20810450 then (if q < 20793967 then (q == 20781771) else (q == 20793967)) else (if q < 20833332 then (q == 20810450) else (q == 20833332))) else (if q < 20862511 then (if q < 20859570 then (q == 20840869) else (q == 20859570)) else (if q < 20887739 then (q == 20862511) else (q == 20887739)))))) else (if q < 21235242 then (if q < 21106300 then (if q < 21033310 then (if q < 20951869 then (q == 20890349) else (if q < 20969811 then (q == 20951869) else (q == 20969811))) else (if q < 21103112 then (if q < 21038012 then (q == 21033310) else (q == 21038012)) else (if q < 21105722 then (q == 21103112) else (q == 21105722)))) else (if q < 21193042 then (if q < 21183589 then (if q < 21183011 then (q == 21106300) else (q == 21183011)) else (if q < 21192143 then (q == 21183589) else (q == 21192143))) else (if q < 21208110 then (if q < 21195652 then (q == 21193042) else (q == 21195652)) else (if q < 21233740 then (q == 21208110) else (q == 21233740))))) else (if q < 21448442 then (if q < 21362848 then (if q < 21313041 then (if q < 21300845 then (q == 21235242) else (q == 21300845)) else (if q < 21352920 then (q == 21313041) else (q == 21352920))) else (if q < 21417663 then (if q < 21368543 then (q == 21362848) else (q == 21368543)) else (if q < 21424684 then (q == 21417663) else (q == 21424684)))) else (if q < 21557985 then (if q < 21541502 then (if q < 21449283 then (q == 21448442) else (q == 21449283)) else (if q < 21557086 then (q == 21541502) else (q == 21557086))) else (if q < 21637884 then (if q < 21618540 then (q == 21557985) else (q == 21618540)) else (if q < 21666367 then (q == 21637884) else (q == 21666367)))))))) else (if q < 23301174 then (if q < 22572376 then (if q < 22118688 then (if q < 21853257 then (if q < 21785547 then (if q < 21673904 then (q == 21669269) else (if q < 21735796 then (q == 21673904) else (q == 21735796))) else (if q < 21836465 then (if q < 21788449 then (q == 21785547) else (q == 21788449)) else (if q < 21852614 then (q == 21836465) else (q == 21852614)))) else (if q < 21967516 then (if q < 21955645 then (if q < 21871134 then (q == 21853257) else (q == 21871134)) else (if q < 21964257 then (q == 21955645) else (q == 21964257))) else (if q < 22081967 then (if q < 21982777 then (q == 21967516) else (q == 21982777)) else (if q < 22116078 then (q == 22081967) else (q == 22116078))))) else (if q < 22307487 then (if q < 22220498 then (if q < 22195977 then (q == 22118688) else (if q < 22198785 then (q == 22195977) else (q == 22198785))) else (if q < 22303978 then (if q < 22288786 then (q == 22220498) else (q == 22288786)) else (if q < 22306588 then (q == 22303978) else (q == 22306588)))) else (if q < 22416804 then (if q < 22366075 then (if q < 22325429 then (q == 22307487) else (q == 22325429)) else (if q < 22374629 then (q == 22366075) else (q == 22374629))) else (if q < 22483331 then (if q < 22417728 then (q == 22416804) else (q == 22417728)) else (if q < 22551029 then (q == 22483331) else (q == 22551029)))))) else (if q < 22856390 then (if q < 22689194 then (if q < 22637119 then (if q < 22600149 then (q == 22572376) else (if q < 22630928 then (q == 22600149) else (q == 22630928))) else (if q < 22649665 then (if q < 22640060 then (q == 22637119) else (q == 22640060)) else (if q < 22681657 then (q == 22649665) else (q == 22681657)))) else (if q < 22760958 then (if q < 22739572 then (if q < 22717859 then (q == 22689194) else (q == 22717859)) else (if q < 22748762 then (q == 22739572) else (q == 22748762))) else (if q < 22829502 then (if q < 22800837 then (q == 22760958) else (q == 22800837)) else (if q < 22848853 then (q == 22829502) else (q == 22848853))))) else (if q < 23054123 then (if q < 22968033 then (if q < 22883522 then (if q < 22865580 then (q == 22856390) else (q == 22865580)) else (if q < 22946320 then (q == 22883522) else (q == 22946320))) else (if q < 23005003 then (if q < 23000301 then (q == 22968033) else (q == 23000301)) else (if q < 23053620 then (q == 23005003) else (q == 23053620)))) else (if q < 23165263 then (if q < 23121821 then (if q < 23082292 then (q == 23054123) else (q == 23082292)) else (if q < 23150002 then (q == 23121821) else (q == 23150002))) else (if q < 23275952 then (if q < 23200731 then (q == 23165263) else (q == 23200731)) else (if q < 23298564 then (q == 23275952) else (q == 23298564))))))) else (if q < 24066803 then (if q < 23633358 then (if q < 23387595 then (if q < 23319268 then (if q < 23316366 then (q == 23301174) else (if q < 23319051 then (q == 23316366) else (q == 23319051))) else (if q < 23378463 then (if q < 23319911 then (q == 23319268) else (q == 23319911)) else (if q < 23384654 then (q == 23378463) else (q == 23384654)))) else (if q < 23486464 then (if q < 23429192 then (if q < 23415433 then (q == 23387595) else (q == 23415433)) else (if q < 23436729 then (q == 23429192) else (q == 23436729))) else (if q < 23508493 then (if q < 23489074 then (q == 23486464) else (q == 23489074)) else (if q < 23558394 then (q == 23508493) else (q == 23558394))))) else (if q < 23773346 then (if q < 23730247 then (if q < 23640895 then (q == 23633358) else (if q < 23649507 then (q == 23640895) else (q == 23649507))) else (if q < 23752538 then (if q < 23751895 then (q == 23730247) else (q == 23751895)) else (if q < 23770736 then (q == 23752538) else (q == 23770736)))) else (if q < 23931248 then (if q < 23822546 then (if q < 23819605 then (q == 23773346) else (q == 23819605)) else (if q < 23869356 then (q == 23822546) else (q == 23869356))) else (if q < 24066008 then (if q < 24048066 then (q == 23931248) else (q == 24048066)) else (if q < 24066586 then (q == 24066008) else (q == 24066586)))))) else (if q < 24397042 then (if q < 24238098 then (if q < 24162968 then (if q < 24069413 then (q == 24066803) else (if q < 24097582 then (q == 24069413) else (q == 24097582))) else (if q < 24187489 then (if q < 24165776 then (q == 24162968) else (q == 24165776)) else (if q < 24236609 then (q == 24187489) else (q == 24236609)))) else (if q < 24315507 then (if q < 24288340 then (if q < 24264778 then (q == 24238098) else (q == 24264778)) else (if q < 24304307 then (q == 24288340) else (q == 24304307))) else (if q < 24331439 then (if q < 24323044 then (q == 24315507) else (q == 24323044)) else (if q < 24331656 then (q == 24331439) else (q == 24331656))))) else (if q < 24570081 then (if q < 24501537 then (if q < 24498852 then (if q < 24458438 then (q == 24397042) else (q == 24458438)) else (if q < 24499430 then (q == 24498852) else (q == 24499430))) else (if q < 24520881 then (if q < 24502040 then (q == 24501537) else (q == 24502040)) else (if q < 24567140 then (q == 24520881) else (q == 24567140)))) else (if q < 24656185 then (if q < 24648648 then (if q < 24597919 then (q == 24570081) else (q == 24597919)) else (if q < 24653283 then (q == 24648648) else (q == 24653283))) else (if q < 24733474 then (if q < 24723869 then (q == 24656185) else (q == 24723869)) else (if q < 24740880 then (q == 24733474) else (q == 24740880)))))))))) else (if q < 33615781 then (if q < 28549652 then (if q < 26415465 then (if q < 25514720 then (if q < 25088812 then (if q < 24850513 then (if q < 24823381 then (if q < 24767828 then (q == 24764283) else (if q < 24815844 then (q == 24767828) else (q == 24815844))) else (if q < 24832571 then (if q < 24831993 then (q == 24823381) else (q == 24831993)) else (if q < 24845117 then (q == 24832571) else (q == 24845117)))) else (if q < 24935024 then (if q < 24913311 then (if q < 24884646 then (q == 24850513) else (q == 24884646)) else (if q < 24934381 then (q == 24913311) else (q == 24934381))) else (if q < 25078974 then (if q < 25051842 then (q == 24935024) else (q == 25051842)) else (if q < 25079191 then (q == 25078974) else (q == 25079191))))) else (if q < 25345454 then (if q < 25178164 then (if q < 25166101 then (q == 25088812) else (if q < 25175554 then (q == 25166101) else (q == 25175554))) else (if q < 25283357 then (if q < 25249072 then (q == 25178164) else (q == 25249072)) else (if q < 25335432 then (q == 25283357) else (q == 25335432)))) else (if q < 25470826 then (if q < 25400175 then (if q < 25396183 then (q == 25345454) else (q == 25396183)) else (if q < 25403720 then (q == 25400175) else (q == 25403720))) else (if q < 25511818 then (if q < 25471404 then (q == 25470826) else (q == 25471404)) else (if q < 25513925 then (q == 25511818) else (q == 25513925)))))) else (if q < 25946769 then (if q < 25736257 then (if q < 25665963 then (if q < 25532662 then (q == 25514720) else (if q < 25579528 then (q == 25532662) else (q == 25579528))) else (if q < 25681916 then (if q < 25668573 then (q == 25665963) else (q == 25668573)) else (if q < 25684526 then (q == 25681916) else (q == 25684526)))) else (if q < 25836347 then (if q < 25770961 then (if q < 25745862 then (q == 25736257) else (q == 25745862)) else (if q < 25835769 then (q == 25770961) else (q == 25835769))) else (if q < 25906355 then (if q < 25844959 then (q == 25836347) else (q == 25844959)) else (if q < 25925699 then (q == 25906355) else (q == 25925699))))) else (if q < 26181391 then (if q < 26032999 then (if q < 25965289 then (q == 25946769) else (if q < 26015057 then (q == 25965289) else (q == 26015057))) else (if q < 26101200 then (if q < 26098590 then (q == 26032999) else (q == 26098590)) else (if q < 26178489 then (q == 26101200) else (q == 26178489)))) else (if q < 26298430 then (if q < 26261460 then (if q < 26255331 then (q == 26181391) else (q == 26255331)) else (if q < 26271298 then (q == 26261460) else (q == 26271298))) else (if q < 26348587 then (if q < 26298647 then (q == 26298430) else (q == 26298647)) else (if q < 26399316 then (q == 26348587) else (q == 26399316))))))) else (if q < 27367166 then (if q < 26928926 then (if q < 26653890 then (if q < 26483792 then (if q < 26416108 then (q == 26415465) else (if q < 26465843 then (q == 26416108) else (q == 26465843))) else (if q < 26527108 then (if q < 26518496 then (q == 26483792) else (q == 26518496)) else (if q < 26582661 then (q == 26527108) else (q == 26582661)))) else (if q < 26848092 then (if q < 26731274 then (if q < 26694304 then (q == 26653890) else (q == 26694304)) else (if q < 26783349 then (q == 26731274) else (q == 26783349))) else (if q < 26851637 then (if q < 26848735 then (q == 26848092) else (q == 26848735)) else (if q < 26918743 then (q == 26851637) else (q == 26918743))))) else (if q < 27113880 then (if q < 27018833 then (if q < 26937480 then (q == 26928926) else (if q < 26980579 then (q == 26937480) else (q == 26980579))) else (if q < 27045965 then (if q < 27027445 then (q == 27018833) else (q == 27027445)) else (if q < 27046182 then (q == 27045965) else (q == 27046182)))) else (if q < 27281076 then (if q < 27163000 then (if q < 27147775 then (q == 27113880) else (q == 27147775)) else (if q < 27193779 then (q == 27163000) else (q == 27193779))) else (if q < 27302423 then (if q < 27283686 then (q == 27281076) else (q == 27283686)) else (if q < 27360975 then (q == 27302423) else (q == 27360975)))))) else (if q < 27861415 then (if q < 27530884 then (if q < 27419241 then (if q < 27370107 then (q == 27367166) else (if q < 27411704 then (q == 27370107) else (q == 27411704))) else (if q < 27478809 then (if q < 27437817 then (q == 27419241) else (q == 27437817)) else (if q < 27480916 then (q == 27478809) else (q == 27480916)))) else (if q < 27703248 then (if q < 27616471 then (if q < 27595627 then (q == 27530884) else (q == 27595627)) else (if q < 27666278 then (q == 27616471) else (q == 27666278))) else (if q < 27728114 then (if q < 27712853 then (q == 27703248) else (q == 27712853)) else (if q < 27860516 then (q == 27728114) else (q == 27860516))))) else (if q < 28051925 then (if q < 28030578 then (if q < 27913760 then (if q < 27864025 then (q == 27861415) else (q == 27864025)) else (if q < 27941314 then (q == 27913760) else (q == 27941314))) else (if q < 28049098 then (if q < 28031221 then (q == 28030578) else (q == 28031221)) else (if q < 28049315 then (q == 28049098) else (q == 28049315)))) else (if q < 28382456 then (if q < 28228451 then (if q < 28145480 then (q == 28051925) else (q == 28145480)) else (if q < 28379554 then (q == 28228451) else (q == 28379554))) else (if q < 28450783 then (if q < 28385397 then (q == 28382456) else (q == 28385397)) else (if q < 28494099 then (q == 28450783) else (q == 28494099)))))))) else (if q < 30745104 then (if q < 29497232 then (if q < 29061486 then (if q < 28778113 then (if q < 28610917 then (if q < 28552593 then (q == 28549652) else (if q < 28610018 then (q == 28552593) else (q == 28610018))) else (if q < 28661295 then (if q < 28628859 then (q == 28610917) else (q == 28628859)) else (if q < 28750340 then (q == 28661295) else (q == 28750340)))) else (if q < 28867158 then (if q < 28815083 then (if q < 28799460 then (q == 28778113) else (q == 28799460)) else (if q < 28827629 then (q == 28815083) else (q == 28827629))) else (if q < 29021289 then (if q < 28885734 then (q == 28867158) else (q == 28885734)) else (if q < 29043002 then (q == 29021289) else (q == 29043002))))) else (if q < 29303731 then (if q < 29129991 then (if q < 29061703 then (q == 29061486) else (if q < 29064388 then (q == 29061703) else (q == 29064388))) else (if q < 29160770 then (if q < 29132932 then (q == 29129991) else (q == 29132932)) else (if q < 29231584 then (q == 29160770) else (q == 29231584)))) else (if q < 29378695 then (if q < 29327966 then (if q < 29308433 then (q == 29303731) else (q == 29308433)) else (if q < 29357553 then (q == 29327966) else (q == 29357553))) else (if q < 29394844 then (if q < 29386232 then (q == 29378695) else (q == 29386232)) else (if q < 29453916 then (q == 29394844) else (q == 29453916)))))) else (if q < 30076776 then (if q < 29811923 then (if q < 29562618 then (if q < 29497875 then (q == 29497232) else (if q < 29562040 then (q == 29497875) else (q == 29562040))) else (if q < 29633269 then (if q < 29614693 then (q == 29562618) else (q == 29614693)) else (if q < 29792504 then (q == 29633269) else (q == 29792504)))) else (if q < 29944325 then (if q < 29908305 then (if q < 29827471 then (q == 29811923) else (q == 29827471)) else (if q < 29936788 then (q == 29908305) else (q == 29936788))) else (if q < 30033677 then (if q < 29997569 then (q == 29944325) else (q == 29997569)) else (if q < 30055968 then (q == 30033677) else (q == 30055968))))) else (if q < 30490919 then (if q < 30247377 then (if q < 30243972 then (if q < 30142379 then (q == 30076776) else (q == 30142379)) else (if q < 30244767 then (q == 30243972) else (q == 30244767))) else (if q < 30466304 then (if q < 30398620 then (q == 30247377) else (q == 30398620)) else (if q < 30469206 then (q == 30466304) else (q == 30469206)))) else (if q < 30577009 then (if q < 30540039 then (if q < 30509620 then (q == 30490919) else (q == 30509620)) else (if q < 30575006 then (q == 30540039) else (q == 30575006))) else (if q < 30595850 then (if q < 30577908 then (q == 30577009) else (q == 30577908)) else (if q < 30636402 then (q == 30595850) else (q == 30636402))))))) else (if q < 32000668 then (if q < 31324544 then (if q < 31028477 then (if q < 30834149 then (if q < 30805470 then (q == 30745104) else (if q < 30824311 then (q == 30805470) else (q == 30824311))) else (if q < 30956713 then (if q < 30911438 then (q == 30834149) else (q == 30911438)) else (if q < 31009957 then (q == 30956713) else (q == 31009957)))) else (if q < 31145512 then (if q < 31119274 then (if q < 31028694 then (q == 31028477) else (q == 31028694)) else (if q < 31126811 then (q == 31119274) else (q == 31126811))) else (if q < 31238454 then (if q < 31216741 then (q == 31145512) else (q == 31216741)) else (if q < 31257155 then (q == 31238454) else (q == 31257155))))) else (if q < 31648790 then (if q < 31581684 then (if q < 31392242 then (q == 31324544) else (if q < 31481594 then (q == 31392242) else (q == 31481594))) else (if q < 31589397 then (if q < 31586787 then (q == 31581684) else (q == 31586787)) else (if q < 31590296 then (q == 31589397) else (q == 31590296)))) else (if q < 31843927 then (if q < 31757492 then (if q < 31710626 then (q == 31648790) else (q == 31710626)) else (if q < 31759495 then (q == 31757492) else (q == 31759495))) else (if q < 31923826 then (if q < 31846537 then (q == 31843927) else (q == 31846537)) else (if q < 31987956 then (q == 31923826) else (q == 31987956)))))) else (if q < 32771883 then (if q < 32404630 then (if q < 32139777 then (if q < 32043767 then (q == 32000668) else (if q < 32139199 then (q == 32043767) else (q == 32139199))) else (if q < 32229129 then (if q < 32210963 then (q == 32139777) else (q == 32210963)) else (if q < 32336932 then (q == 32229129) else (q == 32336932)))) else (if q < 32574728 then (if q < 32476611 then (if q < 32433295 then (q == 32404630) else (q == 32433295)) else (if q < 32507030 then (q == 32476611) else (q == 32507030))) else (if q < 32594072 then (if q < 32593429 then (q == 32574728) else (q == 32593429)) else (if q < 32769273 then (q == 32594072) else (q == 32769273))))) else (if q < 33224146 then (if q < 33034704 then (if q < 32791302 then (if q < 32772461 then (q == 32771883) else (q == 32772461)) else (if q < 32923704 then (q == 32791302) else (q == 32923704))) else (if q < 33115444 then (if q < 33112503 then (q == 33034704) else (q == 33112503)) else (if q < 33152165 then (q == 33115444) else (q == 33152165)))) else (if q < 33448585 then (if q < 33340065 then (if q < 33322263 then (q == 33224146) else (q == 33322263)) else (if q < 33340964 then (q == 33340065) else (q == 33340964))) else (if q < 33587116 then (if q < 33519418 then (q == 33448585) else (q == 33519418)) else (if q < 33605853 then (q == 33587116) else (q == 33605853))))))))) else (if q < 41031046 then (if q < 36773814 then (if q < 35119156 then (if q < 34371621 then (if q < 33954947 then (if q < 33782239 then (if q < 33670596 then (q == 33615781) else (if q < 33673206 then (q == 33670596) else (q == 33673206))) else (if q < 33794435 then (if q < 33784849 then (q == 33782239) else (q == 33784849)) else (if q < 33890817 then (q == 33794435) else (q == 33890817)))) else (if q < 34196120 then (if q < 34106190 then (if q < 34038480 then (q == 33954947) else (q == 34038480)) else (if q < 34124891 then (q == 34106190) else (q == 34124891))) else (if q < 34334651 then (if q < 34217190 then (q == 34196120) else (q == 34217190)) else (if q < 34355355 then (q == 34334651) else (q == 34355355))))) else (if q < 34806823 then (if q < 34522551 then (if q < 34420741 then (q == 34371621) else (if q < 34448910 then (q == 34420741) else (q == 34448910))) else (if q < 34682984 then (if q < 34560420 then (q == 34522551) else (q == 34560420)) else (if q < 34787982 then (q == 34682984) else (q == 34787982)))) else (if q < 34967335 then (if q < 34855692 then (if q < 34853082 then (q == 34806823) else (q == 34853082)) else (if q < 34964725 then (q == 34855692) else (q == 34964725))) else (if q < 35102890 then (if q < 35053770 then (q == 34967335) else (q == 35053770)) else (if q < 35118513 then (q == 35102890) else (q == 35118513)))))) else (if q < 35868658 then (if q < 35572808 then (if q < 35307056 then (if q < 35199253 then (q == 35119156) else (if q < 35220966 then (q == 35199253) else (q == 35220966))) else (if q < 35535517 then (if q < 35307955 then (q == 35307056) else (q == 35307955)) else (if q < 35554107 then (q == 35535517) else (q == 35554107)))) else (if q < 35689662 then (if q < 35631396 then (if q < 35603227 then (q == 35572808) else (q == 35603227)) else (if q < 35682125 then (q == 35631396) else (q == 35682125))) else (if q < 35865470 then (if q < 35801305 then (q == 35689662) else (q == 35801305)) else (if q < 35866048 then (q == 35865470) else (q == 35866048))))) else (if q < 36320343 then (if q < 36211641 then (if q < 36122289 then (if q < 35970468 then (q == 35868658) else (q == 35970468)) else (if q < 36130901 then (q == 36122289) else (q == 36130901))) else (if q < 36301642 then (if q < 36300999 then (q == 36211641) else (q == 36300999)) else (if q < 36319444 then (q == 36301642) else (q == 36319444)))) else (if q < 36649975 then (if q < 36489542 then (if q < 36322346 then (q == 36320343) else (q == 36322346)) else (if q < 36550807 then (q == 36489542) else (q == 36550807))) else (if q < 36718003 then (if q < 36702050 then (q == 36649975) else (q == 36702050)) else (if q < 36754973 then (q == 36718003) else (q == 36754973))))))) else (if q < 38684994 then (if q < 37767361 then (if q < 37304775 then (if q < 37051144 then (if q < 36878436 then (q == 36773814) else (if q < 37048534 then (q == 36878436) else (q == 37048534))) else (if q < 37134677 then (if q < 37069881 then (q == 37051144) else (q == 37069881)) else (if q < 37137579 then (q == 37134677) else (q == 37137579)))) else (if q < 37334734 then (if q < 37331907 then (if q < 37313387 then (q == 37304775) else (q == 37313387)) else (if q < 37332124 then (q == 37331907) else (q == 37332124))) else (if q < 37502508 then (if q < 37501930 then (q == 37334734) else (q == 37501930)) else (if q < 37764751 then (q == 37502508) else (q == 37764751))))) else (if q < 38149967 then (if q < 37937459 then (if q < 37832461 then (q == 37767361) else (if q < 37885114 then (q == 37832461) else (q == 37885114))) else (if q < 38082269 then (if q < 38060922 then (q == 37937459) else (q == 38060922)) else (if q < 38097892 then (q == 38082269) else (q == 38097892)))) else (if q < 38514393 then (if q < 38317163 then (if q < 38178632 then (q == 38149967) else (q == 38178632)) else (if q < 38403253 then (q == 38317163) else (q == 38403253))) else (if q < 38517798 then (if q < 38514896 then (q == 38514393) else (q == 38514896)) else (if q < 38669041 then (q == 38517798) else (q == 38669041)))))) else (if q < 39697382 then (if q < 39085402 then (if q < 38845427 then (if q < 38736725 then (q == 38684994) else (if q < 38780041 then (q == 38736725) else (q == 38780041))) else (if q < 38947237 then (if q < 38897502 then (q == 38845427) else (q == 38897502)) else (if q < 38949847 then (q == 38947237) else (q == 38949847)))) else (if q < 39418543 then (if q < 39280378 then (if q < 39101668 then (q == 39085402) else (q == 39101668)) else (if q < 39415933 then (q == 39280378) else (q == 39415933))) else (if q < 39530186 then (if q < 39527576 then (q == 39418543) else (q == 39527576)) else (if q < 39585739 then (q == 39530186) else (q == 39585739))))) else (if q < 40194247 then (if q < 39919211 then (if q < 39848560 then (if q < 39783817 then (q == 39697382) else (q == 39783817)) else (if q < 39851170 then (q == 39848560) else (q == 39851170))) else (if q < 40116958 then (if q < 40027913 then (q == 39919211) else (q == 40027913)) else (if q < 40166078 then (q == 40116958) else (q == 40166078)))) else (if q < 40598705 then (if q < 40428321 then (if q < 40284154 then (q == 40194247) else (q == 40284154)) else (if q < 40533319 then (q == 40428321) else (q == 40533319))) else (if q < 40863850 then (if q < 40860948 then (q == 40598705) else (q == 40860948)) else (if q < 40864493 then (q == 40863850) else (q == 40864493)))))))) else (if q < 48084621 then (if q < 44240889 then (if q < 42623773 then (if q < 41781191 then (if q < 41280854 then (if q < 41033656 then (q == 41031046) else (if q < 41052393 then (q == 41033656) else (q == 41052393))) else (if q < 41611385 then (if q < 41610486 then (q == 41280854) else (q == 41610486)) else (if q < 41613995 then (q == 41611385) else (q == 41613995)))) else (if q < 42064781 then (if q < 41876238 then (if q < 41867626 then (q == 41781191) else (q == 41867626)) else (if q < 42043434 then (q == 41876238) else (q == 42043434))) else (if q < 42500310 then (if q < 42395312 then (q == 42064781) else (q == 42395312)) else (if q < 42622874 then (q == 42500310) else (q == 42622874))))) else (if q < 43510088 then (if q < 42880014 then (if q < 42792972 then (q == 42623773) else (if q < 42827939 then (q == 42792972) else (q == 42827939))) else (if q < 43077244 then (if q < 43058403 then (q == 42880014) else (q == 43058403)) else (if q < 43247845 then (q == 43077244) else (q == 43247845)))) else (if q < 43843229 then (if q < 43805360 then (if q < 43512698 then (q == 43510088) else (q == 43512698)) else (if q < 43805938 then (q == 43805360) else (q == 43805938))) else (if q < 44070791 then (if q < 44010425 then (q == 43843229) else (q == 44010425)) else (if q < 44148590 then (q == 44070791) else (q == 44148590)))))) else (if q < 46000812 then (if q < 44847005 then (if q < 44589865 then (if q < 44260233 then (q == 44240889) else (if q < 44482062 then (q == 44260233) else (q == 44482062))) else (if q < 44706683 then (if q < 44590764 then (q == 44589865) else (q == 44590764)) else (if q < 44818326 then (q == 44706683) else (q == 44818326)))) else (if q < 45593897 then (if q < 45253277 then (if q < 44988424 then (q == 44847005) else (q == 44988424)) else (if q < 45405098 then (q == 45253277) else (q == 45405098))) else (if q < 45772351 then (if q < 45596507 then (q == 45593897) else (q == 45596507)) else (if q < 45889169 then (q == 45772351) else (q == 45889169))))) else (if q < 46902135 then (if q < 46587584 then (if q < 46154600 then (if q < 46037782 then (q == 46000812) else (q == 46037782)) else (if q < 46344042 then (q == 46154600) else (q == 46344042))) else (if q < 46673674 then (if q < 46606285 then (q == 46587584) else (q == 46606285)) else (if q < 46785317 then (q == 46673674) else (q == 46785317)))) else (if q < 47686062 then (if q < 47337086 then (if q < 47220268 then (q == 46902135) else (q == 47220268)) else (if q < 47355823 then (q == 47337086) else (q == 47355823))) else (if q < 47856160 then (if q < 47788450 then (q == 47686062) else (q == 47788450)) else (if q < 47967803 then (q == 47856160) else (q == 47967803))))))) else (if q < 52419011 then (if q < 49983324 then (if q < 48869126 then (if q < 48573276 then (if q < 48121591 then (q == 48084621) else (if q < 48368211 then (q == 48121591) else (q == 48368211))) else (if q < 48803740 then (if q < 48800838 then (q == 48573276) else (q == 48800838)) else (if q < 48868548 then (q == 48803740) else (q == 48868548)))) else (if q < 49304077 then (if q < 49131369 then (if q < 48970936 then (q == 48869126) else (q == 48970936)) else (if q < 49133979 then (q == 49131369) else (q == 49133979))) else (if q < 49816128 then (if q < 49551275 then (q == 49304077) else (q == 49551275)) else (if q < 49881514 then (q == 49816128) else (q == 49881514))))) else (if q < 50767829 then (if q < 50316465 then (if q < 50051612 then (q == 49983324) else (if q < 50313855 then (q == 50051612) else (q == 50313855))) else (if q < 50452020 then (if q < 50335202 then (q == 50316465) else (q == 50335202)) else (if q < 50563663 then (q == 50452020) else (q == 50563663)))) else (if q < 51783119 then (if q < 51064000 then (if q < 50884647 then (q == 50767829) else (q == 50884647)) else (if q < 51150435 then (q == 51064000) else (q == 51150435))) else (if q < 51950315 then (if q < 51899937 then (q == 51783119) else (q == 51899937)) else (if q < 52067133 then (q == 51950315) else (q == 52067133)))))) else (if q < 56513166 then (if q < 53866928 then (if q < 52851638 then (if q < 52530654 then (q == 52419011) else (if q < 52647472 then (q == 52530654) else (q == 52647472))) else (if q < 53533787 then (if q < 53431399 then (q == 52851638) else (q == 53431399)) else (if q < 53864026 then (q == 53533787) else (q == 53864026)))) else (if q < 54876706 then (if q < 54546175 then (if q < 54034124 then (q == 53866928) else (q == 54034124)) else (if q < 54614463 then (q == 54546175) else (q == 54614463))) else (if q < 55046512 then (if q < 54879316 then (q == 54876706) else (q == 54879316)) else (if q < 55626851 then (q == 55046512) else (q == 55626851))))) else (if q < 60337554 then (if q < 58596975 then (if q < 57071259 then (if q < 56629984 then (q == 56513166) else (q == 56629984)) else (if q < 58253745 then (q == 57071259) else (q == 58253745))) else (if q < 59609363 then (if q < 59155068 then (q == 58596975) else (q == 59155068)) else (if q < 60167456 then (q == 59609363) else (q == 60167456)))) else (if q < 63316933 then (if q < 62134447 then (if q < 61349942 then (q == 60337554) else (q == 61349942)) else (if q < 62816596 then (q == 62134447) else (q == 62816596))) else (if q < 65912793 then (if q < 64900405 then (q == 63316933) else (q == 64900405)) else (if q < 67879784 then (q == 65912793) else (q == 67879784)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 246552327 14352635 hit5) (upCost.drop 0) 5 86116521 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan (hit5) (downCost.drop 17) 2 67879784 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan (hit5) (downCost.drop 17) 1 48347831 19531953 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan (hit5) (downCost.drop 16) 2 67879784 0 = false := by
  change scan (hit5) (19531953 :: downCost.drop 17) 2 67879784 0 = false
  exact scan_reassemble (hit5) 19531953 (downCost.drop 17) 2 67879784 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan (hit5) (downCost.drop 16) 1 48647350 19232434 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan (hit5) (downCost.drop 15) 2 67879784 0 = false := by
  change scan (hit5) (19232434 :: downCost.drop 16) 2 67879784 0 = false
  exact scan_reassemble (hit5) 19232434 (downCost.drop 16) 2 67879784 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan (hit5) (downCost.drop 15) 1 49138803 18740981 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan (hit5) (downCost.drop 14) 2 67879784 0 = false := by
  change scan (hit5) (18740981 :: downCost.drop 15) 2 67879784 0 = false
  exact scan_reassemble (hit5) 18740981 (downCost.drop 15) 2 67879784 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan (hit5) (downCost.drop 14) 1 49684139 18195645 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan (hit5) (downCost.drop 13) 2 67879784 0 = false := by
  change scan (hit5) (18195645 :: downCost.drop 14) 2 67879784 0 = false
  exact scan_reassemble (hit5) 18195645 (downCost.drop 14) 2 67879784 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan (hit5) (downCost.drop 13) 1 49878545 18001239 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan (hit5) (downCost.drop 12) 2 67879784 0 = false := by
  change scan (hit5) (18001239 :: downCost.drop 13) 2 67879784 0 = false
  exact scan_reassemble (hit5) 18001239 (downCost.drop 13) 2 67879784 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan (hit5) (downCost.drop 12) 1 50951796 16927988 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan (hit5) (downCost.drop 11) 2 67879784 0 = false := by
  change scan (hit5) (16927988 :: downCost.drop 12) 2 67879784 0 = false
  exact scan_reassemble (hit5) 16927988 (downCost.drop 12) 2 67879784 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan (hit5) (downCost.drop 11) 1 51187732 16692052 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan (hit5) (downCost.drop 10) 2 67879784 0 = false := by
  change scan (hit5) (16692052 :: downCost.drop 11) 2 67879784 0 = false
  exact scan_reassemble (hit5) 16692052 (downCost.drop 11) 2 67879784 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan (hit5) (downCost.drop 10) 1 51682109 16197675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan (hit5) (downCost.drop 9) 2 67879784 0 = false := by
  change scan (hit5) (16197675 :: downCost.drop 10) 2 67879784 0 = false
  exact scan_reassemble (hit5) 16197675 (downCost.drop 10) 2 67879784 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan (hit5) (downCost.drop 9) 1 51940862 15938922 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan (hit5) (downCost.drop 8) 2 67879784 0 = false := by
  change scan (hit5) (15938922 :: downCost.drop 9) 2 67879784 0 = false
  exact scan_reassemble (hit5) 15938922 (downCost.drop 9) 2 67879784 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan (hit5) (downCost.drop 8) 1 53665363 14214421 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan (hit5) (downCost.drop 7) 2 67879784 0 = false := by
  change scan (hit5) (14214421 :: downCost.drop 8) 2 67879784 0 = false
  exact scan_reassemble (hit5) 14214421 (downCost.drop 8) 2 67879784 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan (hit5) (downCost.drop 7) 1 55710588 12169196 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan (hit5) (downCost.drop 6) 2 67879784 0 = false := by
  change scan (hit5) (12169196 :: downCost.drop 7) 2 67879784 0 = false
  exact scan_reassemble (hit5) 12169196 (downCost.drop 7) 2 67879784 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan (hit5) (downCost.drop 6) 1 56470023 11409761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan (hit5) (downCost.drop 5) 2 67879784 0 = false := by
  change scan (hit5) (11409761 :: downCost.drop 6) 2 67879784 0 = false
  exact scan_reassemble (hit5) 11409761 (downCost.drop 6) 2 67879784 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan (hit5) (downCost.drop 5) 1 56865109 11014675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan (hit5) (downCost.drop 4) 2 67879784 0 = false := by
  change scan (hit5) (11014675 :: downCost.drop 5) 2 67879784 0 = false
  exact scan_reassemble (hit5) 11014675 (downCost.drop 5) 2 67879784 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan (hit5) (downCost.drop 4) 1 57686930 10192854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan (hit5) (downCost.drop 3) 2 67879784 0 = false := by
  change scan (hit5) (10192854 :: downCost.drop 4) 2 67879784 0 = false
  exact scan_reassemble (hit5) 10192854 (downCost.drop 4) 2 67879784 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan (hit5) (downCost.drop 3) 1 59001568 8878216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan (hit5) (downCost.drop 2) 2 67879784 0 = false := by
  change scan (hit5) (8878216 :: downCost.drop 3) 2 67879784 0 = false
  exact scan_reassemble (hit5) 8878216 (downCost.drop 3) 2 67879784 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan (hit5) (downCost.drop 2) 1 59462376 8417408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan (hit5) (downCost.drop 1) 2 67879784 0 = false := by
  change scan (hit5) (8417408 :: downCost.drop 2) 2 67879784 0 = false
  exact scan_reassemble (hit5) 8417408 (downCost.drop 2) 2 67879784 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan (hit5) (downCost.drop 1) 1 61944557 5935227 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan (hit5) (downCost.drop 0) 2 67879784 0 = false := by
  change scan (hit5) (5935227 :: downCost.drop 1) 2 67879784 0 = false
  exact scan_reassemble (hit5) 5935227 (downCost.drop 1) 2 67879784 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 246552327 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 246552327 100469156 2 5 14352635 32589372 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([5935227,8417408] : List ℕ).toFinset downCost.toFinset 2 8417408 14352635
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := SparseExchangePoints.answer
