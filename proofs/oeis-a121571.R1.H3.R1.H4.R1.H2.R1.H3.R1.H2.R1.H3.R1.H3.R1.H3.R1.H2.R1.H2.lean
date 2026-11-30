import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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


private def downCost : List ℕ := [0,460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+74792972 := by decide +kernel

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

/-- Search the packed sorted values using a fuel bound and exact natural-number extraction. -/
private def packedDemand (words query : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, lo, hi =>
    if lo < hi then
      let m := (lo+hi)/2
      let v := (words >>> (27*m)) &&& 134217727
      if query == v then true
      else if query < v then packedDemand words query f lo m
      else packedDemand words query f (m+1) hi
    else false

private def hit1Block0 (q : ℕ) : Bool := (if q < 6628227 then (if q < 2879079 then (if q < 2102206 then (if q < 1748194 then (if q < 1403916 then (q == 954237) else (if q < 1562594 then (q == 1403916) else (q == 1562594))) else (if q < 1758191 then (q == 1748194) else (if q < 1904937 then (q == 1758191) else (q == 1904937)))) else (if q < 2536009 then (if q < 2131544 then (q == 2102206) else (if q < 2358155 then (q == 2131544) else (q == 2358155))) else (if q < 2561046 then (q == 2536009) else (if q < 2617925 then (q == 2561046) else (q == 2617925))))) else (if q < 4618375 then (if q < 3286265 then (if q < 3072780 then (q == 2879079) else (if q < 3117343 then (q == 3072780) else (q == 3117343))) else (if q < 3877652 then (q == 3286265) else (if q < 3942374 then (q == 3877652) else (q == 3942374)))) else (if q < 4827769 then (if q < 4704179 then (q == 4618375) else (if q < 4711715 then (q == 4704179) else (q == 4711715))) else (if q < 6270313 then (q == 4827769) else (if q < 6469549 then (q == 6270313) else (q == 6469549)))))) else (if q < 9008007 then (if q < 8195155 then (if q < 7423788 then (if q < 6813827 then (q == 6628227) else (if q < 6823824 then (q == 6813827) else (q == 6823824))) else (if q < 7447620 then (q == 7423788) else (if q < 7683558 then (q == 7447620) else (q == 7683558)))) else (if q < 8480600 then (if q < 8283331 then (q == 8195155) else (if q < 8351898 then (q == 8283331) else (q == 8351898))) else (if q < 8914403 then (q == 8480600) else (if q < 8939440 then (q == 8914403) else (q == 8939440))))) else (if q < 11082573 then (if q < 9893402 then (if q < 9451174 then (q == 9008007) else (if q < 9495737 then (q == 9451174) else (q == 9495737))) else (if q < 10256046 then (q == 9893402) else (if q < 10996769 then (q == 10256046) else (q == 10996769)))) else (if q < 12513253 then (if q < 11090109 then (q == 11082573) else (if q < 11335946 then (q == 11090109) else (q == 11335946))) else (if q < 12795453 then (q == 12513253) else (if q < 12847943 then (q == 12795453) else (q == 12847943)))))))
private def hit1Block1 (q : ℕ) : Bool := (if q < 17083268 then (if q < 14768168 then (if q < 13451562 then (if q < 13202218 then (if q < 13006621 then (q == 12992722) else (if q < 13192221 then (q == 13006621) else (q == 13192221))) else (if q < 13260788 then (q == 13202218) else (if q < 13426525 then (q == 13260788) else (q == 13426525)))) else (if q < 14007859 then (if q < 13802182 then (q == 13451562) else (if q < 13963296 then (q == 13802182) else (q == 13963296))) else (if q < 14061952 then (q == 14007859) else (if q < 14730292 then (q == 14061952) else (q == 14730292))))) else (if q < 15875719 then (if q < 15594695 then (if q < 15386401 then (q == 14768168) else (if q < 15508891 then (q == 15386401) else (q == 15508891))) else (if q < 15602231 then (q == 15594695) else (if q < 15678450 then (q == 15602231) else (q == 15678450)))) else (if q < 16334559 then (if q < 16271796 then (q == 15875719) else (if q < 16309522 then (q == 16271796) else (q == 16309522))) else (if q < 16846293 then (q == 16334559) else (if q < 16890856 then (q == 16846293) else (q == 16890856)))))) else (if q < 18477692 then (if q < 17714340 then (if q < 17518743 then (if q < 17280537 then (q == 17083268) else (if q < 17360065 then (q == 17280537) else (q == 17360065))) else (if q < 17651165 then (q == 17518743) else (if q < 17704343 then (q == 17651165) else (q == 17704343)))) else (if q < 18295674 then (if q < 17739377 then (q == 17714340) else (if q < 18251111 then (q == 17739377) else (q == 18251111))) else (if q < 18314304 then (q == 18295674) else (if q < 18391888 then (q == 18314304) else (q == 18391888))))) else (if q < 19639182 then (if q < 18891647 then (if q < 18485228 then (q == 18477692) else (if q < 18574074 then (q == 18485228) else (q == 18574074))) else (if q < 19055983 then (q == 18891647) else (if q < 19242414 then (q == 19055983) else (q == 19242414)))) else (if q < 19890046 then (if q < 19796706 then (q == 19639182) else (if q < 19882510 then (q == 19796706) else (q == 19882510))) else (if q < 19898523 then (q == 19890046) else (if q < 20243062 then (q == 19898523) else (q == 20243062)))))))
private def hit1Block2 (q : ℕ) : Bool := (if q < 24919484 then (if q < 22602119 then (if q < 21647880 then (if q < 20783918 then (if q < 20587340 then (q == 20401740) else (if q < 20597337 then (q == 20587340) else (q == 20597337))) else (if q < 21197301 then (q == 20783918) else (if q < 21457071 then (q == 21197301) else (q == 21457071)))) else (if q < 22002155 then (if q < 21806558 then (q == 21647880) else (if q < 21992158 then (q == 21806558) else (q == 21992158))) else (if q < 22125411 then (q == 22002155) else (if q < 22226462 then (q == 22125411) else (q == 22226462))))) else (if q < 23751641 then (if q < 23403769 then (if q < 22781520 then (q == 22602119) else (if q < 22861889 then (q == 22781520) else (q == 22861889))) else (if q < 23530229 then (q == 23403769) else (if q < 23666915 then (q == 23530229) else (q == 23666915)))) else (if q < 24186338 then (if q < 23948910 then (q == 23751641) else (if q < 24151304 then (q == 23948910) else (q == 24151304))) else (if q < 24382713 then (q == 24186338) else (if q < 24407750 then (q == 24382713) else (q == 24407750)))))) else (if q < 27675181 then (if q < 26465079 then (if q < 25109459 then (if q < 24964047 then (q == 24919484) else (if q < 25071733 then (q == 24964047) else (q == 25071733))) else (if q < 25724356 then (q == 25109459) else (if q < 26286766 then (q == 25724356) else (q == 26286766)))) else (if q < 26558419 then (if q < 26514277 then (q == 26465079) else (if q < 26550883 then (q == 26514277) else (q == 26550883))) else (if q < 27034301 then (q == 26558419) else (if q < 27477912 then (q == 27034301) else (q == 27477912))))) else (if q < 28474931 then (if q < 28134021 then (if q < 27691584 then (q == 27675181) else (if q < 28108984 then (q == 27691584) else (q == 28108984))) else (if q < 28316253 then (q == 28134021) else (if q < 28439119 then (q == 28316253) else (q == 28439119)))) else (if q < 28670528 then (if q < 28645755 then (q == 28474931) else (if q < 28660531 then (q == 28645755) else (q == 28660531))) else (if q < 28690318 then (q == 28670528) else (if q < 29270492 then (q == 28690318) else (q == 29270492)))))))
private def hit1Block3 (q : ℕ) : Bool := (if q < 36585645 then (if q < 32996763 then (if q < 30854711 then (if q < 30198602 then (if q < 29530262 then (q == 29450627) else (if q < 30191350 then (q == 29530262) else (q == 30191350))) else (if q < 30277154 then (q == 30198602) else (if q < 30284690 then (q == 30277154) else (q == 30284690)))) else (if q < 32201202 then (if q < 31740106 then (q == 30854711) else (if q < 32042524 then (q == 31740106) else (q == 32042524))) else (if q < 32386802 then (q == 32201202) else (if q < 32396799 then (q == 32386802) else (q == 32396799))))) else (if q < 35107492 then (if q < 33924873 then (if q < 33182650 then (q == 32996763) else (if q < 33256533 then (q == 33182650) else (q == 33256533))) else (if q < 34359957 then (q == 33924873) else (if q < 34580982 then (q == 34359957) else (q == 34580982)))) else (if q < 35615071 then (if q < 35417802 then (q == 35107492) else (if q < 35466377 then (q == 35417802) else (q == 35466377))) else (if q < 36048874 then (q == 35615071) else (if q < 36073911 then (q == 36048874) else (q == 36073911)))))) else (if q < 38513999 then (if q < 38086228 then (if q < 37390517 then (if q < 36630208 then (q == 36585645) else (if q < 36908921 then (q == 36630208) else (q == 36908921))) else (if q < 37501611 then (q == 37390517) else (if q < 37698880 then (q == 37501611) else (q == 37698880)))) else (if q < 38157720 then (if q < 38131240 then (q == 38086228) else (if q < 38132683 then (q == 38131240) else (q == 38132683))) else (if q < 38217044 then (q == 38157720) else (if q < 38224580 then (q == 38217044) else (q == 38224580))))) else (if q < 39170108 then (if q < 38714017 then (if q < 38669454 then (q == 38513999) else (if q < 38711268 then (q == 38669454) else (q == 38711268))) else (if q < 38833763 then (q == 38714017) else (if q < 39145071 then (q == 38833763) else (q == 39145071)))) else (if q < 39726405 then (if q < 39474326 then (q == 39170108) else (if q < 39681842 then (q == 39474326) else (q == 39681842))) else (if q < 39982414 then (q == 39726405) else (if q < 40141092 then (q == 39982414) else (q == 40141092)))))))
private def hit1Block4 (q : ℕ) : Bool := (if q < 43020462 then (if q < 41227437 then (if q < 40486714 then (if q < 40326692 then (if q < 40300853 then (q == 40215049) else (if q < 40308389 then (q == 40300853) else (q == 40308389))) else (if q < 40336689 then (q == 40326692) else (if q < 40480990 then (q == 40336689) else (q == 40480990)))) else (if q < 41112062 then (if q < 40678259 then (q == 40486714) else (if q < 40936653 then (q == 40678259) else (q == 40936653))) else (if q < 41137099 then (q == 41112062) else (if q < 41196423 then (q == 41137099) else (q == 41196423))))) else (if q < 42066223 then (if q < 41648833 then (if q < 41313241 then (q == 41227437) else (if q < 41320777 then (q == 41313241) else (q == 41320777))) else (if q < 41693396 then (q == 41648833) else (if q < 41864763 then (q == 41693396) else (q == 41864763)))) else (if q < 42420498 then (if q < 42224901 then (q == 42066223) else (if q < 42410501 then (q == 42224901) else (q == 42410501))) else (if q < 42453705 then (q == 42420498) else (if q < 42520872 then (q == 42453705) else (q == 42520872)))))) else (if q < 44604681 then (if q < 43406267 then (if q < 43237289 then (if q < 43078611 then (q == 43020462) else (if q < 43194428 then (q == 43078611) else (q == 43194428))) else (if q < 43280232 then (q == 43237289) else (if q < 43287768 then (q == 43280232) else (q == 43287768)))) else (if q < 43948572 then (if q < 43422889 then (q == 43406267) else (if q < 43432886 then (q == 43422889) else (q == 43432886))) else (if q < 44032850 then (q == 43948572) else (if q < 44292620 then (q == 44032850) else (q == 44292620))))) else (if q < 45399877 then (if q < 45045602 then (if q < 44848811 then (q == 44604681) else (if q < 44960960 then (q == 44848811) else (q == 44960960))) else (if q < 45204280 then (q == 45045602) else (if q < 45389880 then (q == 45204280) else (q == 45389880)))) else (if q < 45999841 then (if q < 45490076 then (q == 45399877) else (if q < 45617069 then (q == 45490076) else (q == 45617069))) else (if q < 46026118 then (q == 45999841) else (if q < 46259611 then (q == 46026118) else (q == 46259611)))))))
private def hit1Block5 (q : ℕ) : Bool := (if q < 51089306 then (if q < 48109927 then (if q < 47415492 then (if q < 46927951 then (if q < 46773653 then (q == 46502464) else (if q < 46784420 then (q == 46773653) else (q == 46784420))) else (if q < 46932620 then (q == 46927951) else (if q < 46981689 then (q == 46932620) else (q == 46981689)))) else (if q < 47945008 then (if q < 47440529 then (q == 47415492) else (if q < 47584060 then (q == 47440529) else (q == 47584060))) else (if q < 47952263 then (q == 47945008) else (if q < 47996826 then (q == 47952263) else (q == 47996826))))) else (if q < 49583662 then (if q < 48857462 then (if q < 48469455 then (q == 48109927) else (if q < 48757135 then (q == 48469455) else (q == 48757135))) else (if q < 49122315 then (q == 48857462) else (if q < 49497858 then (q == 49122315) else (q == 49497858)))) else (if q < 49911999 then (if q < 49591198 then (q == 49583662) else (if q < 49869850 then (q == 49591198) else (q == 49869850))) else (if q < 50766932 then (q == 49911999) else (if q < 50964201 then (q == 50766932) else (q == 50964201)))))) else (if q < 52145539 then (if q < 51693310 then (if q < 51423041 then (if q < 51349032 then (q == 51089306) else (if q < 51398004 then (q == 51349032) else (q == 51398004))) else (if q < 51507710 then (q == 51423041) else (if q < 51514467 then (q == 51507710) else (q == 51514467)))) else (if q < 51836841 then (if q < 51703307 then (q == 51693310) else (if q < 51711736 then (q == 51703307) else (q == 51711736))) else (if q < 51934775 then (q == 51836841) else (if q < 51979338 then (q == 51934775) else (q == 51979338))))) else (if q < 52739647 then (if q < 52563041 then (if q < 52170576 then (q == 52145539) else (if q < 52303271 then (q == 52170576) else (q == 52303271))) else (if q < 52682310 then (q == 52563041) else (if q < 52726873 then (q == 52682310) else (q == 52726873)))) else (if q < 53231381 then (if q < 52962384 then (q == 52739647) else (if q < 53159653 then (q == 52962384) else (q == 53159653))) else (if q < 53480370 then (q == 53231381) else (if q < 53487182 then (q == 53480370) else (q == 53487182)))))))
private def hit1Block6 (q : ℕ) : Bool := (if q < 56215429 then (if q < 55019713 then (if q < 54174790 then (if q < 53618493 then (if q < 53573710 then (q == 53566174) else (if q < 53593456 then (q == 53573710) else (q == 53593456))) else (if q < 53887490 then (q == 53618493) else (if q < 54130227 then (q == 53887490) else (q == 54130227)))) else (if q < 54321245 then (if q < 54227905 then (q == 54174790) else (if q < 54313709 then (q == 54227905) else (q == 54313709))) else (if q < 54772885 then (q == 54321245) else (if q < 54935099 then (q == 54772885) else (q == 54935099))))) else (if q < 55685819 then (if q < 55490222 then (if q < 55216982 then (q == 55019713) else (if q < 55331544 then (q == 55216982) else (q == 55331544))) else (if q < 55650785 then (q == 55490222) else (if q < 55675822 then (q == 55650785) else (q == 55675822)))) else (if q < 55873091 then (if q < 55761626 then (q == 55685819) else (if q < 55769162 then (q == 55761626) else (q == 55769162))) else (if q < 56079079 then (q == 55873091) else (if q < 56187556 then (q == 56079079) else (q == 56187556)))))) else (if q < 57033318 then (if q < 56423357 then (if q < 56285783 then (if q < 56232119 then (q == 56215429) else (if q < 56237757 then (q == 56232119) else (q == 56237757))) else (if q < 56306894 then (q == 56285783) else (if q < 56331931 then (q == 56306894) else (q == 56331931)))) else (if q < 56843665 then (if q < 56433354 then (q == 56423357) else (if q < 56545553 then (q == 56433354) else (q == 56545553))) else (if q < 56888228 then (q == 56843665) else (if q < 56992428 then (q == 56888228) else (q == 56992428))))) else (if q < 57648537 then (if q < 57392736 then (if q < 57213893 then (q == 57033318) else (if q < 57293088 then (q == 57213893) else (q == 57293088))) else (if q < 57526996 then (q == 57392736) else (if q < 57558171 then (q == 57526996) else (q == 57558171)))) else (if q < 57755440 then (if q < 57685674 then (q == 57648537) else (if q < 57733151 then (q == 57685674) else (q == 57733151))) else (if q < 57818955 then (q == 57755440) else (if q < 57826491 then (q == 57818955) else (q == 57826491)))))))
private def hit1Block7 (q : ℕ) : Bool := (if q < 59938600 then (if q < 58726014 then (if q < 58214280 then (if q < 57961428 then (if q < 57871274 then (q == 57870002) else (if q < 57881271 then (q == 57871274) else (q == 57881271))) else (if q < 58140271 then (q == 57961428) else (if q < 58189243 then (q == 58140271) else (q == 58189243)))) else (if q < 58481235 then (if q < 58389260 then (q == 58214280) else (if q < 58475064 then (q == 58389260) else (q == 58475064))) else (if q < 58482600 then (q == 58481235) else (if q < 58617537 then (q == 58482600) else (q == 58617537))))) else (if q < 59502932 then (if q < 58770577 then (if q < 58741005 then (q == 58726014) else (if q < 58755397 then (q == 58741005) else (q == 58755397))) else (if q < 59316005 then (q == 58770577) else (if q < 59409345 then (q == 59316005) else (q == 59409345)))) else (if q < 59584325 then (if q < 59513274 then (q == 59502932) else (if q < 59530886 then (q == 59513274) else (q == 59530886))) else (if q < 59743003 then (q == 59584325) else (if q < 59928603 then (q == 59743003) else (q == 59928603)))))) else (if q < 60538564 then (if q < 60271609 then (if q < 60065454 then (if q < 59947077 then (q == 59938600) else (if q < 59972114 then (q == 59947077) else (q == 59972114))) else (if q < 60197941 then (q == 60065454) else (if q < 60240434 then (q == 60197941) else (q == 60240434)))) else (if q < 60399112 then (if q < 60357413 then (q == 60271609) else (if q < 60364949 then (q == 60357413) else (q == 60364949))) else (if q < 60483848 then (q == 60399112) else (if q < 60528411 then (q == 60483848) else (q == 60528411))))) else (if q < 60954940 then (if q < 60798334 then (if q < 60584712 then (q == 60538564) else (if q < 60594709 then (q == 60584712) else (q == 60594709))) else (if q < 60945476 then (q == 60798334) else (if q < 60950849 then (q == 60945476) else (q == 60950849)))) else (if q < 61288720 then (if q < 61152209 then (q == 60954940) else (if q < 61194673 then (q == 61152209) else (q == 61194673))) else (if q < 61375248 then (q == 61288720) else (if q < 61454443 then (q == 61375248) else (q == 61454443)))))))
private def hit1Block8 (q : ℕ) : Bool := (if q < 64039295 then (if q < 62870318 then (if q < 62167346 then (if q < 62029443 then (if q < 61586012 then (q == 61466674) else (if q < 61611049 then (q == 61586012) else (q == 61611049))) else (if q < 62115247 then (q == 62029443) else (if q < 62122783 then (q == 62115247) else (q == 62122783)))) else (if q < 62467061 then (if q < 62281461 then (q == 62167346) else (if q < 62393393 then (q == 62281461) else (q == 62393393))) else (if q < 62477058 then (q == 62467061) else (if q < 62778892 then (q == 62477058) else (q == 62778892))))) else (if q < 63664287 then (if q < 63077022 then (if q < 62927655 then (q == 62870318) else (if q < 63008178 then (q == 62927655) else (q == 63008178))) else (if q < 63336792 then (q == 63077022) else (if q < 63570700 then (q == 63336792) else (q == 63570700)))) else (if q < 63761718 then (if q < 63668378 then (q == 63664287) else (if q < 63754182 then (q == 63668378) else (q == 63754182))) else (if q < 63880617 then (q == 63761718) else (if q < 64005132 then (q == 63880617) else (q == 64005132)))))) else (if q < 65678230 then (if q < 64834856 then (if q < 64318235 then (if q < 64224895 then (q == 64039295) else (if q < 64234892 then (q == 64224895) else (q == 64234892))) else (if q < 64450722 then (q == 64318235) else (if q < 64661241 then (q == 64450722) else (q == 64661241)))) else (if q < 65519552 then (if q < 65094626 then (q == 64834856) else (if q < 65106831 then (q == 65094626) else (q == 65106831))) else (if q < 65546636 then (q == 65519552) else (if q < 65628029 then (q == 65546636) else (q == 65628029))))) else (if q < 66419075 then (if q < 65873827 then (if q < 65762966 then (q == 65678230) else (if q < 65863830 then (q == 65762966) else (q == 65863830))) else (if q < 66284138 then (q == 65873827) else (if q < 66375564 then (q == 66284138) else (q == 66375564)))) else (if q < 66989180 then (if q < 66473791 then (q == 66419075) else (if q < 66733561 then (q == 66473791) else (q == 66733561))) else (if q < 67031673 then (q == 66989180) else (if q < 67304470 then (q == 67031673) else (q == 67304470)))))))
private def hit1Block9 (q : ℕ) : Bool := (if q < 68943405 then (if q < 68166487 then (if q < 68058010 then (q == 67401901) else (q == 68058010)) else (if q < 68747014 then (q == 68166487) else (if q < 68914022 then (q == 68747014) else (q == 68914022)))) else (if q < 70671856 then (if q < 69924321 then (q == 68943405) else (if q < 70385949 then (q == 69924321) else (q == 70385949))) else (if q < 71563256 then (q == 70671856) else (if q < 72310791 then (q == 71563256) else (q == 72310791)))))
private def hit1 (q : ℕ) : Bool := (if q < 46502464 then (if q < 20401740 then (if q < 12992722 then hit1Block0 q else hit1Block1 q) else (if q < 29450627 then hit1Block2 q else (if q < 40215049 then hit1Block3 q else hit1Block4 q))) else (if q < 57870002 then (if q < 53566174 then hit1Block5 q else hit1Block6 q) else (if q < 61466674 then hit1Block7 q else (if q < 67401901 then hit1Block8 q else hit1Block9 q))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up1 : scan (rejectedDemand queries 140121294 0 hit1) (upCost.drop 0) 1 74792972 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down1 : scan hit1 (downCost.drop 0) 1 72310791 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row1 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=1) (cy : y.card=1) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 74792972 1 1 0 2482181 downCost upCost queries hit1 downOrder upOrder qBound
  · exact floor ([0] : List ℕ).toFinset downCost.toFinset 1 0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181] : List ℕ).toFinset upCost.toFinset 1 2482181 2482181
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up1
  · simpa only [List.drop_zero] using down1
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def hit2Block0 (q : ℕ) : Bool := packedDemand 0x23f43a046614008a2ec810c42702129a804228fc083a1c81053f4020660e0402fe807e31300f3c4001e4c16039aba80721ee80e1e6901aa2be034dbe806920c80c44f401873a40308dd805f61e80b8a70016ddba02be714056c4000acb2401590ba028f45c04f7e4809c8bc013623402651f004c782009813d012c79a0258f3004a32e0090307011cb2e023533c0461490081e3d010294201fdcc003cb358079563 q 6 0 48
private def hit2Block1 (q : ℕ) : Bool := packedDemand 0x40067607f45540fb7a381f234203e35e807a8db00efaac81d515d0395bd007038b80dfb2781bd8df037128006b2ea80d45cb81a89b3034ee4c067244c0cad5181911dd031e7c206359c40c31e5018477302fdf3c05e4a180bc481017874502ea89805c387c0b793f816859a02c8fc2058998c0aeb86015c49602a961e054f24c0a675e0146b16028d28c04eeccc09c3260135f3f0262eca04c17d00962bf8123ca5 q 6 0 48
private def hit2Block2 (q : ℕ) : Bool := packedDemand 0x547ac20a823e014ff1d829bbaa0533c720a6527414bb960297234052b5ca0a4f5d0148b33828c83d051559a09ecac813c2088275ba104df74c09afe741351160266be104c82ce098cee413088d825bbf4049603a092af481229e38243656047ab2208f29d011b4a602357ad0452236089ceac1114f1022051e043cf5c0862fbc10a0698212a2204248fe0836dc01065a6820a4a20413104082221c10240902036cb q 6 0 48
private def hit2Block3 (q : ℕ) : Bool := packedDemand 0x6de98e0db68001b646c836bc8f06d717a0da2ddc1b41000365bca06c96040d8c9041af4a1035a65d06b45da0d62b501a9d97834da430678cd60cb8d18196925832cb2a0658baa0cb08a01956dd03265100630dfc0c5978418af470314871061fd260c3a668184e6302ff94505f7dc20bacc2817289e82de70505b23e20b5b0e416853602cbd4a0593fb40b2222815b5a502b50ae05687800ab5d5815418182a3e4e q 6 0 48
private def hit2Block4 (q : ℕ) : Bool := packedDemand 0x86ad2e10d480421781a042cdbd085971010b282021523d842853c084b9f81097358212af50423f8c0847f1610861f820c19b8410cb4081e0c0103bd0c20473f04066fb07f9ef60fee3a01fc15383f437e07e13220f9fd941f1d2d03e2a3707ac74a0f505d01e6bd403c51a907861780f026bc1ce6b20397b9c0729e280e4d2bc1c972703907410719b120e3194c1c12ac83807e906fd3e40de20941b9809836f770 q 6 0 48
private def hit2Block5 (q : ℕ) : Bool := packedDemand 0x9fd3bc13f4cfc27c20b84f670109ecd4e13d778427811104ec94309d7d4c13a910427502a84e3d4609c3fac1385dec26ceda04d5984099ef6e13342a826376e84c386b09801e012fcc9025e78504bc43f096ce4e12c83dc2587d084af23009522d6127eea824f3ba04985940929e241248f1c248155048db9d09104a412107742400e50478fd408cb258119329023034e845d05208ab0b01145644227f9a8439ac7 q 6 0 48
private def hit2Block6 (q : ℕ) : Bool := packedDemand 0xb21042163064c2c5d7f8589d8f0b1246816212f82c3a618585fc60b071721604ff82bbf9585768ff0ae9cc615cc7742b96270570ad00ada72e15b44602b38e505621000ac3ea61575a342ab1dc8554db30aa50f415432042a4fd005435d00a7d4c214ea7b029c0e305344640a60b2e14bdf8c296f4505269960a4548c1480a7428e7d0051c9fa0a38276146c8c028d02705179410a2a914141fd60283182050098a q 6 0 48
private def hit2Block7 (q : ℕ) : Bool := packedDemand 0xd21fa01a3c56034750286804d80cfb25019c0d7032bf0e0653b3f0c9ad2619140cc322460864230e0c83efe190167831c9c106319200c56ce418a5da43143d5862705c0c44bbc1879bdc30c3b106170820c27d38184e3903073d4060c01e0c1211218165e43029da06023ed0bf36b817d42802f774905ebea40bd451a17672482ec25985d2f860b85a6616e1d4c2d63f505a82450b4392416858342cc84a85969ee q 6 0 48
private def hit2Block8 (q : ℕ) : Bool := packedDemand 0xe71b121ce321039955b872f4450e4d6d61c8283438f180071ce070e344241c458543851a706fd32f0df7d081bed6fc37d86806f97770dea9a21bc3800376cc006ecb720dd2a481ba0b9c373bd986e66930dca14c1b92eb837154886e16ee0dc1a421b686dc36c22386d80ec0d9b1221b309dc365efa86ca22a0d918581b148f0361a8d86c282d0d77e0a1adee983583a306b04b40d5d52a1a95a84351c988698997 q 6 0 48
private def hit2Block9 (q : ℕ) : Bool := packedDemand 0x1043a10207b07040ee10881616e10296d020428d8404eaa8808bff100edb0201ba384006e487f28630fdeb301fb48c83f120f87e07c80f9b9b41f026343de87a07bce410f72c121ed6de83d98d487a3afb0f43b161e7a1cc3cd9de87992a00f2ea601e3d5b03c7310078ce5f0f10ba81e1b2483c1302077d9340ef49481de7d3c3bc39a07756890ed50ec1da7aa43b2a9487638080ebf2be1d7cd703adf58074598e q 6 0 48
private def hit2Block10 (q : ℕ) : Bool := packedDemand 0x11f975423eaa3447c68e88e64fe11cbe1c238f7c446fea088ddc2411b6a2e236145c4688c788ce55d117e81c22f5a7445baec08b68f11169caa22b805c4552dc88aa042115221c229b09c4535008895b17111fa36221d10443d281087a38210f2a0221d7ad8439ecc887365010e320a21c3e384309e1086086710b917a214a4ac422ebd8845c211087608210d9b841f5b008358b8106769020bc1f84168a60826f7f q 6 0 48
private def hit2Block11 (q : ℕ) : Bool := packedDemand 0x1339a1a26698004ccfb60999bdd13303f8264d4e04c87f009889e113081bc260cb404bef88897b80412f5ec825e32684bbcad897263612e118c25c0f004b7425096dc1712da20025aebe84b3ce40962e0412c19ce256e6684ac3a60950d85129c60825194a84a2ec88944021127715424ecb2449af020930111125e1ea249dcb848e8988917bd1122dbe6245021848893d890b0341208cec240367047ff5188fe68f q 6 0 48
private def hit2Block12 (q : ℕ) : Bool := packedDemand 0x14b6c10296c5c85296fd8a52d2e14a07d8293f59c523bf78a3c80c14744b228e741051c9928a384e9146d83028cc0a85192b68a2f4a9145042e289d830512a778a235bd143c4302841ab450704b8a0bde71412e30281833450116c0a00fd413fa5fe27e28e44f943609e950e13cd240278ad084eaf1c09d4e3d13a7280274afc84e05ab89bae8513706a826d9ac84d7d3d09ab321134ead026945504d272d89a4963 q 6 0 48
private def hit2Block13 (q : ℕ) : Bool := packedDemand 0x16570182ca8b3858fc600b1f4bb1638ce42c66fc458b0c98b11e1716162f62c1675857f27d0afde2e15f7bda2bee3d45798740af301b15e25562bc3bf85778c70aecf1b15d943e2b808c856fcb98adc37f15b44c42b3a3b4565d608ac57dc15833022af9414559d870aaf6de154fa2e2a8971454eaf60a9c3f81522dd82a1c28c5418480a8074214f97ec29e4ef853b8718a7612514ebd4c29d64bc537fac0a6eb63 q 6 0 48
private def hit2Block14 (q : ℕ) : Bool := packedDemand 0x17b7f342f5db505e9dc40bd035017991822f2cab85de4af8bb96e2177085c2ede08c5db35f0bb2104175d19e2eb90bc5d4c150ba5cc31742f242e7ebd85cecec8b9b2cc172d4822e59ef85cb3cc0b9330817223d62e432585c7a3d8b7adf116f4a9e2de06405bb0518b7399616dffbc2db8e1c5b6ee60b53dfb169f3962d25ff85a3f7d8b471f6168e1e22d1925859ec590b3a137166b8d62cd44b4599a028b319d9 q 6 0 48
private def hit2Block15 (q : ℕ) : Bool := packedDemand 0x1931fb232628d864adf68c94bf21926dea3244324646d310c8cbfd191472e320c8c86414aa0c814c218f8f0e31cd81063986b8c6fef118df05e31b1658635acd8c68ed918ca1bc31725a062a4040c4e71c1899f9a311fbe461ee630c3b5b91868fcc30c05d46178a70c2d9cc1845772306d95060947e0c0e0b9181107e3016d18601eeb0bfeeb917ddd542fb90985f40f40be74e317c79862f8999c5f100d8bdcee6 q 6 0 48
private def hit2Block16 (q : ℕ) : Bool := packedDemand 0x1ab5ad03539c586a4cea8d45e3c1a884e2350e02069f5730d3e4751a79aec34d7b68699f3c0d2fd0d1a56b3c34a6398693f250d26eaf1a4d35e347dba068e04e0d138f11a255c6343ec7068580b8d0a65d1a003ea33fe12867f2428cfcc5519f8b8233daa2067a4b58cf437b19e44bc33ac6b4674aac8ce73c119b32fa334118866373d8cc5e821989abc32fa420657b690cad9621952dd03280a9464f8d30c9e188 q 6 0 48
private def hit2Block17 (q : ℕ) : Bool := packedDemand 0x1ca617a393d50072731b8e4ac791c7c6a638dba2071825e0e273f41c3e556387385070b0b18e0f4dd1c12b66381ba986fa97a8df4ee21be6b0a37b2dfc6f5dc20dea6871bc1148377c9206ef32c8dd99a61ba2dbc372e22c6e446f0dc68cb1b8cf8237101486dedf18dbbe9b1b72f1c36cb7406d88300d9c1341b298b0364952c6c61470d8b49a1b12448361c41c6c24af0d79b4b1acad70359412c6af5fa8d5cad8 q 6 0 48
private def hit2Block18 (q : ℕ) : Bool := packedDemand 0x1e0ffe43c1c8f87833c08f05d4f1e078c43c05554780a440efc42b1de618c3baf5c07757b30edb4091dac9d83b56ae876a02a8ecfdee1d992e43afd66075c9e58eb313f1d614643ab51fc7561598eaa5431d3f6b23a6f53c74ab0b8e8fa611d1b9e23a339b07458698e8b0631d0d93e3a11648741a990e7f5351cf26d039e371473baec0e6ddf11cd772439a69d4734aef8e66aae1cc6e5a397257072b8490e53553 q 6 0 48
private def hit2Block19 (q : ℕ) : Bool := packedDemand 0x1f922aa3f1ed3c7e1d0e8fc0c331f80ae23ef34f07db41e8fb41301f5409e3e98de87d12bf8fa17751f2e2f03e58ff87c36180f84f951efcd7a3dd9f647baed38f7060c1ee01b63dbef687b02a28f6005a1ebbc703d62bd47ab5710f54d721e97ce83d1ca847a2c6d8f42fe71e84aa63d049dc79ff230f3c48e1e738f23cc3e9479849c0f2c34b1e566a03c9180078ca1d8f14b751e28b7a3c4a518785f3f8f09d62 q 6 0 48
private def hit2Block20 (q : ℕ) : Bool := packedDemand 0x2133ef24260824849a671090dc12118c84422d900845a7f108a8d22110d26420cb748411711081544210022641e35b083acd3106b54f20cfc78419d4f0831c60905d02920b971241654f48247ec903cceb206e54e40c8e6c814124901e9aa202875240032587ff2710ffdab01ff7b523fe35887fb32a8ff36cf1fe59c23fcb2747f59a98fe41121fc3fea3f804cc7ecfb30fd5ab81fa99de3f44a487e72b50fcadcc q 6 0 48
private def hit2Block21 (q : ℕ) : Bool := packedDemand 0x22ca648457ca748ad2a79157e4222af29445512288a67a9914b1e3228d4a845110088a21a391424bc22845ca44ee72089b15b912b947225528444971a8890eaf112183122320b2445b91c886be7910b7332216184442a8b8881eb610f6c3d21e04e2438c3e086ede110d759421aac9e4344f1c86635290cabb8219526a43214d885bf6b90b765d216e94a42dbfb085b42990b5a09215fa4042b584c854a92909c096 q 6 0 48
private def hit2Block22 (q : ℕ) : Bool := packedDemand 0x24c75ba4986700930a9512604a224bb35a495bcb4926de79247203247319848cdca4917dee922d718245874a48a24589127151218c9224311544855f089070ac92098152410bb047c4bb08f692011ecceb23d69a047954b48f12e911df62523b23e047596908e5e1a11c123d235744046ab46c8d2c2991a07c9233fed6466641c8c1c731182eb423036ec46045108bac9e117432922dbcd845b41888b6625116c218 q 6 0 48
private def hit2Block23 (q : ℕ) : Bool := packedDemand 0x26aee8c4d5b4509aab871352add26a2bb84d427009a7159934a8fb26616e04cc060899809f1328ef0264578c4c8a12c9906d9931a2ec263039e4c3548c9813881301cad26015724bf726897d0ee92ed11e25d18a44b98fb097235092e293125a8c324b40448967b2c92cda05258f0704b1445c95ddaf12b89bd255118a4a8fb1c950282929d9e625365b24a402bc946cd1128581a25051b249fd93493cc97926ddd9 q 6 0 48
private def hit2Block24 (q : ℕ) : Bool := packedDemand 0x288a43850d0378a1670b942281628403285066bbca0c85e9412af02824746503c40ca028dc94041b727f5cb24fd67ec9f9e7a13f0cad27dcb404faafa09f18ae13e210e27c13664f7dbfc9eadd013c6f1827821404ee2cb49dc25e13b6dbd275bd7e4e87da09d0f48939d3aa27349944e3fb349c39a99386921270988c4e108509c05ac137660826df28c4dbe0f09b6e791367b2526c515c4d87c149adf259358caa q 6 0 48
private def hit2Block25 (q : ℕ) : Bool := packedDemand 0x2a9e23654e577ca99a0915274c62a471245428410a84b2394ff2f129fad3453f1174a7dd1594e8ec129d021c5396804a72a8494e2cf429c1c90536ac48a6c9d914d8da229ad3465335668a64ac394c5aca2987cec530ac0ca5c28094b2ddd295eb5052bcfc0a5528194a54a629347505264bc8a49493949192b292176e520d124a411fd947c22e28f791651e39a4a3865b94591a928b0eee5122f50a23dec94466dc q 6 0 48
private def hit2Block26 (q : ℕ) : Bool := packedDemand 0x2cf10d859da044b3a4ee9673fab2cd03d85999e1cb2e90c1651cca2c9da6c592ebf4b232be163fbb12c7c09458a96fcb0e6ba961c5c62c0c1485804ea0b0029195f65952bc38e45768284ae1d7c95c12e82b7af3856f1668adcfb215b9e8d2b6c9aa56c6774ad3f64959c74a2b37a305650f38ac64c6958b0702b07b5255f5ce4abd6ff957a8aa2af2d3e55e423cab9a691570bca2acbb6e559058cab2023955b149 q 6 0 48
private def hit2Block27 (q : ℕ) : Bool := packedDemand 0x2ed03d45d9c45cbb1baf9759a2e2ea70c25d3b17cba3376174497c2e7382e5cc5a90b98819972fa502e516605ca0224b8ed4617130412e109b25c08c30b7ea8296f5fce2de84bc5bacd80b74ceb16e68692dc0d385b7ccc8b6f2bf96de3372dbb4525b6f9c8b6cce996d35842d9d7805b1d690b5d6ce96b97412d6da645aceaa4b574b916984812d2c7285a4f21cb47a84168e3f02d1af305a1f670b3d66e967a824 q 6 0 48
private def hit2Block28 (q : ℕ) : Bool := packedDemand 0x30c9b9a618ebe4c319b4185edd730ba0ce614da24c28361184e8ab30937ae6121b78c2409d983e627307a2ce60f1e48c1db3d1827f673022010602d278c0551d9806a282ffa2085feff00bfce3717e17372fbd0a65f5a490beb3c997d57982fa999a5f50a6cbe8cc897c99d92f607aa5eb96f8bcf19d17933c82f203c45e19eb0bc29e79784a3c2efd0d85df76ccbbe0af9770d1b2edf6205db95c8bb515c1769824 q 6 0 48
private def hit2Block29 (q : ℕ) : Bool := packedDemand 0x32e8448659aceccb26e5995dd0232b80e26569830ca7f4f994a159328f4986516d3cc9fcc11935a88326746c6495c44c8d2a619155e632270ec64142e8c7f77698fe94a31fcf1263e68ecc7b99718f43a831e72ec63c7018c78ce798e6bbc31bd25c6373368c6b2da18d5af73196f4263278b8c6092518bda15316722662ade2cc54e1218a586231464b0626c4b0c4a8311892f7531210d061daa00c384599869cc6 q 6 0 48
private def hit2Block30 (q : ℕ) : Bool := packedDemand 0x34ea0c669bad14d367789a6bef634cd14e698a110d3036d1a6013734b80de696e6e0d2cfb51a59c4834add5c695458cd233dc1a44d1c346586e68726d4d0dfd79a1451134180c26827c50d0403f99fc35e33ed09e67d8644cf806f99dc8f5339b0b0672f024ce5c4899c65ba338548a66ff928cdc0bf19ab3c4335576e66a8614cc9e31998ffa93319b866630c18cc60eb998a219330f618660e878cc0fd8197ec1b q 6 0 48
private def hit2Block31 (q : ℕ) : Bool := packedDemand 0x36af2fc6d4b170da87761b3da5c36788006ceff00d9d4cd9b3469a3657df26ca57bcd92f6f1b1fd1136320a66c5a518d89ee29b121c736208ae6c3b8c8d85cb91b0042435fe6466bed4acd7d12b9af73e335e9fc06bd3358d772d81aedaf335d288c6b9f900d71e871ae379d35ba05a6b1df58d614381abf263357b0bc6ad7a18d541b61aa0c0035207986a1c934d42df89a84067350771a6a07874d3c92a1a76dd3 q 6 0 48
private def hit2Block32 (q : ℕ) : Bool := packedDemand 0x38b7972716578ce2bcf69c56b4b38acb50712d750e256199c41b2238787fc70ddf8ce1870b9c2f81838574487090174e04a359c08c42380edf6700cfa4dfe6a21bf27cf37d99806fabaa4df38629be585437bfbfc6f71bb4ded5209bd794e37aca406f30798de491c9bbca2b376e33c6eb6f9cdd5bf79ba7fa53745ba86e860d4dcfb081b89b7f371025a6e017fcdbe98d1b6c69536d4b506d9fa6cdafaa81b5db4b q 6 0 48
private def hit2Block33 (q : ℕ) : Bool := packedDemand 0x3a3bbd67470d3ce8cecb1d15c343a26a4e74354c4e867ee1d0c7da3a16f82740778ce7ff731cfd00539edc7073da254e78de09ceb8c139cc04e7392884e71fb21ce08ef39bed647367038e6b43c9ccde823997a227316d10e5fa289cb9bf8396799e727c924e4edf69c8e15d3919f5a721d7e8e427769c7a84038f026671df0ece3bc519c739b438e388871b4910e362769c6b4d438cebb87190fd8e2fa129c5cd18 q 6 0 48
private def hit2Block34 (q : ℕ) : Bool := packedDemand 0x3c14f967823d0cf0336e9dfffca3bf8e0877d0aa4ef7ca51dee0dc3bd2ff477a3994ef3d451de4a6d3bba596776f314eec6571dd7b933ba8a5e774ad78ee87591dc5be33b75ba076d9bd4ed41e81da20d03b3c82c765eb4cec68441d84d0e3b084a275fe67cebcf7d9d6ac583ad1dd07565140eab3649d53fbc3aa7434753fb38ea6ef79d4c6963a9180e751ced4e9ef6d1d37d0d3a65fd674c49ece972251d26abc q 6 0 48
private def hit2Block35 (q : ℕ) : Bool := packedDemand 0x3dee4dc7bd7a44f79a3b1ee13913dc04ea7b7b4b8f6c70f1ed70ae3d96fa67b223c8f621799ec27253d843047ae9eecf5b8d71eb67d93d6037c7a7d9d0f4e4f89e956ba3d280bc7a3f0dcf4569f1e7f5d83cf7f6479e3e6cf3ba109e74d143ce903879cb738f388cf9e70cb13cdcb4879a7894f3405a9e66a903cb1134795f0c8f298c49e478143c8214878f9c0cf143029e2851f3c4187c7869338f06a079e0ced8 q 6 0 48
private def hit2Block36 (q : ℕ) : Bool := packedDemand 0x3f7acb47ef0150fdd34c9fb99c93f6fe447ec4904fd6d3e9fa373a3f322b47e5aa10fc0ff11f74c843edcd8a7db66f4fb5fdc1f6bac03ed1d8a7d9fb28fb34e69f645e03ec21927d7cd64fa82fd9f4fb3e3e9955e7d2bf9cfa52169f492773e8afd07d13574fa15839f3eab83e6d4b07cd669cf9a1a59f2e17e3e560567c7e2a4f8e94f9f17ee23e21f3c7c3a244f850891f09bbd3e107447c1b92cf81a269f00ca4 q 6 0 48
private def hit2Block37 (q : ℕ) : Bool := packedDemand 0x4171a9882dce710566cfa0acc7e41576c48243aed04640c2088ab7410c1508210ce103fd01a075b7c40eb49281be6bd037a06206d89240d630a81910e102e1a0a05152e408f13e810f54d02028da03dc8540795188088b3d00b857a009ff0401236480222b9002d9220032be4005fca8004ed90007309fff6463fda4ce7fb14acff55ad1fea71a3fcbb767f8b7d0feac479fd46383f9f1327f391acfe48fa1fbfb96 q 6 0 48
private def hit2Block38 (q : ℕ) : Bool := packedDemand 0x42cd8a68596a990b259b2164aab42c6b5c85890a50b11b8a15e33b429d4a88530d1d0a5f27a14a8b042828b084fdba109f963213c8b74269e5284bfb350953de2128da4424c72a848af5d08f723a11ac47422ba6c8438d4d086dbfa10b472420252884000b907fe1c20fd88541f9b9083e958907c138a0f2a7241c6f9e8377dc906e445a0da17e41aebfa83567fd06a7ba20d3c8f419966683206e905f85ea0bed63 q 6 0 48
private def hit2Block39 (q : ℕ) : Bool := packedDemand 0x44a332a88da6311199992227c2e44481c488822a910e70da2162bf4428a9e881764d102711a2027164404cbc87fef190ffb11a1fe62843ee5a487d2ca50fa327a1e9d1643cf12a878a6710f0ba2a1e11f043bf3aa877d6cd0ec9f321d5216439994687311e90e5799a1caaa9436e4f486d801d0d8556a1ae6e1435cc8086972690d2021a1a031b433fe4a86675610cae9da18de0c430757885bd56d0b7813a16ce20 q 6 0 48
private def hit2Block40 (q : ℕ) : Bool := packedDemand 0x4684f708d0368119d5e9a339498466bd628cd05051917bb2320cb1463e42a8c70ac518a95c22fd03745edcd48bc720917737122e162345ba2ae8b6a3c516ce2022d946c45adabe8b5b1e51686a422c4d9b45876bc8b0dc7915f315a2ae51e4559d848aab979154c2fa2a0ab3453c1488a5d6fd146d4e228cfdf451362a8a1d021141644a280f1944d7fda89a928913395e225cd4a44b8952896f53d12d4292259f08 q 6 0 48
private def hit2Block41 (q : ℕ) : Bool := packedDemand 0x485fe26906886920ce96241761f482da36904ba8120889823fec1f47f84088fec8251f636023ea95047d423e8f946c91f223b23e2aa547bba0c8f5d9851ead1223d4eb847a0e208f3800d1e5052a3c9f1547915528f0d5251dee4b23bc03f476ab4a8eb40c91d596123a0b03472c72c8e3a73d1c26a023843d246f3e5a8de06f51b5e042363e4b46c65228d7a4611adcb5a35af1c469a35e8d1d2451a37f12344ec5 q 6 0 48
private def hit2Block42 (q : ℕ) : Bool := packedDemand 0x4a86c4094ee82d29cc8f25372114a6900494c4111295102a5271b74a31d24942ddd92850a22509d114a107a893cd2a1279256a4ee86349d7704938c4ed26e9e324db71a49ae3f2931c6e525d90624b9fcf496e01092b1321251d56a4a2566493de18926b21524b7922494515491d15a9219bd9241ff4a48249e48fbfe691de5392369b72462eac48ad5d291487012272bb243e735487a1b290f037921d5f0a43073c q 6 0 48
private def hit2Block43 (q : ℕ) : Bool := packedDemand 0x4c8647698cddb13192a7a62f1234c512b2987ab1130b486a6142004c2159698404d9305bba25fb8004bf4b5297c04b52f6d1025e6d004bcb60e976a39d2eba7f25d13314b98174971abd92e029025c012a4b7de3496d041d2d925825b0a9f4b5c72496ae98d2d2c4b259c3ce4b332949647ca52c771b2580e924afb33495eca352bb8cfa5674a64aca19e956d3e52ad15e255854c4a9bd5a95376352a609ea54581a q 6 0 48
private def hit2Block44 (q : ℕ) : Bool := packedDemand 0x4e8863c9d096b93996c9a7313e34e5c2389cb5a093936f32725ba94e46ee49c8743538c5fe270dbb14e1a4a09c2d291383aa327073b64e0e1069c0abf9380077a6fb1374de55489bb4585375269a6e87634dbbf489b5d23d369c1ba6d283c4da37169b07e0d35eecd26bbaa94d6e79c9aba8a1354854a69d1f84d375da9a443d934147aa6828c94cf57a899e243d3367b1a65f2074ca87e89949e75327bf826498e0 q 6 0 48
private def hit2Block45 (q : ℕ) : Bool := packedDemand 0x50ced4ca18cf514274a7284b768508c982a102555419596282fb7f5057a08a0aabd1414343a826fa85046ee0a07f38540f04528055244fed6d49fc13153f2305a7e40b64fc51369f7e81d3e6cb7a7c5e964f874be9ef62493dc5b827b6e004f45bd69e87b513d01a6a79cc1e4f29eb29e4b6453c941fa78ba174f1428c9e20e693b9ec027722b84ee3cf09d948dd3aee94a75b61c4ea740e9d464693a7906a74ed15 q 6 0 48
private def hit2Block46 (q : ℕ) : Bool := packedDemand 0x53324b8a6462554c64e8298b3ca530e530a61b6054c036e29805b752e6240a5a1ca54b3688a965dfa52a440ea5401d54a4f542949e78528fb16a5159f949ebb2a9339565245f50a468d7548cdf1a9185ed52302fca414575481fcba9036c151fa9e8a3f3341478ad428edf4051d7066a3913a547000ea8dd7b751a80e0a34b8cd46351228be3335163e34a2bf6214569bca89e129512eebaa24d9a544165da86b024 q 6 0 48
private def hit2Block47 (q : ℕ) : Bool := packedDemand 0x5573d9caaad995554fad2aa69735522ee6aa390cd53d9e82a7a81454e0468a990a1d5318252a5a1bd54a7fe0a93b5e55259d9aa44dbf54837b2a8ffe7d51f7d22a3daa7547ab20a8db719515b5baa208a454337c2a8228594ff20ca9fb23b53e7ee8a7cdd2d4f50b2a9e807853cb2d6a76949d4ebebf29d0b6c539dbf8a733dad4e598a29bfd965378bbaa6e7b414dc235a9b3d03535fdf0a6b86214d1cd7299d7e1 q 6 0 48
private def hit2Block48 (q : ℕ) : Bool := packedDemand 0x576afbaaece5955d892c2bb0abb5760accaec0d055d76a5abab6a35749398ae8cf195d08ff2b9f2945737176ae6787d5cc2d9ab857bd5707ab0ae0e5895beefb2b6f29b56d219cad9fe555ae8c12b5b52b56b6824ad2e5495a32732b316e7563bb94ac76bd158db5eab154f05620f9cac3a97958199baaff24355f6b9cabe6cc95770deaaea9ef55ca158ab87b195701462ada0bf55ae166ab3beb9563af3aabce95 q 6 0 48
private def hit2Block49 (q : ℕ) : Bool := packedDemand 0x5a14818b3f42a16769ccaceb62959cdf54b3918b966b37eacd57025995afcb2fa5bd65ed2c2cb0999595af66b2b1335654e33aca642f5945340b24bb51642bddac7c23858f580cb19cb296336baac6555a58b9b76b1418b9623080ac436b358742e2b0e228161aa0aac25aaa5843314b07e375609cc8abfd46f57edf48afbf0815f60c8abdb5ca57a8bb2af50c0d5e8f662bd19d4578dfbaaf149b55ddcd52bb5a52 q 6 0 48
private def hit2Block50 (q : ℕ) : Bool := packedDemand 0x5c0831ab7cce2d6f4ce82de60915ba5a68b732d9d6e55252dc8d5c5b9156eb720cf56e36a3adb45285b63c36b6af1396d34ebada422e5b35c7ab66506d6cab82ad872975b09236b6056356c08652d7c3a85af4c70b5d45f96ba133ad671a85acae18b58b3716b05f7ad5e4e25abba8ab525b8d6a0ee1ad3b8ba5a66382b4ca91d698a0aad30fe25a514deb4a1f2969352d2d1c5255a2e47eb458d6168a11dad11b2e q 6 0 48
private def hit2Block51 (q : ℕ) : Bool := packedDemand 0x5e2532cbc45e91786b582efd4d35df8c54bbcd465779779aef0e065ddcdf2bb7506d76ae7caed5a545d9132abb1132576162f2ec1c635d823f2bad378175639e2ea656f5d41fdeba7228174d311ae942345d1268aba18df973569bae6862a5cbb846b97479972d7caae5aa3d5c9f854b91b31171e3722e3b12a5c73648b8d67c97195dbae32a455c61c8eb8bb44570df8dae145545c1df40b83113d705a2a2e09f57 q 6 0 48
private def hit2Block52 (q : ℕ) : Bool := packedDemand 0x60171b8c01a85d802a08b0018c560025bebff82357fd2ff2fede3a5fd58a8bf7f9057ef068afcc5245f93c2ebf2647d7e48d2afc2c5c5f7de50befa74d7de8dc2fbc22a5f6282ebeb66757d41462f9c9175f28748be498d17c1ad12f7fe155efae10bddd4ed7baff32f75d415ed6e88bdad7bd7b17a5af5cd7e5eaa19abd4082179fdaa2f3cb8d5e68a42bcd11157971aa2f2c2375e53654bca58c9793c612f14432 q 6 0 48
private def hit2Block53 (q : ℕ) : Bool := packedDemand 0x62c376ac57c3cd8ad613b1593bc62b0782c5311058a0b17313f8be625a13ec4aa6498923e2b1209ba62108f4c4187f587ea4930f4f1f61ad178c32370186239c30bee06617cad6c2ea4e985cc24b0b80d4616f5b2c295bf9852324b0a2bad6143764c284d0584f1bd309a8eb6115c3ec229a958400973075c1f60cbe20c17b30182a3703051c6b609c4f2c0d9891819f8bb02444b6043ea6c0767d580bc1430125b1 q 6 0 48
private def hit2Block54 (q : ℕ) : Bool := packedDemand 0x64ec094c9b527d9360483269c6764cd5a6c9544c59294c4324ba1b64956a2c91edd5915581322a5ad6451b24c86a2f190cc60b2183c46427cccc8178d9900f5131feef563efc7ac78e2b98f0c8db1e11a163bc920c75c7258e563fb1c4ab2638532ac700a218dfc1db1b3ca16364d36c6b95a58d5b9731a7888632fc22c655c118ca9063192d88631a196c62a0558c4552b173b7962e00b0c5b8ba18b60d93168204 q 6 0 48
private def hit2Block55 (q : ℕ) : Bool := packedDemand 0x67821e0ceb48219cb2b6339039f671e218ce38a099c5dbab38445366f3762cdceb159b89dc335e67566b5d2ccd626e19aa664b34fa52668a136cd0fae19a14c733428b2668492cccf9e0199bd4fb335d2f664ca28cc8f2b9990abeb320e03663a5c4cc5523998678db30c37d65ec4fecbba2e197571f32d1845659f5aacb3711195e95b32baba9657375ccae1ac595ab8232b49dc6544352ca51fad946b54b281290 q 6 0 48
private def hit2Block56 (q : ℕ) : Bool := packedDemand 0x6a171fed40ce31a801e2b4ece6a69d179ed3934a5a6be3534d52b269a574ad349ab5a6879c34c7cb6698be8cd30342da5d0d2b4b672b6962034d2c007da52b52b49c5946932518d23966da4324b348549b6907f3cd1fab3da3006c345de5b688b236d0c8f01a172b7b42be62684143cd0789d5a0d394b419e9e682dde2d04d189a03130b3fe96267f854ecfe32959f715733e2b9f67afb18cf5e0dd9eb00e33cd78f q 6 0 48
private def hit2Block57 (q : ℕ) : Bool := packedDemand 0x6d9b080db2dc8db6480b36b06166d5ac9eda6ec59b4d07a367b90c6ce9e80d9b7e55b33f40b6639b56cc229ed967a21b251de36439666c66e40d8c9c95b18914361030f6c1a6c4d7bf621af2bc5b5db7f96bb21d8d7372a1ad724635abbec6b55280d69c421ad1b3cb5a19096b193bad623af1ac280b357aa196acff46d59e939ab3119b55a4926aa260ed53ea6da9da8635395796a71bfed499e0da902db351466a q 6 0 48
private def hit2Block58 (q : ℕ) : Bool := packedDemand 0x726e5fae4d2fc1c91616391c1f0720ede0e3ecb5dc7058d38dedaa7193cfce323a0dc59078387bee970f1e78e1020b5c1ec3338398827054616e0a2e59c0a885b8071126ffc358dfc2fc1bf30fcb7dbbfc6f85278df050fdbddb3ab7a70e66f493b2de755e5bc950ab7774d96ed7420dda4c0dbaef5fb75b7166ea1206dcef80db99c483731b206e5f3d4dc72fd1b8ddfcb71522d6e15860dc13999b75354b6d3a0d q 6 0 48
private def hit2Block59 (q : ℕ) : Bool := packedDemand 0x1041f7ae028aee3f5ab617e63e02fa90d49ee8e08bdca94a7b1e4e8f6131dde8a09dbcf997e79ddf0ef362995e2cb48bc38778784930eeffc175dfa5303bb938a776c7baeddb48ddaf6b83b4c6f4769109cec64275d7c58b3ae458775c3cf4ead25e9d56203baa85617528ee0ea37691d2c84d3a51dd3748460ee8a45cdd048a9b9c9a9973789bae6e36b5cd8d73399b5c4732e652e623a19cc0703b9688ff q 6 0 47
private def hit2 (q : ℕ) : Bool := (if q < 26733595 then (if q < 12439270 then (if q < 5859822 then (if q < 2768462 then (if q < 1195173 then hit2Block0 q else (if q < 2111179 then hit2Block1 q else hit2Block2 q)) else (if q < 4430535 then (if q < 3602288 then hit2Block3 q else hit2Block4 q) else (if q < 5245322 then hit2Block5 q else hit2Block6 q))) else (if q < 9430671 then (if q < 7625102 then (if q < 6916503 then hit2Block7 q else hit2Block8 q) else (if q < 8548223 then hit2Block9 q else hit2Block10 q)) else (if q < 10939235 then (if q < 10111331 then hit2Block11 q else hit2Block12 q) else (if q < 11737561 then hit2Block13 q else hit2Block14 q)))) else (if q < 18268696 then (if q < 15021395 then (if q < 13230472 then hit2Block15 q else (if q < 14011096 then hit2Block16 q else hit2Block17 q)) else (if q < 16559564 then (if q < 15768930 then hit2Block18 q else hit2Block19 q) else (if q < 17416342 then hit2Block20 q else hit2Block21 q))) else (if q < 22393161 then (if q < 20286634 then (if q < 19324377 then hit2Block22 q else hit2Block23 q) else (if q < 21259996 then hit2Block24 q else hit2Block25 q)) else (if q < 24549412 then (if q < 23570468 then hit2Block26 q else hit2Block27 q) else (if q < 25599174 then hit2Block28 q else hit2Block29 q))))) else (if q < 41217301 then (if q < 33291158 then (if q < 29740312 then (if q < 27749843 then hit2Block30 q else (if q < 28695371 then hit2Block31 q else hit2Block32 q)) else (if q < 31510232 then (if q < 30567100 then hit2Block33 q else hit2Block34 q) else (if q < 32509092 then hit2Block35 q else hit2Block36 q))) else (if q < 36982469 then (if q < 35048992 then (if q < 34336099 then hit2Block37 q else hit2Block38 q) else (if q < 36019976 then hit2Block39 q else hit2Block40 q)) else (if q < 39082010 then (if q < 37947196 then hit2Block41 q else hit2Block42 q) else (if q < 40147168 then hit2Block43 q else hit2Block44 q)))) else (if q < 49366066 then (if q < 44813973 then (if q < 42381348 then hit2Block45 q else (if q < 43636705 then hit2Block46 q else hit2Block47 q)) else (if q < 47258414 then (if q < 45832786 then hit2Block48 q else hit2Block49 q) else (if q < 48275287 then hit2Block50 q else hit2Block51 q))) else (if q < 54318991 then (if q < 51806724 then (if q < 50406833 then hit2Block52 q else hit2Block53 q) else (if q < 52957840 then hit2Block54 q else hit2Block55 q)) else (if q < 57489933 then (if q < 55658090 then hit2Block56 q else hit2Block57 q) else (if q < 60197119 then hit2Block58 q else hit2Block59 q))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up2 : scan (rejectedDemand queries 140121294 460808 hit2) (upCost.drop 0) 2 74332164 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk0 : scan hit2 (downCost.drop 16) 2 68189675 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk1 : scan hit2 (downCost.drop 16) 1 57075130 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk2 : scan hit2 (downCost.drop 15) 2 68189675 0 = false := by
  change scan hit2 (11114545 :: downCost.drop 16) 2 68189675 0 = false
  exact scan_reassemble hit2 11114545 (downCost.drop 16) 2 68189675 0
    (by decide) (by decide) down2Chunk0 down2Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk3 : scan hit2 (downCost.drop 15) 1 57374649 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk4 : scan hit2 (downCost.drop 14) 2 68189675 0 = false := by
  change scan hit2 (10815026 :: downCost.drop 15) 2 68189675 0 = false
  exact scan_reassemble hit2 10815026 (downCost.drop 15) 2 68189675 0
    (by decide) (by decide) down2Chunk2 down2Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk5 : scan hit2 (downCost.drop 14) 1 57866102 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk6 : scan hit2 (downCost.drop 13) 2 68189675 0 = false := by
  change scan hit2 (10323573 :: downCost.drop 14) 2 68189675 0 = false
  exact scan_reassemble hit2 10323573 (downCost.drop 14) 2 68189675 0
    (by decide) (by decide) down2Chunk4 down2Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk7 : scan hit2 (downCost.drop 13) 1 58411438 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk8 : scan hit2 (downCost.drop 12) 2 68189675 0 = false := by
  change scan hit2 (9778237 :: downCost.drop 13) 2 68189675 0 = false
  exact scan_reassemble hit2 9778237 (downCost.drop 13) 2 68189675 0
    (by decide) (by decide) down2Chunk6 down2Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk9 : scan hit2 (downCost.drop 12) 1 58605844 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk10 : scan hit2 (downCost.drop 11) 2 68189675 0 = false := by
  change scan hit2 (9583831 :: downCost.drop 12) 2 68189675 0 = false
  exact scan_reassemble hit2 9583831 (downCost.drop 12) 2 68189675 0
    (by decide) (by decide) down2Chunk8 down2Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk11 : scan hit2 (downCost.drop 11) 1 59679095 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk12 : scan hit2 (downCost.drop 10) 2 68189675 0 = false := by
  change scan hit2 (8510580 :: downCost.drop 11) 2 68189675 0 = false
  exact scan_reassemble hit2 8510580 (downCost.drop 11) 2 68189675 0
    (by decide) (by decide) down2Chunk10 down2Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk13 : scan hit2 (downCost.drop 10) 1 59915031 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk14 : scan hit2 (downCost.drop 9) 2 68189675 0 = false := by
  change scan hit2 (8274644 :: downCost.drop 10) 2 68189675 0 = false
  exact scan_reassemble hit2 8274644 (downCost.drop 10) 2 68189675 0
    (by decide) (by decide) down2Chunk12 down2Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk15 : scan hit2 (downCost.drop 9) 1 60409408 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk16 : scan hit2 (downCost.drop 8) 2 68189675 0 = false := by
  change scan hit2 (7780267 :: downCost.drop 9) 2 68189675 0 = false
  exact scan_reassemble hit2 7780267 (downCost.drop 9) 2 68189675 0
    (by decide) (by decide) down2Chunk14 down2Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk17 : scan hit2 (downCost.drop 8) 1 60668161 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk18 : scan hit2 (downCost.drop 7) 2 68189675 0 = false := by
  change scan hit2 (7521514 :: downCost.drop 8) 2 68189675 0 = false
  exact scan_reassemble hit2 7521514 (downCost.drop 8) 2 68189675 0
    (by decide) (by decide) down2Chunk16 down2Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk19 : scan hit2 (downCost.drop 7) 1 62392662 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk20 : scan hit2 (downCost.drop 6) 2 68189675 0 = false := by
  change scan hit2 (5797013 :: downCost.drop 7) 2 68189675 0 = false
  exact scan_reassemble hit2 5797013 (downCost.drop 7) 2 68189675 0
    (by decide) (by decide) down2Chunk18 down2Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk21 : scan hit2 (downCost.drop 6) 1 64437887 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk22 : scan hit2 (downCost.drop 5) 2 68189675 0 = false := by
  change scan hit2 (3751788 :: downCost.drop 6) 2 68189675 0 = false
  exact scan_reassemble hit2 3751788 (downCost.drop 6) 2 68189675 0
    (by decide) (by decide) down2Chunk20 down2Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk23 : scan hit2 (downCost.drop 5) 1 65197322 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk24 : scan hit2 (downCost.drop 4) 2 68189675 0 = false := by
  change scan hit2 (2992353 :: downCost.drop 5) 2 68189675 0 = false
  exact scan_reassemble hit2 2992353 (downCost.drop 5) 2 68189675 0
    (by decide) (by decide) down2Chunk22 down2Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk25 : scan hit2 (downCost.drop 4) 1 65592408 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk26 : scan hit2 (downCost.drop 3) 2 68189675 0 = false := by
  change scan hit2 (2597267 :: downCost.drop 4) 2 68189675 0 = false
  exact scan_reassemble hit2 2597267 (downCost.drop 4) 2 68189675 0
    (by decide) (by decide) down2Chunk24 down2Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk27 : scan hit2 (downCost.drop 3) 1 66414229 1775446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk28 : scan hit2 (downCost.drop 2) 2 68189675 0 = false := by
  change scan hit2 (1775446 :: downCost.drop 3) 2 68189675 0 = false
  exact scan_reassemble hit2 1775446 (downCost.drop 3) 2 68189675 0
    (by decide) (by decide) down2Chunk26 down2Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk29 : scan hit2 (downCost.drop 2) 1 67728867 460808 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk30 : scan hit2 (downCost.drop 1) 2 68189675 0 = false := by
  change scan hit2 (460808 :: downCost.drop 2) 2 68189675 0 = false
  exact scan_reassemble hit2 460808 (downCost.drop 2) 2 68189675 0
    (by decide) (by decide) down2Chunk28 down2Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2Chunk31 : scan hit2 (downCost.drop 1) 1 68189675 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down2 : scan hit2 (downCost.drop 0) 2 68189675 0 = false := by
  change scan hit2 (0 :: downCost.drop 1) 2 68189675 0 = false
  exact scan_reassemble hit2 0 (downCost.drop 1) 2 68189675 0
    (by decide) (by decide) down2Chunk30 down2Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row2 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=2) (cy : y.card=2) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 74792972 2 2 460808 6603297 downCost upCost queries hit2 downOrder upOrder qBound
  · exact floor ([0,460808] : List ℕ).toFinset downCost.toFinset 2 460808 460808
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116] : List ℕ).toFinset upCost.toFinset 2 4121116 6603297
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up2
  · simpa only [List.drop_zero] using down2
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have ranks : y.card=1 ∨ y.card=2 := by omega
  rcases ranks with rank1 | rank2
  · exact row1 x y hx hy (by omega) rank1 hq
  · exact row2 x y hx hy (by omega) rank2 hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := SparseExchangePoints.answer
