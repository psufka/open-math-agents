import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 147642808+73240516 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 31758434 then (if q < 27599177 then (if q < 25913931 then (if q < 25253127 then (if q < 24937412 then (if q < 24730867 then (if q < 24634751 then (if q < 24597018 then (q == 24574491) else (q == 24597018)) else (if q < 24657278 then (q == 24634751) else (if q < 24721482 then (q == 24657278) else (q == 24721482)))) else (if q < 24785726 then (if q < 24746394 then (q == 24730867) else (if q < 24747616 then (q == 24746394) else (q == 24747616))) else (if q < 24799060 then (q == 24785726) else (if q < 24921374 then (q == 24799060) else (q == 24921374))))) else (if q < 25075672 then (if q < 25008732 then (if q < 24940024 then (q == 24937412) else (if q < 24947854 then (q == 24940024) else (q == 24947854))) else (if q < 25025481 then (q == 25008732) else (if q < 25061396 then (q == 25025481) else (q == 25061396)))) else (if q < 25199750 then (if q < 25138872 then (q == 25075672) else (if q < 25168485 then (q == 25138872) else (q == 25168485))) else (if q < 25230600 then (q == 25199750) else (if q < 25247349 then (q == 25230600) else (q == 25247349)))))) else (if q < 25513290 then (if q < 25403725 then (if q < 25308227 then (if q < 25270553 then (q == 25253127) else (if q < 25304133 then (q == 25270553) else (q == 25304133))) else (if q < 25343465 then (q == 25308227) else (if q < 25382286 then (q == 25343465) else (q == 25382286)))) else (if q < 25478402 then (if q < 25404813 then (q == 25403725) else (if q < 25442487 then (q == 25404813) else (q == 25442487))) else (if q < 25495151 then (q == 25478402) else (if q < 25496541 then (q == 25495151) else (q == 25496541))))) else (if q < 25687559 then (if q < 25647139 then (if q < 25586879 then (q == 25513290) else (if q < 25621330 then (q == 25586879) else (q == 25621330))) else (if q < 25671521 then (q == 25647139) else (if q < 25681590 then (q == 25671521) else (q == 25681590)))) else (if q < 25773016 then (if q < 25731781 then (q == 25687559) else (if q < 25756267 then (q == 25731781) else (q == 25756267))) else (if q < 25823207 then (q == 25773016) else (if q < 25887451 then (q == 25823207) else (q == 25887451))))))) else (if q < 26711871 then (if q < 26259737 then (if q < 26098596 then (if q < 25960242 then (if q < 25930680 then (q == 25913931) else (if q < 25947711 then (q == 25930680) else (q == 25947711))) else (if q < 25964336 then (q == 25960242) else (if q < 26055762 then (q == 25964336) else (q == 26055762)))) else (if q < 26169399 then (if q < 26116022 then (q == 26098596) else (if q < 26151260 then (q == 26116022) else (q == 26151260))) else (if q < 26213426 then (q == 26169399) else (if q < 26242988 then (q == 26213426) else (q == 26242988))))) else (if q < 26543560 then (if q < 26394674 then (if q < 26273686 then (q == 26259737) else (if q < 26385329 then (q == 26273686) else (q == 26385329))) else (if q < 26429125 then (q == 26394674) else (if q < 26479316 then (q == 26429125) else (q == 26479316)))) else (if q < 26647667 then (if q < 26560309 then (q == 26543560) else (if q < 26586789 then (q == 26560309) else (q == 26586789))) else (if q < 26695246 then (q == 26647667) else (if q < 26697858 then (q == 26695246) else (q == 26697858)))))) else (if q < 27225814 then (if q < 26943068 then (if q < 26830203 then (if q < 26714607 then (q == 26711871) else (if q < 26803723 then (q == 26714607) else (q == 26803723))) else (if q < 26869535 then (q == 26830203) else (if q < 26926319 then (q == 26869535) else (q == 26926319)))) else (if q < 27028387 then (if q < 27005183 then (q == 26943068) else (if q < 27021221 then (q == 27005183) else (q == 27021221))) else (if q < 27066061 then (q == 27028387) else (if q < 27135476 then (q == 27066061) else (q == 27135476))))) else (if q < 27445393 then (if q < 27310456 then (if q < 27271124 then (q == 27225814) else (if q < 27286074 then (q == 27271124) else (q == 27286074))) else (if q < 27370716 then (q == 27310456) else (if q < 27395202 then (q == 27370716) else (q == 27395202)))) else (if q < 27503679 then (if q < 27459832 then (q == 27445393) else (if q < 27462142 then (q == 27459832) else (q == 27462142))) else (if q < 27553870 then (q == 27503679) else (if q < 27563939 then (q == 27553870) else (q == 27563939)))))))) else (if q < 29604519 then (if q < 28469138 then (if q < 28031520 then (if q < 27873856 then (if q < 27738919 then (if q < 27614130 then (q == 27599177) else (if q < 27722170 then (q == 27614130) else (q == 27722170))) else (if q < 27813596 then (q == 27738919) else (if q < 27842591 then (q == 27813596) else (q == 27842591)))) else (if q < 27971260 then (if q < 27881923 then (q == 27873856) else (if q < 27927233 then (q == 27881923) else (q == 27927233))) else (if q < 27980945 then (q == 27971260) else (if q < 28017571 then (q == 27980945) else (q == 28017571))))) else (if q < 28209979 then (if q < 28143163 then (if q < 28033609 then (q == 28031520) else (if q < 28118251 then (q == 28033609) else (q == 28118251))) else (if q < 28155925 then (q == 28143163) else (if q < 28159788 then (q == 28155925) else (q == 28159788)))) else (if q < 28361665 then (if q < 28226728 then (q == 28209979) else (if q < 28311474 then (q == 28226728) else (q == 28311474))) else (if q < 28425909 then (q == 28361665) else (if q < 28442658 then (q == 28425909) else (q == 28442658)))))) else (if q < 29098767 then (if q < 28779055 then (if q < 28627369 then (if q < 28469705 then (q == 28469138) else (if q < 28486454 then (q == 28469705) else (q == 28486454))) else (if q < 28644118 then (q == 28627369) else (if q < 28704996 then (q == 28644118) else (q == 28704996)))) else (if q < 28910059 then (if q < 28887532 then (q == 28779055) else (if q < 28893310 then (q == 28887532) else (q == 28893310))) else (if q < 28983648 then (q == 28910059) else (if q < 29043908 then (q == 28983648) else (q == 29043908))))) else (if q < 29452531 then (if q < 29261513 then (if q < 29192805 then (q == 29098767) else (if q < 29253065 then (q == 29192805) else (q == 29253065))) else (if q < 29321773 then (q == 29261513) else (if q < 29361105 then (q == 29321773) else (q == 29361105)))) else (if q < 29543641 then (if q < 29481526 then (q == 29452531) else (if q < 29512791 then (q == 29481526) else (q == 29512791))) else (if q < 29566168 then (q == 29543641) else (if q < 29603842 then (q == 29566168) else (q == 29603842))))))) else (if q < 30411637 then (if q < 29984562 then (if q < 29791443 then (if q < 29656506 then (if q < 29621268 then (q == 29604519) else (if q < 29639757 then (q == 29621268) else (q == 29639757))) else (if q < 29738779 then (q == 29656506) else (if q < 29755528 then (q == 29738779) else (q == 29755528)))) else (if q < 29899920 then (if q < 29809582 then (q == 29791443) else (if q < 29848914 then (q == 29809582) else (q == 29848914))) else (if q < 29917622 then (q == 29899920) else (if q < 29934371 then (q == 29917622) else (q == 29934371))))) else (if q < 30217117 then (if q < 30069308 then (if q < 30000600 then (q == 29984562) else (if q < 30038274 then (q == 30000600) else (q == 30038274))) else (if q < 30108640 then (q == 30069308) else (if q < 30200492 then (q == 30108640) else (q == 30200492)))) else (if q < 30351377 then (if q < 30226972 then (q == 30217117) else (if q < 30277377 then (q == 30226972) else (q == 30277377))) else (if q < 30352054 then (q == 30351377) else (if q < 30368803 then (q == 30352054) else (q == 30368803)))))) else (if q < 31239360 then (if q < 30900448 then (if q < 30556029 then (if q < 30509718 then (q == 30411637) else (if q < 30526467 then (q == 30509718) else (q == 30526467))) else (if q < 30694383 then (q == 30556029) else (if q < 30856601 then (q == 30694383) else (q == 30856601)))) else (if q < 31010899 then (if q < 30950639 then (q == 30900448) else (if q < 30960708 then (q == 30950639) else (q == 30960708))) else (if q < 31024912 then (q == 31010899) else (if q < 31182576 then (q == 31024912) else (q == 31182576))))) else (if q < 31522106 then (if q < 31379102 then (if q < 31243454 then (q == 31239360) else (if q < 31377714 then (q == 31243454) else (q == 31377714))) else (if q < 31448517 then (q == 31379102) else (if q < 31486191 then (q == 31448517) else (q == 31486191)))) else (if q < 31606748 then (if q < 31538855 then (q == 31522106) else (if q < 31556557 then (q == 31538855) else (q == 31556557))) else (if q < 31623497 then (q == 31606748) else (if q < 31708243 then (q == 31623497) else (q == 31708243))))))))) else (if q < 37839812 then (if q < 34351315 then (if q < 33206351 then (if q < 32284301 then (if q < 31990989 then (if q < 31816720 then (if q < 31796108 then (q == 31758434) else (if q < 31799971 then (q == 31796108) else (q == 31799971))) else (if q < 31866911 then (q == 31816720) else (if q < 31974951 then (q == 31866911) else (q == 31974951)))) else (if q < 32142300 then (if q < 32035211 then (q == 31990989) else (if q < 32126637 then (q == 32035211) else (q == 32126637))) else (if q < 32194964 then (q == 32142300) else (if q < 32233726 then (q == 32194964) else (q == 32233726))))) else (if q < 32738950 then (if q < 32468966 then (if q < 32293986 then (q == 32284301) else (if q < 32452217 then (q == 32293986) else (q == 32452217))) else (if q < 32472829 then (q == 32468966) else (if q < 32523020 then (q == 32472829) else (q == 32523020)))) else (if q < 32940410 then (if q < 32782746 then (q == 32738950) else (if q < 32889835 then (q == 32782746) else (q == 32889835))) else (if q < 33001288 then (q == 32940410) else (if q < 33018037 then (q == 33001288) else (q == 33018037)))))) else (if q < 33857300 then (if q < 33505846 then (if q < 33435043 then (if q < 33244025 then (q == 33206351) else (if q < 33296689 then (q == 33244025) else (q == 33296689))) else (if q < 33438906 then (q == 33435043) else (if q < 33489097 then (q == 33438906) else (q == 33489097)))) else (if q < 33674146 then (if q < 33574554 then (q == 33505846) else (if q < 33613886 then (q == 33574554) else (q == 33613886))) else (if q < 33748823 then (q == 33674146) else (if q < 33765572 then (q == 33748823) else (q == 33765572))))) else (if q < 34051820 then (if q < 33917560 then (if q < 33900134 then (q == 33857300) else (if q < 33916883 then (q == 33900134) else (q == 33916883))) else (if q < 33952798 then (q == 33917560) else (if q < 33991560 then (q == 33952798) else (q == 33991560)))) else (if q < 34199629 then (if q < 34091152 then (q == 34051820) else (if q < 34161955 then (q == 34091152) else (q == 34161955))) else (if q < 34230663 then (q == 34199629) else (if q < 34334566 then (q == 34230663) else (q == 34334566))))))) else (if q < 35957463 then (if q < 35213489 then (if q < 34665095 then (if q < 34530158 then (if q < 34421681 then (q == 34351315) else (if q < 34513409 then (q == 34421681) else (q == 34513409))) else (if q < 34647669 then (q == 34530158) else (if q < 34664418 then (q == 34647669) else (q == 34664418)))) else (if q < 34947164 then (if q < 34822759 then (q == 34665095) else (if q < 34882960 then (q == 34822759) else (q == 34882960))) else (if q < 35007424 then (q == 34947164) else (if q < 35196740 then (q == 35007424) else (q == 35196740))))) else (if q < 35690755 then (if q < 35539069 then (if q < 35263680 then (q == 35213489) else (if q < 35496235 then (q == 35263680) else (q == 35496235))) else (if q < 35556495 then (q == 35539069) else (if q < 35630495 then (q == 35556495) else (q == 35630495)))) else (if q < 35835147 then (if q < 35782483 then (q == 35690755) else (if q < 35799232 then (q == 35782483) else (q == 35799232))) else (if q < 35869598 then (q == 35835147) else (if q < 35919789 then (q == 35869598) else (q == 35919789)))))) else (if q < 36704998 then (if q < 36287992 then (if q < 36113012 then (if q < 35973501 then (q == 35957463) else (if q < 36109149 then (q == 35973501) else (q == 36109149))) else (if q < 36152344 then (q == 36113012) else (if q < 36286604 then (q == 36152344) else (q == 36286604)))) else (if q < 36455341 then (if q < 36304030 then (q == 36287992) else (if q < 36395081 then (q == 36304030) else (q == 36395081))) else (if q < 36530018 then (q == 36455341) else (if q < 36546767 then (q == 36530018) else (q == 36546767))))) else (if q < 37557066 then (if q < 37254069 then (if q < 36765258 then (q == 36704998) else (if q < 37202876 then (q == 36765258) else (q == 37202876))) else (if q < 37314329 then (q == 37254069) else (if q < 37421418 then (q == 37314329) else (q == 37421418)))) else (if q < 37748084 then (if q < 37596398 then (q == 37557066) else (if q < 37731335 then (q == 37596398) else (q == 37731335))) else (if q < 37751947 then (q == 37748084) else (if q < 37802138 then (q == 37751947) else (q == 37802138)))))))) else (if q < 41984116 then (if q < 39792527 then (if q < 38512670 then (if q < 38170341 then (if q < 38061864 then (if q < 37910178 then (q == 37839812) else (if q < 37926927 then (q == 37910178) else (q == 37926927))) else (if q < 38152915 then (q == 38061864) else (if q < 38168953 then (q == 38152915) else (q == 38168953)))) else (if q < 38343933 then (if q < 38213175 then (q == 38170341) else (if q < 38304601 then (q == 38213175) else (q == 38304601))) else (if q < 38404193 then (q == 38343933) else (if q < 38495921 then (q == 38404193) else (q == 38495921))))) else (if q < 39196001 then (if q < 38826450 then (if q < 38587347 then (q == 38512670) else (if q < 38647607 then (q == 38587347) else (q == 38647607))) else (if q < 38960710 then (q == 38826450) else (if q < 39179252 then (q == 38960710) else (q == 39179252)))) else (if q < 39478747 then (if q < 39243456 then (q == 39196001) else (if q < 39260205 then (q == 39243456) else (q == 39260205))) else (if q < 39509781 then (q == 39478747) else (if q < 39791850 then (q == 39509781) else (q == 39791850)))))) else (if q < 40599645 then (if q < 40095524 then (if q < 39926787 then (if q < 39809276 then (q == 39792527) else (if q < 39852110 then (q == 39809276) else (q == 39852110))) else (if q < 39943536 then (q == 39926787) else (if q < 40035264 then (q == 39943536) else (q == 40035264)))) else (if q < 40270504 then (if q < 40134856 then (q == 40095524) else (if q < 40226282 then (q == 40134856) else (q == 40226282))) else (if q < 40286542 then (q == 40270504) else (if q < 40465385 then (q == 40286542) else (q == 40465385))))) else (if q < 41236581 then (if q < 40843059 then (if q < 40691373 then (q == 40599645) else (if q < 40708122 then (q == 40691373) else (q == 40708122))) else (if q < 40882391 then (q == 40843059) else (if q < 41018039 then (q == 40882391) else (q == 41018039)))) else (if q < 41734459 then (if q < 41567110 then (q == 41236581) else (if q < 41674199 then (q == 41567110) else (q == 41674199))) else (if q < 41892690 then (q == 41734459) else (if q < 41909439 then (q == 41892690) else (q == 41909439))))))) else (if q < 44522574 then (if q < 43432033 then (if q < 42481994 then (if q < 42223219 then (if q < 42044376 then (q == 41984116) else (if q < 42152853 then (q == 42044376) else (q == 42152853))) else (if q < 42330308 then (q == 42223219) else (if q < 42465956 then (q == 42330308) else (q == 42465956)))) else (if q < 42748702 then (if q < 42640225 then (q == 42481994) else (if q < 42656974 then (q == 42640225) else (q == 42656974))) else (if q < 42808962 then (q == 42748702) else (if q < 42900388 then (q == 42808962) else (q == 42900388))))) else (if q < 44104891 then (if q < 43775039 then (if q < 43492293 then (q == 43432033) else (if q < 43556497 then (q == 43492293) else (q == 43556497))) else (if q < 43791788 then (q == 43775039) else (if q < 44088142 then (q == 43791788) else (q == 44088142)))) else (if q < 44348305 then (if q < 44105568 then (q == 44104891) else (if q < 44239828 then (q == 44105568) else (q == 44239828))) else (if q < 44387637 then (q == 44348305) else (if q < 44447897 then (q == 44387637) else (q == 44447897)))))) else (if q < 47061743 then (if q < 45987240 then (if q < 45195432 then (if q < 44539323 then (q == 44522574) else (if q < 45004414 then (q == 44539323) else (q == 45004414))) else (if q < 45549622 then (q == 45195432) else (if q < 45970491 then (q == 45549622) else (q == 45970491)))) else (if q < 46297157 then (if q < 46145471 then (q == 45987240) else (if q < 46205731 then (q == 46145471) else (q == 46205731))) else (if q < 46643349 then (q == 46297157) else (if q < 46953266 then (q == 46643349) else (q == 46953266))))) else (if q < 48700678 then (if q < 48088080 then (if q < 47745074 then (q == 47061743) else (if q < 48027820 then (q == 47745074) else (q == 48027820))) else (if q < 48401183 then (q == 48088080) else (if q < 48683929 then (q == 48401183) else (q == 48683929)))) else (if q < 50458512 then (if q < 48835615 then (q == 48700678) else (if q < 50283532 then (q == 48835615) else (q == 50283532))) else (if q < 52340861 then (q == 50458512) else (if q < 52996970 then (q == 52340861) else (q == 52996970))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 147642808 24565491 hit4) (upCost.drop 0) 4 48675025 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 27) 3 52996970 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 27) 2 39025089 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 26) 3 52996970 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 27) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 27) 3 52996970 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 26) 2 39047008 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 25) 3 52996970 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 26) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 26) 3 52996970 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 25) 2 39059452 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 24) 3 52996970 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 25) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 25) 3 52996970 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 24) 2 39103418 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 23) 3 52996970 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 24) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 24) 3 52996970 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 23) 2 39138869 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 22) 3 52996970 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 23) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 23) 3 52996970 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 22) 2 39202552 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 21) 3 52996970 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 22) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 22) 3 52996970 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 21) 2 39309998 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 20) 3 52996970 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 21) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 21) 3 52996970 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 20) 2 39374711 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 19) 3 52996970 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 20) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 20) 3 52996970 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 19) 2 39410088 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 18) 3 52996970 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 19) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 19) 3 52996970 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 18) 2 39487291 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 17) 3 52996970 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 18) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 18) 3 52996970 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 17) 2 39529285 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 16) 3 52996970 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 17) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 17) 3 52996970 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 16) 2 39620490 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 15) 3 52996970 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 16) 3 52996970 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 16) 3 52996970 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 15) 2 40025062 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 14) 3 52996970 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 15) 3 52996970 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 15) 3 52996970 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 14) 2 40168209 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 13) 3 52996970 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 14) 3 52996970 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 14) 3 52996970 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 13) 2 40408940 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 12) 3 52996970 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 13) 3 52996970 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 13) 3 52996970 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 12) 2 40496547 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 11) 3 52996970 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 12) 3 52996970 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 12) 3 52996970 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 11) 2 40994811 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 10) 3 52996970 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 11) 3 52996970 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 11) 3 52996970 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 10) 2 41107316 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 9) 3 52996970 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 10) 3 52996970 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 10) 3 52996970 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 9) 2 41472681 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 8) 3 52996970 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 9) 3 52996970 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 9) 3 52996970 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 8) 2 41882425 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 7) 3 52996970 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 8) 3 52996970 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 8) 3 52996970 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 8) 2 42181944 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 8) 1 31067399 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 7) 2 42181944 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 8) 2 42181944 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 8) 2 42181944 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 6) 3 52996970 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 7) 3 52996970 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 7) 3 52996970 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 8) 2 42673397 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 8) 1 31558852 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 7) 2 42673397 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 8) 2 42673397 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 8) 2 42673397 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 7) 1 31858371 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 6) 2 42673397 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 7) 2 42673397 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 7) 2 42673397 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 5) 3 52996970 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 6) 3 52996970 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 6) 3 52996970 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 8) 2 43218733 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 8) 1 32104188 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 7) 2 43218733 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 8) 2 43218733 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 8) 2 43218733 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 7) 1 32403707 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 6) 2 43218733 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 7) 2 43218733 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 7) 2 43218733 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 6) 1 32895160 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 5) 2 43218733 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 6) 2 43218733 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 6) 2 43218733 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 4) 3 52996970 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 5) 3 52996970 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 5) 3 52996970 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 8) 2 43413139 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 8) 1 32298594 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 7) 2 43413139 9583831 = false := by
  change scan (hit4) (11114545 :: downCost.drop 8) 2 43413139 9583831 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 8) 2 43413139 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 7) 1 32598113 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 6) 2 43413139 9583831 = false := by
  change scan (hit4) (10815026 :: downCost.drop 7) 2 43413139 9583831 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 7) 2 43413139 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 6) 1 33089566 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 5) 2 43413139 9583831 = false := by
  change scan (hit4) (10323573 :: downCost.drop 6) 2 43413139 9583831 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 6) 2 43413139 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 5) 1 33634902 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 4) 2 43413139 9583831 = false := by
  change scan (hit4) (9778237 :: downCost.drop 5) 2 43413139 9583831 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 5) 2 43413139 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 3) 3 52996970 0 = false := by
  change scan (hit4) (9583831 :: downCost.drop 4) 3 52996970 0 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 4) 3 52996970 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 8) 2 44486390 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 8) 1 33371845 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 7) 2 44486390 8510580 = false := by
  change scan (hit4) (11114545 :: downCost.drop 8) 2 44486390 8510580 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 8) 2 44486390 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 7) 1 33671364 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 6) 2 44486390 8510580 = false := by
  change scan (hit4) (10815026 :: downCost.drop 7) 2 44486390 8510580 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 7) 2 44486390 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 6) 1 34162817 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 5) 2 44486390 8510580 = false := by
  change scan (hit4) (10323573 :: downCost.drop 6) 2 44486390 8510580 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 6) 2 44486390 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 5) 1 34708153 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 4) 2 44486390 8510580 = false := by
  change scan (hit4) (9778237 :: downCost.drop 5) 2 44486390 8510580 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 5) 2 44486390 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 4) 1 34902559 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 3) 2 44486390 8510580 = false := by
  change scan (hit4) (9583831 :: downCost.drop 4) 2 44486390 8510580 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 4) 2 44486390 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan (hit4) (downCost.drop 2) 3 52996970 0 = false := by
  change scan (hit4) (8510580 :: downCost.drop 3) 3 52996970 0 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 3) 3 52996970 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan (hit4) (downCost.drop 8) 2 44722326 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan (hit4) (downCost.drop 8) 1 33607781 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan (hit4) (downCost.drop 7) 2 44722326 8274644 = false := by
  change scan (hit4) (11114545 :: downCost.drop 8) 2 44722326 8274644 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 8) 2 44722326 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan (hit4) (downCost.drop 7) 1 33907300 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan (hit4) (downCost.drop 6) 2 44722326 8274644 = false := by
  change scan (hit4) (10815026 :: downCost.drop 7) 2 44722326 8274644 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 7) 2 44722326 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan (hit4) (downCost.drop 6) 1 34398753 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan (hit4) (downCost.drop 5) 2 44722326 8274644 = false := by
  change scan (hit4) (10323573 :: downCost.drop 6) 2 44722326 8274644 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 6) 2 44722326 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan (hit4) (downCost.drop 5) 1 34944089 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan (hit4) (downCost.drop 4) 2 44722326 8274644 = false := by
  change scan (hit4) (9778237 :: downCost.drop 5) 2 44722326 8274644 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 5) 2 44722326 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan (hit4) (downCost.drop 4) 1 35138495 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan (hit4) (downCost.drop 3) 2 44722326 8274644 = false := by
  change scan (hit4) (9583831 :: downCost.drop 4) 2 44722326 8274644 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 4) 2 44722326 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan (hit4) (downCost.drop 3) 1 36211746 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan (hit4) (downCost.drop 2) 2 44722326 8274644 = false := by
  change scan (hit4) (8510580 :: downCost.drop 3) 2 44722326 8274644 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 3) 2 44722326 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan (hit4) (downCost.drop 1) 3 52996970 0 = false := by
  change scan (hit4) (8274644 :: downCost.drop 2) 3 52996970 0 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 2) 3 52996970 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan (hit4) (downCost.drop 8) 2 45216703 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan (hit4) (downCost.drop 8) 1 34102158 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan (hit4) (downCost.drop 7) 2 45216703 7780267 = false := by
  change scan (hit4) (11114545 :: downCost.drop 8) 2 45216703 7780267 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 8) 2 45216703 7780267
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan (hit4) (downCost.drop 7) 1 34401677 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan (hit4) (downCost.drop 6) 2 45216703 7780267 = false := by
  change scan (hit4) (10815026 :: downCost.drop 7) 2 45216703 7780267 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 7) 2 45216703 7780267
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan (hit4) (downCost.drop 6) 1 34893130 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan (hit4) (downCost.drop 5) 2 45216703 7780267 = false := by
  change scan (hit4) (10323573 :: downCost.drop 6) 2 45216703 7780267 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 6) 2 45216703 7780267
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan (hit4) (downCost.drop 5) 1 35438466 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan (hit4) (downCost.drop 4) 2 45216703 7780267 = false := by
  change scan (hit4) (9778237 :: downCost.drop 5) 2 45216703 7780267 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 5) 2 45216703 7780267
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan (hit4) (downCost.drop 4) 1 35632872 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan (hit4) (downCost.drop 3) 2 45216703 7780267 = false := by
  change scan (hit4) (9583831 :: downCost.drop 4) 2 45216703 7780267 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 4) 2 45216703 7780267
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan (hit4) (downCost.drop 3) 1 36706123 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan (hit4) (downCost.drop 2) 2 45216703 7780267 = false := by
  change scan (hit4) (8510580 :: downCost.drop 3) 2 45216703 7780267 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 3) 2 45216703 7780267
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan (hit4) (downCost.drop 2) 1 36942059 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan (hit4) (downCost.drop 1) 2 45216703 7780267 = false := by
  change scan (hit4) (8274644 :: downCost.drop 2) 2 45216703 7780267 = false
  exact scan_reassemble (hit4) 8274644 (downCost.drop 2) 2 45216703 7780267
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 52996970 0 = false := by
  change scan (hit4) (7780267 :: downCost.drop 1) 3 52996970 0 = false
  exact scan_reassemble (hit4) 7780267 (downCost.drop 1) 3 52996970 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 147642808 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 147642808 73240516 3 4 24565491 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([7780267,8274644,8510580] : List ℕ).toFinset downCost.toFinset 3 8510580 24565491
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299] : List ℕ).toFinset upCost.toFinset 4 7761299 20243546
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := SparseExchangePoints.answer
