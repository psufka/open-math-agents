import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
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



private def downCost : List ℕ := [8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 148395938+72487386 := by decide +kernel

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
private def hit4 (q : ℕ) : Bool := (if q < 34510550 then (if q < 30803427 then (if q < 29181241 then (if q < 28728396 then (if q < 28290778 then (if q < 28134402 then (if q < 27951866 then (if q < 27890988 then (q == 27874239) else (q == 27890988)) else (if q < 28025925 then (q == 27951866) else (q == 28025925))) else (if q < 28156929 then (if q < 28140180 then (q == 28134402) else (q == 28140180)) else (if q < 28230518 then (q == 28156929) else (q == 28230518)))) else (if q < 28508383 then (if q < 28439675 then (if q < 28345637 then (q == 28290778) else (q == 28345637)) else (if q < 28499935 then (q == 28439675) else (q == 28499935))) else (if q < 28607975 then (if q < 28568643 then (q == 28508383) else (q == 28568643)) else (if q < 28699401 then (q == 28607975) else (q == 28699401))))) else (if q < 28903376 then (if q < 28850712 then (if q < 28790511 then (if q < 28759661 then (q == 28728396) else (q == 28759661)) else (if q < 28813038 then (q == 28790511) else (q == 28813038))) else (if q < 28868138 then (if q < 28851389 then (q == 28850712) else (q == 28851389)) else (if q < 28886627 then (q == 28868138) else (q == 28886627)))) else (if q < 29056452 then (if q < 29002398 then (if q < 28985649 then (q == 28903376) else (q == 28985649)) else (if q < 29038313 then (q == 29002398) else (q == 29038313))) else (if q < 29146790 then (if q < 29095784 then (q == 29056452) else (q == 29095784)) else (if q < 29164492 then (q == 29146790) else (q == 29164492)))))) else (if q < 29802899 then (if q < 29473842 then (if q < 29316178 then (if q < 29247470 then (if q < 29231432 then (q == 29181241) else (q == 29231432)) else (if q < 29285144 then (q == 29247470) else (q == 29285144))) else (if q < 29447362 then (if q < 29355510 then (q == 29316178) else (q == 29355510)) else (if q < 29463987 then (q == 29447362) else (q == 29463987)))) else (if q < 29615673 then (if q < 29598247 then (if q < 29524247 then (q == 29473842) else (q == 29524247)) else (if q < 29598924 then (q == 29598247) else (q == 29598924))) else (if q < 29756588 then (if q < 29658507 then (q == 29615673) else (q == 29658507)) else (if q < 29773337 then (q == 29756588) else (q == 29773337))))) else (if q < 30429446 then (if q < 30197509 then (if q < 30103471 then (if q < 29941253 then (q == 29802899) else (q == 29941253)) else (if q < 30147318 then (q == 30103471) else (q == 30147318))) else (if q < 30257769 then (if q < 30207578 then (q == 30197509) else (q == 30207578)) else (if q < 30271782 then (q == 30257769) else (q == 30271782)))) else (if q < 30625972 then (if q < 30490324 then (if q < 30486230 then (q == 30429446) else (q == 30486230)) else (if q < 30624584 then (q == 30490324) else (q == 30624584))) else (if q < 30733061 then (if q < 30695387 then (q == 30625972) else (q == 30695387)) else (if q < 30768976 then (q == 30733061) else (if q < 30785725 then (q == 30768976) else (q == 30785725)))))))) else (if q < 32685776 then (if q < 31531171 then (if q < 31113781 then (if q < 31005304 then (if q < 30870367 then (if q < 30853618 then (q == 30803427) else (q == 30853618)) else (if q < 30955113 then (q == 30870367) else (q == 30955113))) else (if q < 31046841 then (if q < 31042978 then (q == 31005304) else (q == 31042978)) else (if q < 31063590 then (q == 31046841) else (q == 31063590)))) else (if q < 31373507 then (if q < 31237859 then (if q < 31221821 then (q == 31113781) else (q == 31221821)) else (if q < 31282081 then (q == 31237859) else (q == 31282081))) else (if q < 31441834 then (if q < 31389170 then (q == 31373507) else (q == 31389170)) else (if q < 31480596 then (q == 31441834) else (q == 31480596))))) else (if q < 32136705 then (if q < 31719699 then (if q < 31699087 then (if q < 31540856 then (q == 31531171) else (q == 31540856)) else (if q < 31715836 then (q == 31699087) else (q == 31715836))) else (if q < 31985820 then (if q < 31769890 then (q == 31719699) else (q == 31769890)) else (if q < 32029616 then (q == 31985820) else (q == 32029616)))) else (if q < 32453221 then (if q < 32248158 then (if q < 32187280 then (q == 32136705) else (q == 32187280)) else (if q < 32264907 then (q == 32248158) else (q == 32264907))) else (if q < 32543559 then (if q < 32490895 then (q == 32453221) else (q == 32490895)) else (if q < 32681913 then (q == 32543559) else (q == 32681913)))))) else (if q < 33408825 then (if q < 33104170 then (if q < 32860756 then (if q < 32752716 then (if q < 32735967 then (q == 32685776) else (q == 32735967)) else (if q < 32821424 then (q == 32752716) else (q == 32821424))) else (if q < 32995693 then (if q < 32921016 then (q == 32860756) else (q == 32921016)) else (if q < 33012442 then (q == 32995693) else (q == 33012442)))) else (if q < 33199668 then (if q < 33163753 then (if q < 33147004 then (q == 33104170) else (q == 33147004)) else (if q < 33164430 then (q == 33163753) else (q == 33164430))) else (if q < 33298690 then (if q < 33238430 then (q == 33199668) else (q == 33238430)) else (if q < 33338022 then (q == 33298690) else (q == 33338022))))) else (if q < 33894539 then (if q < 33598185 then (if q < 33477533 then (if q < 33446499 then (q == 33408825) else (q == 33446499)) else (if q < 33581436 then (q == 33477533) else (q == 33581436))) else (if q < 33760279 then (if q < 33668551 then (q == 33598185) else (q == 33668551)) else (if q < 33777028 then (q == 33760279) else (q == 33777028)))) else (if q < 34129830 then (if q < 33911965 then (if q < 33911288 then (q == 33894539) else (q == 33911288)) else (if q < 34069629 then (q == 33911965) else (q == 34069629))) else (if q < 34254294 then (if q < 34194034 then (q == 34129830) else (q == 34194034)) else (if q < 34443610 then (q == 34254294) else (if q < 34460359 then (q == 34443610) else (q == 34460359))))))))) else (if q < 39342394 then (if q < 36994954 then (if q < 35533474 then (if q < 35082017 then (if q < 34877365 then (if q < 34785939 then (if q < 34743105 then (q == 34510550) else (q == 34743105)) else (if q < 34803365 then (q == 34785939) else (q == 34803365))) else (if q < 35029353 then (if q < 34937625 then (q == 34877365) else (q == 34937625)) else (if q < 35046102 then (q == 35029353) else (q == 35046102)))) else (if q < 35220371 then (if q < 35166659 then (if q < 35116468 then (q == 35082017) else (q == 35116468)) else (if q < 35204333 then (q == 35166659) else (q == 35204333))) else (if q < 35359882 then (if q < 35356019 then (q == 35220371) else (q == 35356019)) else (if q < 35399214 then (q == 35359882) else (q == 35399214))))) else (if q < 36012128 then (if q < 35702211 then (if q < 35550900 then (if q < 35534862 then (q == 35533474) else (q == 35534862)) else (if q < 35641951 then (q == 35550900) else (q == 35641951))) else (if q < 35793637 then (if q < 35776888 then (q == 35702211) else (q == 35776888)) else (if q < 35951868 then (q == 35793637) else (q == 35951868)))) else (if q < 36668288 then (if q < 36500939 then (if q < 36449746 then (q == 36012128) else (q == 36449746)) else (if q < 36561199 then (q == 36500939) else (q == 36561199))) else (if q < 36843268 then (if q < 36803936 then (q == 36668288) else (q == 36803936)) else (if q < 36978205 then (q == 36843268) else (q == 36978205)))))) else (if q < 37834217 then (if q < 37415823 then (if q < 37157048 then (if q < 37049008 then (if q < 36998817 then (q == 36994954) else (q == 36998817)) else (if q < 37086682 then (q == 37049008) else (q == 37086682))) else (if q < 37308734 then (if q < 37173797 then (q == 37157048) else (q == 37173797)) else (if q < 37399785 then (q == 37308734) else (q == 37399785)))) else (if q < 37590803 then (if q < 37460045 then (if q < 37417211 then (q == 37415823) else (q == 37417211)) else (if q < 37551471 then (q == 37460045) else (q == 37551471))) else (if q < 37742791 then (if q < 37651063 then (q == 37590803) else (q == 37651063)) else (if q < 37759540 then (q == 37742791) else (q == 37759540))))) else (if q < 38725617 then (if q < 38426122 then (if q < 38073320 then (if q < 37894477 then (q == 37834217) else (q == 37894477)) else (if q < 38207580 then (q == 38073320) else (q == 38207580))) else (if q < 38490326 then (if q < 38442871 then (q == 38426122) else (q == 38442871)) else (if q < 38507075 then (q == 38490326) else (q == 38507075)))) else (if q < 39056146 then (if q < 39038720 then (if q < 38756651 then (q == 38725617) else (q == 38756651)) else (if q < 39039397 then (q == 39038720) else (q == 39039397))) else (if q < 39173657 then (if q < 39098980 then (q == 39056146) else (q == 39098980)) else (if q < 39190406 then (q == 39173657) else (if q < 39282134 then (q == 39190406) else (q == 39282134)))))))) else (if q < 43021909 then (if q < 41139560 then (if q < 39954992 then (if q < 39533412 then (if q < 39473152 then (if q < 39381726 then (q == 39342394) else (q == 39381726)) else (if q < 39517374 then (q == 39473152) else (q == 39517374))) else (if q < 39846515 then (if q < 39712255 then (q == 39533412) else (q == 39712255)) else (if q < 39938243 then (q == 39846515) else (q == 39938243)))) else (if q < 40483451 then (if q < 40129261 then (if q < 40089929 then (q == 39954992) else (q == 40089929)) else (if q < 40264909 then (q == 40129261) else (q == 40264909))) else (if q < 40921069 then (if q < 40813980 then (q == 40483451) else (q == 40813980)) else (if q < 40981329 then (q == 40921069) else (q == 40981329))))) else (if q < 41728864 then (if q < 41399723 then (if q < 41230986 then (if q < 41156309 then (q == 41139560) else (q == 41156309)) else (if q < 41291246 then (q == 41230986) else (q == 41291246))) else (if q < 41577178 then (if q < 41470089 then (q == 41399723) else (q == 41470089)) else (if q < 41712826 then (q == 41577178) else (q == 41712826)))) else (if q < 42055832 then (if q < 41903844 then (if q < 41887095 then (q == 41728864) else (q == 41887095)) else (if q < 41995572 then (q == 41903844) else (q == 41995572))) else (if q < 42678903 then (if q < 42147258 then (q == 42055832) else (q == 42147258)) else (if q < 42739163 then (q == 42678903) else (if q < 42803367 then (q == 42739163) else (q == 42803367))))))) else (if q < 45392341 then (if q < 43694767 then (if q < 43352438 then (if q < 43335012 then (if q < 43038658 then (q == 43021909) else (q == 43038658)) else (if q < 43351761 then (q == 43335012) else (q == 43351761))) else (if q < 43595175 then (if q < 43486698 then (q == 43352438) else (q == 43486698)) else (if q < 43634507 then (q == 43595175) else (q == 43634507)))) else (if q < 44442302 then (if q < 43786193 then (if q < 43769444 then (q == 43694767) else (q == 43769444)) else (if q < 44251284 then (q == 43786193) else (q == 44251284))) else (if q < 45217361 then (if q < 44796492 then (q == 44442302) else (q == 44796492)) else (if q < 45234110 then (q == 45217361) else (q == 45234110))))) else (if q < 47334950 then (if q < 46200136 then (if q < 45544027 then (if q < 45452601 then (q == 45392341) else (q == 45452601)) else (if q < 45890219 then (q == 45544027) else (q == 45890219))) else (if q < 46991944 then (if q < 46308613 then (q == 46200136) else (q == 46308613)) else (if q < 47274690 then (q == 46991944) else (q == 47274690)))) else (if q < 48082485 then (if q < 47930799 then (if q < 47648053 then (q == 47334950) else (q == 47648053)) else (if q < 47947548 then (q == 47930799) else (q == 47947548))) else (if q < 49705382 then (if q < 49530402 then (q == 48082485) else (q == 49530402)) else (if q < 51587731 then (q == 49705382) else (if q < 52243840 then (q == 51587731) else (q == 52243840))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 148395938 27872648 hit4) (upCost.drop 0) 4 44614738 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan (hit4) (downCost.drop 25) 3 52243840 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan (hit4) (downCost.drop 25) 2 38271959 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan (hit4) (downCost.drop 24) 3 52243840 0 = false := by
  change scan (hit4) (13971881 :: downCost.drop 25) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13971881 (downCost.drop 25) 3 52243840 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan (hit4) (downCost.drop 24) 2 38293878 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan (hit4) (downCost.drop 23) 3 52243840 0 = false := by
  change scan (hit4) (13949962 :: downCost.drop 24) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13949962 (downCost.drop 24) 3 52243840 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan (hit4) (downCost.drop 23) 2 38306322 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan (hit4) (downCost.drop 22) 3 52243840 0 = false := by
  change scan (hit4) (13937518 :: downCost.drop 23) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13937518 (downCost.drop 23) 3 52243840 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan (hit4) (downCost.drop 22) 2 38350288 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan (hit4) (downCost.drop 21) 3 52243840 0 = false := by
  change scan (hit4) (13893552 :: downCost.drop 22) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13893552 (downCost.drop 22) 3 52243840 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan (hit4) (downCost.drop 21) 2 38385739 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan (hit4) (downCost.drop 20) 3 52243840 0 = false := by
  change scan (hit4) (13858101 :: downCost.drop 21) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13858101 (downCost.drop 21) 3 52243840 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan (hit4) (downCost.drop 20) 2 38449422 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan (hit4) (downCost.drop 19) 3 52243840 0 = false := by
  change scan (hit4) (13794418 :: downCost.drop 20) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13794418 (downCost.drop 20) 3 52243840 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan (hit4) (downCost.drop 19) 2 38556868 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan (hit4) (downCost.drop 18) 3 52243840 0 = false := by
  change scan (hit4) (13686972 :: downCost.drop 19) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13686972 (downCost.drop 19) 3 52243840 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan (hit4) (downCost.drop 18) 2 38621581 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan (hit4) (downCost.drop 17) 3 52243840 0 = false := by
  change scan (hit4) (13622259 :: downCost.drop 18) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13622259 (downCost.drop 18) 3 52243840 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan (hit4) (downCost.drop 17) 2 38656958 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan (hit4) (downCost.drop 16) 3 52243840 0 = false := by
  change scan (hit4) (13586882 :: downCost.drop 17) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13586882 (downCost.drop 17) 3 52243840 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan (hit4) (downCost.drop 16) 2 38734161 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan (hit4) (downCost.drop 15) 3 52243840 0 = false := by
  change scan (hit4) (13509679 :: downCost.drop 16) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13509679 (downCost.drop 16) 3 52243840 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan (hit4) (downCost.drop 15) 2 38776155 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan (hit4) (downCost.drop 14) 3 52243840 0 = false := by
  change scan (hit4) (13467685 :: downCost.drop 15) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13467685 (downCost.drop 15) 3 52243840 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan (hit4) (downCost.drop 14) 2 38867360 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan (hit4) (downCost.drop 13) 3 52243840 0 = false := by
  change scan (hit4) (13376480 :: downCost.drop 14) 3 52243840 0 = false
  exact scan_reassemble (hit4) 13376480 (downCost.drop 14) 3 52243840 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan (hit4) (downCost.drop 13) 2 39271932 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan (hit4) (downCost.drop 12) 3 52243840 0 = false := by
  change scan (hit4) (12971908 :: downCost.drop 13) 3 52243840 0 = false
  exact scan_reassemble (hit4) 12971908 (downCost.drop 13) 3 52243840 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan (hit4) (downCost.drop 12) 2 39415079 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan (hit4) (downCost.drop 11) 3 52243840 0 = false := by
  change scan (hit4) (12828761 :: downCost.drop 12) 3 52243840 0 = false
  exact scan_reassemble (hit4) 12828761 (downCost.drop 12) 3 52243840 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan (hit4) (downCost.drop 11) 2 39655810 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan (hit4) (downCost.drop 10) 3 52243840 0 = false := by
  change scan (hit4) (12588030 :: downCost.drop 11) 3 52243840 0 = false
  exact scan_reassemble (hit4) 12588030 (downCost.drop 11) 3 52243840 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan (hit4) (downCost.drop 10) 2 39743417 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan (hit4) (downCost.drop 9) 3 52243840 0 = false := by
  change scan (hit4) (12500423 :: downCost.drop 10) 3 52243840 0 = false
  exact scan_reassemble (hit4) 12500423 (downCost.drop 10) 3 52243840 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan (hit4) (downCost.drop 9) 2 40241681 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan (hit4) (downCost.drop 8) 3 52243840 0 = false := by
  change scan (hit4) (12002159 :: downCost.drop 9) 3 52243840 0 = false
  exact scan_reassemble (hit4) 12002159 (downCost.drop 9) 3 52243840 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan (hit4) (downCost.drop 8) 2 40354186 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan (hit4) (downCost.drop 7) 3 52243840 0 = false := by
  change scan (hit4) (11889654 :: downCost.drop 8) 3 52243840 0 = false
  exact scan_reassemble (hit4) 11889654 (downCost.drop 8) 3 52243840 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan (hit4) (downCost.drop 7) 2 40719551 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan (hit4) (downCost.drop 6) 3 52243840 0 = false := by
  change scan (hit4) (11524289 :: downCost.drop 7) 3 52243840 0 = false
  exact scan_reassemble (hit4) 11524289 (downCost.drop 7) 3 52243840 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan (hit4) (downCost.drop 6) 2 41129295 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan (hit4) (downCost.drop 5) 3 52243840 0 = false := by
  change scan (hit4) (11114545 :: downCost.drop 6) 3 52243840 0 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 6) 3 52243840 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan (hit4) (downCost.drop 6) 2 41428814 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan (hit4) (downCost.drop 6) 1 30314269 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan (hit4) (downCost.drop 5) 2 41428814 10815026 = false := by
  change scan (hit4) (11114545 :: downCost.drop 6) 2 41428814 10815026 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 6) 2 41428814 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan (hit4) (downCost.drop 4) 3 52243840 0 = false := by
  change scan (hit4) (10815026 :: downCost.drop 5) 3 52243840 0 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 5) 3 52243840 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan (hit4) (downCost.drop 6) 2 41920267 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan (hit4) (downCost.drop 6) 1 30805722 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan (hit4) (downCost.drop 5) 2 41920267 10323573 = false := by
  change scan (hit4) (11114545 :: downCost.drop 6) 2 41920267 10323573 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 6) 2 41920267 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan (hit4) (downCost.drop 5) 1 31105241 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan (hit4) (downCost.drop 4) 2 41920267 10323573 = false := by
  change scan (hit4) (10815026 :: downCost.drop 5) 2 41920267 10323573 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 5) 2 41920267 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan (hit4) (downCost.drop 3) 3 52243840 0 = false := by
  change scan (hit4) (10323573 :: downCost.drop 4) 3 52243840 0 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 4) 3 52243840 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan (hit4) (downCost.drop 6) 2 42465603 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan (hit4) (downCost.drop 6) 1 31351058 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan (hit4) (downCost.drop 5) 2 42465603 9778237 = false := by
  change scan (hit4) (11114545 :: downCost.drop 6) 2 42465603 9778237 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 6) 2 42465603 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan (hit4) (downCost.drop 5) 1 31650577 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan (hit4) (downCost.drop 4) 2 42465603 9778237 = false := by
  change scan (hit4) (10815026 :: downCost.drop 5) 2 42465603 9778237 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 5) 2 42465603 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan (hit4) (downCost.drop 4) 1 32142030 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan (hit4) (downCost.drop 3) 2 42465603 9778237 = false := by
  change scan (hit4) (10323573 :: downCost.drop 4) 2 42465603 9778237 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 4) 2 42465603 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan (hit4) (downCost.drop 2) 3 52243840 0 = false := by
  change scan (hit4) (9778237 :: downCost.drop 3) 3 52243840 0 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 3) 3 52243840 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan (hit4) (downCost.drop 6) 2 42660009 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan (hit4) (downCost.drop 6) 1 31545464 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan (hit4) (downCost.drop 5) 2 42660009 9583831 = false := by
  change scan (hit4) (11114545 :: downCost.drop 6) 2 42660009 9583831 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 6) 2 42660009 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan (hit4) (downCost.drop 5) 1 31844983 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan (hit4) (downCost.drop 4) 2 42660009 9583831 = false := by
  change scan (hit4) (10815026 :: downCost.drop 5) 2 42660009 9583831 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 5) 2 42660009 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan (hit4) (downCost.drop 4) 1 32336436 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan (hit4) (downCost.drop 3) 2 42660009 9583831 = false := by
  change scan (hit4) (10323573 :: downCost.drop 4) 2 42660009 9583831 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 4) 2 42660009 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan (hit4) (downCost.drop 3) 1 32881772 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan (hit4) (downCost.drop 2) 2 42660009 9583831 = false := by
  change scan (hit4) (9778237 :: downCost.drop 3) 2 42660009 9583831 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 3) 2 42660009 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan (hit4) (downCost.drop 1) 3 52243840 0 = false := by
  change scan (hit4) (9583831 :: downCost.drop 2) 3 52243840 0 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 2) 3 52243840 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan (hit4) (downCost.drop 6) 2 43733260 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan (hit4) (downCost.drop 6) 1 32618715 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan (hit4) (downCost.drop 5) 2 43733260 8510580 = false := by
  change scan (hit4) (11114545 :: downCost.drop 6) 2 43733260 8510580 = false
  exact scan_reassemble (hit4) 11114545 (downCost.drop 6) 2 43733260 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan (hit4) (downCost.drop 5) 1 32918234 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan (hit4) (downCost.drop 4) 2 43733260 8510580 = false := by
  change scan (hit4) (10815026 :: downCost.drop 5) 2 43733260 8510580 = false
  exact scan_reassemble (hit4) 10815026 (downCost.drop 5) 2 43733260 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan (hit4) (downCost.drop 4) 1 33409687 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan (hit4) (downCost.drop 3) 2 43733260 8510580 = false := by
  change scan (hit4) (10323573 :: downCost.drop 4) 2 43733260 8510580 = false
  exact scan_reassemble (hit4) 10323573 (downCost.drop 4) 2 43733260 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan (hit4) (downCost.drop 3) 1 33955023 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan (hit4) (downCost.drop 2) 2 43733260 8510580 = false := by
  change scan (hit4) (9778237 :: downCost.drop 3) 2 43733260 8510580 = false
  exact scan_reassemble (hit4) 9778237 (downCost.drop 3) 2 43733260 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan (hit4) (downCost.drop 2) 1 34149429 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan (hit4) (downCost.drop 1) 2 43733260 8510580 = false := by
  change scan (hit4) (9583831 :: downCost.drop 2) 2 43733260 8510580 = false
  exact scan_reassemble (hit4) 9583831 (downCost.drop 2) 2 43733260 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan (hit4) (downCost.drop 0) 3 52243840 0 = false := by
  change scan (hit4) (8510580 :: downCost.drop 1) 3 52243840 0 = false
  exact scan_reassemble (hit4) 8510580 (downCost.drop 1) 3 52243840 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 148395938 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 148395938 72487386 3 4 27872648 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8510580,9583831,9778237] : List ℕ).toFinset downCost.toFinset 3 9778237 27872648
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := SparseExchangePoints.answer
