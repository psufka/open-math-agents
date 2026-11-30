import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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

end SparseExchangePoints

namespace StaticCostSearch

inductive Tree
  | empty
  | node (pivot : ℕ) (lower upper : Tree)

def contains : Tree → ℕ → Bool
  | .empty, _ => false
  | .node pivot lower upper, q =>
    if q < pivot then contains lower q
    else if pivot < q then contains upper q
    else true

end StaticCostSearch

namespace SparseExchangePoints

open Finset

private theorem excludedBySearch (base cap k floorD floorU : ℕ)
    (down up queries knownUpper : List ℕ) (lowEntry : ℕ → Bool)
    (sortedDown : down.Pairwise (·≤·)) (sortedUp : up.Pairwise (·≤·))
    (qmax : ∀ q∈queries, q≤base+cap)
    (lowerD : ∀ s⊆down.toFinset, s.card=k → floorD≤∑ i∈s,i)
    (lowerU : ∀ s⊆up.toFinset, s.card=k → floorU≤∑ i∈s,i)
    (completeD : scan (fun n => !lowEntry n) down k (cap-floorU) 0=false)
    (completeU : scan (fun n => !(knownUpper.contains n)) up k (cap-floorD) 0=false)
    (exclude : ∀ q∈queries, ∀ u∈knownUpper, base+u+floorD≤q → lowEntry (q-base-u)=false)
    (x y : Finset ℕ) (hx : x⊆down.toFinset) (hy : y⊆up.toFinset)
    (cx : x.card=k) (cy : y.card=k) (q : ℕ) (hq : q∈queries) :
    q ≠ base+(∑ i∈x,i)+(∑ i∈y,i) := by
  intro equation
  let a := ∑ i∈x,i
  let b := ∑ i∈y,i
  have total : q=base+a+b := equation
  have maxq := qmax q hq
  have minA : floorD≤a := lowerD x hx cx
  have minB : floorU≤b := lowerU y hy cy
  have rangeA : a≤cap-floorU := by omega
  have rangeB : b≤cap-floorD := by omega
  have hasB : b∈knownUpper := by
    by_contra n
    have flag : !(knownUpper.contains b)=true := by
      have e : knownUpper.contains b=false := by
        cases h : knownUpper.contains b
        · rfl
        · exact (n (List.contains_iff_mem.mp h)).elim
      simp only [e,Bool.not_false]
    have hit := detects (fun n => !(knownUpper.contains n)) up y k (cap-floorD) 0
      sortedUp hy cy rangeB (by simpa only [Nat.zero_add] using flag)
    rw [completeU] at hit
    contradiction
  have no : lowEntry a=false := by
    have eq : q-base-b=a := by omega
    simpa only [eq] using (exclude q hq b hasB (by omega))
  have flag : !lowEntry a=true := by simp only [no,Bool.not_false]
  have hit := detects (fun n => !lowEntry n) down x k (cap-floorU) 0
    sortedDown hx cx rangeA (by simpa only [Nat.zero_add] using flag)
  rw [completeD] at hit
  contradiction

end SparseExchangePoints

namespace SparseExchangePoints
open Finset

private def downCost : List ℕ := [0,460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319]
private def queries : List ℕ := [165059824,165244958,165317004,165435580,165596933,165819259,166018891,166214345,166253042,166254827,166401984,166610609,166623400,166749204,167007957,167036166,167402571,167905194,168147039,168200001,168284333,168310371,168350804,168414959,168732458,168811612,168940442,169345692,169345743,169345801,169346030,169346225,169346848,169348629,169349530,169353491,169357456,169359927,169366014,169378559,169396171,169403373,169429645,169451564,169464008,169507974,169543425,169551857,169607108,169714554,169758288,169779267,169814644,169872185,169891847,169933841,170025046,170310591,170336880,170429618]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+30308324 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩))
    (by omega)



private def lowTree : StaticCostSearch.Tree := (.node 17701750 (.node 14502407 (.node 12770590 (.node 10118781 (.node 7521514 (.node 4212596 (.node 2992353 (.node 2236254 (.node 1775446 (.node 460808 .empty .empty) .empty) (.node 2597267 .empty .empty)) (.node 3453161 (.node 3058075 .empty .empty) (.node 3751788 .empty .empty))) (.node 5797013 (.node 5527234 (.node 4767799 (.node 4372713 .empty .empty) .empty) (.node 5589620 .empty .empty)) (.node 6349055 (.node 6257821 .empty .empty) (.node 6744141 .empty .empty)))) (.node 8789366 (.node 8274644 (.node 7982322 (.node 7780267 (.node 7572459 .empty .empty) .empty) (.node 8241075 .empty .empty)) (.node 8510580 (.node 8394280 .empty .empty) (.node 8735452 .empty .empty))) (.node 9583831 (.node 9548801 (.node 9296960 (.node 8971388 .empty .empty) .empty) (.node 9555713 .empty .empty)) (.node 10044639 (.node 9778237 .empty .empty) (.node 10050090 .empty .empty))))) (.node 11532055 (.node 10871911 (.node 10513867 (.node 10323573 (.node 10286026 (.node 10239045 .empty .empty) .empty) (.node 10377534 .empty .empty)) (.node 10784381 (.node 10772620 .empty .empty) (.node 10815026 .empty .empty))) (.node 11275834 (.node 11266997 (.node 11114545 (.node 11107847 .empty .empty) .empty) (.node 11273302 .empty .empty)) (.node 11502933 (.node 11359277 .empty .empty) (.node 11524289 .empty .empty)))) (.node 12262368 (.node 12002159 (.node 11889654 (.node 11575353 (.node 11553683 .empty .empty) .empty) (.node 11985097 .empty .empty)) (.node 12099019 (.node 12026432 .empty .empty) (.node 12181098 .empty .empty))) (.node 12500423 (.node 12375504 (.node 12350462 .empty .empty) (.node 12462967 .empty .empty)) (.node 12588030 (.node 12576184 .empty .empty) (.node 12590472 .empty .empty)))))) (.node 14005355 (.node 13577280 (.node 13315926 (.node 12971908 (.node 12920840 (.node 12889991 (.node 12828761 .empty .empty) .empty) (.node 12961231 .empty .empty)) (.node 13289569 (.node 13048838 .empty .empty) (.node 13299735 .empty .empty))) (.node 13432716 (.node 13376480 (.node 13335619 (.node 13318527 .empty .empty) .empty) (.node 13412293 .empty .empty)) (.node 13509679 (.node 13467685 .empty .empty) (.node 13530025 .empty .empty)))) (.node 13837288 (.node 13711812 (.node 13665100 (.node 13622259 (.node 13586882 .empty .empty) .empty) (.node 13686972 .empty .empty)) (.node 13794418 (.node 13777605 .empty .empty) (.node 13807379 .empty .empty))) (.node 13949962 (.node 13928493 (.node 13893552 (.node 13858101 .empty .empty) .empty) (.node 13937518 .empty .empty)) (.node 13971881 (.node 13970487 .empty .empty) (.node 13998153 .empty .empty))))) (.node 14106898 (.node 14054678 (.node 14047690 (.node 14041599 (.node 14035512 (.node 14022967 .empty .empty) .empty) (.node 14044070 .empty .empty)) (.node 14051996 (.node 14048035 .empty .empty) (.node 14052897 .empty .empty))) (.node 14055834 (.node 14055725 (.node 14055496 (.node 14055301 .empty .empty) .empty) (.node 14055783 .empty .empty)) (.node 14075361 (.node 14071657 .empty .empty) (.node 14083067 .empty .empty)))) (.node 14398326 (.node 14307593 (.node 14255226 (.node 14147780 (.node 14121556 .empty .empty) .empty) (.node 14275869 .empty .empty)) (.node 14354360 (.node 14318909 .empty .empty) (.node 14363476 .empty .empty))) (.node 14466163 (.node 14432689 (.node 14410770 .empty .empty) (.node 14458961 .empty .empty)) (.node 14486921 (.node 14483775 .empty .empty) (.node 14496320 .empty .empty))))))) (.node 16339818 (.node 15641442 (.node 15097690 (.node 14516591 (.node 14515486 (.node 14512804 (.node 14508843 (.node 14504878 .empty .empty) .empty) (.node 14513705 .empty .empty)) (.node 14516304 (.node 14516109 .empty .empty) (.node 14516533 .empty .empty))) (.node 14747354 (.node 14599426 (.node 14566814 (.node 14516642 .empty .empty) .empty) (.node 14604207 .empty .empty)) (.node 14882007 (.node 14866333 .empty .empty) (.node 14994512 .empty .empty)))) (.node 15397705 (.node 15285125 (.node 15243131 (.node 15185297 (.node 15151926 .empty .empty) .empty) (.node 15276077 .empty .empty)) (.node 15362328 (.node 15301781 .empty .empty) (.node 15380844 .empty .empty))) (.node 15569864 (.node 15492776 (.node 15462418 (.node 15426028 .empty .empty) .empty) (.node 15569175 .empty .empty)) (.node 15580383 (.node 15575250 .empty .empty) (.node 15633547 .empty .empty))))) (.node 15830747 (.node 15798413 (.node 15753947 (.node 15725408 (.node 15712964 (.node 15668998 .empty .empty) .empty) (.node 15747327 .empty .empty)) (.node 15780801 (.node 15773599 .empty .empty) (.node 15796158 .empty .empty))) (.node 15823481 (.node 15819516 (.node 15817045 (.node 15810958 .empty .empty) .empty) (.node 15821114 .empty .empty)) (.node 15828343 (.node 15827442 .empty .empty) (.node 15830124 .empty .empty)))) (.node 16064952 (.node 15964261 (.node 15831229 (.node 15831171 (.node 15830942 .empty .empty) .empty) (.node 15831280 .empty .empty)) (.node 16032094 (.node 15973747 .empty .empty) (.node 16054911 .empty .empty))) (.node 16219526 (.node 16120586 (.node 16106946 .empty .empty) (.node 16184149 .empty .empty)) (.node 16284239 (.node 16252211 .empty .empty) (.node 16290847 .empty .empty)))))) (.node 16911558 (.node 16638866 (.node 16569148 (.node 16490819 (.node 16455368 (.node 16391685 (.node 16368833 .empty .empty) .empty) (.node 16460038 .empty .empty)) (.node 16534785 (.node 16502032 .empty .empty) (.node 16547229 .empty .empty))) (.node 16612039 (.node 16595420 (.node 16580549 (.node 16579235 .empty .empty) .empty) (.node 16602622 .empty .empty)) (.node 16620234 (.node 16614612 .empty .empty) (.node 16632779 .empty .empty)))) (.node 16653050 (.node 16651945 (.node 16649263 (.node 16645302 (.node 16641337 .empty .empty) .empty) (.node 16650164 .empty .empty)) (.node 16652763 (.node 16652568 .empty .empty) (.node 16652992 .empty .empty))) (.node 16785224 (.node 16679325 (.node 16653101 .empty .empty) (.node 16723696 .empty .empty)) (.node 16850454 (.node 16786771 .empty .empty) (.node 16885905 .empty .empty))))) (.node 17048187 (.node 17036423 (.node 16997708 (.node 16964234 (.node 16942315 (.node 16929871 .empty .empty) .empty) (.node 16990506 .empty .empty)) (.node 17027865 (.node 17015320 .empty .empty) (.node 17033952 .empty .empty))) (.node 17047654 (.node 17045250 (.node 17044349 (.node 17040388 .empty .empty) .empty) (.node 17047031 .empty .empty)) (.node 17048078 (.node 17047849 .empty .empty) (.node 17048136 .empty .empty)))) (.node 17374047 (.node 17299751 (.node 17219473 (.node 17128268 (.node 17105345 .empty .empty) .empty) (.node 17261467 .empty .empty)) (.node 17338670 (.node 17321302 .empty .empty) (.node 17364098 .empty .empty))) (.node 17609889 (.node 17546206 (.node 17438760 .empty .empty) (.node 17558504 .empty .empty)) (.node 17686667 (.node 17645340 .empty .empty) (.node 17689306 .empty .empty)))))))) (.node 21651124 (.node 19852796 (.node 19173493 (.node 17845087 (.node 17799823 (.node 17787300 (.node 17757143 (.node 17749941 (.node 17723669 .empty .empty) .empty) (.node 17774755 .empty .empty)) (.node 17795858 (.node 17793387 .empty .empty) (.node 17799172 .empty .empty))) (.node 17807284 (.node 17806466 (.node 17804685 (.node 17803784 .empty .empty) .empty) (.node 17807089 .empty .empty)) (.node 17807571 (.node 17807513 .empty .empty) (.node 17807622 .empty .empty)))) (.node 18595293 (.node 18288817 (.node 18094411 (.node 18052881 (.node 17858475 .empty .empty) .empty) (.node 18103840 .empty .empty)) (.node 18336540 (.node 18297436 .empty .empty) (.node 18385043 .empty .empty))) (.node 18834153 (.node 18636059 (.node 18625774 (.node 18598217 .empty .empty) .empty) (.node 18768921 .empty .empty)) (.node 19045803 (.node 18894812 .empty .empty) (.node 19089670 .empty .empty))))) (.node 19746975 (.node 19419272 (.node 19362068 (.node 19306692 (.node 19304556 (.node 19264698 .empty .empty) .empty) (.node 19325606 .empty .empty)) (.node 19389189 (.node 19383895 .empty .empty) (.node 19411168 .empty .empty))) (.node 19655114 (.node 19591431 (.node 19523673 (.node 19483985 .empty .empty) .empty) (.node 19625125 .empty .empty)) (.node 19690565 (.node 19669921 .empty .empty) (.node 19734531 .empty .empty)))) (.node 19841083 (.node 19802368 (.node 19795166 (.node 19782426 (.node 19768894 .empty .empty) .empty) (.node 19798933 .empty .empty)) (.node 19832525 (.node 19819980 .empty .empty) (.node 19838612 .empty .empty))) (.node 19851691 (.node 19849009 (.node 19845048 .empty .empty) (.node 19849910 .empty .empty)) (.node 19852509 (.node 19852314 .empty .empty) (.node 19852738 .empty .empty)))))) (.node 21246552 (.node 20698376 (.node 20280690 (.node 20101810 (.node 20021937 (.node 19907404 (.node 19852847 .empty .empty) .empty) (.node 20034869 .empty .empty)) (.node 20164298 (.node 20109544 .empty .empty) (.node 20276803 .empty .empty))) (.node 20493422 (.node 20398857 (.node 20368297 (.node 20350275 .empty .empty) .empty) (.node 20400234 .empty .empty)) (.node 20593263 (.node 20512739 .empty .empty) (.node 20609028 .empty .empty)))) (.node 21098610 (.node 20897994 (.node 20862674 (.node 20775067 (.node 20752175 .empty .empty) .empty) (.node 20892782 .empty .empty)) (.node 21011003 (.node 20989199 .empty .empty) (.node 21031193 .empty .empty))) (.node 21138599 (.node 21108120 (.node 21103405 .empty .empty) (.node 21108396 .empty .empty)) (.node 21156747 (.node 21143773 .empty .empty) (.node 21208486 .empty .empty))))) (.node 21526869 (.node 21415066 (.node 21339341 (.node 21302526 (.node 21289946 (.node 21247952 .empty .empty) .empty) (.node 21315932 .empty .empty)) (.node 21379615 (.node 21367149 .empty .empty) (.node 21402526 .empty .empty))) (.node 21473485 (.node 21467239 (.node 21459032 (.node 21438118 .empty .empty) .empty) (.node 21471476 .empty .empty)) (.node 21493395 (.node 21482488 .empty .empty) (.node 21519667 .empty .empty)))) (.node 21576192 (.node 21569549 (.node 21563113 (.node 21557026 (.node 21544481 .empty .empty) .empty) (.node 21565584 .empty .empty)) (.node 21574411 (.node 21573510 .empty .empty) (.node 21574685 .empty .empty))) (.node 21577297 (.node 21577010 (.node 21576815 .empty .empty) (.node 21577239 .empty .empty)) (.node 21585990 (.node 21577348 .empty .empty) (.node 21638368 .empty .empty))))))) (.node 22515935 (.node 22132839 (.node 21834945 (.node 21784323 (.node 21742329 (.node 21717785 (.node 21673819 (.node 21667891 .empty .empty) .empty) (.node 21730229 .empty .empty)) (.node 21778420 (.node 21752148 .empty .empty) (.node 21780396 .empty .empty))) (.node 21824337 (.node 21815779 (.node 21803234 (.node 21785622 .empty .empty) .empty) (.node 21821866 .empty .empty)) (.node 21832263 (.node 21828302 .empty .empty) (.node 21833164 .empty .empty)))) (.node 21896903 (.node 21836101 (.node 21835992 (.node 21835763 (.node 21835568 .empty .empty) .empty) (.node 21836050 .empty .empty)) (.node 21861526 (.node 21847862 .empty .empty) (.node 21887060 .empty .empty))) (.node 22069062 (.node 21978265 (.node 21961616 (.node 21929571 .empty .empty) .empty) (.node 22020259 .empty .empty)) (.node 22097462 (.node 22084254 .empty .empty) (.node 22132745 .empty .empty))))) (.node 22326640 (.node 22278660 (.node 22213227 (.node 22197552 (.node 22171861 (.node 22168196 .empty .empty) .empty) (.node 22212162 .empty .empty)) (.node 22246525 (.node 22224606 .empty .empty) (.node 22272797 .empty .empty))) (.node 22316243 (.node 22304998 (.node 22297611 (.node 22279999 .empty .empty) .empty) (.node 22310156 .empty .empty)) (.node 22322679 (.node 22318714 .empty .empty) (.node 22325732 .empty .empty)))) (.node 22366267 (.node 22330369 (.node 22329945 (.node 22329322 (.node 22327541 .empty .empty) .empty) (.node 22330140 .empty .empty)) (.node 22330478 (.node 22330427 .empty .empty) (.node 22339315 .empty .empty))) (.node 22448098 (.node 22404132 (.node 22368681 .empty .empty) (.node 22412592 .empty .empty)) (.node 22482461 (.node 22460542 .empty .empty) (.node 22508733 .empty .empty)))))) (.node 23315449 (.node 22750145 (.node 22565258 (.node 22555739 (.node 22552179 (.node 22546092 (.node 22533547 .empty .empty) .empty) (.node 22554650 .empty .empty)) (.node 22562576 (.node 22558615 .empty .empty) (.node 22563477 .empty .empty))) (.node 22566414 (.node 22566305 (.node 22566076 (.node 22565881 .empty .empty) .empty) (.node 22566363 .empty .empty)) (.node 22638834 (.node 22606998 .empty .empty) (.node 22704680 .empty .empty)))) (.node 23152334 (.node 23004199 (.node 22911603 (.node 22823996 (.node 22817185 .empty .empty) .empty) (.node 22960311 .empty .empty)) (.node 23093510 (.node 23051516 .empty .empty) (.node 23116704 .empty .empty))) (.node 23245922 (.node 23170713 (.node 23154717 .empty .empty) (.node 23206090 .empty .empty)) (.node 23287916 (.node 23270803 .empty .empty) (.node 23295481 .empty .empty))))) (.node 23619343 (.node 23521349 (.node 23413943 (.node 23400496 (.node 23378249 (.node 23365119 .empty .empty) .empty) (.node 23403056 .empty .empty)) (.node 23465209 (.node 23441932 .empty .empty) (.node 23477383 .empty .empty))) (.node 23581984 (.node 23555712 (.node 23533793 (.node 23526448 .empty .empty) .empty) (.node 23572655 .empty .empty)) (.node 23606798 (.node 23589186 .empty .empty) (.node 23614968 .empty .empty)))) (.node 23639327 (.node 23636338 (.node 23631866 (.node 23627901 (.node 23625430 .empty .empty) .empty) (.node 23635827 .empty .empty)) (.node 23638509 (.node 23636728 .empty .empty) (.node 23639132 .empty .empty))) (.node 23643787 (.node 23639614 (.node 23639556 .empty .empty) (.node 23639665 .empty .empty)) (.node 23700053 (.node 23671789 .empty .empty) (.node 23702575 .empty .empty)))))))))
private def upper : List ℕ := [6603297,8361131,10000066,10243480,10899589,11882415,12538524,12956918,13640249,14296358,14404835,14595853,15152370,16043770,16178707,16353687,16791305,17801604,18236036,18549139,18892145,19134882,19683953,20340062,20431488,20773817,21087597,22397391,22531651,23144926,24414000,24592843,25070109,25438312,27077247,27127438,27405303,28417691,28575355,28835081,29044238,29322890]
private def seen (n : ℕ) : Bool := StaticCostSearch.contains lowTree n

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def allLow : scan (fun n => !seen n) downCost 2 23705027 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def allUpper : scan (fun n => !(upper.contains n)) upCost 2 29847516 0 = false := by
  decide +kernel

private def good (q : ℕ) : Bool :=
  upper.all (fun u => decide (q<140121294+u+460808) || !(seen (q-140121294-u)))


private def block1 : List ℕ := [165059824,165244958,165317004,165435580,165596933,165819259,166018891,166214345,166253042,166254827]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked1 : block1.all good=true := by decide +kernel

private def block2 : List ℕ := [166401984,166610609,166623400,166749204,167007957,167036166,167402571,167905194,168147039,168200001]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked2 : block2.all good=true := by decide +kernel

private def block3 : List ℕ := [168284333,168310371,168350804,168414959,168732458,168811612,168940442,169345692,169345743,169345801]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked3 : block3.all good=true := by decide +kernel

private def block4 : List ℕ := [169346030,169346225,169346848,169348629,169349530,169353491,169357456,169359927,169366014,169378559]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked4 : block4.all good=true := by decide +kernel

private def block5 : List ℕ := [169396171,169403373,169429645,169451564,169464008,169507974,169543425,169551857,169607108,169714554]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked5 : block5.all good=true := by decide +kernel

private def block6 : List ℕ := [169758288,169779267,169814644,169872185,169891847,169933841,170025046,170310591,170336880,170429618]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def checked6 : block6.all good=true := by decide +kernel

private theorem allGood : queries.all good=true := by
  have split : queries=block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 := by decide +kernel
  rw [split]
  simp only [List.all_append,checked1,checked2,checked3,checked4,checked5,checked6,Bool.true_and]

private theorem blocksSound (q : ℕ) (hq : q∈queries) (u : ℕ) (hu : u∈upper)
    (inside : 140121294+u+460808≤q) : seen (q-140121294-u)=false := by
  have here : good q=true := List.all_eq_true.mp allGood q hq
  unfold good at here
  have checked := List.all_eq_true.mp here u hu
  have no : ¬ q<140121294+u+460808 := Nat.not_lt.mpr inside
  simp only [decide_eq_false no,Bool.false_or,Bool.not_eq_true'] at checked
  exact checked

theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro x y hx hy cx cy q hq
  apply excludedBySearch 140121294 30308324 2 460808 6603297
    downCost upCost queries upper seen downOrder upOrder qBound
  · exact floor ([0,460808] : List ℕ).toFinset downCost.toFinset 2 460808 460808
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116] : List ℕ).toFinset upCost.toFinset 2 4121116 6603297
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact allLow
  · exact allUpper
  · exact blocksSound
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := SparseExchangePoints.answer
