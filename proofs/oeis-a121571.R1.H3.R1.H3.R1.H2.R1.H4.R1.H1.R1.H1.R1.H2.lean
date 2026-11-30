import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq


namespace FourthQuotientCount
open Finset

def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

theorem sum_scale (P : Finset ℕ) (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∑ p ∈ P, p^4) = 240*(∑ p ∈ P, p^4/240)+P.card := by
  calc
    _ = ∑ p ∈ P, (240*(p^4/240)+1) := Finset.sum_congr rfl ok
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

theorem reflect_sum {P : Finset ℕ} {k q : ℕ} (ok : ∀ p ∈ P, p^4 = 240*(p^4/240)+1) :
    (∃ s ⊆ P, s.card = k ∧ (∑ p ∈ s, p^4) = 240*q+k) ↔ Reach (fun p => p^4/240) P k q := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    refine ⟨s,hs,hk,?_⟩
    change (∑ p ∈ s, p^4/240) = q
    omega
  · rintro ⟨s,hs,hk,hw⟩
    have t := sum_scale s (fun p h => ok p (hs h))
    change (∑ p ∈ s,p^4/240) = q at hw
    exact ⟨s,hs,hk,by omega⟩

theorem reach_step {w : ℕ → ℕ} {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
    Reach w (insert p P) (k+1) q ↔ Reach w P (k+1) q ∨ (w p ≤ q ∧ Reach w P k (q-w p)) := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    by_cases hp : p ∈ s
    · right
      have wt := Finset.add_sum_erase s w hp
      constructor
      · omega
      · refine ⟨s.erase p, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
        · rw [Finset.card_erase_of_mem hp,hk]; omega
        · omega
    · left
      refine ⟨s, ?_, hk, hw⟩
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with eq | mem
      · exact (hp (eq ▸ hi)).elim
      · exact mem
  · rintro (⟨s,hs,hk,hw⟩ | ⟨le,s,hs,hk,hw⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), hk, hw⟩
    · have no : p ∉ s := fun h => fresh (hs h)
      refine ⟨insert p s, Finset.insert_subset_insert p hs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem no,hk]
      · rw [Finset.sum_insert no,hw]; omega

theorem empty_card {w : ℕ → ℕ} {P : Finset ℕ} {q : ℕ} : Reach w P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    have hz : s=∅ := Finset.card_eq_zero.mp hk
    simpa [hz] using hw.symm
  · rintro rfl
    exact ⟨∅, by simp, by simp, by simp⟩

end FourthQuotientCountnamespace Sparse84
open Finset FourthQuotientCount
open scoped Classical
private def clipped (w : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, lo, hi => if lo=0 ∧ 0<hi then [0] else []
  | [], _+1, _, _ => []
  | p::ps, k+1, lo, hi =>
    clipped w ps (k+1) lo hi ++
      (if w p < hi then (clipped w ps k (lo-w p) (hi-w p)).map (·+w p) else [])

private theorem clipped_iff (w : ℕ→ℕ) (ps : List ℕ) (distinct : ps.Nodup) (k lo hi q : ℕ) :
    q∈clipped w ps k lo hi ↔ lo≤q ∧ q<hi ∧ Reach w ps.toFinset k q := by
  induction ps generalizing k lo hi q with
  | nil =>
    cases k with
    | zero =>
      rw [empty_card]
      by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,h] <;> omega
    | succ k =>
      have empty : ¬Reach w ([] : List ℕ).toFinset (k+1) q := by
        rintro ⟨s,sub,card,_⟩
        have e : s=∅ := Finset.subset_empty.mp (by simpa using sub)
        simp [e] at card
      rw [clipped]
      constructor
      · intro hit
        simp at hit
      · rintro ⟨_,_,hit⟩
        exact (empty hit).elim
  | cons p ps ih =>
    cases k with
    | zero =>
      rw [empty_card]
      by_cases h : lo=0 ∧ 0<hi <;> simp [clipped,h] <;> omega
    | succ k =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
      have outside : p∉ps.toFinset := by simpa using fresh
      simp only [clipped,List.mem_append,List.toFinset_cons,reach_step outside]
      have skip : q∈clipped w ps (k+1) lo hi ↔
          lo≤q ∧ q<hi ∧ Reach w ps.toFinset (k+1) q := by
        apply ih
        exact tail
      have take (v : ℕ) : v∈clipped w ps k (lo-w p) (hi-w p) ↔
          lo-w p≤v ∧ v<hi-w p ∧ Reach w ps.toFinset k v := by
        apply ih
        exact tail
      rw [skip]
      by_cases valid : w p<hi
      · simp only [if_pos valid,List.mem_map,take]
        constructor
        · rintro (⟨low,up,miss⟩ | ⟨v,⟨low,up,found⟩,eq⟩)
          · exact ⟨low,up,Or.inl miss⟩
          · refine ⟨by omega,by omega,Or.inr ⟨by omega,?_⟩⟩
            rwa [show q-w p=v by omega]
        · rintro ⟨low,up,miss|⟨large,found⟩⟩
          · exact Or.inl ⟨low,up,miss⟩
          · exact Or.inr ⟨q-w p,⟨by omega,by omega,found⟩,by omega⟩
      · simp only [if_neg valid,List.not_mem_nil,or_false]
        constructor
        · rintro ⟨low,up,found⟩
          exact ⟨low,up,Or.inl found⟩
        · rintro ⟨low,up,found|⟨large,_⟩⟩
          · exact ⟨low,up,found⟩
          · omega

private theorem relative_count (P : ℕ→Prop) (xs : List ℕ) (a width support missing : ℕ)
    (law : ∀ q, q∈xs ↔ a≤q ∧ q<a+width ∧ P q)
    (computed : xs.toFinset.card=support) (tally : support+missing=width) :
    ((range width).filter (fun i => ¬P (a+i))).card=missing := by
  let shift : ℕ ↪ ℕ := ⟨(a+·), by
    intro x y same
    change a+x=a+y at same
    omega⟩
  have same : ((range width).filter (fun i => P (a+i))).map shift = xs.toFinset := by
    ext q
    rw [List.mem_toFinset,law]
    constructor
    · intro h
      obtain ⟨i,hit,rfl⟩ := mem_map.mp h
      obtain ⟨bound,yes⟩ := mem_filter.mp hit
      change a≤a+i ∧ a+i<a+width ∧ P (a+i)
      exact ⟨by omega,by have := mem_range.mp bound; omega,yes⟩
    · rintro ⟨lo,hi,yes⟩
      have eq : a+(q-a)=q := by omega
      refine mem_map.mpr ⟨q-a,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
      · simpa only [eq] using yes
      · exact eq
  have known := congrArg card same
  rw [card_map,computed] at known
  have both := Finset.card_filter_add_card_filter_not (s:=range width) (fun i => P (a+i))
  rw [known,card_range] at both
  omega

private theorem tally_join (P : ℕ → Prop) (begin doneLength len endIndex width a b answer : ℕ)
    (atBlock : begin+doneLength = endIndex) (sizes : doneLength+len = width) (total : a+b=answer)
    (first : ((range doneLength).filter (fun i => ¬ P (begin+i))).card = a)
    (lastPart : ((range len).filter (fun i => ¬ P (endIndex+i))).card = b) :
    ((range width).filter (fun i => ¬ P (begin+i))).card = answer := by
  simp only [Finset.card_filter] at first lastPart ⊢
  simpa only [← sizes, Finset.sum_range_add, ← Nat.add_assoc, atBlock, first, lastPart] using total


private def smallCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x ∈ xs then smallCount xs else smallCount xs + 1

private theorem smallCount_eq (xs : List ℕ) : smallCount xs = xs.toFinset.card := by
  induction xs with
  | nil => simp [smallCount]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · have mem : x ∈ xs.toFinset := List.mem_toFinset.mpr h
      simp [smallCount, h, ih, Finset.insert_eq_of_mem mem]
    · have absent : x ∉ xs.toFinset := fun m => h (List.mem_toFinset.mp m)
      simp [smallCount, h, ih, Finset.card_insert_of_notMem absent]

private def half (k : ℕ) (b : Bool) (xs : List ℕ) : List ℕ :=
  xs.filter fun x => x.testBit k == b

private theorem half_mem (k : ℕ) (b : Bool) (xs : List ℕ) (x : ℕ) :
    x ∈ (half k b xs).toFinset ↔ x ∈ xs ∧ x.testBit k = b := by
  simp [half]

private def tally : ℕ → List ℕ → ℕ
  | 0, xs => smallCount xs
  | k + 1, xs => tally k (half k false xs) + tally k (half k true xs)

private theorem tally_eq (k : ℕ) (xs : List ℕ) : tally k xs = xs.toFinset.card := by
  induction k generalizing xs with
  | zero => exact smallCount_eq xs
  | succ k ih =>
    have disj : Disjoint (half k false xs).toFinset (half k true xs).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hl hr
      have l := ((half_mem k false xs x).mp hl).2
      have r := ((half_mem k true xs x).mp hr).2
      simp [l] at r
    have cover : (half k false xs).toFinset ∪ (half k true xs).toFinset = xs.toFinset := by
      ext x
      rw [Finset.mem_union, half_mem, half_mem, List.mem_toFinset]
      cases x.testBit k <;> simp
    change tally k (half k false xs) + tally k (half k true xs) = _
    rw [ih, ih, ← Finset.card_union_of_disjoint disj, cover]

private def costs : Array ℕ := #[ 10,61,119,348,543,1166,2947,3848,7809,11774,14245,20332,32877,50489,57691,83963,105882,118326,162292,197743,261426,368872,433585,468962,546165,588159,679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818,3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491,11458577,12280398,13595036,14055844,16538025,18176960,19934794,21817143,22473252,24530581,25978498,26726033,30708545,37011975,38978966,39991354,42075163,50015053,53741324,60409697,61814515,64697512,69209634,75588028,80653661,85969737,89656928,95408521,103502487,107737340,116595554,128423603,130893217,143779788,146467188,154755766,160473625,169345680,181741270,188188231,191475284,198178383,219346552,234371394,242166869,258339575,266723142,279679019,307000902,311742141,356925699,373025107,401060175,418622279,436754938,442928057,461840496,494699149,515237580,536408990,543609010,565644440,588343089,603850478,611718133,660550758,703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613,949950439,1006145595,1052867449,1113536148,1163928766,1202831123,1242700611,1269825410,1325404700,1368271485,1397421386 ]
private def cost (i : ℕ) : ℕ := costs[i]?.getD 0
private def ids := List.range 132

/-- Ascending eligible costs make an exhausted high bound terminate the branch. -/
private def fastClip (w : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, lo, hi => if lo=0 ∧ 0<hi then [0] else []
  | [], _+1, _, _ => []
  | p::ps, k+1, lo, hi =>
    if w p < hi then
      fastClip w ps (k+1) lo hi ++ (fastClip w ps k (lo-w p) (hi-w p)).map (·+w p)
    else []

private theorem clipped_empty (w : ℕ → ℕ) (ps : List ℕ) (k lo hi : ℕ)
    (outside : ∀ p ∈ ps, hi ≤ w p) : clipped w ps (k+1) lo hi=[] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := outside p (by simp)
    have tail : ∀ z ∈ ps, hi ≤ w z := fun z hz => outside z (List.mem_cons_of_mem _ hz)
    simp [clipped, show ¬ w p < hi by omega, ih tail]

private theorem fastClip_eq (w : ℕ → ℕ) (ps : List ℕ)
    (ordered : ps.Pairwise (fun a b => w a ≤ w b)) (k lo hi : ℕ) :
    fastClip w ps k lo hi=clipped w ps k lo hi := by
  induction ps generalizing k lo hi with
  | nil => cases k <;> simp only [fastClip,clipped]
  | cons p ps ih =>
    obtain ⟨after, tail⟩ := List.pairwise_cons.mp ordered
    cases k with
    | zero => simp only [fastClip,clipped]
    | succ k =>
      by_cases hp : w p < hi
      · simp only [fastClip,clipped,if_pos hp,ih tail]
      · have outside : ∀ z ∈ ps, hi ≤ w z := fun z hz => (Nat.le_of_not_gt hp).trans (after z hz)
        simp [fastClip,clipped,hp,clipped_empty w ps k lo hi outside]

private def represented (q : ℕ) : Prop := Reach cost (range 132) 3 q
private theorem ids_ascending : ids.Pairwise (fun x y => cost x ≤ cost y) := by decide +kernel
private def candidates (a b : ℕ) := fastClip cost ids 3 a b

private theorem exact_candidates (a len q : ℕ) :
    q∈candidates a (a+len) ↔ a≤q ∧ q<a+len ∧ represented q := by
  have set_ids : ids.toFinset=range 132 := by ext i; simp [ids]
  rw [candidates,fastClip_eq cost ids ids_ascending,clipped_iff cost ids List.nodup_range,set_ids] <;> rfl

private theorem count_cell (a len support miss : ℕ)
    (radix_count : tally 12 (candidates a (a+len))=support) (capacity : support+miss=len) :
    ((range len).filter (fun i => ¬represented (a+i))).card=miss := by
  rw [tally_eq] at radix_count
  exact relative_count represented (candidates a (a+len)) a len support miss
    (fun q => exact_candidates a len q) radix_count capacity

private theorem sum0 : ((range 0).filter (fun q => ¬represented (0+q))).card=0 := by simp

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def support1 : tally 12 (candidates 0 8388608)=11135 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem sum1 : ((range 8388608).filter (fun q => ¬represented (0+q))).card=8377473 :=
  tally_join represented 0 0 8388608 0 8388608 0 8377473 8377473
    (by decide) (by decide) (by decide) sum0
    (count_cell 0 8388608 11135 8377473 support1 (by decide))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def support2 : tally 12 (candidates 8388608 16777216)=6238 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem sum2 : ((range 16777216).filter (fun q => ¬represented (0+q))).card=16759843 :=
  tally_join represented 0 8388608 8388608 8388608 16777216 8377473 8382370 16759843
    (by decide) (by decide) (by decide) sum1
    (count_cell 8388608 8388608 6238 8382370 support2 (by decide))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def support3 : tally 12 (candidates 16777216 25165824)=5629 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem sum3 : ((range 25165824).filter (fun q => ¬represented (0+q))).card=25142822 :=
  tally_join represented 0 16777216 8388608 16777216 25165824 16759843 8382979 25142822
    (by decide) (by decide) (by decide) sum2
    (count_cell 16777216 8388608 5629 8382979 support3 (by decide))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def support4 : tally 12 (candidates 25165824 33554432)=5044 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem sum4 : ((range 33554432).filter (fun q => ¬represented (0+q))).card=33526386 :=
  tally_join represented 0 25165824 8388608 25165824 33554432 25142822 8383564 33526386
    (by decide) (by decide) (by decide) sum3
    (count_cell 25165824 8388608 5044 8383564 support4 (by decide))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def support5 : tally 12 (candidates 33554432 41943040)=4013 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem sum5 : ((range 41943040).filter (fun q => ¬represented (0+q))).card=41910981 :=
  tally_join represented 0 33554432 8388608 33554432 41943040 33526386 8384595 41910981
    (by decide) (by decide) (by decide) sum4
    (count_cell 33554432 8388608 4013 8384595 support5 (by decide))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def support6 : tally 12 (candidates 41943040 50331648)=3595 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem sum6 : ((range 50331648).filter (fun q => ¬represented (0+q))).card=50295994 :=
  tally_join represented 0 41943040 8388608 41943040 50331648 41910981 8385013 50295994
    (by decide) (by decide) (by decide) sum5
    (count_cell 41943040 8388608 3595 8385013 support6 (by decide))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def support7 : tally 12 (candidates 50331648 58720256)=3181 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem sum7 : ((range 58720256).filter (fun q => ¬represented (0+q))).card=58681421 :=
  tally_join represented 0 50331648 8388608 50331648 58720256 50295994 8385427 58681421
    (by decide) (by decide) (by decide) sum6
    (count_cell 50331648 8388608 3181 8385427 support7 (by decide))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private def support8 : tally 12 (candidates 58720256 67108864)=3902 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem sum8 : ((range 67108864).filter (fun q => ¬represented (0+q))).card=67066127 :=
  tally_join represented 0 58720256 8388608 58720256 67108864 58681421 8384706 67066127
    (by decide) (by decide) (by decide) sum7
    (count_cell 58720256 8388608 3902 8384706 support8 (by decide))

end Sparse84

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := Sparse84.sum8
