import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Eval

namespace FourthQuotientCount
def lookup (table : List ℕ) (k : ℕ) := table[k]?.getD 0
end FourthQuotientCount
namespace FourthPaged
def denseCell (w : ℕ) (old : List ℕ) : ℕ → ℕ
  | 0 => FourthQuotientCount.lookup old 0
  | k+1 => FourthQuotientCount.lookup old (k+1) ||| (FourthQuotientCount.lookup old k <<< w)

def denseUp (C w : ℕ) (old : List ℕ) := (List.range (C+1)).map (denseCell w old)

def dense (C : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | w::ws => denseUp C w (dense C ws)

end FourthPaged

namespace FourthQuotientCount
open Finset
def Reach (w : ℕ → ℕ) (P : Finset ℕ) (k q : ℕ) :=
  ∃ s ⊆ P, s.card = k ∧ ∑ i ∈ s, w i = q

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

end FourthQuotientCount

namespace LateWitness
open Finset FourthQuotientCount
open scoped Classical

private def weightTable : Array ℕ := #[10,61,119,348,543,1166,2947,3848,7809,11774,14245,20332,32877,50489,57691,83963,105882,118326,162292,197743,261426,368872,433585,468962,546165,588159,679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818,3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491,11458577,12280398,13595036,14055844,16538025,18176960,19934794,21817143,22473252,24530581,25978498,26726033,30708545,37011975,38978966,39991354,42075163,50015053,53741324,60409697,61814515,64697512,69209634,75588028,80653661,85969737,89656928,95408521,103502487,107737340,116595554,128423603,130893217,143779788,146467188,154755766,160473625,169345680,181741270,188188231,191475284,198178383,219346552,234371394,242166869,258339575,266723142,279679019,307000902,311742141,356925699,373025107,401060175,418622279,436754938,442928057,461840496,494699149,515237580,536408990,543609010,565644440,588343089,603850478,611718133,660550758,703429984,712250315]
private def weight (i : ℕ) : ℕ := weightTable[i]?.getD 0
private def fullIds : List ℕ := [113,112,111,110,109,108,107,106,105,104,103,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]
private theorem fullNodup : fullIds.Nodup := by decide +kernel
private theorem fullSet : fullIds.toFinset = range 114 := by decide +kernel
private theorem fullWeights : fullIds.map weight = [712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] := by decide +kernel

private def publicBit := (fun (ws : List ℕ) (q : ℕ) =>
  let row := fun (table : List ℕ) (k : ℕ) => table[k]?.getD 0
  let step := fun (w : ℕ) (old : List ℕ) =>
    (List.range 8).map fun
      | 0 => row old 0
      | k+1 => row old (k+1) ||| (row old k <<< w)
  (row (ws.foldr step [1]) 7).testBit q = true)

private theorem dense_fold (ws : List ℕ) :
    FourthPaged.dense 7 ws = ws.foldr
      (fun w (old : List ℕ) => (List.range 8).map fun
        | 0 => old[0]?.getD 0
        | k+1 => old[k+1]?.getD 0 ||| (old[k]?.getD 0 <<< w)) [1] := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [FourthPaged.dense,List.foldr_cons,← ih] <;> rfl

private theorem publicBit_iff (ws : List ℕ) (q : ℕ) :
    publicBit ws q ↔ (lookup (FourthPaged.dense 7 ws) 7).testBit q = true := by
  rw [dense_fold] <;> rfl

private theorem dense_at (k : ℕ) (h : k≤7) (w : ℕ) (ws : List ℕ) :
    lookup (FourthPaged.dense 7 (w::ws)) k =
      FourthPaged.denseCell w (FourthPaged.dense 7 ws) k := by
  simp [FourthPaged.dense,FourthPaged.denseUp,lookup,List.getElem?_range (show k<8 by omega)]

private theorem dense_reach (f : ℕ → ℕ) (ps : List ℕ) (nd : ps.Nodup)
    (k q : ℕ) (within : k≤7) :
    (lookup (FourthPaged.dense 7 (ps.map f)) k).testBit q=true ↔ Reach f ps.toFinset k q := by
  revert nd k q
  induction ps with
  | nil =>
    intro _nd k q within
    cases k with
    | zero =>
      rw [empty_card]
      simp [FourthPaged.dense,lookup,Nat.testBit_one_eq_true_iff_self_eq_zero]
    | succ j =>
      constructor
      · simp [FourthPaged.dense,lookup]
      · rintro ⟨s, sub, card, _⟩
        have empty : s=∅ := Finset.subset_empty.mp (by simpa using sub)
        simp [empty] at card
  | cons p ps ih =>
    intro nd k q within
    have nd' := List.nodup_cons.mp nd
    have fresh : p∉ps.toFinset := by simpa using nd'.1
    rw [List.map_cons,dense_at _ within,List.toFinset_cons]
    cases k with
    | zero =>
      simpa only [FourthPaged.denseCell,empty_card] using ih nd'.2 0 q within
    | succ j =>
      rw [reach_step fresh]
      simp only [FourthPaged.denseCell,Nat.testBit_lor,Nat.testBit_shiftLeft,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq,ih nd'.2 (j+1) q within,
        ih nd'.2 j (q-f p) (by omega : j≤7)]


private theorem fullPositive (q : ℕ) (witness : Reach weight (range 114) 7 q) :
    publicBit [712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] q := by
  have proof := dense_reach weight fullIds fullNodup 7 q (by decide)
  rw [fullWeights,fullSet] at proof
  exact (publicBit_iff _ _).mpr (proof.mpr witness)

private theorem weights_public : (([643,641,631,619,617,613,607,601,599,593,587,577,571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)) = [712250315,703429984,660550758,611718133,603850478,588343089,565644440,543609010,536408990,515237580,494699149,461840496,442928057,436754938,418622279,401060175,373025107,356925699,311742141,307000902,279679019,266723142,258339575,242166869,234371394,219346552,198178383,191475284,188188231,181741270,169345680,160473625,154755766,146467188,143779788,130893217,128423603,116595554,107737340,103502487,95408521,89656928,85969737,80653661,75588028,69209634,64697512,61814515,60409697,53741324,50015053,42075163,39991354,38978966,37011975,30708545,26726033,25978498,24530581,22473252,21817143,19934794,18176960,16538025,14055844,13595036,12280398,11458577,11063491,10304056,8258831,6534330,6275577,5781200,5545264,4472013,4277607,3732271,3240818,2941299,2531555,2166190,2053685,1555421,1467814,1227083,1083936,679364,588159,546165,468962,433585,368872,261426,197743,162292,118326,105882,83963,57691,50489,32877,20332,14245,11774,7809,3848,2947,1166,543,348,119,61,10] := by decide +kernel

private def ids (code : ℕ) : List ℕ :=
  [code % 128, (code >>> 7) % 128, (code >>> 14) % 128, (code >>> 21) % 128,
   (code >>> 28) % 128, (code >>> 35) % 128, (code >>> 42) % 128]

private def strictlyWithin : List ℕ → ℕ → Bool
  | [], _ => true
  | i :: xs, left => decide (left ≤ i ∧ i < 114) && strictlyWithin xs (i+1)

private theorem strictlyWithin_sound (xs : List ℕ) (left : ℕ)
    (checked : strictlyWithin xs left = true) :
    (∀ i ∈ xs, left ≤ i ∧ i < 114) ∧ xs.Pairwise (· < ·) := by
  induction xs generalizing left with
  | nil => simp
  | cons i xs ih =>
      change (decide (left ≤ i ∧ i < 114) && strictlyWithin xs (i+1)) = true at checked
      obtain ⟨here, tail⟩ := Bool.and_eq_true_iff.mp checked
      have head : left ≤ i ∧ i < 114 := of_decide_eq_true here
      obtain ⟨limits, sorted⟩ := ih (i+1) tail
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, sorted⟩⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | rest
        · exact head
        · have bound := limits j rest
          exact ⟨by omega, bound.2⟩
      · intro j hj
        have bound := (limits j hj).1
        omega

private def checkRow (qc : ℕ × ℕ) : Bool :=
  let xs := ids qc.2
  strictlyWithin xs 0 && decide ((xs.map weight).sum = qc.1)

private theorem row_sound (qc : ℕ × ℕ) (checked : checkRow qc = true) :
    Reach weight (range 114) 7 qc.1 := by
  let xs := ids qc.2
  change (strictlyWithin xs 0 && decide ((xs.map weight).sum = qc.1)) = true at checked
  obtain ⟨order, hits⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨limits, sorted⟩ := strictlyWithin_sound xs 0 order
  have nd : xs.Nodup := sorted.imp (fun h => Nat.ne_of_lt h)
  refine ⟨xs.toFinset, ?_, ?_, ?_⟩
  · intro i mem
    exact Finset.mem_range.mpr (limits i (List.mem_toFinset.mp mem)).2
  · rw [List.toFinset_card_of_nodup nd]
    simp [xs,ids]
  · rw [List.sum_toFinset _ nd]
    exact of_decide_eq_true hits

private def chunk0 : List (ℕ × ℕ) := [(587202955,446923312087296),(587203068,389934578780162),(587203085,429375512710016),(587203543,416151029632385),(587203844,472079258930178),(587204008,394332627043073),(587204009,416320961693184),(587204111,416116426473600),(587204139,455075785477505),(587204451,472352496419200),(587204564,472217219958400),(587204594,433806008452867),(587205040,411684034461952),(587205474,403195292271361),(587205590,381036492784386),(587205737,459741941826177),(587205947,463901106326656),(587206145,429172042811139),(587206202,463902439801473),(587206246,407763759548800),(587206280,416389408457601),(587206324,463733325677184),(587206367,433873878205696),(587206487,455448597774592),(587206543,459609577914496),(587206621,433466737131905),(587206678,442055057524224),(587207102,416618031137025),(587207193,407561097070593),(587207368,472250778468480),(587207403,376707431959936),(587207410,446827017570176)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk0OK : chunk0.all checkRow=true := by decide +kernel

private def chunk1 : List (ℕ × ℕ) := [(587207479,463733327627136),(587207647,437725478863747),(587207674,472319210570370),(587207765,472182071559554),(587208116,398627858878984),(587208191,463766366225536),(587208450,398695783417088),(587208559,433839030255872),(587208814,442529338295041),(587208888,442260146127232),(587209048,407729950885120),(587209364,420987103560320),(587209663,463901643131137),(587209738,420650299294848),(587209773,442498195865984),(587209942,459742197776896),(587210010,468231456407936),(587210105,385502187225474),(587211439,403127912693888),(587211710,468230946964609),(587211783,468197155520896),(587211834,468197155520897),(587211847,442464112872064),(587211850,468163598926976),(587211999,459575757325829),(587212503,433771392976385),(587212818,411855015855234),(587212900,411717853858690),(587212940,455414781562240),(587213273,442498195866496),(587213348,438134536044801),(587214226,442464618070402)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk1OK : chunk1.all checkRow=true := by decide +kernel

private def chunk2 : List (ℕ × ℕ) := [(587214250,459642090226432),(587214697,459708943270657),(587215216,450986980526210),(587215240,442396502557312),(587215454,446418488361344),(587215818,403024837923585),(587215956,412194024195840),(587216306,463868860105088),(587216331,424910095304064),(587216351,446590536338688),(587216501,403060256625152),(587216735,463867555741952),(587216828,459741937780352),(587217303,429375781112323),(587217463,459740872509825),(587217684,459574736324992),(587217837,451222362571905),(587218040,468331048075776),(587218162,407695597734016),(587218374,407695857860736),(587218685,442464374833792),(587218701,425080540907008)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem chunk2OK : chunk2.all checkRow=true := by decide +kernel

private def ledger := chunk0 ++ chunk1 ++ chunk2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ledgerOK : ledger.all checkRow=true := by
  simp only [ledger,List.all_append,chunk0OK,chunk1OK,chunk2OK,Bool.and_self]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem exactIndices : ledger.map Prod.fst = ([587202955,587203068,587203085,587203543,587203844,587204008,587204009,587204111,587204139,587204451,587204564,587204594,587205040,587205474,587205590,587205737,587205947,587206145,587206202,587206246,587206280,587206324,587206367,587206487,587206543,587206621,587206678,587207102,587207193,587207368,587207403,587207410,587207479,587207647,587207674,587207765,587208116,587208191,587208450,587208559,587208814,587208888,587209048,587209364,587209663,587209738,587209773,587209942,587210010,587210105,587211439,587211710,587211783,587211834,587211847,587211850,587211999,587212503,587212818,587212900,587212940,587213273,587213348,587214226,587214250,587214697,587215216,587215240,587215454,587215818,587215956,587216306,587216331,587216351,587216501,587216735,587216828,587217303,587217463,587217684,587217837,587218040,587218162,587218374,587218685,587218701] : List ℕ) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro q mem
  change q ∈ ([587202955,587203068,587203085,587203543,587203844,587204008,587204009,587204111,587204139,587204451,587204564,587204594,587205040,587205474,587205590,587205737,587205947,587206145,587206202,587206246,587206280,587206324,587206367,587206487,587206543,587206621,587206678,587207102,587207193,587207368,587207403,587207410,587207479,587207647,587207674,587207765,587208116,587208191,587208450,587208559,587208814,587208888,587209048,587209364,587209663,587209738,587209773,587209942,587210010,587210105,587211439,587211710,587211783,587211834,587211847,587211850,587211999,587212503,587212818,587212900,587212940,587213273,587213348,587214226,587214250,587214697,587215216,587215240,587215454,587215818,587215956,587216306,587216331,587216351,587216501,587216735,587216828,587217303,587217463,587217684,587217837,587218040,587218162,587218374,587218685,587218701] : List ℕ) at mem
  rw [← exactIndices] at mem
  obtain ⟨qc,listed,rfl⟩ := List.mem_map.mp mem
  have hit := row_sound qc (List.all_eq_true.mp ledgerOK qc listed)
  change publicBit (([643,641,631,619,617,613,607,601,599,593,587,577,571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7] : List ℕ).map (fun n => n^4/240)) qc.1
  rw [weights_public]
  exact fullPositive qc.1 hit

end LateWitness
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := LateWitness.answer
