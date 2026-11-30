import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace R84BoundedShard
open Finset
open scoped Classical
private def costs : Array ℕ := #[ 10,61,119,348,543,1166,2947,3848,7809,11774,14245,20332,32877,50489,57691,83963,105882,118326,162292,197743,261426,368872,433585,468962,546165,588159,679364,1083936,1227083,1467814,1555421,2053685,2166190,2531555,2941299,3240818,3732271,4277607,4472013,5545264,5781200,6275577,6534330,8258831,10304056,11063491,11458577,12280398,13595036,14055844,16538025,18176960,19934794,21817143,22473252,24530581,25978498,26726033,30708545,37011975,38978966,39991354,42075163,50015053,53741324,60409697,61814515,64697512,69209634,75588028,80653661,85969737,89656928,95408521,103502487,107737340,116595554,128423603,130893217,143779788,146467188,154755766,160473625,169345680,181741270,188188231,191475284,198178383,219346552,234371394,242166869,258339575,266723142,279679019,307000902,311742141,356925699,373025107,401060175,418622279,436754938,442928057,461840496,494699149,515237580,536408990,543609010,565644440,588343089,603850478,611718133,660550758,703429984,712250315,730139562,757602647,785833279,795416501,854769496,875272801,906716613,949950439,1006145595,1052867449,1113536148,1163928766,1202831123,1242700611,1269825410,1325404700,1368271485,1397421386 ]
private def cost (i : ℕ) : ℕ := costs[i]?.getD 0
private theorem decoded : (((List.range 764).filter (fun p => (0x220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a2880 : ℕ).testBit p)).map (fun p => p^4/240)).toArray = costs := by decide +kernel
private def bandRows : Array ℕ := #[
0,
0,
0,
0,
0,
0,
0,
0xc90192032c5658ccd319a633d268b0d375a6eb5636ac8d7a5af535ea6bd4d9bdb37b6706deadbd9b7b377b6ef6e005c0138027004e21dc43b8887110e221c86b90d721ae439c87390e7326e64dcc9b9937326e865d0cba197432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x19203240658acb199a6334c67a4d161a6eb4dd6ac6d591af4b5ea6bd4d7a9b37b66f6ce0dbd5b7b36f66ef6ddedc00b8027004e009c43b8877110e221c44390d721ae435c87390e721ce64dcc9b9937326e64dd0cba197432e865d0cba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x32406480cb15963334c6698cf49a2c34dd69bad58dab235e96bd4d7a9af5366f6cded9c1b7ab6f66decddedbbdb8017004e009c013887710ee221c443888721ae435c86b90e721ce439cc9b9937326e64dcc9ba197432e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480c901962b2c66698cd319e9345869bad375ab1b5646bd2d7a9af535ea6cded9bdb3836f56decdbd9bbdb77b7002e009c013802710ee21dc4438887110e435c86b90d721ce439c8739937326e64dcc9b9937432e865d0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0xc90192032c5658ccd319a633d268b0d375a6eb5636ac8d7a5af535ea6bd4d9bdb37b6706deadbd9b7b377b6ef6e005c0138027004e21dc43b8887110e221c86b90d721ae439c87390e7326e64dcc9b9937326e865d0cba197432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x19203240658acb199a6334c67a4d161a6eb4dd6ac6d591af4b5ea6bd4d7a9b37b66f6ce0dbd5b7b36f66ef6ddedc00b8027004e009c43b8877110e221c44390d721ae435c87390e721ce64dcc9b9937326e64dd0cba197432e865d0cba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x32406480cb15963334c6698cf49a2c34dd69bad58dab235e96bd4d7a9af5366f6cded9c1b7ab6f66decddedbbdb8017004e009c013887710ee221c443888721ae435c86b90e721ce439cc9b9937326e64dcc9ba197432e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480c901962b2c66698cd319e9345869bad375ab1b5646bd2d7a9af535ea6cded9bdb3836f56decdbd9bbdb77b7002e009c013802710ee21dc4438887110e435c86b90d721ce439c8739937326e64dcc9b9937432e865d0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0]
private def caps : Array ℕ := #[95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,94,93,93,93,93,93,93,93,93,92,92,92,92,91,91,91,90,90,90,89,89,89,88,88,88,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132]
private def r84Indices (a b : ℕ) : List ℕ := (List.range (b-a)).map (a+·)

private theorem memR84Indices (a b i : ℕ) : i ∈ r84Indices a b ↔ (a ≤ i ∧ i < b) := by
  unfold r84Indices
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have size := List.mem_range.mp hj
    omega
  · intro h
    exact List.mem_map.mpr ⟨i-a,List.mem_range.mpr (by omega),by omega⟩

private def value (i j k : ℕ) := cost i + cost j + cost k

private theorem adjacent : ∀ i∈(range 131), cost i≤cost (i+1) := by decide +kernel

private theorem increasing (i j : ℕ) (ordered : i≤j) (last : j<132) : cost i≤cost j := by
  induction j generalizing i with
  | zero =>
      have : i=0 := by omega
      subst i
      exact le_rfl
  | succ j ih =>
      by_cases same : i=j+1
      · rw [same]
      · exact (ih i (by omega) (by omega)).trans (adjacent j (mem_range.mpr (by omega)))

private def cutOK (f : ℕ → ℕ) (t a edge : ℕ) : Prop :=
  a≤edge ∧ edge≤132 ∧ (edge=132 ∨ t≤f edge) ∧ (edge=a ∨ f (edge-1)<t)

private instance (f : ℕ → ℕ) (t a edge : ℕ) : Decidable (cutOK f t a edge) := by
  unfold cutOK
  infer_instance

private theorem cut_iff (f : ℕ → ℕ) (t a edge k : ℕ)
    (mono : ∀ i j, i≤j → j<132 → f i≤f j)
    (h : cutOK f t a edge) (first : a≤k) (last : k<132) :
    edge≤k ↔ t≤f k := by
  obtain ⟨lower,upper,reaches,prior⟩ := h
  constructor
  · intro after
    have bound : t≤f edge := reaches.resolve_left (by omega)
    exact bound.trans (mono edge k after last)
  · intro inside
    by_contra! before
    have previous : f (edge-1)<t := prior.resolve_left (by omega)
    have contra := mono k (edge-1) (by omega) (by omega)
    omega

private def pairCode (i j : ℕ) :=
  ((bandRows[i]?.getD 0) >>> (15*(j-(i+1)))) &&& 32767

private def lower (i j : ℕ) := pairCode i j % 133
private def upper (i j : ℕ) := pairCode i j / 133
private def cap (i : ℕ) := caps[i]?.getD 132
private def rowOK (i : ℕ) : Bool :=
  decide (i+1 ≤ cap i ∧ (cap i ≥ 131 ∨ 629145600 ≤ value i (cap i) (cap i+1))) &&
  (r84Indices (i+1) (cap i)).all (fun j =>
    decide (cutOK (value i j) 620756992 (j+1) (lower i j) ∧
      cutOK (value i j) 629145600 (j+1) (upper i j)))

private theorem pair_check (i j : ℕ) (il : i < 132) (mem : j ∈ r84Indices (i+1) (cap i))
    (cert : rowOK i = true) :
    cutOK (value i j) 620756992 (j+1) (lower i j) ∧
      cutOK (value i j) 629145600 (j+1) (upper i j) := by
  have bits := (Bool.and_eq_true_iff.mp cert).2
  exact of_decide_eq_true (List.all_eq_true.mp bits j mem)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block7 : (r84Indices 7 11).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block11 : (r84Indices 11 15).all rowOK=true := by decide +kernel

private theorem row_check (x : ℕ) (first : 7 ≤ x) (last : x < 15) : rowOK x=true := by
  by_cases bound : x < 11
  · exact List.all_eq_true.mp block7 x ((memR84Indices _ _ _).mpr ⟨by omega,bound⟩)
  exact List.all_eq_true.mp block11 x ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)

private theorem selected (i j k : ℕ) (orderI : i<j) (orderJ : j<k) (upperK : k<132)
    (first : 7 ≤ i) (last : i < 15)
    (jm : j ∈ r84Indices (i+1) (cap i)) :
    k∈r84Indices (lower i j) (upper i j) ↔ 620756992≤value i j k ∧ value i j k<629145600 := by
  have edges := pair_check i j (by omega) jm (row_check i first last)
  have mono : ∀ p q, p≤q → q<132 → value i j p≤value i j q := by
    intro p q order bound
    exact Nat.add_le_add_left (increasing p q order bound) _
  rw [memR84Indices,cut_iff _ _ _ _ k mono edges.1 (by omega) upperK]
  have right := cut_iff _ _ _ _ k mono edges.2 (by omega) upperK
  exact and_congr Iff.rfl (Iff.trans (by omega : k<upper i j ↔ ¬upper i j≤k)
    (right.not.trans (by omega : ¬629145600≤value i j k ↔ value i j k<629145600)))

private theorem pair_admitted (i j k : ℕ) (ij : i < j) (jk : j < k) (kl : k < 132)
    (first : 7 ≤ i) (last : i < 15)
    (inside : value i j k < 629145600) : j ∈ r84Indices (i+1) (cap i) := by
  have cert := (Bool.and_eq_true_iff.mp (row_check i first last)).1
  have limit : i+1 ≤ cap i ∧ (cap i ≥ 131 ∨ 629145600 ≤ value i (cap i) (cap i+1)) :=
    of_decide_eq_true cert
  apply (memR84Indices _ _ _).mpr
  refine ⟨by omega, ?_⟩
  by_contra! late
  have hit := limit.2.resolve_left (by omega)
  have jm := increasing (cap i) j late (by omega)
  have km := increasing (cap i+1) k (by omega) kl
  unfold value at hit inside
  omega

private def digitPart (n : ℕ) (b : Bool) (xs : List ℕ) : List ℕ :=
  xs.filter (fun v => v.testBit n == b)

-- The absolute quotients in this proof are all below 2^30. At level zero
-- of our radix pass, a bucket may retain duplicate values.
private def radixOrder : ℕ → List ℕ → List ℕ
  | _, [] => []
  | _, [a] => [a]
  | 0, a::b::xs => a::b::xs
  | n+1, a::b::xs =>
    radixOrder n (digitPart n false (a::b::xs)) ++
    radixOrder n (digitPart n true (a::b::xs))

private theorem mem_radixOrder (n q : ℕ) (xs : List ℕ) :
    q ∈ radixOrder n xs ↔ q ∈ xs := by
  induction n generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a xs => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a xs => cases xs with
      | nil => rfl
      | cons b xs =>
        simp only [radixOrder,List.mem_append,ih,digitPart,List.mem_filter]
        cases q.testBit n <;> simp

private def adjacentUnique : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a::b::xs => if a=b then adjacentUnique (b::xs) else a::adjacentUnique (b::xs)

private theorem mem_adjacentUnique (q : ℕ) (xs : List ℕ) :
    q ∈ adjacentUnique xs ↔ q ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      by_cases eq : a=b
      · subst a
        simp only [adjacentUnique,if_true,ih,List.mem_cons]
        tauto
      · simp only [adjacentUnique,if_neg eq,List.mem_cons] at *
        tauto

private theorem aligned_mem (xs ys : List ℕ) (h : adjacentUnique (radixOrder 30 xs) = adjacentUnique (radixOrder 30 ys)) (q : ℕ) :
    q ∈ ys ↔ q ∈ xs := by
  have eq := congrArg (fun (zs : List ℕ) => q ∈ zs) h
  simpa only [mem_adjacentUnique,mem_radixOrder] using Iff.of_eq eq.symm


private def selectedSums : List ℕ := (r84Indices 7 15).flatMap (fun i =>
  (r84Indices (i+1) (cap i)).flatMap (fun j =>
    (r84Indices (lower i j) (upper i j)).map (value i j)))

private theorem selectedSums_mem (q : ℕ) :
    q ∈ selectedSums ↔ (620756992 ≤ q ∧ q < 629145600 ∧
      ∃ i j k : ℕ, 7 ≤ i ∧ i < 15 ∧ i < j ∧ j < k ∧ k < 132 ∧ value i j k = q) := by
  simp only [selectedSums,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨i,im,j,jm,k,km,rfl⟩
    have iBounds := (memR84Indices _ _ _).mp im
    have ji : i+1 ≤ j := ((memR84Indices _ _ _).mp jm).1
    have edges := pair_check i j (by omega) jm (row_check i iBounds.1 iBounds.2)
    have kk := (memR84Indices _ _ _).mp km
    have jk : j < k := by have h := edges.1.1; omega
    have ki : k < 132 := by have h := edges.2.2.1; omega
    have inside := (selected i j k (by omega) jk ki iBounds.1 iBounds.2 jm).mp km
    exact ⟨inside.1,inside.2,i,j,k,iBounds.1,iBounds.2,by omega,jk,ki,rfl⟩
  · rintro ⟨lo,hi,i,j,k,il,iu,ij,jk,kl,rfl⟩
    have jm := pair_admitted i j k ij jk kl il iu hi
    exact ⟨i,(memR84Indices _ _ _).mpr ⟨il,iu⟩,j,jm,k,(selected i j k ij jk kl il iu jm).mpr ⟨lo,hi⟩,rfl⟩

private def expected : List ℕ := (let d := fun n : ℕ => ((0xc170787c958787c954787cb50787cd48787cf38787cf34787d12c787d320787d31c787d518787d708787d704787d8f4787d8f0787d8ec787dadc787dad8787dad4787dad0787dacc787dcc8787dcc4787dcc0787dcbc787dcb8787dcb4787dcb0787 : ℕ) >>> (7*n)) &&& 127; (List.range 28).flatMap (fun t => (List.range (d (4*t+1)-d (4*t))).map (fun i => cost (i+d (4*t)) + cost (d (4*t+2)) + cost (d (4*t+3)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem arithmetic : adjacentUnique (radixOrder 30 selectedSums) = adjacentUnique (radixOrder 30 expected) := by decide +kernel

set_option maxRecDepth 20000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2]
  rw [decoded]
  intro q
  change q ∈ expected ↔ _
  exact (aligned_mem selectedSums expected arithmetic q).trans (selectedSums_mem q)

end R84BoundedShard
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := R84BoundedShard.result
