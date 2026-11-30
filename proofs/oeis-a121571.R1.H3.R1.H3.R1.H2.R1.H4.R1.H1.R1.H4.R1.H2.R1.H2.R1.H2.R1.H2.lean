import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace R84EndpointArithmetic
open Finset
open scoped Classical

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
private def bandRows : Array ℕ := #[
0x192032c5658ccd2d9a633d167a4d375ab1b5636ac8d7a5af535ea6bd4d7a9b3836706deadbd9b7b377b7002e005c013802710ee21dc4438887110e221c86b90e721ce439cc9b9937326e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x3240658acb199a5b34c67a2cf49a6eb5636ac6d591af4b5ea6bd4d7a9af536706ce0dbd5b7b36f66ef6e005c00b8027004e21dc43b8887110e221c44390d721ce439c8739937326e64dd0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480cb15963334b6698cf459e934dd6ac6d58dab235e96bd4d7a9af535ea6ce0d9c1b7ab6f66decddedc00b8017004e009c43b8877110e221c443888721ae439c87390e7326e64dcc9ba197432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0xc901962b2c66696cd319e8b3d269bad58dab1b5646bd2d7a9af535ea6bd4d9c1b3836f56decdbd9bbdb8017002e009c013887710ee221c4438887110e435c87390e721ce64dcc9b9937432e865d0cba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x192032c5658ccd2d9a633d167a4d375ab1b5636ac8d7a5af535ea6bd4d7a9b3836706deadbd9b7b377b7002e005c013802710ee21dc4438887110e221c86b90e721ce439cc9b9937326e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x3240658acb199a5b34c67a2cf49a6eb5636ac6d591af4b5ea6bd4d7a9af536706ce0dbd5b7b36f66ef6e005c00b8027004e21dc43b8887110e221c44390d721ce439c8739937326e64dd0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480cb15963334b6698cf459e934dd6ac6d58dab235e96bd4d7a9af535ea6ce0d9c1b7ab6f66decddedc00b8017004e009c43b8877110e221c443888721ae439c87390e7326e64dcc9ba197432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0xc901962b2c66696cd319e8b3d269bad58dab1b5646bd2d7a9af535ea6bd4d9c1b3836f56decdbd9bbdb8017002e009c013887710ee221c4438887110e435c87390e721ce64dcc9b9937432e865d0cba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x192032c5658ccd2d9a633d167a4d375ab1b5636ac8d7a5af535ea6bd4d7a9b3836706deadbd9b7b377b7002e005c013802710ee21dc4438887110e221c86b90e721ce439cc9b9937326e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x3240658acb199a5b34c67a2cf49a6eb5636ac6d591af4b5ea6bd4d7a9af536706ce0dbd5b7b36f66ef6e005c00b8027004e21dc43b8887110e221c44390d721ce439c8739937326e64dd0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480cb15963334b6698cf459e934dd6ac6d58dab235e96bd4d7a9af535ea6ce0d9c1b7ab6f66decddedc00b8017004e009c43b8877110e221c443888721ae439c87390e7326e64dcc9ba197432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0xc901962b2c66696cd319e8b3d269bad58dab1b5646bd2d7a9af535ea6bd4d9c1b3836f56decdbd9bbdb8017002e009c013887710ee221c4438887110e435c87390e721ce64dcc9b9937432e865d0cba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x192032c5658ccd2d9a633d167a4d375ab1b5636ac8d7a5af535ea6bd4d7a9b3836706deadbd9b7b377b7002e005c013802710ee21dc4438887110e221c86b90e721ce439cc9b9937326e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x3240658acb199a5b34c67a2cf49a6eb5636ac6d591af4b5ea6bd4d7a9af536706ce0dbd5b7b36f66ef6e005c00b8027004e21dc43b8887110e221c44390d721ce439c8739937326e64dd0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480cb15963334b6698cf459e934dd6ac6d58dab235e96bd4d7a9af535ea6ce0d9c1b7ab6f66decddedc00b8017004e009c43b8877110e221c443888721ae439c87390e7326e64dcc9ba197432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0xc901962b2c66696cd319e8b3d269bad58dab1b5646bd2d7a9af535ea6bd4d9c1b3836f56decdbd9bbdb8017002e009c013887710ee221c4438887110e435c87390e721ce64dcc9b9937432e865d0cba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x192032c5658ccd2d9a633d167a4d375ab1b5636ac8d7a5af535ea6bd4d7a9b3836706deadbd9b7b377b7002e005c013802710ee21dc4438887110e221c86b90e721ce439cc9b9937326e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x3240658acb199a5b34c67a2cf49a6eb5636ac6d591af4b5ea6bd4d7a9af536706ce0dbd5b7b36f66ef6e005c00b8027004e21dc43b8887110e221c44390d721ce439c8739937326e64dd0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480cb15963334b6698cf459e934dd6ac6d58dab235e96bd4d7a9af535ea6ce0d9c1b7ab6f66decddedc00b8017004e009c43b8877110e221c443888721ae439c87390e7326e64dcc9ba197432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0xc901962b2c66696cd319e8b3d269bad58dab1b5646bd2d7a9af535ea6bd4d9c1b3836f56decdbd9bbdb8017002e009c013887710ee221c4438887110e435c87390e721ce64dcc9b9937432e865d0cba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x192032c5658ccd2d9a633d167a4d375ab1b5636ac8d7a5af535ea6bd4d7a9b3836706deadbd9b7b377b7002e005c013802710ee21dc4438887110e221c86b90e721ce439cc9b9937326e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x3240658acb199a5b34c67a2cf49a6eb5636ac6d591af4b5ea6bd4d7a9af536706ce0dbd5b7b36f66ef6e005c00b8027004e21dc43b8887110e221c44390d721ce439c8739937326e64dd0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480cb15963334b6698cf459e934dd6ac6d58dab235e96bd4d7a9af535ea6ce0d9c1b7ab6f66decddedc00b8017004e009c43b8877110e221c443888721ae439c87390e7326e64dcc9ba197432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0xc901962b2c66696cd319e8b3d269bad58dab1b5646bd2d7a9af535ea6bd4d9c1b3836f56decdbd9bbdb8017002e009c013887710ee221c4438887110e435c87390e721ce64dcc9b9937432e865d0cba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x192032c5658ccd2d9a633d167a4d375ab1b5636ac8d7a5af535ea6bd4d7a9b3836706deadbd9b7b377b7002e005c013802710ee21dc4438887110e221c86b90e721ce439cc9b9937326e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x3240658acb199a5b34c67a2cf49a6eb5636ac6d591af4b5ea6bd4d7a9af536706ce0dbd5b7b36f66ef6e005c00b8027004e21dc43b8887110e221c44390d721ce439c8739937326e64dd0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480cb15963334b6698cf459e934dd6ac6d58dab235e96bd4d7a9af535ea6ce0d9c1b7ab6f66decddedc00b8017004e009c43b8877110e221c443888721ae439c87390e7326e64dcc9ba197432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0xc90192032c66696cd319e8b3d269bad589ab1b5646bd2d7a9af535ea6bd4d9c1b3836f56decdbd9bbdb8017002e009c013887710ee221c4438887110e435c86b90e721ce64dcc9b9937430e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x19203240658ccd2d9a633d167a4d375ab135636ac8d7a5af535ea6bd4d7a9b3836706deadbd9b7b377b7002e005c013802710ee21dc4438887110e221c86b90d721ce439cc9b9937326e861d0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x32406480cb199a5b34c67a2cf49a6eb5626ac6d591af4b5ea6bd4d7a9af536706ce0dbd5b7b36f66ef6e005c00b8027004e21dc43b8887110e221c44390d721ae439c8739937326e64dcc9ba197432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480c901963334b6698cf459e934dd6ac4d58dab235e96bd4d7a9af535ea6ce0d9c1b7ab6f66decddedc00b8017004e009c43b8877110e221c443888721ae435c87390e7326e64dcc9b9937432e865d0cba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0xc90192032c66696cd319e8b3d269bad589ab1b5646bd2d7a9af535ea6bd4d9c1b3836f56decdbd9bbdb8017002e009c013887710ee21dc4438887110e435c86b90d721ce64dcc9b9937326e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x19203240658ccd2d9a6334c67a4d375ab135636ac8d7a5af535ea6bd4d7a9b3836706deadbd9b7b377b7002e005c013802710ee21dc43b8887110e221c86b90d721ae439cc9b9937326e64dd0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x32406480cb199a5b34c6698cf49a6eb5626ac6d591af4b5ea6bd4d7a9af536706ce0dbd5b7b36f66ef6e005c00b8027004e21dc43b8877110e221c44390d721ae435c8739937326e64dcc9ba197432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480c901963334b6698cd319e934586ac4d58dab235e96bd4d7a9af535ea6ce0d9c1b7ab6f66decddedc00b8017004e009c013887710ee221c443888721ae435c86b90e7326e64dcc9b9937430e865d0cba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0xc90192032c66696cd319a633d268b0d375ab1b5646bd2d7a9af535ea6bd4d9c1b3836f56decdbd9bbdb8007002e009c013802710ee21dc43b8887110e435c86b90d721ce439cc9b9937326e861d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x19203240658ccd2d9a6334c67a4d161a6eb5636ac8d7a5af535ea6bd4d7a9b37b6706deadbd9b7b377b7000e005c0138027004e21dc43b8877110e221c86b90d721ae439c8739937326e64dcc9ba187432e865d0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x32406480cb199a5b34c6698cf49a2c34dd6ac4d591af4b5ea6bd4d7a9af5366f6ce0dbd5b7b36f66ef6ddedc00b8027004e009c43b887710ee221c44390d721ae435c86b90e7326e64dcc9b9937326e865d0cba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x6480c901963334b6698cd319e9345869bad589ab235e96bd4d7a9af535ea6cded9c1b7ab6f66decddedbbdb8017004e009c013887710ee21dc443888721ae435c86b90d721ce64dcc9b9937326e64dd0cba197432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a,
0xc90192032c56696cd319a633d268b0d375ab135636bd2d7a9af535ea6bd4d9bdb3836f56decdbd9bbdb77b7002e005c013802710ee21dc43b8887110e435c86b90d721ae439cc9b9937326e64dcc9ba187432e865d0cba197432e869d0d3a1a7434e869d0d3a1a,
0x19203240658acd2d9a6334c67a4d161a6eb5626ac6d7a5af535ea6bd4d7a9b37b6706ce0dbd9b7b36f66ef6e005c00b8027004e21dc43b8877110e221c86b90d721ae435c8739937326e64dcc9b9937430e865d0cba197432e865d0d3a1a7434e869d0d3a1a,
0x32406480cb15963334c6698cf49a2c34dd6ac4d58daf4b5ea6bd4d7a9af5366f6cded9c1b7ab6f66decddedc00b8017004e009c43b887710ee221c44390d721ae435c86b90e7326e64dcc9b9937326e64dd0cba197432e865d0cba197434e869d0d3a1a,
0x6480c901962b2c66698cd319e9345869bad375ab1b5646bd4d7a9af535ea6cded9bdb3836f56decdbd9bbdb8017002e009c013887710ee21dc443888721ae435c86b90d721ce64dcc9b9937326e64dcc9ba197432e865d0cba197432e865d0d3a1a,
0xc90192032c5658ccd319a633d268b0d375a6eb5636ac8d7a5af535ea6bd4d9bdb37b6706deadbd9b7b377b6ef6e005c0138027004e21dc43b8887110e221c86b90d721ae439c87390e7326e64dcc9b9937326e865d0cba197432e865d0cba19,
0x19203240658acb199a6334c67a2d161a2c34dd6ac6d591af4b5ea6bd4d7a9b37b66f6ce0dbd5b7b36f66ef6ddedc00b8017004e009c013887710ee221c4438887110e435c86b90e721ce439cc9b9937326e64dcc9ba197432e865d0cba19,
0x323f6480cb15963334c6698cf45a2c345869bad589ab235e96bd4d7a9af5366f6cded9c1b7ab6f56decddedbbdb8017002e009c013802710ee21dc4438887110e221c86b90d721ce439c8739937326e64dcc9b9937432e865d0cba19,
0x647ec901962b2c66698cd319e8b45868b0d375ab135646bd2d7a9af535ea6cded9bdb3836f56deadbd9bbdb77b7002e005c0138027004e21dc43b8887110e221c44390d721ae439c87390e721ce64dcc9b9937326e861d0cba19,
0xc8fd92032c5658ccd319a633d168b0d161a6eb5626ac8d7a5af535ea6bd4d7a9b37b6706deadbd5b7b36f66ef6e001c00b8027004e009c0138877110e221c4438887110e435c87390e721ce439c8739937326e64dcc9b993,
0x191fb240658acb199a6334c67a2d15da2c345869bad591af4b5e96bd4d7a9af5366f6ce0dbd5b7ab6f66decddedbbdb8017004e009c013802710ee21dc4438887110e221c86b90e721ce439c87390e7326e64dcc9b993,
0x323f6480c901962b34b6698cf45a2bb45868b0d375ab235e96bd2d7a9af535ea6cded9c1b7ab6f56decdbd9bbdb77b7002e009c0138027004e21dc43b8887110e221c44390d721ce439c87390e721ce439cc9b993,
0x647ec90192032c56696cd319e8b45768b0d161a6eb5646ac8d7a5af535ea6bd4d7a9b3836706deadbd9b7b36f66ef6e005c00b8027004e009c43b8877110e221c443888721ae435c86b90d721ce439c87390e,
0xc8fd9203240658acd2d9a6334c68aed161a2c34dd6ac6d591af4b5ea6bd4d7a9af5366f6ce0dbd5b7b36f66decddedc0038017004e009c013802710ee221c4438887110e435c86b90d721ae439c87390e,
0x32406480cb159a5b34c6698d15da2bb45868b0d58dab235e96bd4d7a9af535ea6cded9c1b3836f56decdbd9bbdb77b7002e009c0138027004e21dc4438887110e221c44390d721ae435c86b90d,
0x6480c901962b34b6696cd319e9345768b0d161ab1b5646ac8d7a5af535ea6bd4d9bdb3836706deadbd9b7b36f66ef6e005c00b8027004e009c43b8877110e221c443888721ae435c86b90d,
0xc9019203240658ccd2d9a633d268aed15da2c35636ac8d591af4b5ea6bd4d7a9b37b6706ce0dbd5b7b36f66decddedc00b8017004e009c013802710ee221c4438887110e221c86b90d,
0x192032406480cb199a5b34c67a4d15da2bb4586ac4d591ab235e96bd2d7a9af5366f6ce0d9c1b7ab6f56decdbd9bbdb8007002e005c0138027004e21dc43b8877110e221c443888,
0x32406480c901963334b6698cf49a2bb45768b0d375ab1b5646bd2d7a5af535ea6cded9c1b3836f56deadbd9b7b36f66ef6e005c00b8017004e009c43b887710ee221c443888,
0x6480c90192032c66696cd319e9345768aed161a6eb5636ac8d7a5af4b5ea6bd4d7a9b37b6706deadbd5b7b36f66decddedc00b8017002e009c013887710ee21dc43b888,
0xc9019203240658acb199a633d167a4d15da2bb4dd6ac6d591ab235e96bd4d7a9af5366f6ce0d9c1b7ab6f56decdbd9bbdb77b7002e005c0138027004e21dc43b887,
0x192032406480cb15963334b67a2cf459e9345768b0d375ab1b5646ac8d7a5af535ea6bd4d9bdb3836706ce0dbd5b7b36f66decddedbbdb8017002e009c013802,
0x323f6480c90192032c56696cd319e8b3d267a4d161a6eb5626ac8d591af4b5e96bd4d7a9b37b6706ce0d9c1b7ab6f56decdbd9bbdb77b7002e005c013802,
0x647ec9019203240658acd2d9a633d167a2cf49a2c34dd69bad58dab235e96bd2d7a9af535ea6cded9c1b3836f56deadbd9b7b36f66ef6e001c00b802,
0xc8fd92032406480cb159a5b34c67a2cf459e9345768b0d375ab1b5646bd2d7a5af535ea6bd4d9bdb3836706ce0dbd5b7b36f66decdbd9bbdb801,
0x18dcb2406480c90192032c66698cd319a633d167a4d161a2c34dd6ac4d591ab235ea6bd4d7a9af5366f6cded9c1b3836f56deadbd9b7b36f6,
0x647ec9019203240658acd319a6334c67a2cf49a2bb45869bad375ab235646bd2d7a9af535ea6bd4d9bdb3836706ce0dbd5b7ab6f5,
0xc6e591fb2406480cb159a5b34c6698cd319e8b3d268aed161a2c35636ac6d591af4b5ea6bd4d7a9af5366f6cded9c1b3836f5,
0x18dcb23f6480c901920334b6698cd319a633d167a4d15da2c34586ac4d58dab235e96bd4d7a9af535ea6cded9bdb383670,
0x3134647cc90192032406696cd2d9a6334c67a2cf499e9345768b0d375ab135646bd2d7a5af535ea6bd4d7a9b37b670,
0x6268c6e592032406480cb199a5b34b6698cd319e8b3d268aed15da6eb4dd6ac8d591af4b5ea6bd4d7a9af535ea,
0xc4d189a323f6480c901962b2c66696cd2d9a633d167a2cf499e9345868b0d58dab235646bd2d7a9af535ea,
0x189a3134647cc90192032c5658ccb199a5b34c6698cf459e933d268aed161a6eb5636ac8d591af4b5ea,
0x31336268c6e591fb2406480cb15962b2c66698cd319a633d167a2d15da2bb4586ac4d58dab235e9,
0x6266c4d189a323e6480c90192032c5658ccd2d9a6334c67a2cf459e9345768b0d375ab13564,
0x1899b1346372c90192032406480cb15963334c6698cd319a633d267a4d15da2c34dd,
0x30ae6268c4d191f32406480c90192032c56696cd2d9a6334c67a2cf459e93457,
0x615ac4cd89a31b96480c9019203240658acb199a5b34c6698cd319e8b3d2,
0x185731336268c90192032406480c901962b2c66696cd2d9a6334c,
0x30ad615ac4d18dcb23f6480c90192032406480cb15963334b,
0x604ec2b5899b1b9647cc8fd92032406480c901962b2c5,
0x1813b0ad6268c4d189a323e6480c9019203240,
0x2fa2615ac4d189a31346372c9019203240,
0x5f42c09d899b1346268c4d191f3240,
0xbe857d130ae6266c4d189a31b9,
0x2fa1615ac2b9899b133,
0x5e36be89813b0ad,
0x17d12fa2,
0x2fa1,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0]
private def caps : Array ℕ := #[95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,94,94,94,94,94,94,94,94,94,94,94,94,93,93,93,93,93,93,93,93,93,92,92,92,91,91,91,90,90,90,90,89,89,88,88,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132]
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
  decide (i+1 ≤ cap i ∧ (cap i ≥ 131 ∨ 637534208 ≤ value i (cap i) (cap i+1))) &&
  (r84Indices (i+1) (cap i)).all (fun j =>
    decide (cutOK (value i j) 629145600 (j+1) (lower i j) ∧
      cutOK (value i j) 637534208 (j+1) (upper i j)))

private theorem pair_check (i j : ℕ) (il : i < 132) (mem : j ∈ r84Indices (i+1) (cap i))
    (cert : rowOK i = true) :
    cutOK (value i j) 629145600 (j+1) (lower i j) ∧
      cutOK (value i j) 637534208 (j+1) (upper i j) := by
  have bits := (Bool.and_eq_true_iff.mp cert).2
  exact of_decide_eq_true (List.all_eq_true.mp bits j mem)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block00 : (r84Indices 0 4).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block01 : (r84Indices 4 8).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block02 : (r84Indices 8 12).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block03 : (r84Indices 12 16).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block04 : (r84Indices 16 20).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block05 : (r84Indices 20 24).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block06 : (r84Indices 24 28).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block07 : (r84Indices 28 32).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block08 : (r84Indices 32 36).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block09 : (r84Indices 36 40).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block10 : (r84Indices 40 44).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block11 : (r84Indices 44 48).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block12 : (r84Indices 48 52).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block13 : (r84Indices 52 56).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block14 : (r84Indices 56 60).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block15 : (r84Indices 60 64).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block16 : (r84Indices 64 68).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block17 : (r84Indices 68 72).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block18 : (r84Indices 72 76).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block19 : (r84Indices 76 80).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block20 : (r84Indices 80 84).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block21 : (r84Indices 84 88).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block22 : (r84Indices 88 92).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block23 : (r84Indices 92 96).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block24 : (r84Indices 96 100).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block25 : (r84Indices 100 104).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block26 : (r84Indices 104 108).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block27 : (r84Indices 108 112).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block28 : (r84Indices 112 116).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block29 : (r84Indices 116 120).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block30 : (r84Indices 120 124).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block31 : (r84Indices 124 128).all rowOK=true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def block32 : (r84Indices 128 132).all rowOK=true := by decide +kernel

private theorem row_check (i : ℕ) (limit : i<132) : rowOK i=true := by
  by_cases last : i<4
  · exact List.all_eq_true.mp block00 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<8
  · exact List.all_eq_true.mp block01 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<12
  · exact List.all_eq_true.mp block02 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<16
  · exact List.all_eq_true.mp block03 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<20
  · exact List.all_eq_true.mp block04 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<24
  · exact List.all_eq_true.mp block05 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<28
  · exact List.all_eq_true.mp block06 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<32
  · exact List.all_eq_true.mp block07 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<36
  · exact List.all_eq_true.mp block08 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<40
  · exact List.all_eq_true.mp block09 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<44
  · exact List.all_eq_true.mp block10 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<48
  · exact List.all_eq_true.mp block11 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<52
  · exact List.all_eq_true.mp block12 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<56
  · exact List.all_eq_true.mp block13 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<60
  · exact List.all_eq_true.mp block14 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<64
  · exact List.all_eq_true.mp block15 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<68
  · exact List.all_eq_true.mp block16 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<72
  · exact List.all_eq_true.mp block17 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<76
  · exact List.all_eq_true.mp block18 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<80
  · exact List.all_eq_true.mp block19 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<84
  · exact List.all_eq_true.mp block20 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<88
  · exact List.all_eq_true.mp block21 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<92
  · exact List.all_eq_true.mp block22 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<96
  · exact List.all_eq_true.mp block23 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<100
  · exact List.all_eq_true.mp block24 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<104
  · exact List.all_eq_true.mp block25 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<108
  · exact List.all_eq_true.mp block26 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<112
  · exact List.all_eq_true.mp block27 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<116
  · exact List.all_eq_true.mp block28 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<120
  · exact List.all_eq_true.mp block29 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<124
  · exact List.all_eq_true.mp block30 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  by_cases last : i<128
  · exact List.all_eq_true.mp block31 i ((memR84Indices _ _ _).mpr ⟨by omega,last⟩)
  exact List.all_eq_true.mp block32 i ((memR84Indices _ _ _).mpr ⟨by omega,limit⟩)




private theorem selected (i j k : ℕ) (orderI : i<j) (orderJ : j<k) (upperK : k<132)
    (jm : j ∈ r84Indices (i+1) (cap i)) :
    k∈r84Indices (lower i j) (upper i j) ↔ 629145600≤value i j k ∧ value i j k<637534208 := by
  have edges := pair_check i j (by omega) jm (row_check i (by omega))
  have mono : ∀ p q, p≤q → q<132 → value i j p≤value i j q := by
    intro p q order bound
    exact Nat.add_le_add_left (increasing p q order bound) _
  rw [memR84Indices,cut_iff _ _ _ _ k mono edges.1 (by omega) upperK]
  have right := cut_iff _ _ _ _ k mono edges.2 (by omega) upperK
  exact and_congr Iff.rfl (Iff.trans (by omega : k<upper i j ↔ ¬upper i j≤k)
    (right.not.trans (by omega : ¬637534208≤value i j k ↔ value i j k<637534208)))

private theorem pair_admitted (i j k : ℕ) (ij : i < j) (jk : j < k) (kl : k < 132)
    (inside : value i j k < 637534208) : j ∈ r84Indices (i+1) (cap i) := by
  have cert := (Bool.and_eq_true_iff.mp (row_check i (by omega))).1
  have limit : i+1 ≤ cap i ∧ (cap i ≥ 131 ∨ 637534208 ≤ value i (cap i) (cap i+1)) :=
    of_decide_eq_true cert
  apply (memR84Indices _ _ _).mpr
  refine ⟨by omega, ?_⟩
  by_contra! late
  have hit := limit.2.resolve_left (by omega)
  have jm := increasing (cap i) j late (by omega)
  have km := increasing (cap i+1) k (by omega) kl
  unfold value at hit inside
  omega

private def represented (q : ℕ) : Prop :=
  ∃ i j k : ℕ, i < j ∧ j < k ∧ k < 132 ∧ value i j k = q

private def selectedSums : List ℕ := (List.range 132).flatMap (fun i =>
  (r84Indices (i+1) (cap i)).flatMap (fun j =>
    (r84Indices (lower i j) (upper i j)).map (value i j)))

private theorem selectedSums_mem (q : ℕ) :
    q ∈ selectedSums ↔ (629145600 ≤ q ∧ q < 637534208 ∧ represented q) := by
  simp only [selectedSums,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,il,j,jm,k,km,rfl⟩
    have ji : i+1 ≤ j := (memR84Indices _ _ _ |>.mp jm).1
    have edges := pair_check i j il jm (row_check i il)
    have kk := (memR84Indices _ _ _).mp km
    have jk : j < k := by have h := edges.1.1; omega
    have ki : k < 132 := by have h := edges.2.2.1; omega
    have inside := (selected i j k (by omega) jk ki jm).mp km
    exact ⟨inside.1,inside.2,⟨i,j,k,by omega,jk,ki,rfl⟩⟩
  · rintro ⟨lo,hi,i,j,k,ij,jk,kl,rfl⟩
    have jm := pair_admitted i j k ij jk kl hi
    exact ⟨i,by omega,j,jm,k,(selected i j k ij jk kl jm).mpr ⟨lo,hi⟩,rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem support_count : tally 8 selectedSums = 1565 := by decide +kernel

set_option maxRecDepth 12000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2
  have count := relative_count represented selectedSums 629145600 8388608 1565 8387043
    selectedSums_mem ((tally_eq 8 selectedSums).symm.trans support_count) (by decide)
  refine (congrArg Finset.card ?_).trans count
  ext q
  simp only [mem_filter] <;> rfl

end R84EndpointArithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := R84EndpointArithmetic.result
