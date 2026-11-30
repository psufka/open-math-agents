import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
0xcd319a633d268b0d375ab235e96bd4d9bdb3836706ce0dbd9b7b377b7002e009c0138877110e435c86b90e7326e64dd0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d4fbaa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x19a6334c67a4d161a6eb5646bd2d7a9b37b6706ce0d9c1b7b36f66ef6e005c013802710ee221c86b90d721ce64dcc9ba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x334c6698cf49a2c34dd6ac8d7a5af5366f6ce0d9c1b3836f66decddedc00b8027004e21dc44390d721ae439cc9b9937432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x6698cd319e9345869bad591af4b5ea6cded9c1b3836706decdbd9bbdb8017004e009c43b888721ae435c8739937326e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0xcd319a633d268b0d375ab235e96bd4d9bdb3836706ce0dbd9b7b377b7002e009c0138877110e435c86b90e7326e64dd0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d4fbaa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x19a6334c67a4d161a6eb5646bd2d7a9b37b6706ce0d9c1b7b36f66ef6e005c013802710ee221c86b90d721ce64dcc9ba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x334c6698cf49a2c34dd6ac8d7a5af5366f6ce0d9c1b3836f66decddedc00b8027004e21dc44390d721ae439cc9b9937432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x6698cd319e9345869bad591af4b5ea6cded9c1b3836706decdbd9bbdb8017004e009c43b888721ae435c8739937326e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0xcd319a633d268b0d375ab235e96bd4d9bdb3836706ce0dbd9b7b377b7002e009c0138877110e435c86b90e7326e64dd0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d4fbaa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x19a6334c67a4d161a6eb5646bd2d7a9b37b6706ce0d9c1b7b36f66ef6e005c013802710ee221c86b90d721ce64dcc9ba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x334c6698cf49a2c34dd6ac8d7a5af5366f6ce0d9c1b3836f66decddedc00b8027004e21dc44390d721ae439cc9b9937432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x6698cd319e9345869bad591af4b5ea6cded9c1b3836706decdbd9bbdb8017004e009c43b888721ae435c8739937326e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0xcd319a633d268b0d375ab235e96bd4d9bdb3836706ce0dbd9b7b377b7002e009c0138877110e435c86b90e7326e64dd0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d4fbaa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x19a6334c67a4d161a6eb5646ac8d7a9b37b6706ce0d9c1b7b36f66ef6e005c013802710ee221c86b90d721ce64dcc9ba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x334c6698cf49a2c34dd6ac8d591af5366f6ce0d9c1b3836f66decddedc00b8027004e21dc44390d721ae439cc9b9937432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x6698cd319e9345869bad591ab235ea6cded9c1b3836706decdbd9bbdb8017004e009c43b888721ae435c8739937326e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0xcd319a633d268b0d375ab235646bd4d9bdb3836706ce0dbd9b7b377b7002e009c0138877110e435c86b90e7326e64dd0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d4fbaa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x19a6334c67a4d161a6eb5646ac8d7a9b37b6706ce0d9c1b7b36f66ef6e005c013802710ee221c86b90d721ce64dcc9ba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x334c6698cf49a2c34dd6ac8d591af5366f6ce0d9c1b3836f66decddedc00b8027004e21dc44390d721ae439cc9b9937432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x6698cd319e9345869bad591ab235ea6cded9c1b3836706decdbd9bbdb8017004e009c43b8887110e435c8739937326e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0xcd319a633d268b0d375ab235646bd4d9bdb3836706ce0dbd9b7b377b7002e009c0138877110e221c86b90e7326e64dd0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d4fbaa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x19a6334c67a4d161a6eb5646ac8d7a9b37b6706ce0d9c1b7b36f66ef6e005c013802710ee221c44390d721ce64dcc9ba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x334c6698cf49a2c34dd6ac8d591af5366f6ce0d9c1b3836f66decddedc00b8027004e21dc443888721ae439cc9b9937432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x6698cd319e9345869bad591ab235ea6cded9c1b3836706decdbd9bbdb8017004e009c43b8887110e435c8739937326e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0xcd319a633d268b0d375ab235646bd4d9bdb3836706ce0dbd9b7b377b7002e005c0138877110e221c86b90e7326e64dd0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d4fbaa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x19a6334c67a4d161a6eb5646ac8d7a9b37b6706ce0d9c1b7b36f66ef6e005c00b802710ee221c44390d721ce64dcc9ba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x334c6698cf49a2c34dd6ac8d591af5366f6ce0d9c1b3836f66decddedc00b8017004e21dc443888721ae439cc9b9937432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea7dd503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x6698cd319e9345869bad591ab235ea6cded9c1b3836706decdbd9bbdb8017002e009c43b8887110e435c8739937326e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd4fbaa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0xcd319a633d268b0d161ab235646bd4d9bdb3836706ce0dbd9b7b377b7002e005c0138877110e221c86b90e7326e64dd0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d4fba9f7540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x19a6334c67a4d161a2c35646ac8d7a9b37b6706ce0d9c1b7b36f66ef6e005c00b802710ee221c44390d721ce64dcc9ba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f753eea7dd503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x334c6698cf49a2c34586ac8d591af5366f6ce0d9c1b3836f66decddedc00b8017004e21dc443888721ae439cc9b9937432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea7dd4fbaa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x6698cd319e9345868b0d591ab235ea6cded9bdb3836706decdbd9bbdb8017002e009c43b8887110e435c8739937326e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd4fba9f7540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0xcd319a633d268b0d161ab235646bd4d9bdb37b6706ce0dbd9b7b377b7002e005c0138877110e221c86b90e7326e64dd0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d4fba9f753eea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x19a6334c67a4d15da2c35646ac8d7a9b37b66f6ce0d9c1b7b36f66ef6e005c00b8027004e221c44390d721ce64dcc9ba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f753eea7dd503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x334c6698cf49a2bb4586ac6d591af5366f6cded9c1b3836f66decddedc00b8017004e009c443888721ae439c8739937432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea7dd4fba9f7540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x6696cd319e9345768b0d58dab235ea6cded9bdb3836706decdbd9bbdb8017002e009c0138887110e435c87390e7326e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd4fba9f753eea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0xcd2d9a633d268aed161ab1b5646bd4d7a9b37b6706ce0dbd5b7b377b7002e005c0138027110e221c86b90e721ce64dd0c3a197434e869d0d3a1a7434e869d0d3a1a7434e869d4fba9f753eea7dd503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x19a5b34c67a4d15da2c35636ac8d7a9af5366f6ce0d9c1b7ab6f66ef6e005c00b8027004e221c44390d721ae439cc9b9937432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f753eea7dd4fbaa07540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x334b6698cf49a2bb4586ac6d591af535ea6cded9c1b3836f56decddedc00b8017004e009c4438887110e435c8739937326e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea7dd4fba9f7540ea81d503aa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x6696cd319e9345768b0d58dab235ea6bd4d9bdb37b6706deadbd9b7b38007002e009c0138887110e221c86b90e7326e64dd0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d4fba9f753eea7dd4fbaa07540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0xcd2d9a633d268aed161ab1b5646bd4d7a9b37b66f6ce0dbd5b7b36f67000e005c013802710ee221c44390d721ce64dcc9ba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f753eea7dd4fba9f7540ea81d503aa07540ea81d503aa07540ea81d503aa0,
0x19a5b34c67a4d15da2c35636ac8d7a9af5366f6cded9c1b7ab6f66decddedc00b8027004e21dc443888721ae439cc9b9937432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea7dd4fba9f753eea81d503aa07540ea81d503aa07540ea81d503aa0,
0x334b6698cf49a2bb4586ac6d591af535ea6cded9bdb3836f56decdbd9bbdb8017004e009c43b8887110e435c87390e7326e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd4fba9f753eea7dd503aa07540ea81d503aa07540ea81d503aa0,
0x6696cd2d9e8b45768b0d58dab235e96bd4d9bdb37b6706deadbd9b7b377b7000e009c0138877110e221c86b90e721ce64dd0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d4fba9f753eea7dd4fba9f7540ea81d503aa07540ea81d503aa0,
0xcd2d9a5b3d168aed161ab135646bd2d7a9af5366f6ce0dbd5b7b36f66ef6ddedc013802710ee221c44390d721ae439cc9b9937432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd4fba9f753eea7dd503aa07540ea81d503aa0,
0x19a5b34b67a2cf49a2bb5626ac6d7a5af535ea6cded9c1b7ab6f66decddedbbdb8027004e21dc443888721ae435c8739937326e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d4fba9f753eea7dd4fba9f7540ea81d503aa0,
0x334b6696cf459e9345769bad58daf4b5ea6bd4d9bdb37b6f56decdbd9bbdb77b7004e009c43b8887110e435c86b90e7326e64dd0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a753eea7dd4fba9f753eea81d503aa0,
0x658ccd2d9e8b3d268aed375ab1b5e96bd4d7a9b37b66f6ce0dbd5b7b377b6ef6e009c0138877110e221c86b90d721ce439cc9ba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd4fba9f753eea7dd503aa0,
0xcb199a5b3d167a4d15da6eb5636bd2d7a9af535ea6cded9c1b7ab6f66decddedc00b802710ee221c443888721ae435c8739937432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f753eea7dd4fba9f,
0x1963334b67a2cf49a2bb4dd6ac6d7a5af535ea6bd4d9bdb3836f56decdbd9bbdb8017004e009c4438887110e435c86b90e7326e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434ea7dd4fba9f,
0x32c6658ccd319e9345769bad58dab235ea6bd4d7a9b37b6706deadbd9b7b36f67002e005c0138877110e221c86b90d721ce64dcc9ba197432e865d0d3a1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a9f,
0x658ccb199a633d268aed161ab135646bd4d7a9af5366f6ce0dbd5b7ab6f66dece005c00b802710ee221c44390d721ae439c8739937432e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0xcb15963334c67a4cf49a2c34dd6ac8d7a9af535ea6bd4d9c1b7ab6f56decdbd9c00b8017004e21dc43b8887110e435c86b90e7326e64dd0cba197434e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x1962b2c66698cf459e9345869bad591af535ea6bd4d7a9b3836706deadbd9b7b377b7002e009c43b8877110e221c86b90d721ce64dcc9ba197432e869d0d3a1a7434e869d0d3a1a7434e869d0d3a1a,
0x32c5658ccd319e8b3d268b0d375ab235ea6bd4d7a9af536706ce0dbd5b7b36f66ef6e005c013887710ee221c443888721ae439cc9b9937430e865d0cba1a7434e869d0d3a1a7434e869d0d3a1a,
0x658acb159a633d167a4d161a6eb5646bd4d7a9af535ea6cded9c1b7ab6f66decddedbbdb8027004e21dc4438887110e435c86b90e7326e64dcc9ba197434e869d0d3a1a7434e869d0d3a1a,
0xcb15962b34c67a2cf49a2c34586ac6d7a9af535ea6bd4d9bdb3836f56decdbd9bbdb77b7004e009c43b8887110e221c86b90d721ce64dcc9b9937432e869d0d3a1a7434e869d0d3a1a,
0x1962b2c56698cf459e9345868b0d58daf535ea6bd4d7a9b37b6706ce0dbd5b7b377b6ef6e009c0138877110e221c44390d721ae439cc9b9937326e865d0cba1a7434e869d0d3a1a,
0x658acd319a633d168aed161ab1b5e96bd4d7a9af5366f6ce0d9c1b7ab6f56decddedc00b8027004e21dc4438887110e435c86b90e721ce64dd0c3a197434e869d0d3a1a,
0xc9019a5b34c6698cf49a2bb4dd6ac8d7a5af535ea6bd4d9bdb3836706deadbd9b7b377b7002e009c013887710ee221c44390d721ae439c8739937326e865d0cba1a,
0x1920334b6698cd319e9345769bad591af4b5e96bd4d7a9b37b66f6ce0d9c1b7b36f66ef6e005c013802710ee21dc4438887110e435c86b90e721ce64dd0cba19,
0x32406696cd319a633d268aed375ab235e96bd2d7a9af5366f6cded9c1b3836f66decddedc00b8027004e21dc43b8887110e221c86b90d721ae439cc9ba19,
0x6480cd2d9a6334c67a4d15da2c35646bd2d7a5af535ea6bd4d9bdb3836706deadbd9bbdb8017002e009c013887710ee221c44390d721ae435c873993,
0xc901963334b6698cf459e934576ac6d591ab235e96bd4d7a9af5366f6cdedbd5b7ab6f66ef6ddedc00b8027004e009c43b8887110e221c44390d,
0x192032c56696cd319a633d168aed589ab1b5646ac8d7a9af535ea6cded9bdb3836706decdbd9bbdb8017004e009c013887710ee221c443888,
0x32406480cb199a5b34c67a2cf49a6eb5626ac6d591af4b5ea6bd4d7a9af536706ce0dbd5b7b36f66ef6e005c00b8027004e21dc43b887,
0x6480c901963334b6698cd319e934586ac4d58dab235e96bd4d7a9af535ea6ce0d9c1b7ab6f66decddedc0038017004e009c013887,
0xc90192032c56696cd319a633d268b0d375ab135636bd2d7a9af535ea6bd4d9bdb3836706decdbd9b7b377b7002e005c013802,
0x191fb240658acb199a6334c67a2d161a2c34dd6ac6d591af4b5ea6bd4d7a9b37b66f6ce0dbd5b7ab6f66ef6ddedc00b801,
0x323f6480c901962b34b6698cf45a2bb45868b0d375ab235646bd2d7a9af535ea6bd4d9c1b3836f56decdbd9b7b377b,
0xc90192032c56696cd2d9a633d268aed161a2c35636ac8d591af4b5ea6bd4d7a9b37b6706ce0dbd5b7b36f6,
0x192032406480cb199a5b34c67a4d15da2bb45869bad58dab235e96bd2d7a9af535ea6cded9c1b3836f5,
0x32406480c901962b2c66698cf459e933d268aed375ab1b5646ac8d7a5af535ea6bd4d9bdb383670,
0x6480c90192032c5658ccd319e8b3d167a4d15da2c34dd6ac6d591ab235e96bd4d7a9af5366f,
0xc8f992032406480cb159a5b34c67a2cf459e9345768b0d375ab1b5636bd2d7a5af535ea,
0x18dcb2406480c90192032c66698cd319a633d168aed161a2c34dd6ac4d591ab235ea,
0x647cc9019203240658acd319a6334c6698cf49a2bb45768b0d161ab1b563,
0xc4d18dcb2406480c901963334b6696cd319a633d167a4d15da2bb4dd,
0x189a31b96480c90192032c66696cd2d9a6334c67a2cf49a2bb457,
0x31336268c6e591fb2406480cb15962b2c66698cd319a633d1,
0x6266c4d18dcb23f6480c901962b2c5658ccd2d9a6334c,
0x1899b1346372c90192032406480cb15963334b,
0x30ae6268c4d191fb2406480c90192032c6,
0x615ac4cd89a31b96480c9019203240,
0x1856b1336268c8fd9203240,
0x3027615ac4d18dcb23f,
0x604ec2b5899b134,
0x1813b0ae,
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
0x0]
private def caps : Array ℕ := #[96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,95,95,95,95,95,95,95,95,95,95,95,95,94,94,94,94,94,94,93,93,93,93,93,92,92,92,91,91,91,90,90,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132]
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
  decide (i+1 ≤ cap i ∧ (cap i ≥ 131 ∨ 696254464 ≤ value i (cap i) (cap i+1))) &&
  (r84Indices (i+1) (cap i)).all (fun j =>
    decide (cutOK (value i j) 687865856 (j+1) (lower i j) ∧
      cutOK (value i j) 696254464 (j+1) (upper i j)))

private theorem pair_check (i j : ℕ) (il : i < 132) (mem : j ∈ r84Indices (i+1) (cap i))
    (cert : rowOK i = true) :
    cutOK (value i j) 687865856 (j+1) (lower i j) ∧
      cutOK (value i j) 696254464 (j+1) (upper i j) := by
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
    k∈r84Indices (lower i j) (upper i j) ↔ 687865856≤value i j k ∧ value i j k<696254464 := by
  have edges := pair_check i j (by omega) jm (row_check i (by omega))
  have mono : ∀ p q, p≤q → q<132 → value i j p≤value i j q := by
    intro p q order bound
    exact Nat.add_le_add_left (increasing p q order bound) _
  rw [memR84Indices,cut_iff _ _ _ _ k mono edges.1 (by omega) upperK]
  have right := cut_iff _ _ _ _ k mono edges.2 (by omega) upperK
  exact and_congr Iff.rfl (Iff.trans (by omega : k<upper i j ↔ ¬upper i j≤k)
    (right.not.trans (by omega : ¬696254464≤value i j k ↔ value i j k<696254464)))

private theorem pair_admitted (i j k : ℕ) (ij : i < j) (jk : j < k) (kl : k < 132)
    (inside : value i j k < 696254464) : j ∈ r84Indices (i+1) (cap i) := by
  have cert := (Bool.and_eq_true_iff.mp (row_check i (by omega))).1
  have limit : i+1 ≤ cap i ∧ (cap i ≥ 131 ∨ 696254464 ≤ value i (cap i) (cap i+1)) :=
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
    q ∈ selectedSums ↔ (687865856 ≤ q ∧ q < 696254464 ∧ represented q) := by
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
private theorem support_count : tally 8 selectedSums = 1096 := by decide +kernel

set_option maxRecDepth 12000 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2
  have count := relative_count represented selectedSums 687865856 8388608 1096 8387512
    selectedSums_mem ((tally_eq 8 selectedSums).symm.trans support_count) (by decide)
  refine (congrArg Finset.card ?_).trans count
  ext q
  simp only [mem_filter] <;> rfl

end R84EndpointArithmetic

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := R84EndpointArithmetic.result
