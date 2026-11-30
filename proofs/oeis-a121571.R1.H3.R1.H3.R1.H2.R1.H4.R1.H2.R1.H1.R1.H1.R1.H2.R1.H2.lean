import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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

private def cost : ℕ → ℕ := (fun i : ℕ => ((#[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761] : Array ℕ)[i]?.getD 0)^4/240)
private def bandRows : Array ℕ := #[
0x34586ac6d7a9b37b6f66ef6e005c0138877110e64dd0cba197434e869d0d3a1a7434ea7dd503aa07540ea81d503b257756eeaddd63bac7862f0c9e193c327864f0c9e5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87970f4f5e9ebd3d7a7af4f5e9ebd3e7a7cf70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x68b0d58daf5366f6decddedc00b802710ee221cc9ba197432e869d0d3a1a7434e869d4fbaa07540ea81d503aa0764aeeaddd5bbac7758f0c5e193c327864f0c9e193cb7796ef2e1e5c3cb87970f2e1e5c3cb87970f2e1e9ebd3d7a7af4f5e9ebd3d7a7cf4f9ee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0xd161ab1b5ea6cdedbd9bbdb8017004e21dc4439937432e865d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ec95dd5bbab7758eeb1e18bc327864f0c9e193c32796ef2dde5c3cb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d7a7af4f9e9f3dc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x1a2c35636bd4d9bdb7b377b7002e009c43b8887326e865d0cba1a7434e869d0d3a1a753eea81d503aa07540ea81d92bbab7756eeb1dd63c317864f0c9e193c327864f2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3cb87a7af4f5e9ebd3d7a7af4f5e9f3d3e7b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x34586ac6d7a9b37b6f66ef6e005c0138877110e64dd0cba197434e869d0d3a1a7434ea7dd503aa07540ea81d503b257756eeaddd63bac7862f0c9e193c327864f0c9e5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87970f4f5e9ebd3d7a7af4f5e9ebd3e7a7cf70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x68b0d58daf5366f6decddedc00b802710ee221cc9ba197432e869d0d3a1a7434e869d4fbaa07540ea81d503aa0764aeeaddd5bbac7758f0c5e193c327864f0c9e193cb7796ef2e1e5c3cb87970f2e1e5c3cb87970f2e1e9ebd3d7a7af4f5e9ebd3d7a7cf4f9ee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0xd161ab1b5ea6cdedbd9bbdb8017004e21dc4439937432e865d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ec95dd5bbab7758eeb1e18bc327864f0c9e193c32796ef2dde5c3cb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d7a7af4f9e9f3dc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x1a2c35636bd4d9bdb7b377b7002e009c43b8887326e865d0cba1a7434e869d0d3a1a753eea81d503aa07540ea81d92bbab7756eeb1dd63c317864f0c9e193c327864f2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3cb87a7af4f5e9ebd3d7a7af4f5e9f3d3e7b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x34586ac6d7a9b37b6f66ef6e005c0138877110e64dd0cba197434e869d0d3a1a7434ea7dd503aa07540ea81d503b257756eeaddd63bac7862f0c9e193c327864f0c9e5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87970f4f5e9ebd3d7a7af4f5e9ebd3e7a7cf70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x68b0d58daf5366f6decddedc00b802710ee221cc9ba197432e869d0d3a1a7434e869d4fbaa07540ea81d503aa0764aeeaddd5bbac7758f0c5e193c327864f0c9e193cb7796ef2e1e5c3cb87970f2e1e5c3cb87970f2e1e9ebd3d7a7af4f5e9ebd3d7a7cf4f9ee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0xd161ab1b5ea6cdedbd9bbdb8017004e21dc4439937432e865d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ec95dd5bbab7758eeb1e18bc327864f0c9e193c32796ef2dde5c3cb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d7a7af4f9e9f3dc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x1a2c35636bd4d9bdb7b377b7002e009c43b8887326e865d0cba1a7434e869d0d3a1a753eea81d503aa07540ea81d92bbab7756eeb1dd63c317864f0c9e193c327864f2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3cb87a7af4f5e9ebd3d7a7af4f5e9f3d3e7b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x34586ac6d7a9b37b6f66ef6e005c0138877110e64dd0cba197434e869d0d3a1a7434ea7dd503aa07540ea81d503b257756eeaddd63bac7862f0c9e193c327864f0c9e5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87970f4f5e9ebd3d7a7af4f5e9ebd3d7a7cf70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x68b0d58daf5366f6decddedc00b802710ee221cc9ba197432e869d0d3a1a7434e869d4fbaa07540ea81d503aa0764aeeaddd5bbac7758f0c5e193c327864f0c9e193cb7796ef2e1e5c3cb87970f2e1e5c3cb87970f2e1e9ebd3d7a7af4f5e9ebd3d7a7af4f9ee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f711ee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0xd161ab1b5ea6cdedbd9bbdb8017004e21dc4439937432e865d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ec95dd5bbab7758eeb1e18bc327864f0c9e193c32796ef2dde5c3cb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d7a7af4f5e9f3dc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee23dc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x1a2c35636bd4d9bdb7b377b7002e009c43b8887326e865d0cba1a7434e869d0d3a1a753eea81d503aa07540ea81d92bbab7756eeb1dd63c317864f0c9e193c327864f2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3cb87a7af4f5e9ebd3d7a7af4f5e9ebd3e7b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc47b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x34586ac6d7a9b37b6f66ef6e005c0138877110e64dd0cba197434e869d0d3a1a7434ea7dd503aa07540ea81d503b257756eeaddd63bac7862f0c9e193c327864f0c9e5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87970f4f5e9ebd3d7a7af4f5e9ebd3d7a7cf70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b88f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0x68b0d58daf5366f6decddedc00b802710ee221cc9ba197432e869d0d3a1a7434e869d4fbaa07540ea81d503aa0764aeeaddd5bbac7758f0c5e193c327864f0c9e193cb7796ef2e1e5c3cb87970f2e1e5c3cb87970f2e1e9ebd3d7a7af4f5e9ebd3d7a7af4f9ee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f711ee23dc47b88f711ee23dc47b88f711ee23dc4,
0xd161ab1b5ea6cdedbd9bbdb8017004e21dc4439937432e865d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ec95dd5bbab7758eeb1e18bc327864f0c9e193c32796ef2dde5c3cb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d7a7af4f5e9f3dc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee23dc47b88f711ee23dc47b88f711ee23dc4,
0x1a2c35636bd4d9bdb7b377b7002e009c43b8887326e865d0cba1a7434e869d0d3a1a753eea81d503aa07540ea81d92bbab7756eeb1dd63c317864f0c9e193c327864f2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3cb87a7af4f5e9ebd3d7a7af4f5e9ebd3e7b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc47b88f711ee23dc47b88f711ee23dc4,
0x34586ac6d7a9b37b6f66ef6e005c0138877110e64dd0cba197434e869d0d3a1a7434ea7dd503aa07540ea81d503b257756eeaddd63bac7862f0c9e193c327864f0c9e5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87970f4f5e9ebd3d7a7af4f5e9ebd3d7a7cf70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b88f711ee23dc47b88f711ee23dc4,
0x68b0d58daf5366f6decddedc00b802710ee221cc9ba197432e869d0d3a1a7434e869d4fbaa07540ea81d503aa0764aeeaddd5bbac7758f0c5e193c327864f0c9e193cb7796ef2dde5c3cb87970f2e1e5c3cb87970f2e1e9ebd3d7a7af4f5e9ebd3d7a7af4f9ee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee23dc47b88f711ee23dc4,
0xd161ab1b5ea6cdedbd9bbdb8017004e21dc4439937432e865d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ec95dd5bbab7758eeb1e18bc327864f0c9e193c32796ef2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d7a7af4f5e9f3dc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b88f711ee23dc4,
0x1a2c35636bd4d9bdb7b377b7002e009c43b8887326e865d0cba1a7434e869d0d3a1a753eea81d503aa07540ea81d92bbab7756eeb1dd63c317864f0c9e193c327864f2dde5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87a7af4f5e9ebd3d7a7af4f5e9ebd3e7b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f711ee23dc4,
0x34586ac6d7a9b37b6f66ef6e005c0138877110e64dd0cba197434e869d0d3a1a7434ea7dd503aa07540ea81d503b257756eeaddd63bac7862f0c9e193c327864f0c9e5bbcb7796ef2e1e5c3cb87970f2e1e5c3cb87970f4f5e9ebd3d7a7af4f5e9ebd3d7a7cf70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee23dc4,
0x68b0d58daf5366f6decddedc00b802710ee221cc9ba197432e869d0d3a1a7434e869d4fbaa07540ea81d503aa0764aeeaddd5bbac7758f0c5e193c327864f0c9e193cb7796ef2dde5c3cb87970f2e1e5c3cb87970f2e1e9ebd3d7a7af4f5e9ebd3d7a7af4f9ee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc4,
0xd161ab1b5ea6cdedbd9bbdb8017004e21dc4439937432e865d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ec95dd5bbab7758eeb1e18bc327864f0c9e193c32796ef2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d7a7af4f5e9f3dc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc3,
0x1a2c35636bd4d9bdb7b377b7002e009c43b8887326e865d0cba1a7434e869d0d3a1a7434ea81d503aa07540ea81d92bbab7756eeb1dd63c317864f0c9e193c327864f2dde5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87a7af4f5e9ebd3d7a7af4f5e9ebd3d7b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc3,
0x34586ac6d7a9b37b6f66ef6e005c0138877110e64dd0cba197434e869d0d3a1a7434e869d503aa07540ea81d503b257756eeaddd63bac7862f0c9e193c327864f0c9e5bbcb7796ef2e1e5c3cb87970f2e1e5c3cb87970f4f5e9ebd3d7a7af4f5e9ebd3d7a7af70dee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc3,
0x68b0d58daf5366f6decddedc00b802710ee221cc9ba197432e869d0d3a1a7434e869d0d3aa07540ea81d503aa0764aeeaddd5bbac7758f0c5e193c327864f0c9e193cb7796ef2dde5c3cb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d7a7af4f5ee1bdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc3,
0xd161ab1b5ea6cdedbd9bbdb8017004e21dc4439937432e865d0d3a1a7434e869d0d3a1a7540ea81d503aa07540ec95dd5bbab7758eeb1e18bc327864f0c9e193c32796ef2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3cb87a7af4f5e9ebd3d7a7af4f5e9ebdc37b86f70dee1bdc37b86f70dee1bdc37b86f70dee1bdc3,
0x1a2c35636bd4d9bdb7ab77b7002e009c43b8887326e861d0cba1a7434e869d0d3a1a7434ea81d503aa07540ea81d92bbab7756eeb1dd63c317864f0c9e193c327864f2dde5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87970f4f5e9ebd3d7a7af4f5e9ebd3d7a7cf70dee1bdc37b86f70dee1bdc37b86f70dee1bdc3,
0x34586ac6d7a9b37b6f56ef6e005c0138877110e64dcc9ba197434e869d0d3a1a7434e869d503aa07540ea81d503b257756eeaddd63bac7862f0c5e193c327864f0c9e5bbcb7796ef2e1e5c3cb87970f2e1e5c3cb87970f2e1e9ebd3d7a7af4f5e9ebd3d7a7af4f9ee1bdc37b86f70dee1bdc37b86f70dee1bdc3,
0x68b0d58daf5366f6deadbd9c003802710ee221cc9b9937432e869d0d3a1a7434e869d0d3aa07540ea81d503aa0764aeeaddd5bbac7758f0c5e18bc327864f0c9e193cb7796ef2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d7a7af4f5e9f3dc37b86f70dee1bdc37b86f70dee1bdc3,
0xd161ab1b5ea6cdedbd5b7b38007004e21dc4439937326e865d0d3a1a7434e869d0d3a1a7540ea81d503aa07540ec95dd5bbab7758eeb1e18bc317864f0c9e193c32796ef2dde5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87970f4f5e9ebd3d7a7af4f5e9ebd3d7b86f70dee1bdc37b86f70dee1bdc3,
0x1a2c35626bd4d9bdb7ab6f67000e009c43b8887326e64dd0cba1a7434e869d0d3a1a7434ea81d503aa07540ea81d92bbab7756eeb1dd63c317862f0c9e193c327864f2dde5bbcb7796ef2e1e5c3cb87970f2e1e5c3cb87970f2e1e9ebd3d7a7af4f5e9ebd3d7a7af70dee1bdc37b86f70dee1bdc3,
0x34586ac4d7a9af536f56decddedc0138877110e439cc9ba197432e869d0d3a1a7434e869d503aa07540ea81d503b25764ceeaddd63bac7862f0c5e193c327864f0c9e5bbcb7796ef2dde5c3cb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d7a7af4f5e9f3d3e7b86f70dee1bdc3,
0x68b0d589af535ea6deadbd9bbdb802710ee221c8739937432e865d0d3a1a7434e869d0d3aa07540ea81d503aa0764aec95dd5bbab7758f0c5e18bc327864f0c9e193cb7796ef2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3cb87a7af4f5e9ebd3d7a7af4f5e9ebd3e7a7cf4f9ee1bdc3,
0xd161ab135ea6bd4dbd5b7b377b7004e21dc44390e7326e865d0cba1a7434e869d0d3a1a7540ea81d503aa07540ec95d92bbab7756eeb1e18bc317864f0c9e193c32796ef2dde5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87970f4f5e9ebd3d7a7af4f5e9ebd3d7a7cf4f9e9f3d3e,
0x1a2bb4dd6bd4d7a9b7ab6f66ef6e009c013888721ce64dcc9ba197434e869d0d3a1a7434ea7dd503aa07540ea81d92bb257756eeaddd63c317862f0c5e193c327864f2dde5bbcb7796ef2e1e5c3cb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d7a7af4f5e9ebd3d,
0x345769bad7a9af536f56decddedc0138027110e439cc9b9937432e869d0d3a1a7434e869d4fbaa07540ea81d503b25764aeeaddd5bbac7862f0c5e18bc327864f0c9e193cb7796ef2dde5c3cb87970f2e1e5c3cb87970f2e1e5c3cb87a7af4f5e9ebd3d7a7af4f5e9ebd3d,
0x68aed375af535ea6deadbd9bbdb8027004e221c8739937326e865d0d3a1a7434e869d0d3a9f7540ea81d503aa0764aec95dd5bbab7758eeb1e18bc317864f0c9e193c32796ef2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3cb87970f2e1e9ebd3d7a7af4f5e9ebd3d,
0xd15da6eb5ea6bd4dbd5b7b377b7004e009c44390e7326e64dd0cba1a7434e869d0d3a1a753eea81d503aa07540ea81d92bbab7756eeb1dd63c317862f0c5e193c327864f2dde5bbcb77970f2e1e5c3cb87970f2e1e5c3cb87970f2e1e5c3d3d7a7af4f5e9ebd3d,
0x1a2bb4dd6bd4d7a9b7ab6f66ef6e009c013888721ce64dcc9ba197434e869d0d3a1a7434ea7dd4fbaa07540ea81d503b25764aeeaddd63bac7862f0c5e18bc327864f0c9e193cb7796ef2e1e5c3cb87970f2e1e5c3cb87970f2e1e5c3cb87970f2e1e9ebd3d,
0x345769bad7a9af536f56decddedc0138027110e439c8739937432e869d0d3a1a7434e869d4fba9f7540ea81d503aa0764aec95dd5bbab7758f0c5e18bc317864f0c9e193c327864f2dde5bbcb87970f2e1e5c3cb87970f2e1e5c3cb87970f2e1e5c3cb8,
0x68aed375af535ea6ce0dbd9b7b38027004e221c86b90e7326e865d0d3a1a7434e869d0d3a9f753eea81d503aa07540ec95d92bbab7756eeb1dd63c317862f0c9e193c327864f0c9e193cb77970f2e1e5c3cb87970f2e1e5c3cb87970f2e1e5c3cb8,
0xd15da6eb5ea6bd4d9c1b7b36f67002e009c44390d721ce64dd0c3a1a7434e869d0d3a1a753eea7dd503aa07540ea81d92bb257756eeaddd63bac7862f0c5e193c327864f0c9e193c32796ef2e1e5c3cb87970f2e1e5c3cb87970f2e1e5c3cb8,
0x1a2bb4586bd4d7a9b3836f66dece005c013887721ae439cc9b9937434e869d0d3a1a7434ea7dd4fbaa07540ea81d503aa0764aeeaddd5bbac7758f0c5e18bc327864f0c9e193c327864f2dde5c3cb87970f2e1e5c3cb87970f2e1e5c3cb8,
0x345768b0d7a9af536706decdbd9c00b802710ee435c87390e7326e869d0d3a1a7434e869d4fba9f7540ea81d503aa07540ec95d92bbab7758eeb1dd63c317862f0c9e193c327864f0c9e5bbcb7796ef2e1e5c3cb87970f2e1e5c3cb8,
0x67a4d161af535ea6ce0dbd9b7b38017004e21dc86b90e721ce64dd0d3a1a7434e869d0d3a1a753eea81d503aa07540ea81d92bb257756eeb1dd63bac7862f0c5e193c327864f0c9e193cb7796ef2dde5c3cb87970f2e1e5c3cb8,
0xcf49a2c35ea6bd4d9c1b7ab6f67002e009c43b90d721ce439cc9ba197434e869d0d3a1a7434e869d503aa07540ea81d503aa0764aeeaddd5bbac7758eeb1e18bc327864f0c9e193c32796ef2dde5bbcb77970f2e1e5c3cb8,
0x19e934586bd4d7a9b3836f56dece005c013887721ae435c8739937432e869d0d3a1a7434e869d0d3aa07540ea81d503aa07540ec95d92bbab7758eeb1dd63c317862f0c9e193c327864f0c9e5bbcb7796ef2dde5bbcb8,
0x33d268b0d7a9af536706deadbd9bbdb801710ee221c86b90e721ce865d0d3a1a7434e869d0d3a1a753eea81d503aa07540ea81d92bb257756eeb1dd63bac7862f0c5e193c327864f0c9e193cb7796ef2dde5bbcb7,
0x67a4d15daf535ea6ce0dbd5b7b377b7002e009c44390d721ae439d0cba1a7434e869d0d3a1a7434ea7dd503aa07540ea81d503aa0764aeeaddd5bbac7758eeb1e18bc327864f0c9e193c327864f0c9e5bbcb7,
0xcf49a2bb5ea6bd4d9c1b7ab6f66ef6e005c013888721ae435c873a197434e869d0d3a1a7434e869d4fbaa07540ea81d503aa07540ec95dd5bbab7758eeb1dd63c317864f0c9e193c327864f0c9e193cb7,
0x19e8b4576bd2d7a9b37b6706deaddedc00b8027110e435c86b90e7326e869d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ea81d92bb257756eeaddd5bbac7862f0c9e193c327864f0c9e193c32,
0x33d168aed7a5af5366f6ce0dbd5bbdb8017004e221c44390d721ce64dd0cba1a7434e869d0d3a1a753eea81d503aa07540ea81d503b25764aeeaddd5bbab7758eeb1e18bc327864f0c9e193c32,
0x67a2d15daf4b5ea6cded9c1b7ab77b7000e009c443888721ae439cc9ba197434e869d0d3a1a7434ea7dd503aa07540ea81d503aa07540ec95dd5bbab7756eeb1dd63c317864f0c9e193c32,
0xcf459e935e96bd2d9bdb3836f56decddedc0138887110e221c86b9937432e865d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ea81d92bb257756eeaddd63bac7862f0c5e18bc31,
0x33d26ac8d591af5366f6ce0dbd9b7b3801710ee221c443888721ce64dd0cba1a7434e869d0d3a1a753eea7dd503aa07540ea81d503aa0764aec95d92bbab7756eeb1dd63bac,
0x67a2d591ab235ea6cded9c1b7b36f67002e21dc4438887110e439cc9b9937432e869d0d3a1a7434e869d4fbaa07540ea81d503aa07540ea81d92bb257756eeaddd63bac,
0xcf45ab235646bd4d9bdb3836f56dece005c43b8877110e221c86b9937326e865d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ea81d503b25764aec95dd5bbac,
0x19e8b5646ac8d7a9b37b6706deadbd9c003802710ee221c44390d721ce64dd0cba197434e869d0d3a1a7434ea7dd503aa07540ea81d503aa07540ea81d92bbab,
0x334c6ac4d58daf535ea6cded9c1b7ab6f67004e009c43b8877110e435c8739937326e869d0d3a1a7434e869d0d3a9f7540ea81d503aa07540ea81d503aa0,
0x6698d375ab135ea6bd4d7a9b3836f56dece009c013802710ee221c86b90e7326e64dd0d3a1a7434e869d0d3a1a753eea7dd503aa07540ea81d503aa0,
0xcd31a2c34dd6bd2d7a9af5366f6ce0dbd9c00b8027004e009c443888721ae439c873a197432e869d0d3a1a7434e869d0d3a9f7540ea81d503aa0,
0x19a6345868b0d7a5af535ea6cded9c1b7b38017004e009c0138887110e435c87390e7432e865d0d3a1a7434e869d0d3a1a753eea7dd503aa0,
0x334c68b0d161ab235ea6bd4d9bdb3836f56ef6e005c013802710ee221c44390d721ce64dd0c3a1a7434e869d0d3a1a7434e869d4fbaa0,
0x6696d15da2c35646bd2d7a9af5366f6deaddedc0038017004e21dc443888721ae435cc9b9937432e869d0d3a1a7434e869d0d3a1a,
0x19e934576ac6d7a5af535ea6cded9c1b7b377b6ef6e005c0138877110e221c44390e721ce865d0d3a1a7434e869d0d3a1a,
0x33d267a4d589ab235e96bd4d7a9b3836f66decddedbbdb8027004e21dc443888721ae435cc9ba197434e869d0d3a1a,
0x67a2cf49a6eb5646ac8d7a9af5366f6deadbd9b7b377b7002e009c0138877110e435c86b90e7326e865d0d3a1a,
0xcf459e8b4586ac6d591af535ea6cdedbd5b7b36f66dece005c013802710ee21dc443888721ce64dd0c3a1a,
0x19a633d168b0d589ab235e96bd4d7a9b3836f56deadbd9bbdb8017004e009c43b8887110e435c873993,
0x334c6698d15da2c35626ac8d7a5af536706ce0d9c1b7ab6f66ef6e005c013802710ee21dc44390d,
0x6698cd319e9345869bad591af4b5ea6cded9c1b3836f56decddedbbdb8017004e21dc43b888,
0xcd2d9a633d168aed161ab1b5646bd2d7a9b37b66f6ce0dbd5b7b36f66ef6e005c013802,
0x1962b2c66698cf499e9345869bad591af535ea6bd4d9bdb3836f56deadbd9b7b3801,
0x32c5658ccd319e8b3d268b0d375ab235ea6bd4d7a9af536706ce0dbd5b7b36f6,
0xc9019a6334c67a2d15da2c34dd6bd2d7a5af535ea6bd4d9bdb383670,
0x1920334b6698cd319e9345769bad591af4b5ea6bd4d7a9b37b670,
0x3240658ccd319a633d167a4d161ab235646bd2d7a5af535ea,
0x6480cb159a5b34c67a2cf49a2bb5636ac8d591af4b5ea,
0xc90192032c66696cd319e8b3d269bad589ab1b564,
0x191fb2406480cb159a5b34c67a2d15da2c3458,
0x6480c901962b34b6698cd31a2bb457,
0xc9019203240658ccd2d9a633d2,
0x192032406480cb15963334c,
0x647ec9019203240,
0xc4d191f3240,
0x189a3134,
0x3133,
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
private def caps : Array ℕ := #[98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,98,97,97,97,97,97,97,97,97,97,97,96,96,96,96,96,96,96,96,96,96,95,95,95,95,95,95,94,94,94,93,93,93,93,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132]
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
  decide (i+1 ≤ cap i ∧ (cap i ≥ 131 ∨ 805306368 ≤ value i (cap i) (cap i+1))) &&
  (r84Indices (i+1) (cap i)).all (fun j =>
    decide (cutOK (value i j) 796917760 (j+1) (lower i j) ∧
      cutOK (value i j) 805306368 (j+1) (upper i j)))

private theorem pair_check (i j : ℕ) (il : i < 132) (mem : j ∈ r84Indices (i+1) (cap i))
    (cert : rowOK i = true) :
    cutOK (value i j) 796917760 (j+1) (lower i j) ∧
      cutOK (value i j) 805306368 (j+1) (upper i j) := by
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
    k∈r84Indices (lower i j) (upper i j) ↔ 796917760≤value i j k ∧ value i j k<805306368 := by
  have edges := pair_check i j (by omega) jm (row_check i (by omega))
  have mono : ∀ p q, p≤q → q<132 → value i j p≤value i j q := by
    intro p q order bound
    exact Nat.add_le_add_left (increasing p q order bound) _
  rw [memR84Indices,cut_iff _ _ _ _ k mono edges.1 (by omega) upperK]
  have right := cut_iff _ _ _ _ k mono edges.2 (by omega) upperK
  exact and_congr Iff.rfl (Iff.trans (by omega : k<upper i j ↔ ¬upper i j≤k)
    (right.not.trans (by omega : ¬805306368≤value i j k ↔ value i j k<805306368)))

private theorem pair_admitted (i j k : ℕ) (ij : i < j) (jk : j < k) (kl : k < 132)
    (inside : value i j k < 805306368) : j ∈ r84Indices (i+1) (cap i) := by
  have cert := (Bool.and_eq_true_iff.mp (row_check i (by omega))).1
  have limit : i+1 ≤ cap i ∧ (cap i ≥ 131 ∨ 805306368 ≤ value i (cap i) (cap i+1)) :=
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
    q ∈ selectedSums ↔ (796917760 ≤ q ∧ q < 805306368 ∧ represented q) := by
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


private def table : List ℕ := ([800252806,803135803,804540621] : List ℕ)
private def combined : List ℕ := selectedSums ++ table

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem inBand : table.all (fun q => decide (796917760≤q ∧ q<805306368)) = true := by decide +kernel

private theorem all_support (q : ℕ) : q ∈ combined ↔
    796917760≤q ∧ q<805306368 ∧ (represented q ∨ q ∈ table) := by
  rw [combined,List.mem_append,selectedSums_mem]
  constructor
  · rintro (⟨lo,hi,yes⟩|found)
    · exact ⟨lo,hi,Or.inl yes⟩
    · have bound := of_decide_eq_true (List.all_eq_true.mp inBand q found)
      exact ⟨bound.1,bound.2,Or.inr found⟩
  · rintro ⟨lo,hi,yes|found⟩
    · exact Or.inl ⟨lo,hi,yes⟩
    · exact Or.inr found

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem support_count : tally 8 combined = 1987 := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem result : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
  have cnt := relative_count (fun q => represented q ∨ q ∈ table) combined 796917760 8388608 1987 8386621
    all_support ((tally_eq 8 combined).symm.trans support_count) (by decide)
  refine (congrArg Finset.card ?_).trans cnt
  ext q
  simp only [mem_filter] <;> rfl

end R84EndpointArithmetic
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := R84EndpointArithmetic.result
