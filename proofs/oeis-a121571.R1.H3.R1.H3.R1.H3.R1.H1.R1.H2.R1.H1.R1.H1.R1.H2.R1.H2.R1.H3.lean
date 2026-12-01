import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
import Mathlib.Tactic.Eval

namespace Grid85
open Finset
open scoped Classical

private def primesTable : Array ℕ := #[ 7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673]
private def indices (a b : ℕ) : List ℕ := (List.range (b-a)).map (a+·)

private theorem mem_indices (a b i : ℕ) :
    i ∈ indices a b ↔ (a ≤ i ∧ i < b) := by
  unfold indices
  constructor
  · intro h
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp h
    have bound := List.mem_range.mp hm
    omega
  · intro h
    exact List.mem_map.mpr ⟨i-a,List.mem_range.mpr (by omega),by omega⟩

private def w (i : ℕ) : ℕ := (0xcbcafd617b48bdaaed6dd3f5a5032aeae142ea953a09e5a9ed7d604ebe68cc91d84fd51ff037723116731436e1930819b42c8ffc79cf1eb5e6cc3af9051a6e1c81c0d3345dc9a0859fa31e7568e5f9ec53cb1df4a99546410325299d7a4931d918855c8158fe5df461ecbe5ee39bcb1546fc1ca10d12f678179fec9e2da6b95059bc3238ad526d6143005202642886449cb15b08bae9741123cf981f3516843d3cb5986f31b620cd7e1f818ad4a5c2d7e8c485580e600a3f9692133ab574240b0de04200e2207b669500ebcdbcc1cce3b08334070c05f6569a0a08106c1311c1d0252c5960469840e07524d040cbe748818c668202ec9d2a055ba8900a6739b81302e4a022ab78003f166a406b3cd200cf719c0176c49c02bb60440546861809d3a3800fc0a1e018ed2e802fe0fc805836d000a93a600110f334020a2b38038f32f0062e6e400b385cc013507180210dae003eac6a005eef7400b32d30012b94b00211440002977100047cbf80085575000e4fc4001a76c4002d0740003fd32000608de0009e7d0000e71b00019d9a00028ff60003856c000629c8000806d00009ed80000de9400016ff00001e8100001e1000002e0c00002470000021f000002b8000001dc000001e8000000a >>> (31*i)) &&& 2147483647

private def rowWeight (i : ℕ) : ℕ := (primesTable[i]?.getD 0)^4/240

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem wb0 :
    (indices 0 12).all (fun j => decide (w j = rowWeight j)) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem wb1 :
    (indices 12 24).all (fun j => decide (w j = rowWeight j)) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem wb2 :
    (indices 24 36).all (fun j => decide (w j = rowWeight j)) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem wb3 :
    (indices 36 48).all (fun j => decide (w j = rowWeight j)) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem wb4 :
    (indices 48 60).all (fun j => decide (w j = rowWeight j)) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem wb5 :
    (indices 60 72).all (fun j => decide (w j = rowWeight j)) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem wb6 :
    (indices 72 84).all (fun j => decide (w j = rowWeight j)) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem wb7 :
    (indices 84 96).all (fun j => decide (w j = rowWeight j)) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem wb8 :
    (indices 96 108).all (fun j => decide (w j = rowWeight j)) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem wb9 :
    (indices 108 119).all (fun j => decide (w j = rowWeight j)) = true := by decide +kernel

private theorem weight_eq (i : ℕ) (hi : i < 119) : w i = rowWeight i := by
  by_cases bound : i < 12
  · exact of_decide_eq_true (List.all_eq_true.mp wb0 i ((mem_indices _ _ _).mpr ⟨by omega,bound⟩))
  by_cases bound : i < 24
  · exact of_decide_eq_true (List.all_eq_true.mp wb1 i ((mem_indices _ _ _).mpr ⟨by omega,bound⟩))
  by_cases bound : i < 36
  · exact of_decide_eq_true (List.all_eq_true.mp wb2 i ((mem_indices _ _ _).mpr ⟨by omega,bound⟩))
  by_cases bound : i < 48
  · exact of_decide_eq_true (List.all_eq_true.mp wb3 i ((mem_indices _ _ _).mpr ⟨by omega,bound⟩))
  by_cases bound : i < 60
  · exact of_decide_eq_true (List.all_eq_true.mp wb4 i ((mem_indices _ _ _).mpr ⟨by omega,bound⟩))
  by_cases bound : i < 72
  · exact of_decide_eq_true (List.all_eq_true.mp wb5 i ((mem_indices _ _ _).mpr ⟨by omega,bound⟩))
  by_cases bound : i < 84
  · exact of_decide_eq_true (List.all_eq_true.mp wb6 i ((mem_indices _ _ _).mpr ⟨by omega,bound⟩))
  by_cases bound : i < 96
  · exact of_decide_eq_true (List.all_eq_true.mp wb7 i ((mem_indices _ _ _).mpr ⟨by omega,bound⟩))
  by_cases bound : i < 108
  · exact of_decide_eq_true (List.all_eq_true.mp wb8 i ((mem_indices _ _ _).mpr ⟨by omega,bound⟩))
  exact of_decide_eq_true (List.all_eq_true.mp wb9 i ((mem_indices _ _ _).mpr ⟨by omega,hi⟩))


private theorem adjacent : (List.range 118).all (fun p => decide (w p ≤ w (p+1))) = true := by
  decide +kernel

private theorem mono (a b : ℕ) (order : a ≤ b) (bound : b < 119) : w a ≤ w b := by
  induction b generalizing a with
  | zero =>
      have eq : a=0 := by omega
      rw [eq]
  | succ b ih =>
      by_cases same : a=b+1
      · rw [same]
      · have adjacent' : w b ≤ w (b+1) := of_decide_eq_true
          (List.all_eq_true.mp adjacent b (List.mem_range.mpr (by omega)))
        exact (ih a (by omega) (by omega)).trans adjacent'

private def value (i j k l : ℕ) := w i+w j+w k+w l

private def endK (entry : ℕ) := entry &&& 127
private def leftL (entry : ℕ) := (entry >>> 7) &&& 127
private def rightL (entry : ℕ) := (entry >>> 14) &&& 127

private def validPoint (k l i j : ℕ) : Bool :=
  decide (i < j ∧ 871017130 ≤ value k l i j ∧ value k l i j < 872415232)

private def emitGrid (k l a b left right : ℕ) : List ℕ :=
  if left=right then [] else
  (indices a b).flatMap fun i =>
    ((indices left right).filter (validPoint k l i)).map (value k l i)

private theorem grid_iff (k l a b left right q : ℕ) :
    q ∈ emitGrid k l a b left right ↔
      ∃ i j : ℕ, a ≤ i ∧ i < b ∧ left ≤ j ∧ j < right ∧ i < j ∧
        871017130 ≤ q ∧ q < 872415232 ∧ value k l i j=q := by
  unfold emitGrid
  split
  · next h => simp only [List.not_mem_nil, false_iff]; rintro ⟨i,j,_,_,lo,hi,_⟩; omega
  · simp only [List.mem_flatMap,List.mem_map,List.mem_filter,mem_indices,validPoint,decide_eq_true_eq]
    constructor
    · rintro ⟨i,⟨ia,ib⟩,j,⟨⟨ja,jb⟩,ij,hlo,hhi⟩,rfl⟩
      exact ⟨i,j,ia,ib,ja,jb,ij,hlo,hhi,rfl⟩
    · rintro ⟨i,j,ia,ib,ja,jb,ij,hlo,hhi,rfl⟩
      exact ⟨i,⟨ia,ib⟩,j,⟨⟨ja,jb⟩,ij,hlo,hhi⟩,rfl⟩

private def spanOK (k l a code : ℕ) : Prop :=
  a < endK code ∧ endK code < k ∧ leftL code ≤ rightL code ∧ rightL code ≤ k ∧
    (leftL code=0 ∨ value k l (endK code-1) (leftL code-1) < 871017130) ∧
    (rightL code=k ∨ 872415232 ≤ value k l a (rightL code))

private instance (k l a code : ℕ) : Decidable (spanOK k l a code) := by
  unfold spanOK
  infer_instance

private def runsOK (k l : ℕ) : List ℕ → ℕ → Bool
  | [], a => decide (k ≤ a+1 ∨ 872415232 ≤ value k l a (a+1))
  | x::rest, a => decide (spanOK k l a x) && runsOK k l rest (endK x)

private def emitRuns (k l : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::rest, a => emitGrid k l a (endK x) (leftL x) (rightL x) ++ emitRuns k l rest (endK x)

private theorem runs_complete (k l : ℕ) (xs : List ℕ) (a i j : ℕ)
    (valid : runsOK k l xs a=true) (lo : a ≤ i) (ij : i < j) (jk : j < k) (cap : k < 119)
    (inLeft : 871017130 ≤ value k l i j) (inRight : value k l i j < 872415232) :
    value k l i j ∈ emitRuns k l xs a := by
  induction xs generalizing a with
  | nil =>
      have last : k ≤ a+1 ∨ 872415232 ≤ value k l a (a+1) := of_decide_eq_true valid
      have cut := last.resolve_left (by omega)
      have wi := mono a i lo (by omega)
      have wj := mono (a+1) j (by omega) (by omega)
      unfold value at cut inRight
      omega
  | cons code rest ih =>
      change (decide (spanOK k l a code) && runsOK k l rest (endK code)) = true at valid
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp valid
      have used : spanOK k l a code := of_decide_eq_true head
      obtain ⟨first,last,shape,bound,lower,upper⟩ := used
      change value k l i j ∈ emitGrid k l a (endK code) (leftL code) (rightL code) ++
        emitRuns k l rest (endK code)
      apply List.mem_append.mpr
      by_cases located : i < endK code
      · have lLo : leftL code ≤ j := by
          by_contra! smaller
          have test := lower.resolve_left (by omega)
          have wa := mono i (endK code-1) (by omega) (by omega)
          have wb := mono j (leftL code-1) (by omega) (by omega)
          unfold value at test inLeft
          omega
        have lHi : j < rightL code := by
          by_contra! bigger
          have test := upper.resolve_left (by omega)
          have wa := mono a i lo (by omega)
          have wb := mono (rightL code) j bigger (by omega)
          unfold value at test inRight
          omega
        exact Or.inl ((grid_iff ..).mpr ⟨i,j,lo,located,lLo,lHi,ij,inLeft,inRight,rfl⟩)
      · exact Or.inr (ih (endK code) tail (by omega))

private theorem runs_sound (k l : ℕ) (xs : List ℕ) (a q : ℕ)
    (valid : runsOK k l xs a=true)
    (hit : q ∈ emitRuns k l xs a) :
    ∃ i j : ℕ, i<j ∧ j<k ∧ 871017130 ≤ q ∧ q < 872415232 ∧ value k l i j=q := by
  induction xs generalizing a with
  | nil => exact (List.not_mem_nil hit).elim
  | cons code rest ih =>
      change (decide (spanOK k l a code) && runsOK k l rest (endK code)) = true at valid
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp valid
      have used : spanOK k l a code := of_decide_eq_true head
      change q ∈ emitGrid k l a (endK code) (leftL code) (rightL code) ++
        emitRuns k l rest (endK code) at hit
      rcases List.mem_append.mp hit with front | restHit
      · obtain ⟨i,j,ia,ib,ja,jb,ij,lo,hi,total⟩ := (grid_iff ..).mp front
        exact ⟨i,j,ij,by have h := used.2.2.2.1; omega,lo,hi,total⟩
      · exact ih (endK code) tail restHit

private def limitCodes : Array ℕ := #[0,0,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15350,15350,15350,15350,15350,15350,15350,15350,15350,15350,15222,15222,15222,15222,15222,15222,15221,15221,15220,15220,15219,15219,15219,15218,15217,15216,15216,15216,15216,15087,15087,14959,14957,14956,14955,14826,14825,14824,14695,14694,14692,14563,14434,14433,14432,14431,14430,14300,14298,14299,14300,14173,14046,13791,13792,13537,13410,13283,13156,13029,13158,13287,13416,13545,13674,13803,13932,14061,14190,14319,14448,14577,14706,14835,14964,15093,15222,0]
private def tileRows : Array (Array ℕ) := #[
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[0x294ca14a74ea542652a5284],
#[0x15274ea94a554a9203],
#[0x2748994254aa53a4549d1ab4e895a942ad51f56ace88],
#[0x4a89226468d3a4449d2a15298fa94e795a736ad41656a4989],
#[0x48851a54489323429d1a04e90fa74a754a736a9395569c689],
#[0x90fa3488512544853a33e9d21e4e94da84a6942630a5316529ca8a],
#[0x119f4290fa04a84fa54475322389d21b4e94a07],
#[0x4270fa2387911d3a8cf9c487cda4406922130950954a88909],
#[0x20367909b3a84e1c4478da33e6921f2a910124884608],
#[0xd00306c0163800603],
#[],
#[],
#[],
#[],
#[],
#[],
#[0x72e5b81],
#[0x376ed9cb86ae9cb474e9984],
#[0x74e1bba72d9d3a6aedd3476ed985,0x356ad1bb666e1c3272e18ba72c1d3a5eedd2c76ed588],
#[0x1c376ee9cb574e9a3b74cddbb64f1dad78f1607,0xd5ab36edd9386ec1cb85ee9c2e74e56ba74b1dba56edda978ecd8a],
#[0x7af5d81,0x1c376ce5c3574e9a3b76c9e3b58f5e2b7af5487,0x6ad19b76ac9bb662e1bb070e173970b5d3a58edd2a76ed389],
#[0x7cf9d81,0x376ad9c376ae5c3474e59ba74c9dba62eddb078ed5bc78a5f3c4ef9ea57cf918c,0x68cd9b568c9bb560ddb2f70dd6b970b1d3a56edd2576ed109],
#[0x78edd3c78e5f3c70fdf377efda85,0x3568cdbb564ddbb070dd7b970b5d3a58edd2976ed308,0x3260c19325ecd92d68cd63568adab550ddaa76ed92b76e8dc3742e5c1b74e0a0c],
#[0xfdfbe8101e02,0x3b76e9e3c6ef5e367cf5abf7cd1fbf6701fad8101608,0xd19b26ad18356abdbb55ae1bac72e15ba70a5d3a4eedd2076ecd8a,0xbd6ae60bd6b262b19b256d19a76ad12356a7db353adda9b6ed868a],
#[0x8305f81,0x3f7cf5fbf7901fbb8305d04,0x1d3a72edd3776edb3c76cdf3c64f9eb17ef983f7eb603f4d020238300d0b,0x18b060c982f64c573264b59b258d1a2b6ad14b56a9db354cddaa46ed91b76e85c373ee1c1472e098f,0xb162b5ab152f5a9d82d4cc17a562bd1b260899313ec991c66c870a],
#[0x1060c08509f82,0x20c17f0a0bc8509d83,0x3e7cf5fbe78fdfbb8101d4180e60c1710a0b58509a08,0x3a70e5d3a70edd3676edabc78c9ebc62f9eb07cf97bf7cb5fbf5901fa38100f8c,0x305ebd8b05cc982d64c963466adab44ed5aa46cd51b76a85bb63cddb9b70dca0c,0xb15ab5ab13ae58957ad48c172260bd0b15e7d8b03cc981c64c498a],
#[0x20c0810e13f870df03,0x20407f060be870dd83,0x3e7af1fbf7701fba8101cc180de0c16d0a0b3870d908,0xe9cb774e9b3b74d1dbb66f1db078f17bd78b9f3e58fdfab80fc80a,0x17ac5ac57ac64c55b264a99b24ecd9a568cd2346885ab43ed5a996cd478b,0x152752ad3a856a93ab569962b4ab16225ab0fae58757ac36bd69a60b460b],
#[0x4182fe1417b0e13c8911d84,0x203f7d0203d8301e4182ee1c375121b98911c07,0xfdf3b7efdd407ede0406b0603483059c282c21c25d121ac891158a,0x6ed9b386ed5d3968e9d3376e993b76c1e3b58f5e2b7cf143e7a9df3e4afdf247efd00d,0xb562b5cb152f58a57ad50c17a762bd2b2609193142c991f66c8d8a,0x13a3489d2234e951284a8542640a539f549cf2b4e755a836ad49a56a888b],
#[0x203f7f0203e8301ec182f21c2771223a8b15b87,0x3f7efa0c077060ba8709bc386d624469162328b15888,0x7af1d3e7ae5fbe70fdfb780fd9c080ca0c061060af8505543849e1c3491219f8910d0d,0x1ab468ddab370dd93a70c1d395ee9d2e76e963b76ade3b42f1e1b7af0a0b,0x2a4e9d5a74cad4a556a922b568d62b44b161d5ab0d88,0xd8034700153a0099d0a28e8812744883a28287],
#[0x22c487162c28d1a083,0x3f7efa03f79060bb8505d4384e61c371121b78911b4588d22c5671a2b08d1970c,0x7cf5ebf7cf1fbf770203a8301c4182de141690e133890d94488c22c5591a2a58d1908d,0x1dbb74f1db87af1bbe7cd5fbe68fdfb380fd7c080b20c057060aa8504e0b,0x6ad19366ac1bb55eddb2d70dd63a72add3a52edd2476ecf89,0x487d12542853233e9d21d4e94da84a5942628a5312529c789],
#[0x44870a2c5831a2c08f1df84,0xfdf3e7efdec080ee0c1750a0b78709ac486d224467162318b158468aae346531e3218f1cd8e,0x1fbf77020378301ac182d2141630e130870d6c486b224457162278b1520b,0x1d3a72edd3876edbbc76d1ebc66fdf327efd8407eaa0404f060228304e0b,0x64c58b364c1a335ad5a2c6cd55b76aa9bb650ddba770dd3397089d3840e9c9d74e8d8d,0x2c00a17004cc00246400f3400605],
#[0x89120c58b023467f1e3be9121d85,0x7cf1ebf7cf1fbf770203a8301c4182de141690e133890d94488c22c5591a2a58d1908d,0x1ebc76fdfba80fdac080d20c067060b2870964386ae24353122268b10e8b,0x74e5c3a74dddba6ceddb578f193d78c5f3c60f9eaf7cf973f7cb5fbf5901fa28100e0d,0x3160bd9305ccd92c68cd5b468a1ab44ed5aa56cd52376a89bb63eddb9d70dcd0c],
#[0x9326381,0x1264469326282,0x43850624481162bf8d15f468cf63c7772643a9325c08,0x3f7cedfbf7501fb78101b4182d2141610e12f870d6c486b224457162268b1518c,0x78edd3c78e5f3c70fdf377efdac07eca040610602d8305642829a1c2470e19e890c78d,0x70ddb3a70d5d3a68eddb278f163e78adf3d54fdf277efd209,0xb962c60bd5b15ea58b050c982764c533264959b244cd99e68cce8a],
#[0x1264c8952a382,0x24488d2a4c5952a203,0x8f1a34891164c9892a4c2952a085,0x830604488fe2c47b162bc8d19dc78cea3c773223b69121ac990d24c9672a4b0952978d,0x3c78e9ebc72f9eb87ef9bbf7eda040650602f83056c2829e1c2490e1a1890cd8c,0xe9d3976edc3c78d1f3c66fdf327efd8407eae0404f060228304f0a,0xd5a346cd59b86ec9cb860e9c2f74e573a74b5dbb56f1d9f78f0a8a,0x2b4e9d5a84cad4a556ad22c568d62c3eb561b5cb0a08],
#[0x12e54a972e482,0x4991225498f2a546972e284,0x8f1e3499316549892a543972e085,0x8f1e2c891124c9872a541972df85,0x20c0810e13f870df4486f624479162bb8d19d478cde3c76d22433932194992c2549592a52b9728d0f,0x1dbb74f1e377af1b3e7ad5fbe68fdfb380fd74080b20c057060a98504d8b,0x1d3970e9d3776edabc76c9e3c62f9e307cf57bf7cb5fbf5901fa18100d8b,0xd5a326cd58376abdbb65cddbad72e163a72add3a54edd2576ed08a,0x12a148951234e8d12748853a53ea129e5298ea94e7152736ad39856a090b],
#[0x1325cb9932502,0x254a932e5489932383,0x911e3c9931a54a8b2e5c39932085,0x11e3c5911e249910e4c9852a5419931f86,0x468d123c78726441932604a94fe5ca7d2e5bd9931d88,0x8101fc182fa1c3771223a8b11cc58ae2346691e3328f1d8488eb24485726428932528d,0x1d3970e9d3776edabc76c9e3c62f9e307cf57bf7cb5fbf5901fa18100d8b,0x6ed9ab86ed1d3866e9d3276e983b76bde3b56f5e277cf123e7a8df3e42fdf1e7efc80d,0x3260bd9315acd92c68cd5b468a5ab450d5aa66cd52b76a8dbb642ddb9f70dce0c],
#[0x264c95366499b36403,0x25cb95326499b36383,0x932644a951e64c8b366429b36085,0x488f164c889264c3952a0cb970264c7f3663d9b35e08,0x458b1234687223c1932204a94fe64c77366379b35b08,0x22c487162c28d1a0c78f024c87f264be9529dcb96ea64b71326379b3590b,0xfdf3e7efdec080ee0c1750a0b7870dac486d224467162328b158468aae346551e3228f1ce8e,0x1b3568ddbb372e193a70c5d3a60eddac78ed23c7881ebc3ef9e197cf498b,0x66c993366c5a3360d5a2f6ad56b76cb1c3756e1c2972e143a709dd394ce9d2476e8d8d,0x56a552b56a562b50b16255ab122e58897ac42bd6a060b4fb05c7582f36c579462c098d],
#[0x1366cc9d3a502,0x4c992a6cd913a6c69d3a284,0x1325c9993244d991e6cd8d3a6c59d3a206,0x24c891264c7952a34b971664c89366c19d39f87,0x478f1644889264c3952a0cc98fe6cd773a6b89d39b88,0x8b162468b0e346851e3c1912204a92fe54a7d2e5bb9931d4d98d66cd693a6ac9d3958d,0x224487162428d160c68d024487f2643e9325e4a94ee5ca732e5b8992db4c98d66cc61366af9d34e8f,0xf9f3d7efde407eee0c075060b88505ac384d21c367122328b117c58ab63454f1a3258f18a8e,0xd5ab36edd9386ec1cb85ee9c2e74e56ba74b1dba56edda978ecd8a,0x193262cd93068cd73568b1bb556ddb2970dd3b97091d3844e9c9f74e8e0b,0x529942b4e9d5a84cad4a556ad22c568d62c3eb561b5cb0a89],
#[0x26cd993a74b9f3e503,0x4c992e6cc95366c99f3e384,0x4a95265cb91326479b3234d9b1674e873e7429f3e088,0x12a548972a3cc991a6cd893e7419f3e006,0x24488d264c5952a24c99066cd7f3e73b9f3dd07,0x468b1234687223c1932204a94fe64c77366379b35b4e9abe74e5b3e72c9f3d58c,0x21c385162c18f1dfc890f24c9772a53a9729acb96d264b67326329b3558b,0x10e14189120458afe3457d1a33d911ddc990ea4c9712a535972984b96be64b593262b9b30a8e,0x78eddbe7ae9fbe72fdfb881019c180ca0c1610a0ab850954384a61c34f121a48910f8d,0x3160bd9305ccd92c68cd5b468a1ab44ed5aa56cd52376a89bb63eddb9d70dcd0c,0x58b15ad58a57ad4ec172560bd231608993042c989d64c8d89],
#[0x13e7cea142682,0x26cd993e7caa142403,0x993254d9b2674e8f3e7c6a142205,0x4a95265ca91325c7993234d9b1674d853e7c1a141f88,0x952644a951e5cb8d326459b3224d9b0e74d833e7c0a141e09,0x11e3c693262ca931254a872e5c1993204d9afe74d773e7baa14190a,0x1162c48d161c68d0a3c783224409525fca94fa5cb773263a9b31acd9ad274d593e72b9f3d38e,0x89120c58b023467f1e3be9325dca92e654a712e534972d9cc96ca64c61366279b3528d,0x10a0c1870e0458afe346791e3bb9121d4990e24c96f2a4b495299cb94b65cb59325aa993138e,0x78f1d3d78e5f3d70fdf377efdb407eca040630602f8305642829e1c2490e1a1890cd8d,0x17ad5ac982c64c95b364a59b34ed19a668d11b56889ab538d9a9b6ed468b,0x56a552b54a55ab50b15a758b12ad589172c44bd6215eb4fb05c7582f36c579062c058d],
#[0xa346781,0x284f9f4284ea346683,0x13e7cda346602,0x4d9b2e7cf9346846a346284,0x972e54c99266cd8f3e7c5a346085,0x932644a951e5cb8d326459b361cf9d027cf7f427bca345d89,0x93263ca951a5ca8b326449b360cf9cfe7cf7d4683aa345c89,0x11e3c5911e249910e4c9852a5419931fcd9aee74d6f3a7369f39acf9ed28505746828a34528e,0x1122438b160c68d024477f2243e9321ec992f254a772e538972dbcc98d66cc61366ae9d34d8e,0x870e0458afe345791e3bb911dd4890e64c96f2a4b495299cb94b65cb59325a9993138d,0x20c1810e1bf890df4488f62c5771a33a8f19c478ede4476b22434932594a92b654a592e521972cd8f,0x1dba72eddb878edabc78d1f3d66fdf327efd8c07eae04051060248304f8b,0x2b56a962b52b16275ab12ae588d7ac44bd6a160b8fb05e758af34c581964c098c,0x90fa14a84fa54479322389d21b4e94a86],
#[0x1468d0a54a782,0x284f9f4684ea54a683,0x27cf9d468cda54a603,0x4f9f368d097468caa54a484,0x264c97366ca9f3a44f9f1e8d18b4a8c3a54a107,0x4b972664c91366c69f3a24f9f0e8d081468bfa549f08,0x1264c7952a34b971664c89366c19f3dfd09eee8d1754a8b5a549a0a,0x91223c9931a54a8b2e544972e1cc970a64c83366c09d35ecf9cf27cf77427b8a141bd1a0da8d16b4a8b0a549791,0x11a3458f1a2478f0e4c9832a4c09729fcb96fa64c79366ba9d359cf9cca7cf63427a1a140e0e,0x870a14589062c5811e33f8f1df488ef24c9772a53a9729acb96d264c653662b9b3540d,0x4183022437f1223e8b15e468cee3c6751e3b9911db4890d64c869264b3952584a94ba5ca4f2e5a3992ca90,0x20c17f0a0bd8709e4588ee2c5751a2b88d19bc78cd23c767223b2912184990b64c9592a4a7952920f,0x1d3870e9d3776e9abb76d1e3b64f5e307cf173e7ab5fbe58fdfab80fce8b,0x9d2254e952284a8d4a744a93a156a0fab52755aa36ad59958aca0a],
#[0x2951a34a950a74e783,0x28d19f4a8cea74e683,0x4f9f3a8d19b4a94ca74e584,0x9f3a74f9f368d1994a94ba74e505,0x13e7cca142551a326951914e947a74e306,0x264c95366c99f3e351a10e8d1854a940a74df87,0x254a932e5c7993234d9b167cf834283fa341f51a2f6952774e93aa74dc0b,0x911e3c9931a54a8b2e543972e14c99066cc81366bf9d35e4f9eee84f6f46835a345a52a2be9525b4e929a74d391,0x23c78d26445932624a950e5cb83326409b31fcd9afa74d773e7baa141951a0c28d15f4a8a7a54920f,0x22c5891a2c38d1a1478f0644881264bf9529f4b96ee64c75366359b35a4e9ab274e573e72a9f3d38f,0x214183121c08b15fc68af6346791e3bb9121d4990e24c96f2a4b495299cb94ba5cb59325ab993140f,0x1060bf8709e4488ee2c5751a2b78d19b478cd23c767223b091217c990b24c9572a4a5952908e,0x407efa0407b0603c8505dc386ea24373122388b11b458ad6346651e32d8f1d6488e9e4484b2641f9324a90,0x6ed5ab76ed1cb866e9d3276e97bb76b5e3b4ef1e257af123e7885f3d40f9f1c7ef8b8d],
#[0x14e9d2a952882,0x29529f4e94ea952683,0x4f9f3a9519b4e9cca952504,0x13e7cda142651a32e952954e9c9a952386,0x4f9d367cf99427cba346552a5269d2914e9c7a952308,0x1366cc9f3e551a31e9528b4e9c4a952086,0x4b972664c91366c69f3a24f9f0e85081468bfa545f52a4f69d377529b9a951c0c,0x1264c7952a34b971664c89366c19f3dfd09eee8d1754a8b5a549a53a4ca9d361529a9a95138e,0x23c78b2244493261ca95065ca813263f9b31e4d9aee74d713e7379f3db509eb6850594682ba34550f,0x23468b1e3c4911e149930654a812e5bf992decc98f26cd753a6b49d399cf9eca84f494281fa340d0f,0x43870a2c5831e3bf911dec890f24c9772a53a972dacc96ce64c653662c9b3558c,0x8305fc384fa1c37b121bc8b15dc68aea346711e3b5912194990c24c95d2a4ab952938d,0xfdfbe8305dc282e61c2710e1b7890db4488d62c467162b28d157468cb23c6531e3a7911cd8e,0x3e7cf1fbf770203a8301c4182de141690e133890d94488c22c5591a2a48d18f8c,0x3264c59b260d19af68d16b66ab1bb656ddba970dd4397095d3848e9ca274e8f8c],
#[0x152a52ab56802,0x53a746a549f56a4eab56684,0x51a33e9d39b52a4cab56504,0x27cf9d468cda54a653a72ea539552a49ab56387,0x13a74d9f3e6509f2e8d1954a949a74a453a71ea548d56a44ab5618a,0x4f9f3285095468c9a546453a51e9d38d52a45ab56088,0x1366cb9f3e4d1a11a8d18b4a944a74a1d3a70aa548156a3eab55e8a,0x254a932e548992e3cc991a6cd8b3a6c29f3e0d1a0fe8d17d4a93ba74dd54a6d6a546956a2bab5550f,0x24488f264c6952a2cb95125cb87325c299320cd9b0274d7d3a73d9f39e4f9eee84f7146837a345ad2a2ca952614e92ca74d593,0x8d1a2c78f12447872244293260ca95025cb7f325be9931e4d98ee6cd753a6b49f399cf9eca84f4b42822a340e91,0x2345891a343911e0c9910254a7f2e53c9931dcd9ade74d5f3a72d9f3d60b,0x224383122408d15fc68cfa3c6792243b9325d4a92de54a6b2e532972d8cc96b664c593661f9b34d0f,0x10603f8305f4486ee24475162398b15c468ad6346691e3328f1d8c890b24c853264a79524c0e,0xf9f3d7ef9e3f7eee04075060398305c4282d61c2690e1b3891194588ba2c5591a2a78d1920e,0x7cf9dbf7eea03f6f020358301a4182ce1415f0e12d870d64486ae24455162248b14f8d,0x182e5cc17ad64c563364ad9b350d19a76ad12b56a85b353edda9c6ed8b8b],
#[0xad5aa01,0x29d3a552a51ad5a783,0x53a5469d3a152a4fad5a684,0xa3467d3a736a549956acaad5a485,0x4f9f3a8509b468cca54a5d3a72aa549356ac6ad5a288,0x4f9f328d1954a948a74e3d4a916ad48756ac2ad5a088,0x4e9d327cf97468c9a54a3d3a71aa548956ac1ad59f88,0x264c97366ca9d364cf9f228d18b4a943a74e0d4a8fead4795aabbad59d0b,0x2549932a548972e3cc991a6cc8b366c49f3e0d09efe8507d4683da345e52a2ee952754e938a74dbd4a6cea546556a27ab55193,0x932234a931654a892e543972e14c99066cd7f3a6bc9f3ddd09eda8506b46834a3459d2a2b6952594e927a74d291,0x11a3448f1e1c991064c9812a53f9729f4b96f664c773663a9b35cce9cca7ce633e7afa13cd8e,0x1162c48d161478f0644781264bf9529f4b96ee64c75366359b35a4e9ab274e573e72a9f3d38e,0x10a0c1890e0458afe3457b1a33c8f1ddc890ea4c871264b79529a4b94be5cb5b325ab993148e,0x407efe0407d060bc8709dc486ea24473162378b15b468ace346651e32f8f1d6c88eae4484f264229324f10,0x1f3c78fdfbb80fdd4080e20c06f060b685059c384ca1c363121b089116c588ae2c5551a29e8d1880f,0x3c78edfbe74fdfb880fda4080ce0c1650a0ac87095c386a62434f122238b1050c,0x2f5ab18b056c982a64c93b36495a3342d1a1b6ad0b88],
#[0xaf5ea01,0xaf5ea01,0xa74e954a946ad59f5aaceaf5e685,0xa54a854a73ea549d56acdaf5e605,0x509f3a9529b4e9cca94e5d4a92aad5935eb47af5e308,0x9f3e6d1a332952954e9c9a94e454a91ead58b5ab44af5e189,0x9d3664f9f2e8d093468c8a54a3d3a71aa548956ac1af5df89,0x4d9b327cf9542848a3463d2a31a9d38b529c3a952156aafeb567d5eb3daf5de0c,0x264b973664a9b364cf9d1e7cf8d46844a3461d2a5069d381529bfa951f55aaeab566f5eb35af5da0f,0x1264c8952a3cb951a64c8b366439b3614e9b027cf7f468bba545c52a4de9d2694e9b3a95160e,0x478f1a4c88b264c4952a1cb970664b813663f9b35f4f9cea7cf73427b2a1418d1a0c28d15d4a8a5a549110,0x1162c48d161c68d0a3c783224409525fca94fa5cb773263a9b31acd9ad274d593e72b9f3d38e,0x44890e2c4851a2c18d1a04890fe4c87d264bd9529dcb94ea5cb71325b79931acd98c66cd613a6a19d38d90,0x4183022447f1623d8b15e468cee3c6751e3b9911dbc890d64c869264b3952584a94be5ca4f2e5a4992cd90,0x3f7efa0c1770a0b8870dbc486d624469162338b159468ab6346591e3278f1d28c,0x1ebc76fdfba80fdac080d20c067060b2870964386ae24351122268b10e0b,0x3b76e9e3b70f9e377cf5b3f7cd5fbf6901fb0810174180b20c1570a0a08708d8c,0xad4aa56a94ab56a162b4eb16255ab122e58897ac42bd69f60b4eb05c7182f36c579062c040e],
#[0x15ebd6b162a82,0x15eb55b162a02,0x2ad5a75ab52b162883,0x54a94ead5a55ebd1b162784,0x1468d0a74e7d4a936b55995eb4bb162506,0x51a33e9d39b52a4cab56556ad26bd79162bc7b162308,0x4f9f3684f99468cba54a553a726a548f56a45ab56256ad0ebd68562bc1b16200c,0x9b3664f9d2e7cf95427c9a346452a51a9d38b529c4a9521d5ab02bd67f5ebbeb161d8d,0x13264b9b3654e9d227cf8f46845a346252a30a9d38352a3fab55dd6aceabd6715ebb7b16198e,0x993254d9b2674d8f3e7c6a142251a30e952834e9bfa94df54a8f6ad5755aab6ad59ad7acd2bd76762bafb161691,0x4a95265cb91326479b362ce9b0e74e853e7c1a345fd3a4ee9d375529b6a951ad5a8b2ad5575aaa3ad58f90,0x8f1e34891164c9892a4c3952a14b950664b813263f9b35f4f9cea7cf73427b2a141851a0be8d15b4a8a4a549091,0x1162c48d161c68d0a3c783224409525fca94fa5cb773263a9b31acd9ad274d593e72b9f3d38e,0x21c283122408b15fc68afa3467b1e3bb9321d4992e25496b2a534972984b96be64b593262b9b3078f,0x20c1811223f8b11f458af2346771e3ba911dbc890da4c9692a4b1952984b94a65cb4f3259f9930a8f,0x1fbf7d01fbc8305dc282ea1c271121b78911ac588d22c5671a2af8d196c78cae3c74f2239d912070f,0x78edd3c78e5f3c70fdf377efdac07eca040610602d8305642829a1c2450e19e890c60d,0xe9c3774e5b3a74d5dba68eddb378ed7bc78b5f3d58fdf2b7efd40a,0x376ad1c3766e9c3274e58ba74c1dba5aeddac78ed33c7889ebc42f9e1d7cf4d8c],
#[0x162c57b366a02,0x57ad5abd7ab62c54b366904,0x2b55ab62c54b366883,0x56ab52bd7a762c52b366784,0xa94e9d4a94aad5a362c4fb366605,0xa952955a942bd79f62c4db366585,0xa3467d3a736a549956acaad5a4d7af22c588f66c42b366089,0x27cf9d468cda54a653a52ea539552a49ab563d6ab1abd78b62c44b365f8b,0x9d3664f9f2e8d093468c8a54a3d3a51a9d38b52a44ab560d7aefec587966c33b36590d,0x99325cd9b2a74d933e7c8a13e351a316952874e9c1a94e054a8fead4795aabbaf59d57aee6c576b62c34b360791,0x25cb95326499b363cf9d167cf8946841a346052a4fe9d27d4e9bda94ddd4a8eaad46956ab3ad55856acbebd75962ba3b160f93,0x12e5c9993244d9b1a74e893e7c3a13e051a2fe9517d4a93ca74ddd4a6e2a546f56a30ab557d6aaaeb564f5eb24af5d092,0x932244a931e54a8d2e5c5993224d9b067cf7f4283ba345d52a4d69d365529aba95138d,0x11a3448f1a1c78f0a44883264c09529fcb94f65cb793263b9b31d4d9ae274d653e7309f3d68e,0x10e14289120c58b023c67f1e3be9325dca92ea54a732e534972d9cc96ca64c63366299b3538e,0x1060bf8505f4384f61c379162bb8d15cc68ce23c66b1e3b4912194990be4c95b2a4a9952938e,0x20407f0603e8305ec386ee24475162388b15bc68ad2346671e3318f1d8488eb24485726427932520f,0x7cf9dbf7eea03f6d020358301a4182ce1415f0e12d870d64486ae24455162238b14f8d,0x1d386ee9cb674e9abb74d1dbb66f1db078f173d78b5f3e58fdf2b7efd48b,0x6ad19366ac1bb55eddbad70e163a72add3a52edd2476ed009,0xc583064c17b262b99325acd9ac68d15b568a9b354eddaa56ed91b76e85c373ee1c1672e0a8e],
#[0x56ad56c58a966cd1b56a784,0x15ebd4b1629d9b142cd99f6acceb56a686,0x15ab53af5e958b146cd89f66cceb56a606,0x53a74aa54a35eb4faf5e758b136cd89766ccab56a408,0x29d3a552a51ab567d6ad3ac589b66ccab56a387,0x509f3a9529b4e9cca94e5d4a92aad5935eb47af5e358b116cd88366cc0b569e0c,0x9f3e6d1a3329d2954e9c9a952455ab16bd6895ebc3b1620d9b0f2cd9776acb7b569a8d,0x9b3664f9f2a8d18f4a945a74e254a906ad57f5aabead59ed7acf2c577762c3ab36560d,0x1325cb993254d9b267ce8f3e7c6a342251a30e952834e940a94dfd4a8faad5755aab7ad59b57acd6bd76962bb0b161792,0x12e549972e44c991e6cc8d366c59d3624f9d0e7cf85468bfa549e53a6eea546f56a2fab556d6aa9eb564b5eb1faf5cd12,0x12a549972e3cc991a6cd8b3e7c1a141fd1a0fa8d17b4a93ba749d53a6e2a546756a28ab5528e,0x122447932634a95165ca892e5c3992e14c99066cd813a6bd9f39e4f9eee84f7142837a341b51a2d6951634a92fa74d592,0x22c5891e3418f1e04992fe5497d2a53c9729dcc96ea64c73366349b359ce9aae74e513e7279f3d20f,0x10a0c1890e0458afe3457b1a33c8f1ddc890ea4c871264b79529a4b94be5cb59325ab993148e,0x20407f0603e8305e4384ee24475162388b15bc68ad2346671e3308f1d7c88eae4485526425932510f,0xfdfbe8305dc282e61c2710e1b7890db4488d62c467162b28d156c68cb23c6531e3a7911cd0e,0x3c76e9e3c72f9e387ef9bbf7ed603f650203083016c182b21414b0e122870ce8c,0x6cd5ab76cd1c3766e9cb274e98bb74b9dbb58f1da778f123d7889f3c3ef9e9e7cf8c0d,0x64c183262b99325acd9ac68d15b568a9b354eddaa56ed91b76e85c373ee1c1872e0b0d,0x5eb55b05ca582f50c982764c5232648d9b23ecd99a68cca89],
#[0x156ad3af5a958b146cd99b6ad4cb76e586,0x2a54a756ad1ad5a858b13ecd9996ad4ab76e487,0x14e951a74e854a93eb569b62bccb1625d9b322d5a8b6ed44b76e18a,0x14a8d1a54a854a93ead59b5ebccb15e5d8b12acd98f6ad44b76e08a,0x27cf9b468cca74a553a726a549156ac5af5a257af0ec588366c3cb365ddab2ded5a6b6ed32b76d80f,0x13e7cca142551a326951914a947a74e354a916ad5835ab40b15dfd8b0facd96b6acabb56938e,0x4c992e6cc95366c99f3e3d09f168d1894a941a74e054a8fead47756abaad55c56acdebd76b62bb2b161810,0x12e5c9993244d9b1a74e893e7c3a142051a2fe9517d4a93da74ddd4a6e6a547156a31ab55856aaaeb56535eb25af5d112,0x24c9912a4c7952a34c971664c89366429b360cf9efe8d077468baa545bd2a4d69d2674e9b2a95158f,0x126447952634a95165cb89326439b320cd9b0274d7f3e73e9f3de509eea8d071468b7a549953a4b69d3595299fa950b12,0x11e3c59122249910e4c9852a5419931fcd9aee74d6f3a7369f3dad09eb28505746828a34530e,0x4487062c4811a33f8f1de4890ee4c9752a537972d94c96be64c59366229b34e8c,0x1060bf8709e4488ee2c5751a2b78d19b478cd23c767223b091217c990b24c9572a4a49528f8e,0x7cf5e3f7eee03f75020398305bc282ce1c365121b089117c588b22c5571a2a08d18d8d,0x1ebc76fdfba80fdac080d20c067060b2870964386ae24351122268b10e8b,0xe1c3772e1b3a74d5dba66eddb278ed73e78b1f3e56fdf2a7efd38a,0x19305ec98ad66c963466adab452d5aa66cd52b76a91bb642ddb9f70dce0b,0x50993a94e995274aad42456a51ab54895ab42b159f58b0c89,0xe80387ca9b3e58d1f3060f9a2c80d95426c987],
#[0x54a94aad4a15ebcfb1626d9b32ed5a936edc7b972208,0x52a3429d39f529ceab526d6ad32bd79762c4ab36635ab50eddb8372dbeb971e0c,0x28d1a14e9cfa9526d5ab32b569762bcab1624d9b316d5a836edc0b971d8b,0x9f3a6cf9f3285097468caa54a4d3a722a548d56ac4ad56157af06c578162c3fb365d5ab2cad5a616ed2bb76d391,0x26cd993a6cb9f3e551a1228d18f4a946a74e2d4a90ead4815ab3faf59f57aef6c587766c30b36578f,0x264c95366c89d3634f9f1684f85468c1a74dfd4a8eead46f56ab5ad59957acc2bd75f62baab16138f,0x4a95265cb8f326469b322cd9b127cf83427bfa341f51a2f6952774e939a74dc54a6cea546556a27ab55290,0x48911e4c98d2a545972a24b970e64b85326419b3604e9afa74e7b3e73c9f3ddd09ee28506f46836a345ad2a2ca952614e92ca74d594,0x1223c693262ca951264b83326409b35fcf9cee7cf75427b4a1419d1a2ca952574e921a74cd8e,0x468d123c6871e3c293220c9930254a7f2e53e972de4c98ee6cc75366b89d3594e9cc67ce613e7afa13c790,0x850604488fe2c57d1a33b8f1dd488ee24486f264b5952994b94ae5cb53325a49930f8d,0x101fbe8101ec182ee1c375121b88911bc588d62c5691a2b28d198478eb24474f224239320d8e,0x3c78edfbe74fdfb880fda4080ce0c1650a0ac87095c386a62434f122238b1078c,0x3b76e9e3b70f5e377cf1b3f7cd5fbf6901faf81016c180b20c1570a09f8708a8c,0x1b3568ddb3372e193a72c1d3a5eedd2c76ed5bc768de3c3ef5e1b7cf070b,0xb562b5cb152f58a57ad50c17a762bd2b2609193142c991f66c8d8a,0x3800d9d0068e892e787963e4ca9f2850f95267cb0f3e5c489],
#[0x29519f4a94ea74e6d4a932ad4975ab4aaf5e4d8b122cd9896acc0b76dfdcb6eae5c7376e34bb7598f,0x28d19f4e9cda952655ab2ab56935ebc8b1623d9b10acd9836ad3fb76de5cb6dee5c6b76e32bb7580f,0x4d9b327cf9742849a346452a31e9528d4e9c5a952255a906ad5815ebbfb15de58b0eecd9656ac9db568690,0x4c992e6cd953a7499f3e4509f1a8d18b4a8c4a54a1d3a706a538152a3fab51e56aaeebd77562c35b360a90,0x4a95265cb91326479b362ce9d0e7ce853e7c1a345fd3a4ee9d375529b6a951ad5aab2b55495ab20af58a10,0x24c98f2a546972e2cc99126cd833e73f9f3df51a0ea8d1734a8b4a5499d3a4c69d35f529a7a95120f,0x911e2c99312549852a541972e04c98fe6cc7b366bc9d35d4e9ce67ce713e7b7a13d7d0a0b68d059468aba544e11,0x23468b1e3c491221ca930654a812e5bf9931f4d9aee74e6b3e7349f3d9d09ea68504f46824a344f8f,0x89121c5890a346831e3409121fc990fa4c97b2a53b9729d4b96e664b6f326359b3194d9ac274d433a71b9f38311,0x1060bf8505e4488ee2c5751a2b68d19ac78cce3c765223af91216c990b24c9572a4a29528e8e,0xf9ebc7efddc07eea04073060378305b4282ce1c365121b0891174588b22c5571a29f8d18c0e,0x1d3a72edd3876edbbc76d1ebc66fdf327efd8407eaa0404f060228304e0b,0xe5c3774e1b3a74d5dba68eddb378ed7bc78b5f3d58fdf2b7efd40a,0x3260c19325ecd92d68cd63568adab550ddaa76ed92b76e8dc3744e5c1c74e0a8c,0x84da04474fa23c7919f3a90f9c4884da542692a22e991114c8c70a],
#[0x4f9f3685099468cba54a553a726a548f56ac5ad56257ad0ebd78562c41b365ddab2d2d5a676ed2fb76d610,0x13264a9b364cf9f1a84f8946843a346152a5029d37f529bda951e55a8eaad5715aab5ad59a57accebd76562badb161612,0x254a932e5c899323cd991a6cd8b3a7439f3a14f9f068d17f4a8bca749dd3a6eaa536f52a35ab516d5aab2b554b5ab22af58d93,0x24488d264c5952a24b950a64c83366bf9f3ddd09ed68506946833a345952a2b2952574e925a74d08f,0x468d163c789223c293260ca93025ca7f2e5be992decc98f26cd753a6b49d399cf9eca84f474281fa340a90,0x224487162c18d1a0488efe4487d2643d9325e4a94ee5ca712e5b7992dacc98d26cc5f366ad9d34a0f,0x10e14289120c58b023467f1e3be9325dca92ea54a712e534972d9cc96ca64c61366299b3538e,0x10a0bf870df4488f22c5771a2ba8d19cc78cde3c76b223b3912194990c64c9612a52b972878e,0x7cf1dbf7eea03f6b0203483019c182ca1415b0e12c870d5c486a62444f1621e8b1488d,0xe9cb774e9b3b74d1dbb66f1db078f17bd78b9f3e58fdfab80fc90a,0x64c58b364c19b35cd19ad6ad16366aadbb554ddb2970dd3b9708dd3842e9c9f74e8d8d,0xbd62d60bd63262ad93254cd92766cd2b46691a3442d5a1f6ad4c0a],
#[0x4c972a64c93366489b363cf9f168d1834e93fa74df54a8eead46d56ab5ad59957acbebd75b62ba8b161290,0x254a932e5c7993234d9b167cf834283fa341f51a2f6952774e93aa74dc54a6d2a546756a29ab5538f,0x23c78d26445932624a950e5cb83326409b31fcd9afa74d773e7baa141951a0c28d15f4a8a7a54920f,0x8d1a2478d0a44883264c09529fcb96f264c77366389b35bce9ac674e5f3e72e9f3d60d,0x870e14589062c5811e33f8f1df488ef24c9772a53a9729acb96d264c653662b9b3548d,0x10e1c189120468afe3467d1e33c911ddc990ea4c9732a4b69529acb94ca5cb613262c9b30e0e,0x1060bf8709e4488ee2c5751a2b78d19b478cd23c767223b091217c990b24c9572a4a49528f8e,0x1ebc74f9e397cf9c3f7ede040650602f83056c282a21c24b0e1a2890ce8b,0x6ed9b386ed5d3868e9d3376e993b76c1e3b58f1e2b7af153e7a9df3e4afdf247efcf8d,0xc172f60bd73160b593258cd92b66cd53466a5a344ed5a266ad51366a85bb53eddb1b6edcb0e,0xb562b5cb14af58a182e4ec17a562c1232608d93140c991f66c8c0a],
#[0x8d1a2478f0a44883264c09529fcb96f264c77366389b35bce9ac674e613e72f9f3d60d,0x10a0c1870e0458afe346791e3bb9121d4990e24c96f2a4b495299cb94b65cb59325ab993138e,0x10603f8305f4488ee2c475162b98d15ac68cd23c765223ad912164990ae4c9532a49d952878e,0xf9f3c7efddc080ea0c071060b78505a4384ce1c365121b1891184588b22c5571a2a38d18f8e,0x7cf9dbf7eea03f6f020358301a4182ce1415f0e12d870d64486ae24455162248b14f8d,0x3a72e5d3a70edd3776edabc76cdebc64f9e317cf583f7cbdfbf5901fa4810108c,0x305cb193056c98a964c93b36495a3344d1a1c6ad0d88,0x900224c0102800703],
#[0x1060bf8505e4488ee2c5751a2b78d19ac78cce3c765223b091216c990b24c9572a4a29528f0e,0xf9f3d7efde407eee0c075060b88505ac384d21c367122328b117c58ab23454f1a3258f1888e,0x3b76e9e3b70f9e377cf5b3f7cd5fbf6901fb0810174180b20c1570a0a18708d8c,0x1d3a72edd3876edbbc76d1ebc66fdf327efd8407eaa0404f060228304e8b,0xd5a336ed99376ec5c3760e5c2f74e16ba74b1dba56edda778ecc0a,0x44750233e7d2203a9109c4a88da644593232a9d1944e90709],
#[0x3a70e5d3a70edd3676edabc78c9ebc62f9eb07cf973f7cb5fbf5901fa28100e8c,0xd5a326cd58376abdbb65cddbad72e163a72add3a54edd2576ed08a,0x64c18b264c19b25ecd9ad6ad16366aadbb552ddba770dd2b97085d383ee9c9b74e8a8d,0x274a994a64aa53a4569d1ab50895a942ad59f58ace88],
#[0x5ab15ae58a57ac50c172760bd2b1609193046c991f66c8c09,0x2a4e9d5a74cad42556a522b548d62b44b161c5ab0c88],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[]
]
private def cut (k : ℕ) := (limitCodes[k]?.getD 0) &&& 127
private def stop (k : ℕ) := (limitCodes[k]?.getD 0) >>> 7
private def payload (k l : ℕ) : ℕ := ((tileRows[k]?.getD #[])[l-cut k]?).getD 0
private def decode (word : ℕ) : List ℕ :=
  (List.range (word &&& 127)).map (fun j => (word >>> (7+21*j)) &&& 2097151)

private def tailBounds (k : ℕ) : Prop :=
  k+1 ≤ cut k ∧ cut k ≤ stop k ∧ stop k ≤ 119 ∧
    (cut k=k+1 ∨ value k (cut k-1) (k-2) (k-1) < 871017130) ∧
    (stop k=119 ∨ 872415232 ≤ value k (stop k) 0 1)
private instance (k : ℕ) : Decidable (tailBounds k) := by unfold tailBounds; infer_instance

private def rowOK (k : ℕ) : Bool :=
  decide (tailBounds k) && (indices (cut k) (stop k)).all
    (fun l => runsOK k l (decode (payload k l)) 0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok0 : (indices 2 4).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok1 : (indices 4 6).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok2 : (indices 6 8).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok3 : (indices 8 10).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok4 : (indices 10 12).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok5 : (indices 12 14).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok6 : (indices 14 16).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok7 : (indices 16 18).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok8 : (indices 18 20).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok9 : (indices 20 22).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok10 : (indices 22 24).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok11 : (indices 24 26).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok12 : (indices 26 28).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok13 : (indices 28 30).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok14 : (indices 30 32).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok15 : (indices 32 34).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok16 : (indices 34 36).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok17 : (indices 36 38).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok18 : (indices 38 40).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok19 : (indices 40 42).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok20 : (indices 42 44).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok21 : (indices 44 46).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok22 : (indices 46 48).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok23 : (indices 48 50).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok24 : (indices 50 52).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok25 : (indices 52 54).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok26 : (indices 54 56).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok27 : (indices 56 58).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok28 : (indices 58 60).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok29 : (indices 60 62).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok30 : (indices 62 64).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok31 : (indices 64 66).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok32 : (indices 66 68).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok33 : (indices 68 70).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok34 : (indices 70 72).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok35 : (indices 72 74).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok36 : (indices 74 76).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok37 : (indices 76 78).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok38 : (indices 78 80).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok39 : (indices 80 82).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok40 : (indices 82 84).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok41 : (indices 84 86).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok42 : (indices 86 88).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok43 : (indices 88 90).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok44 : (indices 90 92).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok45 : (indices 92 94).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok46 : (indices 94 96).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok47 : (indices 96 98).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok48 : (indices 98 100).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok49 : (indices 100 102).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok50 : (indices 102 104).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok51 : (indices 104 106).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok52 : (indices 106 108).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok53 : (indices 108 110).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok54 : (indices 110 112).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok55 : (indices 112 114).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok56 : (indices 114 116).all rowOK=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok57 : (indices 116 118).all rowOK=true := by decide +kernel

private theorem row_checked (k : ℕ) (lo : 2 ≤ k) (hi : k < 118) : rowOK k=true := by
  by_cases cut : k < 4
  · exact List.all_eq_true.mp ok0 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 6
  · exact List.all_eq_true.mp ok1 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 8
  · exact List.all_eq_true.mp ok2 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 10
  · exact List.all_eq_true.mp ok3 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 12
  · exact List.all_eq_true.mp ok4 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 14
  · exact List.all_eq_true.mp ok5 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 16
  · exact List.all_eq_true.mp ok6 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 18
  · exact List.all_eq_true.mp ok7 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 20
  · exact List.all_eq_true.mp ok8 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 22
  · exact List.all_eq_true.mp ok9 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 24
  · exact List.all_eq_true.mp ok10 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 26
  · exact List.all_eq_true.mp ok11 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 28
  · exact List.all_eq_true.mp ok12 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 30
  · exact List.all_eq_true.mp ok13 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 32
  · exact List.all_eq_true.mp ok14 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 34
  · exact List.all_eq_true.mp ok15 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 36
  · exact List.all_eq_true.mp ok16 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 38
  · exact List.all_eq_true.mp ok17 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 40
  · exact List.all_eq_true.mp ok18 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 42
  · exact List.all_eq_true.mp ok19 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 44
  · exact List.all_eq_true.mp ok20 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 46
  · exact List.all_eq_true.mp ok21 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 48
  · exact List.all_eq_true.mp ok22 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 50
  · exact List.all_eq_true.mp ok23 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 52
  · exact List.all_eq_true.mp ok24 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 54
  · exact List.all_eq_true.mp ok25 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 56
  · exact List.all_eq_true.mp ok26 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 58
  · exact List.all_eq_true.mp ok27 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 60
  · exact List.all_eq_true.mp ok28 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 62
  · exact List.all_eq_true.mp ok29 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 64
  · exact List.all_eq_true.mp ok30 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 66
  · exact List.all_eq_true.mp ok31 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 68
  · exact List.all_eq_true.mp ok32 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 70
  · exact List.all_eq_true.mp ok33 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 72
  · exact List.all_eq_true.mp ok34 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 74
  · exact List.all_eq_true.mp ok35 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 76
  · exact List.all_eq_true.mp ok36 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 78
  · exact List.all_eq_true.mp ok37 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 80
  · exact List.all_eq_true.mp ok38 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 82
  · exact List.all_eq_true.mp ok39 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 84
  · exact List.all_eq_true.mp ok40 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 86
  · exact List.all_eq_true.mp ok41 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 88
  · exact List.all_eq_true.mp ok42 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 90
  · exact List.all_eq_true.mp ok43 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 92
  · exact List.all_eq_true.mp ok44 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 94
  · exact List.all_eq_true.mp ok45 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 96
  · exact List.all_eq_true.mp ok46 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 98
  · exact List.all_eq_true.mp ok47 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 100
  · exact List.all_eq_true.mp ok48 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 102
  · exact List.all_eq_true.mp ok49 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 104
  · exact List.all_eq_true.mp ok50 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 106
  · exact List.all_eq_true.mp ok51 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 108
  · exact List.all_eq_true.mp ok52 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 110
  · exact List.all_eq_true.mp ok53 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 112
  · exact List.all_eq_true.mp ok54 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 114
  · exact List.all_eq_true.mp ok55 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  by_cases cut : k < 116
  · exact List.all_eq_true.mp ok56 k ((mem_indices _ _ _).mpr ⟨by omega,cut⟩)
  exact List.all_eq_true.mp ok57 k ((mem_indices _ _ _).mpr ⟨by omega,hi⟩)


private def emitted : List ℕ := (indices 2 118).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))

private def ordered (q : ℕ) : Prop :=
  ∃ i j k l : ℕ, i<j ∧ j<k ∧ k<l ∧ l<119 ∧ w i+w j+w k+w l=q

private theorem complete (q : ℕ) (lo : 871017130≤q) (hi : q<872415232) (yes : ordered q) : q∈emitted := by
  obtain ⟨i,j,k,l,ij,jk,kl,cap,total⟩ := yes
  have equality : value k l i j=q := by unfold value; omega
  have cert := row_checked k (by omega) (by omega)
  obtain ⟨tested,runs⟩ := Bool.and_eq_true_iff.mp cert
  have bounds : tailBounds k := of_decide_eq_true tested
  obtain ⟨low,order,high,left,right⟩ := bounds
  have loL : cut k≤l := by
    by_contra! early
    have bad := left.resolve_left (by omega)
    have m1 := mono i (k-2) (by omega) (by omega)
    have m2 := mono j (k-1) (by omega) (by omega)
    have m3 := mono l (cut k-1) (by omega) (by omega)
    unfold value at bad equality
    omega
  have hiL : l<stop k := by
    by_contra! late
    have bad := right.resolve_left (by omega)
    have m1 := mono 0 i (by omega) (by omega)
    have m2 := mono 1 j (by omega) (by omega)
    have m3 := mono (stop k) l late cap
    unfold value at bad equality
    omega
  have valid := List.all_eq_true.mp runs l ((mem_indices _ _ _).mpr ⟨loL,hiL⟩)
  rw [← equality]
  unfold emitted
  refine List.mem_flatMap.mpr ⟨k,(mem_indices _ _ _).mpr ⟨by omega,by omega⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨l,(mem_indices _ _ _).mpr ⟨loL,hiL⟩,?_⟩
  exact runs_complete k l _ 0 i j valid (Nat.zero_le _) ij jk (by omega)
    (by rwa [equality]) (by rwa [equality])

private theorem sound (q : ℕ) (seen : q ∈ emitted) :
    871017130 ≤ q ∧ q < 872415232 ∧ ordered q := by
  unfold emitted at seen
  obtain ⟨k,kIn,tail⟩ := List.mem_flatMap.mp seen
  obtain ⟨l,lIn,out⟩ := List.mem_flatMap.mp tail
  obtain ⟨ka,kb⟩ := (mem_indices _ _ _).mp kIn
  obtain ⟨la,lb⟩ := (mem_indices _ _ _).mp lIn
  have validation := row_checked k ka kb
  obtain ⟨tested,runs⟩ := Bool.and_eq_true_iff.mp validation
  have bounds : tailBounds k := of_decide_eq_true tested
  have valid := List.all_eq_true.mp runs l lIn
  obtain ⟨i,j,ij,jk,lo,hi,total⟩ := runs_sound k l _ 0 q valid out
  unfold value at total
  exact ⟨lo,hi,i,j,k,l,ij,jk,by have m := bounds.1; omega,by have m := bounds.2.2.1; omega,by omega⟩
private def pushBit (state : ℕ × ℕ) (value : ℕ) : ℕ × ℕ :=
  let offset := value - 871017130
  (state.1 ||| 2 ^ offset, if state.1.testBit offset then state.2 else state.2 + 1)

private def tracks (state : ℕ × ℕ) (s : Finset ℕ) : Prop :=
  (∀ q, q ∈ s ↔ 871017130 ≤ q ∧ state.1.testBit (q - 871017130) = true) ∧
    state.2 = s.card

private theorem tracks_empty : tracks (0, 0) ∅ := by
  constructor <;> simp

private theorem tracks_push (state : ℕ × ℕ) (s : Finset ℕ) (value : ℕ)
    (valid : tracks state s) (lo : 871017130 ≤ value) : tracks (pushBit state value) (insert value s) := by
  constructor
  · intro q
    change q ∈ insert value s ↔ 871017130 ≤ q ∧
      (state.1 ||| 2 ^ (value - 871017130)).testBit (q - 871017130) = true
    rw [Finset.mem_insert, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      valid.1 q]
    constructor
    · rintro (rfl | ⟨hq, hit⟩)
      · exact ⟨lo, Or.inr rfl⟩
      · exact ⟨hq, Or.inl hit⟩
    · rintro ⟨hq, hit | eq⟩
      · exact Or.inr ⟨hq, hit⟩
      · exact Or.inl (by omega)
  · by_cases seen : value ∈ s
    · have bit := ((valid.1 value).mp seen).2
      simp [pushBit, bit, valid.2, Finset.insert_eq_of_mem seen]
    · have bit : state.1.testBit (value - 871017130) = false := by
        cases test : state.1.testBit (value - 871017130) with
        | false => rfl
        | true => exact (seen ((valid.1 value).mpr ⟨lo, test⟩)).elim
      simp [pushBit, bit, valid.2, Finset.card_insert_of_notMem seen]

private theorem tracks_fold (xs : List ℕ) (state : ℕ × ℕ) (s : Finset ℕ)
    (valid : tracks state s) (bounded : ∀ q ∈ xs, 871017130 ≤ q) :
    tracks (xs.foldl pushBit state) (xs.toFinset ∪ s) := by
  induction xs generalizing state s with
  | nil => simpa using valid
  | cons x xs ih =>
    have low := bounded x (by simp)
    have tail : ∀ q ∈ xs, 871017130 ≤ q := fun q h => bounded q (List.mem_cons_of_mem x h)
    have same : xs.toFinset ∪ insert x s = (x :: xs).toFinset ∪ s := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    change tracks (xs.foldl pushBit (pushBit state x)) ((x :: xs).toFinset ∪ s)
    rw [← same]
    exact ih (pushBit state x) (insert x s) (tracks_push state s x valid low) tail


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


private def rowEmissions (k : ℕ) : List ℕ :=
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)

private theorem joinEmissions {a b x y : List ℕ}
    (ha : a.flatMap rowEmissions = x) (hb : b.flatMap rowEmissions = y) :
    (a ++ b).flatMap rowEmissions = x ++ y := by
  rw [List.flatMap_append, ha, hb]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block2 : List ℕ := eval% (indices 2 4).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block2Eq : (indices 2 4).flatMap rowEmissions = block2 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block4 : List ℕ := eval% (indices 4 6).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4Eq : (indices 4 6).flatMap rowEmissions = block4 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block6 : List ℕ := eval% (indices 6 8).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block6Eq : (indices 6 8).flatMap rowEmissions = block6 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block8 : List ℕ := eval% (indices 8 10).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block8Eq : (indices 8 10).flatMap rowEmissions = block8 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block10 : List ℕ := eval% (indices 10 12).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block10Eq : (indices 10 12).flatMap rowEmissions = block10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block12 : List ℕ := eval% (indices 12 14).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block12Eq : (indices 12 14).flatMap rowEmissions = block12 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block14 : List ℕ := eval% (indices 14 16).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block14Eq : (indices 14 16).flatMap rowEmissions = block14 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block16 : List ℕ := eval% (indices 16 18).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block16Eq : (indices 16 18).flatMap rowEmissions = block16 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block18 : List ℕ := eval% (indices 18 20).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block18Eq : (indices 18 20).flatMap rowEmissions = block18 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block20 : List ℕ := eval% (indices 20 22).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block20Eq : (indices 20 22).flatMap rowEmissions = block20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block22 : List ℕ := eval% (indices 22 24).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block22Eq : (indices 22 24).flatMap rowEmissions = block22 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block24 : List ℕ := eval% (indices 24 26).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block24Eq : (indices 24 26).flatMap rowEmissions = block24 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block26 : List ℕ := eval% (indices 26 28).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block26Eq : (indices 26 28).flatMap rowEmissions = block26 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block28 : List ℕ := eval% (indices 28 30).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block28Eq : (indices 28 30).flatMap rowEmissions = block28 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block30 : List ℕ := eval% (indices 30 32).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block30Eq : (indices 30 32).flatMap rowEmissions = block30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block32 : List ℕ := eval% (indices 32 34).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block32Eq : (indices 32 34).flatMap rowEmissions = block32 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block34 : List ℕ := eval% (indices 34 36).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block34Eq : (indices 34 36).flatMap rowEmissions = block34 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block36 : List ℕ := eval% (indices 36 38).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36Eq : (indices 36 38).flatMap rowEmissions = block36 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block38 : List ℕ := eval% (indices 38 40).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38Eq : (indices 38 40).flatMap rowEmissions = block38 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block40 : List ℕ := eval% (indices 40 42).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block40Eq : (indices 40 42).flatMap rowEmissions = block40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block42 : List ℕ := eval% (indices 42 44).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block42Eq : (indices 42 44).flatMap rowEmissions = block42 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block44 : List ℕ := eval% (indices 44 46).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block44Eq : (indices 44 46).flatMap rowEmissions = block44 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block46 : List ℕ := eval% (indices 46 48).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block46Eq : (indices 46 48).flatMap rowEmissions = block46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block48 : List ℕ := eval% (indices 48 50).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block48Eq : (indices 48 50).flatMap rowEmissions = block48 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block50 : List ℕ := eval% (indices 50 52).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block50Eq : (indices 50 52).flatMap rowEmissions = block50 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block52 : List ℕ := eval% (indices 52 54).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block52Eq : (indices 52 54).flatMap rowEmissions = block52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block54 : List ℕ := eval% (indices 54 56).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block54Eq : (indices 54 56).flatMap rowEmissions = block54 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block56 : List ℕ := eval% (indices 56 58).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block56Eq : (indices 56 58).flatMap rowEmissions = block56 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block58 : List ℕ := eval% (indices 58 60).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58Eq : (indices 58 60).flatMap rowEmissions = block58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block60 : List ℕ := eval% (indices 60 62).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block60Eq : (indices 60 62).flatMap rowEmissions = block60 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block62 : List ℕ := eval% (indices 62 64).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block62Eq : (indices 62 64).flatMap rowEmissions = block62 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block64 : List ℕ := eval% (indices 64 66).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block64Eq : (indices 64 66).flatMap rowEmissions = block64 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block66 : List ℕ := eval% (indices 66 68).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block66Eq : (indices 66 68).flatMap rowEmissions = block66 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block68 : List ℕ := eval% (indices 68 70).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block68Eq : (indices 68 70).flatMap rowEmissions = block68 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block70 : List ℕ := eval% (indices 70 72).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block70Eq : (indices 70 72).flatMap rowEmissions = block70 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block72 : List ℕ := eval% (indices 72 74).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block72Eq : (indices 72 74).flatMap rowEmissions = block72 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block74 : List ℕ := eval% (indices 74 76).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block74Eq : (indices 74 76).flatMap rowEmissions = block74 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block76 : List ℕ := eval% (indices 76 78).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block76Eq : (indices 76 78).flatMap rowEmissions = block76 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block78 : List ℕ := eval% (indices 78 80).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block78Eq : (indices 78 80).flatMap rowEmissions = block78 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block80 : List ℕ := eval% (indices 80 82).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block80Eq : (indices 80 82).flatMap rowEmissions = block80 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block82 : List ℕ := eval% (indices 82 84).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block82Eq : (indices 82 84).flatMap rowEmissions = block82 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block84 : List ℕ := eval% (indices 84 86).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block84Eq : (indices 84 86).flatMap rowEmissions = block84 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block86 : List ℕ := eval% (indices 86 88).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block86Eq : (indices 86 88).flatMap rowEmissions = block86 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block88 : List ℕ := eval% (indices 88 90).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block88Eq : (indices 88 90).flatMap rowEmissions = block88 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block90 : List ℕ := eval% (indices 90 92).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block90Eq : (indices 90 92).flatMap rowEmissions = block90 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block92 : List ℕ := eval% (indices 92 94).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block92Eq : (indices 92 94).flatMap rowEmissions = block92 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block94 : List ℕ := eval% (indices 94 96).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block94Eq : (indices 94 96).flatMap rowEmissions = block94 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block96 : List ℕ := eval% (indices 96 98).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block96Eq : (indices 96 98).flatMap rowEmissions = block96 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block98 : List ℕ := eval% (indices 98 100).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block98Eq : (indices 98 100).flatMap rowEmissions = block98 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block100 : List ℕ := eval% (indices 100 102).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block100Eq : (indices 100 102).flatMap rowEmissions = block100 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block102 : List ℕ := eval% (indices 102 104).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block102Eq : (indices 102 104).flatMap rowEmissions = block102 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block104 : List ℕ := eval% (indices 104 106).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block104Eq : (indices 104 106).flatMap rowEmissions = block104 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block106 : List ℕ := eval% (indices 106 108).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block106Eq : (indices 106 108).flatMap rowEmissions = block106 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block108 : List ℕ := eval% (indices 108 110).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block108Eq : (indices 108 110).flatMap rowEmissions = block108 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block110 : List ℕ := eval% (indices 110 112).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block110Eq : (indices 110 112).flatMap rowEmissions = block110 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block112 : List ℕ := eval% (indices 112 114).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block112Eq : (indices 112 114).flatMap rowEmissions = block112 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block114 : List ℕ := eval% (indices 114 116).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block114Eq : (indices 114 116).flatMap rowEmissions = block114 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block116 : List ℕ := eval% (indices 116 118).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block116Eq : (indices 116 118).flatMap rowEmissions = block116 := by decide +kernel

private def lowPoints := block2 ++ block4 ++ block6 ++ block8 ++ block10 ++ block12 ++ block14 ++ block16 ++ block18 ++ block20 ++ block22 ++ block24 ++ block26 ++ block28 ++ block30 ++ block32 ++ block34 ++ block36 ++ block38 ++ block40 ++ block42 ++ block44 ++ block46 ++ block48 ++ block50 ++ block52 ++ block54 ++ block56 ++ block58 ++ block60 ++ block62 ++ block64 ++ block66 ++ block68 ++ block70 ++ block72 ++ block74 ++ block76 ++ block78 ++ block80 ++ block82 ++ block84 ++ block86 ++ block88 ++ block90 ++ block92 ++ block94 ++ block96 ++ block98 ++ block100 ++ block102 ++ block104 ++ block106 ++ block108 ++ block110 ++ block112 ++ block114 ++ block116
private def points := lowPoints ++ [871328712]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem indexSplit : indices 2 118 = indices 2 4 ++ indices 4 6 ++ indices 6 8 ++ indices 8 10 ++ indices 10 12 ++ indices 12 14 ++ indices 14 16 ++ indices 16 18 ++ indices 18 20 ++ indices 20 22 ++ indices 22 24 ++ indices 24 26 ++ indices 26 28 ++ indices 28 30 ++ indices 30 32 ++ indices 32 34 ++ indices 34 36 ++ indices 36 38 ++ indices 38 40 ++ indices 40 42 ++ indices 42 44 ++ indices 44 46 ++ indices 46 48 ++ indices 48 50 ++ indices 50 52 ++ indices 52 54 ++ indices 54 56 ++ indices 56 58 ++ indices 58 60 ++ indices 60 62 ++ indices 62 64 ++ indices 64 66 ++ indices 66 68 ++ indices 68 70 ++ indices 70 72 ++ indices 72 74 ++ indices 74 76 ++ indices 76 78 ++ indices 78 80 ++ indices 80 82 ++ indices 82 84 ++ indices 84 86 ++ indices 86 88 ++ indices 88 90 ++ indices 90 92 ++ indices 92 94 ++ indices 94 96 ++ indices 96 98 ++ indices 98 100 ++ indices 100 102 ++ indices 102 104 ++ indices 104 106 ++ indices 106 108 ++ indices 108 110 ++ indices 110 112 ++ indices 112 114 ++ indices 114 116 ++ indices 116 118 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem emissionsEq : emitted = lowPoints := by
  have through2 := joinEmissions block2Eq block4Eq
  have through3 := joinEmissions through2 block6Eq
  have through4 := joinEmissions through3 block8Eq
  have through5 := joinEmissions through4 block10Eq
  have through6 := joinEmissions through5 block12Eq
  have through7 := joinEmissions through6 block14Eq
  have through8 := joinEmissions through7 block16Eq
  have through9 := joinEmissions through8 block18Eq
  have through10 := joinEmissions through9 block20Eq
  have through11 := joinEmissions through10 block22Eq
  have through12 := joinEmissions through11 block24Eq
  have through13 := joinEmissions through12 block26Eq
  have through14 := joinEmissions through13 block28Eq
  have through15 := joinEmissions through14 block30Eq
  have through16 := joinEmissions through15 block32Eq
  have through17 := joinEmissions through16 block34Eq
  have through18 := joinEmissions through17 block36Eq
  have through19 := joinEmissions through18 block38Eq
  have through20 := joinEmissions through19 block40Eq
  have through21 := joinEmissions through20 block42Eq
  have through22 := joinEmissions through21 block44Eq
  have through23 := joinEmissions through22 block46Eq
  have through24 := joinEmissions through23 block48Eq
  have through25 := joinEmissions through24 block50Eq
  have through26 := joinEmissions through25 block52Eq
  have through27 := joinEmissions through26 block54Eq
  have through28 := joinEmissions through27 block56Eq
  have through29 := joinEmissions through28 block58Eq
  have through30 := joinEmissions through29 block60Eq
  have through31 := joinEmissions through30 block62Eq
  have through32 := joinEmissions through31 block64Eq
  have through33 := joinEmissions through32 block66Eq
  have through34 := joinEmissions through33 block68Eq
  have through35 := joinEmissions through34 block70Eq
  have through36 := joinEmissions through35 block72Eq
  have through37 := joinEmissions through36 block74Eq
  have through38 := joinEmissions through37 block76Eq
  have through39 := joinEmissions through38 block78Eq
  have through40 := joinEmissions through39 block80Eq
  have through41 := joinEmissions through40 block82Eq
  have through42 := joinEmissions through41 block84Eq
  have through43 := joinEmissions through42 block86Eq
  have through44 := joinEmissions through43 block88Eq
  have through45 := joinEmissions through44 block90Eq
  have through46 := joinEmissions through45 block92Eq
  have through47 := joinEmissions through46 block94Eq
  have through48 := joinEmissions through47 block96Eq
  have through49 := joinEmissions through48 block98Eq
  have through50 := joinEmissions through49 block100Eq
  have through51 := joinEmissions through50 block102Eq
  have through52 := joinEmissions through51 block104Eq
  have through53 := joinEmissions through52 block106Eq
  have through54 := joinEmissions through53 block108Eq
  have through55 := joinEmissions through54 block110Eq
  have through56 := joinEmissions through55 block112Eq
  have through57 := joinEmissions through56 block114Eq
  have through58 := joinEmissions through57 block116Eq
  exact (congrArg (fun xs : List ℕ => xs.flatMap rowEmissions) indexSplit).trans through58

private def support (q : ℕ) : Prop := ordered q ∨ q=871328712

private theorem law (q : ℕ) : q∈points ↔ 871017130≤q ∧ q<871017130+1398102 ∧ support q := by
  have memberships : q∈lowPoints ↔ (871017130≤q ∧ q<872415232 ∧ ordered q) := by
    rw [← emissionsEq]
    exact ⟨sound q,fun h => complete q h.1 h.2.1 h.2.2⟩
  change _ ↔ 871017130≤q ∧ q<872415232 ∧ support q
  simp only [points,List.mem_append,List.mem_singleton,support,memberships]
  constructor
  · rintro (⟨a,b,w⟩ | rfl)
    · exact ⟨a,b,Or.inl w⟩
    · exact ⟨by decide,by decide,Or.inr rfl⟩
  · rintro ⟨a,b,w|w⟩
    · exact Or.inl ⟨a,b,w⟩
    · exact Or.inr w

private def state0 : ℕ × ℕ := (0, 0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state1 : ℕ × ℕ := eval% block2.foldl pushBit state0
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state1Eq : block2.foldl pushBit state0 = state1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state2 : ℕ × ℕ := eval% block4.foldl pushBit state1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state2Eq : block4.foldl pushBit state1 = state2 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state3 : ℕ × ℕ := eval% block6.foldl pushBit state2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state3Eq : block6.foldl pushBit state2 = state3 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state4 : ℕ × ℕ := eval% block8.foldl pushBit state3
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state4Eq : block8.foldl pushBit state3 = state4 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state5 : ℕ × ℕ := eval% block10.foldl pushBit state4
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state5Eq : block10.foldl pushBit state4 = state5 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state6 : ℕ × ℕ := eval% block12.foldl pushBit state5
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state6Eq : block12.foldl pushBit state5 = state6 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state7 : ℕ × ℕ := eval% block14.foldl pushBit state6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state7Eq : block14.foldl pushBit state6 = state7 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state8 : ℕ × ℕ := eval% block16.foldl pushBit state7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state8Eq : block16.foldl pushBit state7 = state8 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state9 : ℕ × ℕ := eval% block18.foldl pushBit state8
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state9Eq : block18.foldl pushBit state8 = state9 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state10 : ℕ × ℕ := eval% block20.foldl pushBit state9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state10Eq : block20.foldl pushBit state9 = state10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state11 : ℕ × ℕ := eval% block22.foldl pushBit state10
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state11Eq : block22.foldl pushBit state10 = state11 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state12 : ℕ × ℕ := eval% block24.foldl pushBit state11
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state12Eq : block24.foldl pushBit state11 = state12 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state13 : ℕ × ℕ := eval% block26.foldl pushBit state12
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state13Eq : block26.foldl pushBit state12 = state13 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state14 : ℕ × ℕ := eval% block28.foldl pushBit state13
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state14Eq : block28.foldl pushBit state13 = state14 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state15 : ℕ × ℕ := eval% block30.foldl pushBit state14
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state15Eq : block30.foldl pushBit state14 = state15 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state16 : ℕ × ℕ := eval% block32.foldl pushBit state15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state16Eq : block32.foldl pushBit state15 = state16 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state17 : ℕ × ℕ := eval% block34.foldl pushBit state16
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state17Eq : block34.foldl pushBit state16 = state17 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state18 : ℕ × ℕ := eval% block36.foldl pushBit state17
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state18Eq : block36.foldl pushBit state17 = state18 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state19 : ℕ × ℕ := eval% block38.foldl pushBit state18
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state19Eq : block38.foldl pushBit state18 = state19 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state20 : ℕ × ℕ := eval% block40.foldl pushBit state19
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state20Eq : block40.foldl pushBit state19 = state20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state21 : ℕ × ℕ := eval% block42.foldl pushBit state20
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state21Eq : block42.foldl pushBit state20 = state21 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state22 : ℕ × ℕ := eval% block44.foldl pushBit state21
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state22Eq : block44.foldl pushBit state21 = state22 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state23 : ℕ × ℕ := eval% block46.foldl pushBit state22
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state23Eq : block46.foldl pushBit state22 = state23 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state24 : ℕ × ℕ := eval% block48.foldl pushBit state23
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state24Eq : block48.foldl pushBit state23 = state24 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state25 : ℕ × ℕ := eval% block50.foldl pushBit state24
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state25Eq : block50.foldl pushBit state24 = state25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state26 : ℕ × ℕ := eval% block52.foldl pushBit state25
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state26Eq : block52.foldl pushBit state25 = state26 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state27 : ℕ × ℕ := eval% block54.foldl pushBit state26
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state27Eq : block54.foldl pushBit state26 = state27 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state28 : ℕ × ℕ := eval% block56.foldl pushBit state27
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state28Eq : block56.foldl pushBit state27 = state28 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state29 : ℕ × ℕ := eval% block58.foldl pushBit state28
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state29Eq : block58.foldl pushBit state28 = state29 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state30 : ℕ × ℕ := eval% block60.foldl pushBit state29
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state30Eq : block60.foldl pushBit state29 = state30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state31 : ℕ × ℕ := eval% block62.foldl pushBit state30
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state31Eq : block62.foldl pushBit state30 = state31 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state32 : ℕ × ℕ := eval% block64.foldl pushBit state31
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state32Eq : block64.foldl pushBit state31 = state32 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state33 : ℕ × ℕ := eval% block66.foldl pushBit state32
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state33Eq : block66.foldl pushBit state32 = state33 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state34 : ℕ × ℕ := eval% block68.foldl pushBit state33
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state34Eq : block68.foldl pushBit state33 = state34 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state35 : ℕ × ℕ := eval% block70.foldl pushBit state34
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state35Eq : block70.foldl pushBit state34 = state35 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state36 : ℕ × ℕ := eval% block72.foldl pushBit state35
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state36Eq : block72.foldl pushBit state35 = state36 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state37 : ℕ × ℕ := eval% block74.foldl pushBit state36
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state37Eq : block74.foldl pushBit state36 = state37 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state38 : ℕ × ℕ := eval% block76.foldl pushBit state37
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state38Eq : block76.foldl pushBit state37 = state38 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state39 : ℕ × ℕ := eval% block78.foldl pushBit state38
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state39Eq : block78.foldl pushBit state38 = state39 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state40 : ℕ × ℕ := eval% block80.foldl pushBit state39
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state40Eq : block80.foldl pushBit state39 = state40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state41 : ℕ × ℕ := eval% block82.foldl pushBit state40
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state41Eq : block82.foldl pushBit state40 = state41 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state42 : ℕ × ℕ := eval% block84.foldl pushBit state41
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state42Eq : block84.foldl pushBit state41 = state42 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state43 : ℕ × ℕ := eval% block86.foldl pushBit state42
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state43Eq : block86.foldl pushBit state42 = state43 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state44 : ℕ × ℕ := eval% block88.foldl pushBit state43
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state44Eq : block88.foldl pushBit state43 = state44 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state45 : ℕ × ℕ := eval% block90.foldl pushBit state44
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state45Eq : block90.foldl pushBit state44 = state45 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state46 : ℕ × ℕ := eval% block92.foldl pushBit state45
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state46Eq : block92.foldl pushBit state45 = state46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state47 : ℕ × ℕ := eval% block94.foldl pushBit state46
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state47Eq : block94.foldl pushBit state46 = state47 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state48 : ℕ × ℕ := eval% block96.foldl pushBit state47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state48Eq : block96.foldl pushBit state47 = state48 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state49 : ℕ × ℕ := eval% block98.foldl pushBit state48
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state49Eq : block98.foldl pushBit state48 = state49 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state50 : ℕ × ℕ := eval% block100.foldl pushBit state49
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state50Eq : block100.foldl pushBit state49 = state50 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state51 : ℕ × ℕ := eval% block102.foldl pushBit state50
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state51Eq : block102.foldl pushBit state50 = state51 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state52 : ℕ × ℕ := eval% block104.foldl pushBit state51
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state52Eq : block104.foldl pushBit state51 = state52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state53 : ℕ × ℕ := eval% block106.foldl pushBit state52
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state53Eq : block106.foldl pushBit state52 = state53 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state54 : ℕ × ℕ := eval% block108.foldl pushBit state53
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state54Eq : block108.foldl pushBit state53 = state54 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state55 : ℕ × ℕ := eval% block110.foldl pushBit state54
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state55Eq : block110.foldl pushBit state54 = state55 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state56 : ℕ × ℕ := eval% block112.foldl pushBit state55
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state56Eq : block112.foldl pushBit state55 = state56 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state57 : ℕ × ℕ := eval% block114.foldl pushBit state56
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state57Eq : block114.foldl pushBit state56 = state57 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state58 : ℕ × ℕ := eval% block116.foldl pushBit state57
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state58Eq : block116.foldl pushBit state57 = state58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state59 : ℕ × ℕ := eval% ([871328712]).foldl pushBit state58
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state59Eq : ([871328712]).foldl pushBit state58 = state59 := by decide +kernel

private theorem joinBitmap {left right : List ℕ} {start middle finish : ℕ × ℕ}
    (first : left.foldl pushBit start = middle) (second : right.foldl pushBit middle = finish) :
    (left ++ right).foldl pushBit start = finish :=
  List.foldl_append.trans ((congrArg (right.foldl pushBit) first).trans second)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem foldPoints : points.foldl pushBit state0 = state59 := by
  have joined2 := joinBitmap state1Eq state2Eq
  have joined3 := joinBitmap joined2 state3Eq
  have joined4 := joinBitmap joined3 state4Eq
  have joined5 := joinBitmap joined4 state5Eq
  have joined6 := joinBitmap joined5 state6Eq
  have joined7 := joinBitmap joined6 state7Eq
  have joined8 := joinBitmap joined7 state8Eq
  have joined9 := joinBitmap joined8 state9Eq
  have joined10 := joinBitmap joined9 state10Eq
  have joined11 := joinBitmap joined10 state11Eq
  have joined12 := joinBitmap joined11 state12Eq
  have joined13 := joinBitmap joined12 state13Eq
  have joined14 := joinBitmap joined13 state14Eq
  have joined15 := joinBitmap joined14 state15Eq
  have joined16 := joinBitmap joined15 state16Eq
  have joined17 := joinBitmap joined16 state17Eq
  have joined18 := joinBitmap joined17 state18Eq
  have joined19 := joinBitmap joined18 state19Eq
  have joined20 := joinBitmap joined19 state20Eq
  have joined21 := joinBitmap joined20 state21Eq
  have joined22 := joinBitmap joined21 state22Eq
  have joined23 := joinBitmap joined22 state23Eq
  have joined24 := joinBitmap joined23 state24Eq
  have joined25 := joinBitmap joined24 state25Eq
  have joined26 := joinBitmap joined25 state26Eq
  have joined27 := joinBitmap joined26 state27Eq
  have joined28 := joinBitmap joined27 state28Eq
  have joined29 := joinBitmap joined28 state29Eq
  have joined30 := joinBitmap joined29 state30Eq
  have joined31 := joinBitmap joined30 state31Eq
  have joined32 := joinBitmap joined31 state32Eq
  have joined33 := joinBitmap joined32 state33Eq
  have joined34 := joinBitmap joined33 state34Eq
  have joined35 := joinBitmap joined34 state35Eq
  have joined36 := joinBitmap joined35 state36Eq
  have joined37 := joinBitmap joined36 state37Eq
  have joined38 := joinBitmap joined37 state38Eq
  have joined39 := joinBitmap joined38 state39Eq
  have joined40 := joinBitmap joined39 state40Eq
  have joined41 := joinBitmap joined40 state41Eq
  have joined42 := joinBitmap joined41 state42Eq
  have joined43 := joinBitmap joined42 state43Eq
  have joined44 := joinBitmap joined43 state44Eq
  have joined45 := joinBitmap joined44 state45Eq
  have joined46 := joinBitmap joined45 state46Eq
  have joined47 := joinBitmap joined46 state47Eq
  have joined48 := joinBitmap joined47 state48Eq
  have joined49 := joinBitmap joined48 state49Eq
  have joined50 := joinBitmap joined49 state50Eq
  have joined51 := joinBitmap joined50 state51Eq
  have joined52 := joinBitmap joined51 state52Eq
  have joined53 := joinBitmap joined52 state53Eq
  have joined54 := joinBitmap joined53 state54Eq
  have joined55 := joinBitmap joined54 state55Eq
  have joined56 := joinBitmap joined55 state56Eq
  have joined57 := joinBitmap joined56 state57Eq
  have joined58 := joinBitmap joined57 state58Eq
  have joined59 := joinBitmap joined58 state59Eq
  exact joined59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem finalCount : state59.2 = 8152 := by decide +kernel

private theorem distinct : points.toFinset.card = 8152 := by
  have bounded : ∀ q ∈ points, 871017130 ≤ q := fun q h => ((law q).mp h).1
  have certificate := tracks_fold points state0 ∅ tracks_empty bounded
  rw [foldPoints, Finset.union_empty] at certificate
  exact certificate.2.symm.trans finalCount

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3
  have computed := relative_count support points 871017130 1398102 8152 1389950
    law distinct (by decide)
  refine (congrArg Finset.card ?_).trans computed
  ext offset
  simp only [mem_filter]
  apply and_congr Iff.rfl
  apply not_congr
  unfold support ordered
  apply or_congr ?_ Iff.rfl
  constructor <;> rintro ⟨i,j,k,l,ij,jk,kl,cap,total⟩ <;>
    refine ⟨i,j,k,l,ij,jk,kl,cap,?_⟩
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 871017130 + offset at total
    rw [← weight_eq i (by omega),← weight_eq j (by omega),← weight_eq k (by omega),← weight_eq l cap] at total
    exact total
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 871017130 + offset
    rw [weight_eq i (by omega),weight_eq j (by omega),weight_eq k (by omega),weight_eq l cap] at total
    exact total

end Grid85
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := Grid85.answer
