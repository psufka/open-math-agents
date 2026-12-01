import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  decide (i < j ∧ 864092160 ≤ value k l i j ∧ value k l i j < 864950318)

private def emitGrid (k l a b left right : ℕ) : List ℕ :=
  if left=right then [] else
  (indices a b).flatMap fun i =>
    ((indices left right).filter (validPoint k l i)).map (value k l i)

private theorem grid_iff (k l a b left right q : ℕ) :
    q ∈ emitGrid k l a b left right ↔
      ∃ i j : ℕ, a ≤ i ∧ i < b ∧ left ≤ j ∧ j < right ∧ i < j ∧
        864092160 ≤ q ∧ q < 864950318 ∧ value k l i j=q := by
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
    (leftL code=0 ∨ value k l (endK code-1) (leftL code-1) < 864092160) ∧
    (rightL code=k ∨ 864950318 ≤ value k l a (rightL code))

private instance (k l a code : ℕ) : Decidable (spanOK k l a code) := by
  unfold spanOK
  infer_instance

private def runsOK (k l : ℕ) : List ℕ → ℕ → Bool
  | [], a => decide (k ≤ a+1 ∨ 864950318 ≤ value k l a (a+1))
  | x::rest, a => decide (spanOK k l a x) && runsOK k l rest (endK x)

private def emitRuns (k l : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::rest, a => emitGrid k l a (endK x) (leftL x) (rightL x) ++ emitRuns k l rest (endK x)

private theorem runs_complete (k l : ℕ) (xs : List ℕ) (a i j : ℕ)
    (valid : runsOK k l xs a=true) (lo : a ≤ i) (ij : i < j) (jk : j < k) (cap : k < 119)
    (inLeft : 864092160 ≤ value k l i j) (inRight : value k l i j < 864950318) :
    value k l i j ∈ emitRuns k l xs a := by
  induction xs generalizing a with
  | nil =>
      have last : k ≤ a+1 ∨ 864950318 ≤ value k l a (a+1) := of_decide_eq_true valid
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
    ∃ i j : ℕ, i<j ∧ j<k ∧ 864092160 ≤ q ∧ q < 864950318 ∧ value k l i j=q := by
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

private def limitCodes : Array ℕ := #[0,0,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15350,15350,15350,15350,15350,15350,15350,15350,15222,15222,15222,15222,15222,15222,15222,15222,15222,15222,15222,15221,15221,15221,15220,15220,15219,15219,15219,15219,15218,15216,15216,15216,15216,15087,14959,14959,14958,14957,14956,14827,14825,14824,14823,14694,14694,14564,14563,14434,14432,14432,14430,14430,14299,14298,14299,14172,14045,13918,13791,13792,13409,13282,13283,13156,13029,13158,13287,13416,13545,13674,13803,13932,14061,14190,14319,14448,14577,14706,14835,14964,15093,15222,0]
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
#[0x122246911a24891083],
#[0x488512544852a3409521f4a94e85],
#[0x8d0a248890a5487d3243a9929c4c98c86],
#[0x223e811a13e9111d4a8cda548613242a9d2134e94688],
#[0x42790223e7d1203c8d09d4884e24446d2a334952154c90909],
#[0x213c7d09f3c88f9d4684da4426922230951134a8c808],
#[0x203a7d09d3c84f9d447ce23406d1a134910964888a08],
#[0x74b1b3a60d1d3460f1a2e78d963e6ca86],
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
#[0xddb366edda82],
#[0x1bb76ae1bb470e1983],
#[0x376cd5c3768e5c3372e5904],
#[0x1c386ee5c3674e9a83,0xd5a346cd59b86ec9cb860e9caf74e9706],
#[0xd9ab56edda3870cdd3a64edd2e76ed686,0x1a3364d5a306ad57b66ab5bb758e5c2b74e14ba72a1d3a4eedd1f76ecd8b],
#[0xf1dbb78f1d02,0x1b3568ddbb372e193a74c1dbb58f1da378f1087,0x19b262d19b068d17b568b5b3558ddbab70dd4b9709dd384ae9ca474e918b],
#[0x7af5d01,0x1ab568ddab370dd93870c5d3960e9d2f76e963b76ade3b40f1e1d7af090b,0x64c98b364c19b35ed19ae68d16b56ab1bb656ddba970dd3b87095cb848e9ca274e8f8d],
#[0x3c78e9ebc72f9eb87cf9b84,0xd5a336ed99376ec5c3760e1c2f74e16ba74b1dba54edda778ec60a,0x3264c19b25ad1a2c6ad55b66aa1bb64eddba570dd1387081cb83ce9c1b74e4d0c],
#[0xedd3976edc3c76d5ebc68f9eb37efd906,0x64c98b364c19b35ed19ad6ad56376aadbb654ddba870dd3b87091cb846e9ca174e8f0d,0x5cb56305ead83054c582964c93b3648d9b340d199d68d0c09],
#[0x3f7cf5fbf7901fbb8101d04,0x1d3a72edd3776edb3c76cdebc64f9eb17cf983f7cbdfbf5b01fa4810110b,0x18b05ec982e64c96b364b1a3356d1a2a6ad53b66a91bb644ddb9f70dcd8b,0xb162b5cb53af5a997ae4ac17a460c113160859303ec989d64c8d8a],
#[0x8305f81,0x203f7f0203e8305e03,0x3f7eee0406f060358305a04,0x70ddb3a72d5d3a68eddb278f163e7aadf3e52fdf277efd289,0x5ab162f5cad82f54c182864c13b264959b242cd99d68ccc09,0x274a993a74aa53a456a112b52855ab3eb159b58b0408],
#[0x20c17f0a0bd8509e03,0x4080fa0c079060bb8509d04,0x1fbe76fdfba80fdbc080da0c1690a0b08509787,0x376ed9c386ae9cb474e99bb74c9dbb62f1dac7af15bd7aa1f3e4efdf247efd10c,0x2d58ad7ad52c17a760c12b2609193144c992166c8d88,0x9d2244e951a74c8942742a539f54a0eab50715a936ad51956aca8a],
#[0x1060bf870dd82,0xfdfbe8101e4182ee142750e139870dc06,0x1ebc76fdfba80fdac080d20c1650e12c870d587,0x376cd5bb768e5c3374e993b74bddbb5cf1da878f13bd7891f3d44f9f1f7ef8c8c,0x15ab54b15a958b13ad589572d48bd6a35eb90b05e818303ac581b64c0a8b,0x223e852213e9111d4a88e25486d324329d2154e94a08],
#[0x80fdfc080fa0c1790a13b8911d05,0x3f7efa04077060ba8505bc284da1c36b121b48911988,0x78f1d3d78e5f3e70fdfb7810194180be0c15b0a0a7850934384961c3451219b891068d,0x1ab468d5ab36edd9386ec5c3860e5c2f74e573a74b5dbb56f1d9c78f0a8b,0x14274ca53a556a522b54895ab42b159f58b0d87,0x500122a00782],
#[0x1122438b16082,0x1fbf7d060bb8509c4386de2446b162338b15907,0xf9ebc7efddc07eea04073060b785059c386ca243611222f8b1558a,0x3b76e9e3b6cf5e357cf9a3f7ccdfbf650202c8305388,0x3366c9a3460d5a2f6ad56b76eb1c3756e1c2a72e143a729dd3a4aedd1b76ec98c,0x4070f213a7509f3888f9b4480d2340651a130910954888909],
#[0x43870a2c483162c08d19f84,0x3e7cf5fbf7901fbb8301d4182e61416b0e1b4891194588be2c55b1a2a78d1930c,0x7cf9dbf7eea03f6d020358301a4182ce1415f0a12d870d64486ae24455162228b14f8d,0xe9d3976edbbc76cdf3d64f9f307ef97bf7eba03f4b020248300b0a,0x193060c992f68cd63568adab552d9aa76ed92b76e91c3740e1c1d72e0d8b],
#[0x10e1c189120468afe3467d1e33c8f1dd86,0xfdfbb8101c4182d6142650e131870d84486b6244591622a8b1538a,0x3e7ae9fbe70fdfb780fd9c080ca0c061060af8505543849e1c34b1219f8910e0c,0x72e1bba72d9d3a6aeddb378ed7bc78b5f3d58fdf2b7efd489,0xb962d60bd63262ad93254cd92766cd2b4668da3442d5a1d6ad4c8a],
#[0x9122301,0x214183121c08b15fc68af6346791e3bb9121d07,0x3e7cedfbf7501fb68101ac182ce1415d0a12d870d64486ae24455162228b14f8c,0x76edd3c76e5e3c70f9eb77cf9b3f7ed603f610202f8305642828a1423f0e11d870cb0d,0x376ed9c376ae9cb474e99bb74c9dbb60f1e2b7af14be7a9df3e4cfdf237efd08c,0x172c56b96aa5eb54af5ca18304ec582564c1232628d93244cd91c66cca8b],
#[0x1264469326282,0x23c78d224459326203,0x830604488fe2c47b162bc8d19dc78eea4476f224369325a09,0x7af1d3e7ae5f3e70fdfb7810194180c20c15f0a0a885093c3849a1c3491219d8910c8d,0xedd3976edc3c76d5ebc68f9eb37efd9407eae0405506024830510a,0x1ab568ddb3370dd93870c5d3960e9d2f76e963b76ade3b42f1e1e7af0b0b,0x2a4ea15ab4eb15a458b112d587d72d36bd6985eb8588],
#[0x1264c7952a302,0x8f1e34891164c9892a4c3952a105,0x8d1a2c78f12448872a4c1952a005,0x8305fc282fa1c27b0e1bc8b15dc68ae23466f1e3358f1da4890ca4c85d264ad952938d,0x76e9d3b76e5e3c6af5eb47cf99bf7eca04057060258305209,0xe5c3774e5b3a74d5dba68eddb378ed7bc78b9f3e58fdf2b7efd48a,0x66c993366c5a3360d1a2f6ad17356ab5bb658e1bab70e14ba709dd394ce9d2476e8d0d,0x213a7d09e3c88f9d4684da442692222e951114a8c688],
#[0x12a549972e402,0x91223c9931a54a8b2e544972e185,0x8f1e2c891124c9872a541972df85,0x23458b1e3448f1e1c99306549812a53f972df07,0x8301fc182fa244771623a8b15cc68cd63c765223ad912164990ae4c9532a49d9528b0d,0x3a74e5dba6eeddb678ed9bd78c9f3d62f9f307ef97bf7eb603f4b02022830068c,0x376cd9c376ae9c3474e99bb74c9dbb60f1e2b7af14be7a9df3e4afdf227efcf8c,0xc98b064c97b364b5a3358d5a2b6ad55376a9dbb64cddba570dd138707dcb838e9c1574e4a0e],
#[0x1325cb9932502,0x9932501,0x254a912e5c69932283,0x8f1e349931654a872e5c19932005,0x11a3448f1e1c9930654a7f2e5be9931d86,0x458b12345851e3c1911e04992fe54a7d2e5bb9931d08,0x3f7efa03f79060bb8505d4384e61c371121b78911b4588d22c5671a2af8d197478cae3c7552239f9120d90,0x376cd9c376ae9c3474e99bb74c9dbb60f1e2b7af14be7a9df3e4afdf227efcf8c,0x3468cdb3564ddab16edd8386ebdc385ae9d2c76ed388,0x5eb55af5ca982f52c582764c52b264919b23ecd99b68cc689],
#[0x9b36581,0x25cb95326499b36383,0x952a4cb972264c8f366469b36285,0x24c88f264c6952a2cb971264c87366419b36007,0x11a3458f1e2488f0e44885264c1952a04b96fe64b7d3263d9b35d8a,0x1162c38d1a0c78f024c97f2a4bc9529dcb96ea64b71326379b3590a,0x10e1c28b160c78efe44879264bb9529d4b96d664b67326329b3558a,0x1fbf77020388301b4182d61c2650e1b0890d74488b62c457162a98d14b0b,0x1a3464d5ab06cd57376cb5c3758e5c2b74e153a72a5d3a4eedd2176ecf0b,0x305ebd8305cc582d64c963366ada3352d1a276ad13356a91b3542ddb1f6edcd8c,0x48891a546892a442992204e94fa74c7542736a539a549c889],
#[0x9d3a601,0x4c992e6cd953a6c99d3a404,0x1325c9993244d991e6cd8d3a6c59d3a206,0x12a549972e44c991e6cd8b3a6c39d3a106,0x91223c9931a54a8b2e544972e1cc970a64c83366c09d39e89,0x23468b1e3448f1e1c99306549812e53f972df4c98f26cd753a6b39d3990b,0x224487162428d1a0c890fe4c87d264bd9529dcb94e65cb71325b69931acd98c66cd613a69f9d38d8f,0x10e14289120c58b023467f1e3be9325dca92ea54a732e534972d9cc96ca64c63366289b3538e,0x1fbe76fdfba8101bc182d2141610e12f870d6c486b224457162268b1520b,0xcd93268cd83468bdab45ad9aac6edd5b86ea5cb84ee9ca574e918a,0x5eb56b060b193256cd92766cd3346691a3444d5a1f6ad4d89,0x213c7d09f3c88f9d4684da4426922230951134a8c888],
#[0x13e74e9f3e682,0x26cd993e74a9f3e483,0x4c992a6cd913a7469f3e284,0x12a548972a3cc991a6cd893e7419f3e006,0x24c9912a547992e2cc99126cc85366c19f3df87,0x1223c5932624a95065cb813263f9b35e4e9aea74e733e7389f3db8a,0x1162c38d1a0c78f024c97f2a4bc9529dcb96ea64b71326379b3594e9a9a74e493e71f9f3cd8e,0x43870624481162bf8d19f488eee4c9752a4b69529acb94c65cb613262c9b30d8c,0x1060c08911fc588fa2c57b1a33b8f1dd4890de4c9692a4b1952984b94a65cb4f3259f9930d8e,0xeddba78f1bbe7ad5fbe68fdfb380fd6c080b20c057060a98504a0a,0x5cb55af5aa97ae52c182762c12b2629193244cd91c66cca89,0x4e953274c9542748a53a3549d12b52855aa3ead59e58acd09],
#[0x13e7cda142602,0x26cd973e7c9a142303,0x1325ca99324cd99226cd8f3e7c5a142086,0x4a932254a8f2e5c699322cd99126cd873e7c0a141e08,0x49931e54a8d2e5c5993224d9b067cf7f427bba141d08,0x23c78b2244493261ca950664c7f366bb9d39bcf9cda7cf6b427aca14158b,0x224487162428d160c68d024487f2643e9325eca94ee5ca732e5b8992db4c98d66cd613a69f9d38d8f,0x10a0c1870e0458afe3457b1a33c8f1ddc890ea4c871264b79529a4b94ba5cb59325ab993148e,0x20c1810e1bf8911f4588f2345771a33a8f19cc78ee24486b26433932594a92ba54a5b2e524972d08f,0x76e9d3b76e5e3c6af5e347cf99bf7eca04057060258305209,0x2c56ad62c52b56275cb52af5a917ae46c17a260c0fb1607593036c989a64c890c,0x24428d22244951a14a910274a7d3a638a139b529cb88],
#[0x14284ea346682,0x13e7cea346682,0x27cf9b4284ba346503,0x13264b9b3654e9d227cf8f42845a346206,0x25cb93326489b3634e9d127cf8742840a345f87,0x93263ca951a5cb8b326449b360cf9cfe7cf7d4683aa345c89,0x24c98d2a545972e1cc99066cd7f3a73c9f3ddd09ede8506d46835a345a0b,0x2346891e3c393260ca94fe5cb7d3263b9b35d4e9cca7ce633e7b0a13cd8b,0x89120c58b023467f1e3be9325dca92e654a712e534972d9cc96ca64c61366279b3530d,0x20c1810e1bf8911f4588f2345771a33a8f1dc488ed64486926433932594a92b654a592e522972cf8f,0x8305fc284f224477162ba8d15bc68cda3c767223b091217c990b24c9572a4a3952908d,0x74e5bba74d9dba68eddb378ed83c78bdebc5af9f2c7efd589,0x12a346952224e950a74c7d3a73aa139c529cdaa4e615282aad41456a490b],
#[0x14a8cfa54a702,0x27cf9d468cda54a603,0x4f9f3a8509b468cca54a584,0x4f9f328d095468c9a54a404,0x264c95366c99d363cf9f1a85089468c3a54a087,0x952a4cc971e64c8d366c59d3614f9f068d07f468bea549d89,0x48911e4c98d2a545972e1cc99066cd813a6bd9f39e4f9eee8506f468b5a54980c,0x11e3c693262ca931254a872e5c1993204d9afe74e773e7baa13d9d1a0ca8d1614a8a9a54938e,0x458b12346871e3c1912204a94fe64b773263a9b31b4d9ad674d5b3a72c9f3d58c,0x21c283122408b15fc68afa3467b1e3bb9121d4990e64c9712a4b59529a4b94c25cb5f325ac993158f,0x4182fe1417d0a13d870de4588ee2c5751a2b88d19bc78cd63c769223b291218c990b64c9592a4a79529310,0x203f7f0203e8301ec182f21c2771223a8b15bc68ace346651e32f8f1d7488eae4485326423932508f,0x376ed5c3868e9cb374e993b76c1e3b56f1e297af13be7a95f3e46fdf1f7efcd8c,0x190060d002e6c015363099b1e48d90206c90f364c608],
#[0x1468d0a74e782,0x50a13e8d19d4a94da74e604,0x4f9f368d1994a8cba74e504,0x9f3e6d0a1328d1974a94aa74e485,0x26cd993a74b9f3e5509f268d1914a946a74e287,0x12e5ca99324cd9b1e7ce8b3e7c4a3420d1a3029527f4e93ea74de8a,0x1264c8952a3cb971a64c8b366c39d3a04f9efe8d1774a938a74da0a,0x23c78d26445932624a950e5cb83326409b31fcd9afa74d773e7baa141951a0c28d15f4a8a6a54920f,0x23c78b2244493221c9930a54a833263f9b35dce9cde7cf6b4282ba34538b,0x224487162428d160c68d024487f2643e9325eca94ee5ca732e5b8992db4c98d66cd613a69e9d38d0f,0x830604486fe2447d162bc8d19dc78ce63c7712243593259ca92be54a5b2e525972d10d,0x10203e8305e4282ee24375122398b11bc58ad6346651e32e8f1d6488ea64484f264209324e8e,0x7efdf4080ee0c1750a1378709b4386d624469162328b158c68ab2346571e3238f1d08d,0x68cd9b56ac9bb660ddbaf70dd6ba70b1d3a56edd2676ed209],
#[0xa952901,0x14e9d1a952782,0x28d19f4e9cda952603,0x13e7cea3466d2a5329d2974e9caa952486,0x274e9b3e7cca346552a5269d2914e9c7a952307,0x13e7cca142551a3269528f4e9c6a952286,0x9b365cf9d267cf9142846a3462d2a5129d2854e9c1a952009,0x12a549992e3cc991a6cd8b3e7c1a141fd1a2fa952774e9baa951a0a,0x91223c9931a54a8b2e5c399320cd9b0274d7b3e73c9f3ddd0a0de8d16b4a930a74d58d,0x23468b1e3c4911e149930654a812e5bf992decc98f26cd753a6b49d399cf9eca84f4742820a340a8f,0x458b12346871e3c1912204a94fe64c77366379b35b4e9aba74e5b3e72c9f3d58c,0x870e0c489022c57f1a33e9121dc992ea5496d2a535972994b96c264c593661b9b3488d,0x4080fe0c17d0e1bb8911d458ae2346691e3328f1d8488eb24485726427932530c,0x3e7af5fbe78fdfbb8101d4182e2141690e1b3890d94488c62c5591a2a58d1910c,0xf9ebb7efdd4080d60c1670a0ae870d64486ae24453162218b14e8a,0x17ad5cc17ad64c163264ad9b252d19a768d12356889ab53ed9a9b6ed498b],
#[0x29d3a552a51ab56783,0x2952a352a4fab56683,0x14284fa342752a5369d39952a4bab56486,0x13e7cda346653a72aa549156a46ab56286,0x27cf99427caa3464d2a51e9d38d52a45ab56087,0x9b3664e9d2e7cf95427c9a346452a51a9d38b52a43ab56009,0x13264b9b3654e9b227cf8f42845a346253a5069d38152a3fab55d8a,0x2549912a547972e34c99166cc89366c39f3e050a0f28d1774a8baa549cd3a6d6a536152a2fab50a8f,0x11e3c693262ca951264b83326409b35fce9cee7cf7542833a345952a2ae952534e91ba74c98e,0x11a2c48d1a1c88f064c8812a53f9931dcd9ade74d5f3a72e9f3d60a,0x1162c38d1a0c78f024c97f2a4bc9529dcb96ea64c71366339b3594e9a9e74e4b3e7219f3ce8e,0x4283022447f162be8d19dc78eea44771224379325aca94ca5cb57325a4993108c,0x7efdf4080f20c1770a13a8709cc386e22446f162b48d158468cbe3c757223a19120f8d,0x3f7cedfbf7501fb78101b4182d2141610a12f870974386b224457162248b1510c,0x78f1d3d78e5f3d70fdf377efdb4080ca0c05d060ad85053c284961c2470e1a1890ca8d,0xb162b5ab14af5a9d7ae4cc17a560c11b1608993040c989f64c8e8a],
#[0xad5aa01,0xad5aa01,0xa74e954a746a54a156acfad5a685,0xa54a854a73ea549d56acdad5a605,0x1427cea54a6d3a732a549556ac9ad5a386,0x4f9f368d099468cba54a553a726a548f56ac5ad5a208,0x13a6cc9f3e5d1a1268d1914a947a74a353a716a548956ac1ad59f8a,0x1366cc9f3e5509f228d18f4a8c6a74e2d4a70aa54835aabfad59f0a,0x992e5cc992a6cd933e7479f3e351a1128d1874a941a74e054a6fea547d56abaad59b8d,0x49932254a8f326459b321cd9b0a74d813e7bfa345dd2a4de9d2694e9b3a95160c,0x478f1a4488b264c4952a1cb970664b813263f9b35f4f9cea7cf73427b2a1418d1a0be8d15b4a8a4a549110,0x1162c48d1a1478f0644881264bf9529f4b96ee64c75366359b35a4e9ab274e573e7299f3d38e,0x224487162428d160c68d024487f2643e9325eca94ee5ca732e5b8992db4c98d66cd613a69d9d38c8f,0x1060c08911fc58af2346771e33a8f1dcc88eda4486b264b3952584a94be5ca4d2e5a4992c80e,0x3f7efa0c077060ba8505c4384de1c36d121b58911a458aca346591e3278f1d20c,0xf1e3b7ef9d3f7ee604069060b2850964386ae2434f122258b10b0a,0x1dbb74f1db87af1bbd7ad9f3e6afdfb480fd7c080b60c1570a09d8508c0b,0x56a552b54a562b4eb16255ab112e5a7d7ad3abd71b60bcd09],
#[0x15ab54af5e982,0x156ad4af5e982,0x29d3a352a4faf5e683,0x1468d0a74e7d4a936ad5995ab4baf5e506,0x4f9f3a8d19b4a94ca74e5d4a92aad58f5ab46af5e288,0x9f3a6cf9f3285097468caa54a4d3a722a548d56ac4af5e089,0x26cd993e7caa13e451a31e9d28b4e9c4a94e154a906ad57f5ab3eaf5de0b,0x26cd973a6ca9f3e4d1a31a952894e9c3a94e0d4a902ad47f56abeaf5dd8b,0x13264a9b3644e9d1a7cf8b427c2a3460d2a3029d37f52a3bab51bd5aadab55675ab32af5d80e,0x24c98f2a546972e24c990e6cd833a73f9f3df50a0ea8d1714a8b3a549953a4be9d35b529a2a950f8f,0x11e3c59122249910e4c9852a5419931fcd9aee74d6f3a7369f39acf9ed28505746827a34528e,0x224487162428d1a0c890fe4c87d264bd9529dcb94ea5cb73325b79931acd98c66cd613a69f9d38d8f,0x43870a2c483162c08f19fc78efa44779264bb9529d4b96d264c653662b9b3540c,0x8305fc282fa1c27b0e1bc8b15dc68ce23c66b1e3b4912194990be4c95b2a4a8952938d,0x3e7cf1fbf770203a8301c4182de1c2670e1b2890d8c488c22c5591a2a28d18f8c,0x3b76e9e3c70f9eb77cf9b3f7ed603f610202f830564282861423f0e11c870ca0c,0xe9d3976edbbc78cdf3e64fdf307efd7c07e9e0404b0601d8304b8a,0x48851a444892a342952204e94fa74c713a736a139a529cb89],
#[0xb162b01,0x15ebd5b162a02,0x15ebd4b162982,0xa9529d5ab4abd6a35ebd0b162785,0x54a94ead5a35ab50b162784,0x14a94fa9526d5ab2ebd79562bc9b162406,0x509f3a9529b4e9cca952555ab26bd68f5ebc6b162288,0x13e7cca346552a326952914e9c7a9522d5ab0eb56835ebc0b161f8a,0x4d9b327ce953e7c9a1423d1a31a9528b4e9c4a9520d5aafeb56795ebbbb161d0c,0x264c95366c99f3e3509f128d087468c2a5460d2a5029d37f529bda951e55a8eaad5735aab5ad59a57accebd76562badb161613,0x4b972a64c93366489b363cf9f168d1834e93fa74df54a8eead56b5aab2ad598d7acbabd75b62ba7b161210,0x4a952264b8d326459b3624e9d067cf814283da341e51a2ee952754e937a74db54a6caa546156a1fab54e10,0x11e3c5911e248910e4c8852a5419931fcd9aee74d6f3e7359f3da509eae8505346826a34520e,0x224487162428d1a0c890fe4c87d264bd9529dcb94ea5cb73325b79931acd98c66cd613a69f9d38e0f,0x1060c08911fc58af6346771e3ba911dbc890da4c9692a4b1952984b94a25cb4f3259d9930d0e,0x8305fc384fa1c37b121bc8b15dc68ae6346711e3b5912194990c24c95f2a4ab952940d,0x3e7cf5fbf790203a8301cc182e2142690e1b3891194588b62c5591a2a68d1920c,0xedd3976edc3c76d5ebc68f9eb37efd9407eae0405506024830510a,0x1b356addbb470dd9ba74c9dba5aeddac78ed3bc7895ebc44f9e9f7cf8d8b,0x1a3464d5a316ad58366abdbb65cddbad70e163a72add3a54edd2376ed08b],
#[0x162c56b366982,0x2b56ab62c54b366883,0x57af52c58a766c50b366784,0xad5a9d7af4ac58a366c4fb366705,0x14e9d2a9528d7af3ec589b66c4bb366506,0x14e9d2a9528d5ab3eb569d62c4db366506,0x14284ea54a6d3a732a539752a4aab564d7af1ec588b66c41b36600a,0x9f3e6d1a3329d39552a48ab52356ab16bd78962c41b365e09,0x4d9b327cf95468c7a54a2d3a712a548356abfad59f57aef2c577762c3ab36560c,0x992e5cc992a6cd933e7479f3e351a1128d1874a941a74e054a6fea547d56abaad59bd7acd6bd76962bb1b161811,0x12e549992e44c991e6cd8d3a6c49f3e1d09f028d17f4a8bda549e53a6eea546f56a2fab55756aaa2b564f5eb21af5cf12,0x12a549972e3cc991a6cd8b3e7c1a141fd1a2fa952774e93aa74dcd4a6d2a546756a29ab5538e,0x48911e4c98d2a545972a24b970e64b85326419b3604e9afa74e7b3e73c9f3ddd09ee28506f46836a345ad2a2c6952614e92ca74d594,0x22c5891e3c19325fca92fa54a7b2e5bb9931d4d9ad274e573e7279f3d28b,0x42850624381162bf8d15ec68cf23c7772243a9325c4a94d25ca5f2e5ad993158c,0x8101fc180fa0c17b0e1bb8911d4588e22c56f1a2b48d199c78ec24485726427932520d,0xfdfbe8305dc282e61c2710e1b7890db4488d62c5671a2ae8d196c78caa3c74f2239b912090e,0x3c78e9f3d70fdf377efdb4080ca0c05d060ad85053c284921c2470e1a1890ca0c,0x366ad5bb768e1c3374e993b74bddbb5af1da778f133d7891f3d42f9f1d7ef890c,0x3260c19325ed19ac6ad15b56aa5b354eddb256edd2386e85c383ae5c1b74e030c,0x5ab16305ead83050c982764c533264959b242cd99d68ccd89],
#[0x57af52c58a766cd0b56a704,0xab56a57af4ec58a566ccfb56a685,0x156ad3ad56957af46c58a166ccdb56a606,0x53a54a9d3a352a50ab567d8b136cd9956acc7b56a308,0x29d3a352a4fab56757af36c589966cc9b56a307,0x4f9f3a8d19b4a94ca74e5d4a92aad58f5ab46af5e2d8b112cd97f6acbbb569d0c,0x4f9f3685097468caa54a4d3a722a548d56ac4ad5a157af06c588166cbab56990c,0x1366cb9f3e4d0a11a8d18b4a944a74a153a706a548156abdad59dd7aeeac586f66c21b364f0e,0x13264a9b3644e9b1a7cf8b468c1a74dfd4a8eead46d56ab5ad59957acc2bd75f62ba9b16138e,0x952a4cb971e64c8d366459b3624f9f0684f7f4283ea341ed1a2f2951774a93aa74dc54a6cea546556a26ab55211,0x932644a951e5ca8d326459b361ce9d027cf7f468bba545c52a4de9d369529ada95160d,0x23c78d264c5952624a950e5cb83326409b35fce9cee7cf75427b3a341951a2c6951534a927a748c0f,0x89121c58b0634681223bf9121f4992f254a772e538972dbcc96d664c693662f9b3568d,0x830604486fe2447d162bc8d19dc78cea3c7732243593259ca92be54a5d2e525972d18d,0x3f7efa0c1770e138870dbc488d62c467162b28d156c68cb23c6511e3a7911cb0c,0x3e7af5fbe78fdfbb8101d4182e2141690e133890d94488c62c5591a2a48d1910c,0xedd3976edc3c76d5e3c68f9eb37efd9407eae0405306024830510a,0x6ad19356ac5b3560ddb2f6edd73970b1d3a56edd2476ed109,0x2d58b182f56c182964c53b264959b242cd99e68ccd88,0x2b509d5a94cad52556ad22c568962c3eb561b5cb0308],
#[0x2a54a756ad2af5e8d8b13ecd99b6ad4bb76e507,0x54a94aad5a15ebcfb15e758b136cd9976ad49b76e388,0x2952a14e9cfa952755ab36bd6995ebcbb162559b31ad59896ad43b76e08b,0x1468d0a74e7d4a936ad5995ab4bb162559b316d59856ad41b76e00a,0x9f3e6d0a12e8d1954a949a74e454a91aad5895ab42af5e0d8b102cd9756ad32b76d58d,0x1366cc9d3a5cf9f2a84f93468c8a54a353a716a548756ac0af59fd7aefac587766c32b36580e,0x264c95366c89d3a34f9f1685085468c1a546053a6fea547756ab7ad559d7accabd76162babb16150f,0x12a549972e3cc991a6cd8b3e7c1a141fd1a2fa952774e93aa74dcd4a6d2a546756a29ab5538e,0x24488f264c6952a2cb971264b87326429b3604e9cfa7cf79427b9a141c51a2de952654e9aca94cc0f,0x9122349931654a89326419b35fcf9eee8506946833a345952a2b2952574e923a74d08d,0x8d1a2478f0e4c9832a53f972df4c96f264c77366ba9d3994f9cc67cf614279ba14090d,0x870a04588fe2c57d1e33b8f1dd4890e24c86d264b5952994b94b25cb57325a5993120d,0x10203e8301e4282ee1c375121b98911c4588da2c56b1a3328f196c78eb24484f2641f9324d8e,0xf5e3b7efdd407ed604069060b2870964386ae2444f1621b8b1490a,0x76edd3c76e5e3c70f9eb77cf9b3f7ed603f610202f8305642828a1423f0e11c870ca8d,0x1bb668ddbb374e593a74c1dbb58f1da578f11bd787debd38f9e9b7cf888b,0x5eb55af5ca982f52c582764c52b264919b23ecd99b68cc809,0xf1a3a7cd9c4070da13a6909e2e84f95447ca07],
#[0x14e9d2a9528d5ab3eb569d62c4db36655ab51edda8d6edc5b97208a,0x28d1a14a94fa74e754a936ad5995ebcab1624d9b316d5a836edbfb971d8b,0x52a33e9529d529cda952655ab2eb56955ebc9b162459b312d5a816edbfb971d0c,0x13e7cca142551a326951914e947a74e354a916ad5835ab40b161fd9b0dacd96b6acabb56948e,0x4d9b3274e953e7c9a13e3d1a31a9528b4e944a74e1d4a906ad57f5aabcaf5ddd8aeeac587366c29b365390,0x12e5c9993244d9b1a7cf8946840a545fd2a4fa9d37752a3aab55956aab2b56575eb28af5d38e,0x49932254a8f2e54699322cd9b0e74e813e7bfa345dd2a2e29526f4e9b4a95160c,0x11e3c693262ca95125cb83326409b35fce9cee7cf7542833a345952a2ae952534e91ba74c90e,0x1223c5932624a95065cb813263f9b35e4e9aea74e733e7b7a13d7d0a0b68d059468aba544c0e,0x22c5891a2c28f1e0c88f024c97f2a53e972ddcc98ea6cd693a72b9f3d38b,0x4284fe1c37d1223c8b15dc68cea3c66f1e3b691219c990c64c9612a52b972860c,0x3f7efa04077060ba8505bc386d624369122338b118c58ac2346571e3218f1cf0c,0x3b76e9e3b70f5e377cf5b3e7cd5fbf6901faf81016c182ae1413b0a119870838c,0x1d3a72eddb778f19be7ac9f3e62fdf307efd7c07e9e0404b0601b830458b,0x1a3364d5a306ad57b66ab5bb758e5c2b74e14ba72a1d3a4eedd1f76ecd8b,0x14274ca53a556a522b54895ab42b159f58b0d87],
#[0x1468cfa74e6d4a932ad5955aac9af5a457af1ec588d66cc1b569fdbb6eee5c6976e2fbb7568e,0xa142752a5369d399529cba952555ab26bd78f62c45b3620d9b302d597b6ad3cb769ddbb6eae5c6576e2bbb75491,0x9b3664f9f2a8d18f4a945a74e254a906ad57f5aabead59ed7aeeec587566c2cb36558d,0x4c992e6cc95366c99f3a3cf9f1a8d1894a941a74e054a6fea547d56abaad59bd7acd6bd76962bb2b161810,0x4a95225ca8f326469b3624e9d067cf81427bea141ed1a0f28d1774a93aa74dbd4a6caa546356a21ab54f90,0x911e3c9931a54a8b2e5c399320cd99026cd7f3a73c9f3ddd09ede8506d46835a345a52a2be9525b4e929a74d391,0x8d1a2c78f12447872244293260ca95025cb7f325be9931ecd9aee74d6b3a7349f3d9d09e9e8504b4681fa344e11,0x468d123c78522441932604a94fe5cb793263b9b35c4e9ac674e613e72e9f3d68c,0x43870a2c483162c08f19fc78efa44779264bb9529d4b96d264c653662b9b3548c,0x407efa0407b060bb870dd4488e22c56b1a3328f1d6488e9e4484b2641b932470c,0x7af1dbf7eea03f6b02034830594284b21c357122278b10d89,0x72e1bba72d9d3a6aeddb378ed7bc78b5f3d58fdf2b7efd489,0xddbb470dd9ba74c9dba5aeddac78ed3bc7895ebc44f9e9f7cf8d8a,0xb96ac60bd5b060a98b052c982864c93b3648d9b342d199d68d0d0a],
#[0x274e9b3e7cca346552a5269d38f52a46ab561d7af06c587f66c3ab365cdab2bed5a5b6ed25b76d18f,0x4b972a64c93366c79f3e2d1a1068d1814a93fa749f53a6f6a547756ab4ad55856acbebd75962ba2b160f90,0x952a44b951e64c8d366c49f3a0cf9f028507d468bca549d53a6dea546556a23ab5508d,0x8f1a34891164c9892a542972e04c98fe6cc7d366bd9d39d4f9ce67cf71427b0a1417d1a0b68d1594a8a0a548e91,0x22c5891a3438f1e0c8910254a7f3263b9b31bcd9ada74d5b3e72c9f3d58b,0x4489062c5811a33f8f19f478ef64c877264ba9529c4b96ce64c61366279b3528c,0x10a141890e0458afe3457b1a33c8f1ddc890ea4c871264b79529a4b94be5cb5b325ab993150e,0x4180fe0c17d121bb8b11d458ae63456b1a3348f1d94890b24c855264a89524d8c,0x3b76e9e3b72f1e387cf5bbe7cd9fbf6b020308305642828a1423f0e11d870cc8c,0x376cd5c3768e5c3374e993b74bddbb5cf1da878f13bd7895f3d44f9f1f7ef8d0c,0x5cb56b060b193256cd92766cd2b46691a3442d5a1f6ad4d89,0x56ad52c56a562c4eb56255cb122e5a8d7ad44bd72160b90305e7d83038c581b64c0a8d],
#[0x4b972664c91366c69f3a24f9f0e85081468bfa549f53a6eea537552a39ab51955aac6b56575eb27af5d290,0x49932254a8f2e5c699322cd9b0e74e813e7bfa345dd2a4e29d369529ada95160c,0x8f1e2c891124c887264c2952a0cc98fe6cd773a7379f3dad09eb28505746828a34538d,0x22c489162c38f1a0c78f024c97f2a4bd9529e4b94ee64b75326399b359ce9aa674e4f3e7249f3d10f,0x43870624481162bf8d19f478eee4c875264b89529acb94c25cb5f325ac993158c,0x1060c08911fc58afa346771e3ba9121bc990d64c9692a4b295298cb94ae5cb53325a29930f8e,0x10203e8301e4282ee1c375121b98911c4588da2c56b1a3328f196c78eb24484f2641f9324d8e,0x76edd3c78d5f3d68f9f337efd9407eb204057060278305289,0xd5ab36edd93870c1cb85ee9cae74e96bb74addbb54f1d9b78f080a,0xb162b5ab152e5aa182f4ec182462c11b2608993142c991f66c8a0a,0x13a64ca53a5549d22b528d5ab42b159d58b0c07],
#[0x22c5891e3418f1e04992fe5497b2a53c9729dcc96ea64c73366349b359ce9aae74e513e7259f3d20f,0x20c181121bf8911f4588f2345771a33a8f19cc78ee24486b26433932594a92be54a5b2e524972d10f,0x1fbf7d01fbd8101e4182ee1c375121b88911bc588d62c5691a2b18d198478cb23c757223a4912110f,0xf9ebb7efdd4080d60c1670a0ad870d64486ae24451162208b14e0a,0x78f1d3d78e5f3d70fdf377efdb4080ca0c05d060ad85053c284961c2490e1a1890cb0d,0x1bb76ce5c3574e9a3b76c9e3c58f5e2b7af553e7aa5f3e4efdf257efd20b,0x15a954ad5a958ad3ac58956ac46b96215cb502f5a7d7ae3ac179b60c098b],
#[0x8101f4180f20c1770e1ba890dcc488e22c56b1a3328f1d6488e9e4484b2641c9324a8d,0x3f7cedfbf7501fb78101b4182d2141610e12f870d6c486b224457162258b1518c,0xe9d3976edbbc78cdf3e64fdf307efd7c07e9e0404d0601d8304c8a,0xe5c3774e5b3a74d5dba68eddb378ed7bc78b9f3d58fdf2b7efd48a,0x193262cd9b068cd7b468b5b3558ddbab70dd438709dcb84ae9ca474e908b],
#[0x376ed9c376ae9cb474e99bb74c9dbb62f1e2b7af153e7a9df3e4cfdf237efd08c,0xc98b064c97b364b5a3358d5a2b6ad55376a9dbb64cddba570dd138707dcb838e9c1674e4a8e,0xc17ac64c15b262a993252cd92666cd2346689a343ed5a1b6ad498a,0x3a60d9d3468f1a327cd983e70885],
#[0x274c994a74aa93a456a11ab52895ab42b159d58b0b88,0x1f367909d3a88f9b4480c23405d1a12c910924888488],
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
    (cut k=k+1 ∨ value k (cut k-1) (k-2) (k-1) < 864092160) ∧
    (stop k=119 ∨ 864950318 ≤ value k (stop k) 0 1)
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

private theorem complete (q : ℕ) (lo : 864092160≤q) (hi : q<864950318) (yes : ordered q) : q∈emitted := by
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
    864092160 ≤ q ∧ q < 864950318 ∧ ordered q := by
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
  let offset := value - 864092160
  (state.1 ||| 2 ^ offset, if state.1.testBit offset then state.2 else state.2 + 1)

private def tracks (state : ℕ × ℕ) (s : Finset ℕ) : Prop :=
  (∀ q, q ∈ s ↔ 864092160 ≤ q ∧ state.1.testBit (q - 864092160) = true) ∧
    state.2 = s.card

private theorem tracks_empty : tracks (0, 0) ∅ := by
  constructor <;> simp

private theorem tracks_push (state : ℕ × ℕ) (s : Finset ℕ) (value : ℕ)
    (valid : tracks state s) (lo : 864092160 ≤ value) : tracks (pushBit state value) (insert value s) := by
  constructor
  · intro q
    change q ∈ insert value s ↔ 864092160 ≤ q ∧
      (state.1 ||| 2 ^ (value - 864092160)).testBit (q - 864092160) = true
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
    · have bit : state.1.testBit (value - 864092160) = false := by
        cases test : state.1.testBit (value - 864092160) with
        | false => rfl
        | true => exact (seen ((valid.1 value).mpr ⟨lo, test⟩)).elim
      simp [pushBit, bit, valid.2, Finset.card_insert_of_notMem seen]

private theorem tracks_fold (xs : List ℕ) (state : ℕ × ℕ) (s : Finset ℕ)
    (valid : tracks state s) (bounded : ∀ q ∈ xs, 864092160 ≤ q) :
    tracks (xs.foldl pushBit state) (xs.toFinset ∪ s) := by
  induction xs generalizing state s with
  | nil => simpa using valid
  | cons x xs ih =>
    have low := bounded x (by simp)
    have tail : ∀ q ∈ xs, 864092160 ≤ q := fun q h => bounded q (List.mem_cons_of_mem x h)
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


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points2 : List ℕ := eval% (indices 2 4).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points2Eq : (indices 2 4).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points2 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points4 : List ℕ := eval% (indices 4 6).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points4Eq : (indices 4 6).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points4 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points6 : List ℕ := eval% (indices 6 8).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points6Eq : (indices 6 8).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points6 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points8 : List ℕ := eval% (indices 8 10).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points8Eq : (indices 8 10).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points8 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points10 : List ℕ := eval% (indices 10 12).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points10Eq : (indices 10 12).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points12 : List ℕ := eval% (indices 12 14).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points12Eq : (indices 12 14).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points12 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points14 : List ℕ := eval% (indices 14 16).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points14Eq : (indices 14 16).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points14 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points16 : List ℕ := eval% (indices 16 18).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points16Eq : (indices 16 18).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points16 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points18 : List ℕ := eval% (indices 18 20).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points18Eq : (indices 18 20).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points18 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points20 : List ℕ := eval% (indices 20 22).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points20Eq : (indices 20 22).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points22 : List ℕ := eval% (indices 22 24).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points22Eq : (indices 22 24).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points22 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points24 : List ℕ := eval% (indices 24 26).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points24Eq : (indices 24 26).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points24 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points26 : List ℕ := eval% (indices 26 28).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points26Eq : (indices 26 28).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points26 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points28 : List ℕ := eval% (indices 28 30).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points28Eq : (indices 28 30).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points28 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points30 : List ℕ := eval% (indices 30 32).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points30Eq : (indices 30 32).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points32 : List ℕ := eval% (indices 32 34).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points32Eq : (indices 32 34).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points32 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points34 : List ℕ := eval% (indices 34 36).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points34Eq : (indices 34 36).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points34 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points36 : List ℕ := eval% (indices 36 38).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points36Eq : (indices 36 38).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points36 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points38 : List ℕ := eval% (indices 38 40).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points38Eq : (indices 38 40).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points38 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points40 : List ℕ := eval% (indices 40 42).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points40Eq : (indices 40 42).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points42 : List ℕ := eval% (indices 42 44).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points42Eq : (indices 42 44).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points42 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points44 : List ℕ := eval% (indices 44 46).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points44Eq : (indices 44 46).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points44 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points46 : List ℕ := eval% (indices 46 48).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points46Eq : (indices 46 48).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points48 : List ℕ := eval% (indices 48 50).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points48Eq : (indices 48 50).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points48 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points50 : List ℕ := eval% (indices 50 52).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points50Eq : (indices 50 52).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points50 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points52 : List ℕ := eval% (indices 52 54).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points52Eq : (indices 52 54).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points54 : List ℕ := eval% (indices 54 56).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points54Eq : (indices 54 56).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points54 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points56 : List ℕ := eval% (indices 56 58).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points56Eq : (indices 56 58).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points56 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points58 : List ℕ := eval% (indices 58 60).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points58Eq : (indices 58 60).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points58 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points60 : List ℕ := eval% (indices 60 62).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points60Eq : (indices 60 62).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points60 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points62 : List ℕ := eval% (indices 62 64).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points62Eq : (indices 62 64).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points62 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points64 : List ℕ := eval% (indices 64 66).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points64Eq : (indices 64 66).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points64 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points66 : List ℕ := eval% (indices 66 68).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points66Eq : (indices 66 68).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points66 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points68 : List ℕ := eval% (indices 68 70).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points68Eq : (indices 68 70).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points68 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points70 : List ℕ := eval% (indices 70 72).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points70Eq : (indices 70 72).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points70 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points72 : List ℕ := eval% (indices 72 74).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points72Eq : (indices 72 74).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points72 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points74 : List ℕ := eval% (indices 74 76).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points74Eq : (indices 74 76).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points74 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points76 : List ℕ := eval% (indices 76 78).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points76Eq : (indices 76 78).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points76 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points78 : List ℕ := eval% (indices 78 80).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points78Eq : (indices 78 80).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points78 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points80 : List ℕ := eval% (indices 80 82).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points80Eq : (indices 80 82).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points80 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points82 : List ℕ := eval% (indices 82 84).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points82Eq : (indices 82 84).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points82 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points84 : List ℕ := eval% (indices 84 86).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points84Eq : (indices 84 86).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points84 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points86 : List ℕ := eval% (indices 86 88).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points86Eq : (indices 86 88).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points86 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points88 : List ℕ := eval% (indices 88 90).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points88Eq : (indices 88 90).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points88 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points90 : List ℕ := eval% (indices 90 92).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points90Eq : (indices 90 92).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points90 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points92 : List ℕ := eval% (indices 92 94).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points92Eq : (indices 92 94).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points92 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points94 : List ℕ := eval% (indices 94 96).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points94Eq : (indices 94 96).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points94 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points96 : List ℕ := eval% (indices 96 98).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points96Eq : (indices 96 98).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points96 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points98 : List ℕ := eval% (indices 98 100).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points98Eq : (indices 98 100).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points98 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points100 : List ℕ := eval% (indices 100 102).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points100Eq : (indices 100 102).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points100 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points102 : List ℕ := eval% (indices 102 104).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points102Eq : (indices 102 104).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points102 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points104 : List ℕ := eval% (indices 104 106).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points104Eq : (indices 104 106).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points104 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points106 : List ℕ := eval% (indices 106 108).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points106Eq : (indices 106 108).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points106 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points108 : List ℕ := eval% (indices 108 110).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points108Eq : (indices 108 110).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points108 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points110 : List ℕ := eval% (indices 110 112).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points110Eq : (indices 110 112).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points110 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points112 : List ℕ := eval% (indices 112 114).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points112Eq : (indices 112 114).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points112 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points114 : List ℕ := eval% (indices 114 116).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points114Eq : (indices 114 116).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points114 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def points116 : List ℕ := eval% (indices 116 118).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem points116Eq : (indices 116 118).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)) = points116 := by decide +kernel

private def lowPoints : List ℕ := points2 ++ points4 ++ points6 ++ points8 ++ points10 ++ points12 ++ points14 ++ points16 ++ points18 ++ points20 ++ points22 ++ points24 ++ points26 ++ points28 ++ points30 ++ points32 ++ points34 ++ points36 ++ points38 ++ points40 ++ points42 ++ points44 ++ points46 ++ points48 ++ points50 ++ points52 ++ points54 ++ points56 ++ points58 ++ points60 ++ points62 ++ points64 ++ points66 ++ points68 ++ points70 ++ points72 ++ points74 ++ points76 ++ points78 ++ points80 ++ points82 ++ points84 ++ points86 ++ points88 ++ points90 ++ points92 ++ points94 ++ points96 ++ points98 ++ points100 ++ points102 ++ points104 ++ points106 ++ points108 ++ points110 ++ points112 ++ points114 ++ points116
private def points : List ℕ := lowPoints

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem indexSplit : indices 2 118 = indices 2 4 ++ indices 4 6 ++ indices 6 8 ++ indices 8 10 ++ indices 10 12 ++ indices 12 14 ++ indices 14 16 ++ indices 16 18 ++ indices 18 20 ++ indices 20 22 ++ indices 22 24 ++ indices 24 26 ++ indices 26 28 ++ indices 28 30 ++ indices 30 32 ++ indices 32 34 ++ indices 34 36 ++ indices 36 38 ++ indices 38 40 ++ indices 40 42 ++ indices 42 44 ++ indices 44 46 ++ indices 46 48 ++ indices 48 50 ++ indices 50 52 ++ indices 52 54 ++ indices 54 56 ++ indices 56 58 ++ indices 58 60 ++ indices 60 62 ++ indices 62 64 ++ indices 64 66 ++ indices 66 68 ++ indices 68 70 ++ indices 70 72 ++ indices 72 74 ++ indices 74 76 ++ indices 76 78 ++ indices 78 80 ++ indices 80 82 ++ indices 82 84 ++ indices 84 86 ++ indices 86 88 ++ indices 88 90 ++ indices 90 92 ++ indices 92 94 ++ indices 94 96 ++ indices 96 98 ++ indices 98 100 ++ indices 100 102 ++ indices 102 104 ++ indices 104 106 ++ indices 106 108 ++ indices 108 110 ++ indices 110 112 ++ indices 112 114 ++ indices 114 116 ++ indices 116 118 := by decide +kernel

private def rowEmissions (k : ℕ) : List ℕ :=
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0)

private theorem joinEmissions {a b x y : List ℕ}
    (ha : a.flatMap rowEmissions = x) (hb : b.flatMap rowEmissions = y) :
    (a ++ b).flatMap rowEmissions = x ++ y := by
  rw [List.flatMap_append, ha, hb]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem emissionsEq : emitted = lowPoints := by
  have through4 := joinEmissions points2Eq points4Eq
  have through6 := joinEmissions through4 points6Eq
  have through8 := joinEmissions through6 points8Eq
  have through10 := joinEmissions through8 points10Eq
  have through12 := joinEmissions through10 points12Eq
  have through14 := joinEmissions through12 points14Eq
  have through16 := joinEmissions through14 points16Eq
  have through18 := joinEmissions through16 points18Eq
  have through20 := joinEmissions through18 points20Eq
  have through22 := joinEmissions through20 points22Eq
  have through24 := joinEmissions through22 points24Eq
  have through26 := joinEmissions through24 points26Eq
  have through28 := joinEmissions through26 points28Eq
  have through30 := joinEmissions through28 points30Eq
  have through32 := joinEmissions through30 points32Eq
  have through34 := joinEmissions through32 points34Eq
  have through36 := joinEmissions through34 points36Eq
  have through38 := joinEmissions through36 points38Eq
  have through40 := joinEmissions through38 points40Eq
  have through42 := joinEmissions through40 points42Eq
  have through44 := joinEmissions through42 points44Eq
  have through46 := joinEmissions through44 points46Eq
  have through48 := joinEmissions through46 points48Eq
  have through50 := joinEmissions through48 points50Eq
  have through52 := joinEmissions through50 points52Eq
  have through54 := joinEmissions through52 points54Eq
  have through56 := joinEmissions through54 points56Eq
  have through58 := joinEmissions through56 points58Eq
  have through60 := joinEmissions through58 points60Eq
  have through62 := joinEmissions through60 points62Eq
  have through64 := joinEmissions through62 points64Eq
  have through66 := joinEmissions through64 points66Eq
  have through68 := joinEmissions through66 points68Eq
  have through70 := joinEmissions through68 points70Eq
  have through72 := joinEmissions through70 points72Eq
  have through74 := joinEmissions through72 points74Eq
  have through76 := joinEmissions through74 points76Eq
  have through78 := joinEmissions through76 points78Eq
  have through80 := joinEmissions through78 points80Eq
  have through82 := joinEmissions through80 points82Eq
  have through84 := joinEmissions through82 points84Eq
  have through86 := joinEmissions through84 points86Eq
  have through88 := joinEmissions through86 points88Eq
  have through90 := joinEmissions through88 points90Eq
  have through92 := joinEmissions through90 points92Eq
  have through94 := joinEmissions through92 points94Eq
  have through96 := joinEmissions through94 points96Eq
  have through98 := joinEmissions through96 points98Eq
  have through100 := joinEmissions through98 points100Eq
  have through102 := joinEmissions through100 points102Eq
  have through104 := joinEmissions through102 points104Eq
  have through106 := joinEmissions through104 points106Eq
  have through108 := joinEmissions through106 points108Eq
  have through110 := joinEmissions through108 points110Eq
  have through112 := joinEmissions through110 points112Eq
  have through114 := joinEmissions through112 points114Eq
  have through116 := joinEmissions through114 points116Eq
  exact (congrArg (fun xs : List ℕ => xs.flatMap rowEmissions) indexSplit).trans through116

private def support (q : ℕ) : Prop := ordered q

private theorem law (q : ℕ) : q∈points ↔ 864092160≤q ∧ q<864092160+858158 ∧ support q := by
  have memberships : q∈lowPoints ↔ (864092160≤q ∧ q<864950318 ∧ ordered q) := by
    rw [← emissionsEq]
    exact ⟨sound q,fun h => complete q h.1 h.2.1 h.2.2⟩
  change _ ↔ 864092160≤q ∧ q<864950318 ∧ support q
  exact memberships

private def state0 : ℕ × ℕ := (0, 0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state1 : ℕ × ℕ := eval% points2.foldl pushBit state0
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state1Eq : points2.foldl pushBit state0 = state1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state2 : ℕ × ℕ := eval% points4.foldl pushBit state1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state2Eq : points4.foldl pushBit state1 = state2 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state3 : ℕ × ℕ := eval% points6.foldl pushBit state2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state3Eq : points6.foldl pushBit state2 = state3 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state4 : ℕ × ℕ := eval% points8.foldl pushBit state3
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state4Eq : points8.foldl pushBit state3 = state4 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state5 : ℕ × ℕ := eval% points10.foldl pushBit state4
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state5Eq : points10.foldl pushBit state4 = state5 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state6 : ℕ × ℕ := eval% points12.foldl pushBit state5
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state6Eq : points12.foldl pushBit state5 = state6 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state7 : ℕ × ℕ := eval% points14.foldl pushBit state6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state7Eq : points14.foldl pushBit state6 = state7 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state8 : ℕ × ℕ := eval% points16.foldl pushBit state7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state8Eq : points16.foldl pushBit state7 = state8 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state9 : ℕ × ℕ := eval% points18.foldl pushBit state8
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state9Eq : points18.foldl pushBit state8 = state9 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state10 : ℕ × ℕ := eval% points20.foldl pushBit state9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state10Eq : points20.foldl pushBit state9 = state10 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state11 : ℕ × ℕ := eval% points22.foldl pushBit state10
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state11Eq : points22.foldl pushBit state10 = state11 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state12 : ℕ × ℕ := eval% points24.foldl pushBit state11
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state12Eq : points24.foldl pushBit state11 = state12 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state13 : ℕ × ℕ := eval% points26.foldl pushBit state12
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state13Eq : points26.foldl pushBit state12 = state13 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state14 : ℕ × ℕ := eval% points28.foldl pushBit state13
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state14Eq : points28.foldl pushBit state13 = state14 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state15 : ℕ × ℕ := eval% points30.foldl pushBit state14
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state15Eq : points30.foldl pushBit state14 = state15 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state16 : ℕ × ℕ := eval% points32.foldl pushBit state15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state16Eq : points32.foldl pushBit state15 = state16 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state17 : ℕ × ℕ := eval% points34.foldl pushBit state16
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state17Eq : points34.foldl pushBit state16 = state17 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state18 : ℕ × ℕ := eval% points36.foldl pushBit state17
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state18Eq : points36.foldl pushBit state17 = state18 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state19 : ℕ × ℕ := eval% points38.foldl pushBit state18
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state19Eq : points38.foldl pushBit state18 = state19 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state20 : ℕ × ℕ := eval% points40.foldl pushBit state19
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state20Eq : points40.foldl pushBit state19 = state20 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state21 : ℕ × ℕ := eval% points42.foldl pushBit state20
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state21Eq : points42.foldl pushBit state20 = state21 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state22 : ℕ × ℕ := eval% points44.foldl pushBit state21
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state22Eq : points44.foldl pushBit state21 = state22 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state23 : ℕ × ℕ := eval% points46.foldl pushBit state22
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state23Eq : points46.foldl pushBit state22 = state23 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state24 : ℕ × ℕ := eval% points48.foldl pushBit state23
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state24Eq : points48.foldl pushBit state23 = state24 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state25 : ℕ × ℕ := eval% points50.foldl pushBit state24
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state25Eq : points50.foldl pushBit state24 = state25 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state26 : ℕ × ℕ := eval% points52.foldl pushBit state25
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state26Eq : points52.foldl pushBit state25 = state26 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state27 : ℕ × ℕ := eval% points54.foldl pushBit state26
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state27Eq : points54.foldl pushBit state26 = state27 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state28 : ℕ × ℕ := eval% points56.foldl pushBit state27
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state28Eq : points56.foldl pushBit state27 = state28 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state29 : ℕ × ℕ := eval% points58.foldl pushBit state28
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state29Eq : points58.foldl pushBit state28 = state29 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state30 : ℕ × ℕ := eval% points60.foldl pushBit state29
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state30Eq : points60.foldl pushBit state29 = state30 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state31 : ℕ × ℕ := eval% points62.foldl pushBit state30
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state31Eq : points62.foldl pushBit state30 = state31 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state32 : ℕ × ℕ := eval% points64.foldl pushBit state31
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state32Eq : points64.foldl pushBit state31 = state32 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state33 : ℕ × ℕ := eval% points66.foldl pushBit state32
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state33Eq : points66.foldl pushBit state32 = state33 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state34 : ℕ × ℕ := eval% points68.foldl pushBit state33
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state34Eq : points68.foldl pushBit state33 = state34 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state35 : ℕ × ℕ := eval% points70.foldl pushBit state34
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state35Eq : points70.foldl pushBit state34 = state35 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state36 : ℕ × ℕ := eval% points72.foldl pushBit state35
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state36Eq : points72.foldl pushBit state35 = state36 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state37 : ℕ × ℕ := eval% points74.foldl pushBit state36
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state37Eq : points74.foldl pushBit state36 = state37 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state38 : ℕ × ℕ := eval% points76.foldl pushBit state37
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state38Eq : points76.foldl pushBit state37 = state38 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state39 : ℕ × ℕ := eval% points78.foldl pushBit state38
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state39Eq : points78.foldl pushBit state38 = state39 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state40 : ℕ × ℕ := eval% points80.foldl pushBit state39
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state40Eq : points80.foldl pushBit state39 = state40 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state41 : ℕ × ℕ := eval% points82.foldl pushBit state40
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state41Eq : points82.foldl pushBit state40 = state41 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state42 : ℕ × ℕ := eval% points84.foldl pushBit state41
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state42Eq : points84.foldl pushBit state41 = state42 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state43 : ℕ × ℕ := eval% points86.foldl pushBit state42
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state43Eq : points86.foldl pushBit state42 = state43 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state44 : ℕ × ℕ := eval% points88.foldl pushBit state43
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state44Eq : points88.foldl pushBit state43 = state44 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state45 : ℕ × ℕ := eval% points90.foldl pushBit state44
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state45Eq : points90.foldl pushBit state44 = state45 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state46 : ℕ × ℕ := eval% points92.foldl pushBit state45
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state46Eq : points92.foldl pushBit state45 = state46 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state47 : ℕ × ℕ := eval% points94.foldl pushBit state46
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state47Eq : points94.foldl pushBit state46 = state47 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state48 : ℕ × ℕ := eval% points96.foldl pushBit state47
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state48Eq : points96.foldl pushBit state47 = state48 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state49 : ℕ × ℕ := eval% points98.foldl pushBit state48
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state49Eq : points98.foldl pushBit state48 = state49 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state50 : ℕ × ℕ := eval% points100.foldl pushBit state49
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state50Eq : points100.foldl pushBit state49 = state50 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state51 : ℕ × ℕ := eval% points102.foldl pushBit state50
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state51Eq : points102.foldl pushBit state50 = state51 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state52 : ℕ × ℕ := eval% points104.foldl pushBit state51
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state52Eq : points104.foldl pushBit state51 = state52 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state53 : ℕ × ℕ := eval% points106.foldl pushBit state52
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state53Eq : points106.foldl pushBit state52 = state53 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state54 : ℕ × ℕ := eval% points108.foldl pushBit state53
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state54Eq : points108.foldl pushBit state53 = state54 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state55 : ℕ × ℕ := eval% points110.foldl pushBit state54
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state55Eq : points110.foldl pushBit state54 = state55 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state56 : ℕ × ℕ := eval% points112.foldl pushBit state55
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state56Eq : points112.foldl pushBit state55 = state56 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state57 : ℕ × ℕ := eval% points114.foldl pushBit state56
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state57Eq : points114.foldl pushBit state56 = state57 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state58 : ℕ × ℕ := eval% points116.foldl pushBit state57
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state58Eq : points116.foldl pushBit state57 = state58 := by decide +kernel

private theorem joinBitmap {left right : List ℕ} {start middle finish : ℕ × ℕ}
    (first : left.foldl pushBit start = middle) (second : right.foldl pushBit middle = finish) :
    (left ++ right).foldl pushBit start = finish :=
  List.foldl_append.trans ((congrArg (right.foldl pushBit) first).trans second)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem foldPoints :
    points.foldl pushBit state0 = state58 := by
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
  exact joined58

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem finalCount : state58.2 = 4860 := by decide +kernel

private theorem distinct : points.toFinset.card = 4860 := by
  have bounded : ∀ q ∈ points, 864092160 ≤ q := fun q h => ((law q).mp h).1
  have certificate := tracks_fold points state0 ∅ tracks_empty bounded
  rw [foldPoints, Finset.union_empty] at certificate
  exact certificate.2.symm.trans finalCount

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
  have computed := relative_count support points 864092160 858158 4860 853298
    law distinct (by decide)
  refine (congrArg Finset.card ?_).trans computed
  ext offset
  simp only [mem_filter]
  apply and_congr Iff.rfl
  apply not_congr
  unfold support ordered
  
  constructor <;> rintro ⟨i,j,k,l,ij,jk,kl,cap,total⟩ <;>
    refine ⟨i,j,k,l,ij,jk,kl,cap,?_⟩
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 864092160 + offset at total
    rw [← weight_eq i (by omega),← weight_eq j (by omega),← weight_eq k (by omega),← weight_eq l cap] at total
    exact total
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 864092160 + offset
    rw [weight_eq i (by omega),weight_eq j (by omega),weight_eq k (by omega),weight_eq l cap] at total
    exact total

end Grid85
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := Grid85.answer
