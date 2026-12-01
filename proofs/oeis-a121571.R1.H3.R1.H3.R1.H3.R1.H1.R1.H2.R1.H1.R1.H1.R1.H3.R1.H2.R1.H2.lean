import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib
import Mathlib.Tactic.Eval

namespace Grid85
open Finset
open scoped Classical

private def primesTable : Array ℕ := #[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677]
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

private def w (i : ℕ) : ℕ := (0x685734c2cbcafd617b48bdaaed6dd3f5a5032aeae142ea953a09e5a9ed7d604ebe68cc91d84fd51ff037723116731436e1930819b42c8ffc79cf1eb5e6cc3af9051a6e1c81c0d3345dc9a0859fa31e7568e5f9ec53cb1df4a99546410325299d7a4931d918855c8158fe5df461ecbe5ee39bcb1546fc1ca10d12f678179fec9e2da6b95059bc3238ad526d6143005202642886449cb15b08bae9741123cf981f3516843d3cb5986f31b620cd7e1f818ad4a5c2d7e8c485580e600a3f9692133ab574240b0de04200e2207b669500ebcdbcc1cce3b08334070c05f6569a0a08106c1311c1d0252c5960469840e07524d040cbe748818c668202ec9d2a055ba8900a6739b81302e4a022ab78003f166a406b3cd200cf719c0176c49c02bb60440546861809d3a3800fc0a1e018ed2e802fe0fc805836d000a93a600110f334020a2b38038f32f0062e6e400b385cc013507180210dae003eac6a005eef7400b32d30012b94b00211440002977100047cbf80085575000e4fc4001a76c4002d0740003fd32000608de0009e7d0000e71b00019d9a00028ff60003856c000629c8000806d00009ed80000de9400016ff00001e8100001e1000002e0c00002470000021f000002b8000001dc000001e8000000a >>> (31*i)) &&& 2147483647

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
    (indices 108 120).all (fun j => decide (w j = rowWeight j)) = true := by decide +kernel

private theorem weight_eq (i : ℕ) (hi : i < 120) : w i = rowWeight i := by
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


private theorem adjacent : (List.range 119).all (fun p => decide (w p ≤ w (p+1))) = true := by
  decide +kernel

private theorem mono (a b : ℕ) (order : a ≤ b) (bound : b < 120) : w a ≤ w b := by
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
  decide (i < j ∧ 873813333 ≤ value k l i j ∧ value k l i j < 875211434)

private def emitGrid (k l a b left right : ℕ) : List ℕ :=
  if left=right then [] else
  (indices a b).flatMap fun i =>
    ((indices left right).filter (validPoint k l i)).map (value k l i)

private theorem grid_iff (k l a b left right q : ℕ) :
    q ∈ emitGrid k l a b left right ↔
      ∃ i j : ℕ, a ≤ i ∧ i < b ∧ left ≤ j ∧ j < right ∧ i < j ∧
        873813333 ≤ q ∧ q < 875211434 ∧ value k l i j=q := by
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
    (leftL code=0 ∨ value k l (endK code-1) (leftL code-1) < 873813333) ∧
    (rightL code=k ∨ 875211434 ≤ value k l a (rightL code))

private instance (k l a code : ℕ) : Decidable (spanOK k l a code) := by
  unfold spanOK
  infer_instance

private def runsOK (k l : ℕ) : List ℕ → ℕ → Bool
  | [], a => decide (k ≤ a+1 ∨ 875211434 ≤ value k l a (a+1))
  | x::rest, a => decide (spanOK k l a x) && runsOK k l rest (endK x)

private def emitRuns (k l : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::rest, a => emitGrid k l a (endK x) (leftL x) (rightL x) ++ emitRuns k l rest (endK x)

private theorem runs_complete (k l : ℕ) (xs : List ℕ) (a i j : ℕ)
    (valid : runsOK k l xs a=true) (lo : a ≤ i) (ij : i < j) (jk : j < k) (cap : k < 120)
    (inLeft : 873813333 ≤ value k l i j) (inRight : value k l i j < 875211434) :
    value k l i j ∈ emitRuns k l xs a := by
  induction xs generalizing a with
  | nil =>
      have last : k ≤ a+1 ∨ 875211434 ≤ value k l a (a+1) := of_decide_eq_true valid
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
    ∃ i j : ℕ, i<j ∧ j<k ∧ 873813333 ≤ q ∧ q < 875211434 ∧ value k l i j=q := by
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

private def limitCodes : Array ℕ := #[0,0,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15350,15350,15350,15350,15350,15350,15350,15350,15350,15350,15222,15222,15222,15222,15222,15221,15220,15220,15220,15219,15219,15218,15217,15216,15216,15216,15216,15087,15087,14959,14957,14956,14956,14955,14825,14824,14823,14694,14692,14691,14562,14433,14432,14432,14430,14300,14298,14299,14300,14173,14046,13919,13792,13537,13410,13283,13156,13029,13158,13287,13416,13545,13674,13803,13932,14061,14190,14319,14448,14577,14706,14835,14964,15093,15222,15351,0]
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
#[],
#[],
#[0x2a4ea55a750ad52756ad284],
#[0x284a9d4a64ca93a5569d22b528d5ab42b159f58b0c08],
#[0x4e913284a954a748a93a3569d12b52855aa3ead59d58ace09],
#[0x4e913274a9542648a53a3549d12b4e855a93ead51d58acd89],
#[0x991a54e912274a8d42544a53a1569cfab50715a936ad51856aca0a],
#[0x4a851a644893a4429d29f5094ea84c714a736a9399569ca89],
#[0x90fa34a851254485322409d21f4e94ea84c6d4a634a5398549c88a],
#[0x109b3e88e9d467cda43e692202e910954a84987],
#[0x1f266cf95347cb183e60b1f345501a2880d93426c808],
#[0x150050b00245c00f3000684],
#[],
#[],
#[],
#[],
#[],
#[0x1cb86ee9c3674e9a83],
#[0x1d3970e9d3776eda83,0xddab570dda3970cdd3a64edd2f76ed686],
#[0x74e5bba74d9dbb68f1db078f1785,0x1bb568ddbb374e193a74c1dbb58f1da578f1087],
#[0x3a70ddd396ce9d3576e9a3b76cde3b60f5e2d7af5608,0x1ab568ddb3370dd93970c5d3960e9d2f76e963b76ade3b44f1e1d7af0d8b],
#[0x7cf9d81,0x386eddd386ae9d3476e99bb76c9ebc58f9eab7cf9488,0xd5a336ed99376ec5c3760e5c2f74e56ba74b1dba56edda878ecd8a],
#[0x3e7ae9f3e72fdf387efdb84,0x1ab468ddab370dd93a70c1d395ee9d2e76e963b76ade3b42f1e1b7af0b0b,0x193262cd93068cd7b56ab1bb656ddba970dd3b97095d3846e9ca174e8f8b],
#[0x101fbe8101e82,0xf1dba7af1c3e7cddfbf6b01fb18101806,0xd19b36ad59366ac5bb660ddbaf70dd73a72b1d3a56edd2776ed20a,0x18b060c982f64c96b364b1a3356d1a2a6ad14b56a9db354addaa46ed91376e85c373ce1c1272e078f],
#[0x8305f81,0x1fbf7d0603b8305d03,0x1dba72eddb878edabd78d1f3d66fdf327efd8c07eae0405306024830500b,0x64c58b364c1a335ad5a2c6cd55b76aa9bb650ddba770dd339708dd3842e9c9f74e8d8d,0x172c58c172b60bd5315ea58b050c982764c533264959b244cd99d68cce0b],
#[0x1060c08509f82,0x20c17f0a0be8509e83,0xfdf3e7efdec080ee0c1750a0b78509a86,0x3a74e5dba70eddb778eda3d78cdf3e64fdf317efd8407ea20404d0601f8304d0c,0xc98b064c97b364b5a3358d5a2b6ad54b66aa1bb54eddb266edd2386e8dcb83ee9c1b74e498e,0xb962b5eb55305aa182f4ec582664c12b2628d93242cd91d66cc68a],
#[0x1060c0870df82,0x20c17f0a0bc870dd83,0x7cf9ebf7cf1fbf770203a8301cc182e21416b0e134870d989,0x3a70e5d3a70edd3676edabc78c9ebc62f9eb07cf97bf7cb5fbf5901fa28100f0c,0x60bd7b15eb99305ac992c66cd5b466a9ab44ed5aa46cd51376a85bb63addb9b70dc90d,0xb15ab5ab13ae58957ad48c172260bd0b15e798b03ac981b64c480a],
#[0x8505fc384fa1c37b121bc8911d85,0x8101fc180fa0c1790e13b8911d05,0xfdfbb80fdc4080de0c06d060b5850594384c61c361121ae891160a,0xe1bb772e1b3a74d5dba66eddb278ed73e78b1f3e56fdf2a7efd38a,0xbd6ac62bd5b160a993052c992766c92336685a333ed1a1a6ad0a0a,0x294e9d5274cad3a556a522b568962b42b161b5ab0a88],
#[0x8301fc182fa243771623a8b15c05,0x3f7efa03f79060bb8505d4384e22436f122358b15988,0x3c78edfbe74fdfb980fda4080ce0c1650a0ac87095c386a62434f122248b10a8c,0x366ad5bb668e1bb374e593a74c5dba5ceddac78ed3bc7891ebc46f9e9f7cf8d0c,0x56a552b56a562b4eb16255ab122e58897ac42bd6a060b4f305c7582f36c579362c088d,0x88e9f467cea4406d22134950984a88a86],
#[0x22c489162c38d1a083,0x101fbe8101ec180f2141770e1ba890dcc488e22c46d162b58d1990a,0x7ef9f3f7ef204077060ba8505b4384d61c369121b3891194588c22c55f1a2ab8d1938d,0x78edd3c78e5ebc70f9f377ef9b3f7ed603f650203083016c182b21414b0e122870ce0d,0x3568cdbb564ddb3170dd83970b5d3a58edd2976ed388,0x4e912a74a914a646a53a2569d0ab507d5a93cad59b58acb89],
#[0x44890e2c5831a3408f1df84,0x3f7efa0c077060ba8505c4386de2436b122348b119c58aca346591e3278f1d28c,0x1ebc78fdfbb80fdd4080e20c06f060b685059c384ca1c363121b089116c588ae2c5551a29d8d1840f,0xeddba78edb3d78d5f3d68fdf337efd9407eb20405706027830528a,0x3364c99b362d19b06ad17b56ab5bb658e1bab72e143a709dd394ae9d2476e8d8c,0x7cc1e426cea23a6d11e308cf97487c986],
#[0x870e1458b063c77f223bd9121e05,0xfdf3e7efde4080ee0c1750e135870da4486ce24465162308b157c68aae3464f1e31e8f1c78e,0x3f7cedfbf7501fb78101b4180d20c1670a0b087097c486b224457162258b1510c,0x74e9cbb74e1dbb6ef1db478f19be7ac9f3e62fdf307efd7c07e9e0404b0601f8304a8d,0x3260c593260cd92e68d16356aadb3552ddb276edd2b86e91cb83ee9c1c74e4c8c],
#[0x1264489326382,0x1224479326302,0x1121c18b120468cfe3c7792243b9325d06,0x7af1e3f7eee03f73020388301bc182d61c2650e1b0890d7c488b22c457162a88d14d8d,0x7cf5d3e7ce5fbe70fdfb780fd9c080ca0c063060b085055c384a21c34d121a28910e8d,0x1d386ee9cb674e9abb74d1dbb66f1db078f173d78b5f3e58fdf2b7efd48b,0x5eb56b160b193256cd92868cd2b46889ab442d5a9b6cd4b09],
#[0x952a401,0x24478f264c6952a283,0x478f1a4c88b264c4952a184,0x850604488fe2c57d1a33b8f1dd488ee24486f264b59529909,0x78eddbe7ce9fbe72fdfb880fda4080ce0c065060b085055c384aa1c34f121a4891108d,0xeddba78edb3d78d5f3d68fdf337efd9407eb20405706028830530a,0x376cd1c3766e9cb274e983b74b5dbb58f1da778f11bd7889f3c3ef9e9c7cf898c,0x2b54a962b52b16265ab12ae588d7ac44bd6a160b8fb05e758af30c581664c068c],
#[0x49932254a8f2e546972e284,0x48911a4c98b2a544972e084,0x488f164c9892a541972e004,0x4183022437f1223e8b11e468aee346751e3398f1dc488ed64486926433932594a92be54a592e524972cf90,0x1e3b74f5e387cf9bbf7cd9fbf6b01fb1810184182b2141490e121870cd8b,0x3a74e5dbb6ef1db478f19be7ac9f3e62fdf307efd7c07e9e0404b0601e830480c,0x6ad19b76cc9c3760e5c2e74e16ba74b1dba56edda778eca89,0x14254ca53a5569d22b52895aa42b159f58b0a07],
#[0x254a932e5c89932383,0x122447932634a95165cb89325c39932106,0x11e3c59322249930e54a832e5409931f86,0x8d1a2c78f1244785264c1952a04b94fe5cb7d325bd9931e09,0x1060bf8505e4488ee2c5751a2b78d19ac78cce3c765223af91216c990b24c9572a4a29528e8e,0x1d3a72eddb778f19be7ac9f3e62fdf307efd7c07e9e0404b0601d830468b,0x1c376ce5c3574e9a3b76c9e3b58f5e2b7cf153e7aa5f3e4efdf267efd10b,0xc983164c983364bd9b35ad5a2c6cd55b76aa5bb74ee1ba570e11397085d383ee9c9c74e8a8e,0xc802e680163600a83],
#[0x13264a9b36482,0x4c972a64c93366489b36384,0x932644a951e5cb8d326459b36185,0x8f1e34891164c9892a4c3952a14b950664b813263f9b35f09,0x2346891e3438f1e14891064c9812a53f9729ecb96f264c77366399b35c0b,0x4589122c5871e3418f1e04992fe5497b2a53c9729dcc96ea64c71366349b3598c,0x3f7efa0c1770a0b8870dbc488d62c467162b28d156c68cb23c6511e3a5911ca8c,0x6ed9ab86ed1d3866e9d3276e983b76b9e3b54f1e277af133e7891f3d46f9f1f7ef8e8d,0xd5a326cd58376abdbb65cddbad72e163a72add3a54edd2576ed08a,0x162c56b562a5cb142f5a9d82d4cc17a562c11b260899313ec991c66c888b],
#[0x1366cc9d3a502,0x264c95366c99d3a303,0x4b972a64c93366c79d3a284,0x24c9912a54799322cd990e6cd853a6c09d39f87,0x1223c5932624a930a54a832e5c09931fcd98f66cd793a6ba9d39c8a,0x8d162468d0e44783264409529fcc98ee6cd6f3a6af9d39689,0x8b161c68d063c7812643f9325f4a92f254a772e5ba992dc4c98de6cd653a6a59d3910d,0x7efdf4080ee0c1750a0b78709b4386d624369122338b119458ac2346571e3238f1cf8d,0xddab46edd9ba70c9d3a60eddac78ed2bc7885ebc3ef9e1b7cf4c0a,0x19b364d19b168d183568bdab55addb2c70dd5b970a5d394ee9d2576e8e8b,0x2b54a962b52b16275ab12ae588d7ac44bd6a160b8fb05e758af32c581864c090c],
#[0x13a6cc9f3e582,0x4c992e6cd953a7489f3e384,0x12e5c9992e44c991e6cd8d3a7449f3e186,0x952a4cb971e64c8d366c59f3e085,0x932234a931654a892e543972e14c99066cd7f3a6bc9f3dd89,0x2346891e3438f1e14891064c9812a53f9729ecb96f264c77366399b35c4e9aca74e613e72f9f3d68f,0x44870e24485162c18d1a0478efe4487d2643c9529dcb96de64c693662d9b3560c,0x890e0c589023467f1e33d8f1de4890ee4c9752a537972d94c96be64c5b366239b34f8d,0x7cf1dbf7eea03f6b0203483019c182ca1415b0e12c870d5c486a62444f1621f8b14a8d,0x64c18b264c19b25ed1a2c6ad55b66aa5bb64eddba570dd2387081cb83ee9c1d74e4d0d,0xb562c60b95b05ea98af50c982764c52b264919b244cd99d68ccd8a,0xd8034700143a00783],
#[0x13e7cea142682,0x9b3664e9d2e7cf95427c9a142405,0x99325cd9b2a7cf8f427c5a142205,0x952a4cb972264c8f366469b362ce9d0e7ce853e7c1a141f89,0x95264ca95225ca8f326469b3624f9d067cf81427bea141e89,0x48911a4c98b2a54499320cd9afe7cf77427b4a141988,0x468b1234687223c1932204a94fe64c77366379b35b4e9abe74e5b3e72c9f3d58c,0x21c385162c18f1dfc890f24c9772a53a972dacc96ce64c653662c9b3558b,0x870e0c489022c57f1a33e911ddc990ea4c9712a535972984b96be64b593262b9b30b0d,0x78eddbe7ce9fbe72fdfb880fda4080ce0c065060b085055c384aa1c34f121a4891100d,0x62c17b260b99315acd92c68cd5b468a1ab44ed5aa56cd52376a89bb640ddb9d70dcd8d,0x58b15ad58a57ad4ec172560bd231608993042c989e64c8d89],
#[0xa346781,0x14684fa346702,0x13e7cda346602,0x9b3664e9d2a7cf93427c7a346305,0x13264a9b3644e9b1a7cf8b427c2a346086,0x952a44c971a64c8b366c49d3a0cf9f0284f7d4683ca345d89,0x932244a931e54a8d2e5c5993224d9b067cf7f4283ba345d09,0x11e3c59322249930e54a832e5409931fcd98f26cd773a6b99d39c4f9ede84f5b4682ca34558e,0x8b121c58b0a346831e3c09321fc992fa54a772e5ba9931bcd9aca74d493a7219f38e0d,0x21c283122408b15fc68afa3467b1e3bb9321d4992e25496b2a534972984b96be64b593262b9b3048f,0x4183022447f1623d8b15e468cee3c6751e3b9911dbc890d64c869264b3952584a94be5ca4f2e5a5992cd90,0x76edd3c76ddebc6af9f347ef99bf7eca04059060298305389,0x5ab15ae58a57ac50c172760bd2b1609193046c991f66c8c09,0x9d1a54e912274a8d42544a53a1569cfab50755a936ad51856aca8a],
#[0x1468d0a54a782,0x28d09f468cea54a683,0x27cf9d4a8cda54a603,0x4f9f3684f99468cba54a504,0x4c992e6cd953a7499f3e4509f1a8d18b4a8c4a54a188,0x4b952a64c93366c79d3a2cf9f1285083468c0a549f88,0x24c9912a547992e2cc99126cc85366c19f3dfd1a0ee8d1754a8b7a549b0b,0x126447952634a95165cb89326439b320cd9b0274d7f3e73e9f3de509eea8d071468b7a54990e,0x8d1a2c78f12447872244293260ca95025cb7f325be9931ecd9aee74d6b3e7349f3d9d09e9e8504b46822a344e91,0x890e1458b06345811e3bf911df4890f6549772a53a9729bcb96d664b69326339b3560d,0x10a0c08911fc58afa346771e3ba911dc4890de4c86b264b4952994b94ae5cb53325a39930f8e,0x21417f0e13e870dec486f22c5771a2ba8d19cc78cda3c76b223b3912194990c24c95f2a4ab952948f,0x3a74e5dba6eeddb678ed9be78c9f3d62f9f307ef97bf7eb603f4b020228300b8c,0x2b4e9d5a84cad4a556ad22c568d62c3eb561b5cb0a08,0x1d1070f96367cc1a3e68c20345d01b2c84d954270408],
#[0x2952a34e950a74e783,0x14a94fa74e682,0x4f9f3a8d19b4e94ca74e584,0x9f3e750a136951994a94ba74e505,0x4f9f328d1954a948a74e384,0x993254d9b2674e8f3e7c6a342251a30e952834e940a74df89,0x12a549972a44c991e6cd8b3a6c39d3a14f9f068d17f4a93ba74dd0a,0x122447932634a95165ca892e5c3992e14c99066cd813a6be9d39ecf9ef284f7146837a345ad2a2ca952614e92ca74d592,0x24478d264c5952a24c970664c81366bf9f39dcf9eea84f6942833a345952a2ae952534e91fa74cb0f,0x458b1234687223c1932204a94fe64c77366379b35b4e9abe74e5b3e72c9f3d58c,0x870e0c489022c57f1a33e911ddc990ea4c9732a4b69529acb94c65cb613262c9b30d8d,0x4182fe1c27d121bc8b15dc68ae6346711e3b5912194990c24c95b2a4ab952938c,0x10203f8301f4182f61c3771223a8b11c458ade345691a3338f198478ebe4485726427932518e,0x6ed9b386ed5d3868e9d3376e993b76c1e3b58f1e2b7af153e7a9df3e4afdf237efcf8d,0x1d0070f95367cb9a3e60c9f3260f9a2e80d16426ca88],
#[0x14e9d2a952882,0x51a3429d29f4e9cea952684,0xa13e7d0a13a9529b4e9cca952585,0x9f3e6d1a3329d2954e9c9a952405,0x27cf9b4684ba546553a5269d391529c7a952307,0x4d9b327cf9542848a3463d2a31a9d38b529c3a952108,0x264b93326489b363ce9b167cf89427c1a346052a4fe9d2794e9bba951d0b,0x24c9912a547992e2cc99126cc85366c19f3dfd1a0ee8d1754a8b7a549b53a4ce9d365529aca95158f,0x11e34691222c99312549852a541972e04c98fe6cc7d366bd9d39d4f9ce67cf71427b0a1417d1a0b68d1594a8a1a548d92,0x23468b1e3c491221ca930654a81325bf9931f4d9aee74e6b3e7349f3d9d09ea68504f46824a344f8f,0x890e1c4890a2c5831a3408f1dfc890fa4c8792a53b972dbcc96d664c693662e9b3560d,0x830204384fe2437d1223d8b15dc68cea3c76f223b491219c992ca54a592e51f972ca0d,0x3f7efa03f7b0203c8305dc384ea1c373121b88911bc588d62c5691a2b18d198478cb23c757223a49121090,0xfdf3d7efde407eee0c075060b98709ac386d224367122328b118458aba345531a3278f18e0e,0x1a3364d5a306ad57b66ab9bb55ae1bac72e15ba70a5d3a4eedd2176ecd8b],
#[0x2a53a752a52ab56883,0x53a746a53a156a4fab56704,0x14a8cfa54a754a736a549956a4bab56506,0x27cf9d468cda74a653a72ea549556a48ab56387,0x4f9f368d0974a8caa74a4d3a722a538f52a46ab56208,0x27cf99468caa54a453a71ea548b56a43ab56107,0x4d99326cd973a6ca9f3e4d09f1e8d18d4a8c5a74a253a70ea548356a3fab55f0c,0x4a95265cb91326479b3234d9b1674e873e7429f3e0d1a2fe951794e93ba74dd54a6dea546b56a2dab55610,0x24c98f2a4c6952a2cb971264c87366c19d35fcf9cfa7cf7b427baa141cd1a0e28d16f4a8b3a549953a4ba9d359529a1a950d93,0x23c68b1e3c491221c9910a54a83325bf9931f4d9aee74d6d3a7359f3da509eae8504f46825a34510f,0x11a3448f1a1c78f0a4c883264c09529fcb94f65cb793263b9b31d4d9ae274d653e7309f3d70e,0x1122418b160468cfe3c67d1e3bd9321dc992ea54a712e533972d94c96c664c5f366279b3520e,0x8305fc282f224477162ba8d15bc68cd63c767223b0912174990b24c9572a4a49528f8d,0xfdf3e7efdec080ee0c1750a0b7870dac486d224467162318b158468aae346531e3218f1ce0e,0x1fbf7701fb88101bc182d6141650e130870d7c486b624459162298b1538b,0x193060c98af64c96b466b1ab456d9aa76ed52b76c91bb744e1b9f72e0c0b],
#[0x2a54a556a50ad5a783,0x53a746a549f56a4ead5a684,0xa3467d3a736a549956acaad5a485,0x9f3e751a336952994e94ba94e554a926ad58f5aac6ad5a289,0x13a74d9f3e651a32a952934e948a74e3d4a91aad48956ac3ad5a08a,0x9f3e650a12a8d1934a8c8a54a3d3a71aa548b56ac1ad5a009,0x4d9b2e7ce933e7c8a142351a316952894e942a74e0d4a902ad47d56abcad59d8c,0x12a549992e3cc991a6cd8b3a6c29f3e0d1a0fe8d17d4a93ba74dd54a8d2ad45756aa9ad54d8e,0x122447932634a95165ca892e5c3992e14c99066cd813a6be9f39e4f9eee84f7142837a341b51a2d6951634a930a74d592,0x468d163c789223c293260ca95025cb7f325bd9931e4d98ee6cd753a6b49d399cf9eca84f4942820a340d90,0x458b1234687223c1932204a94fe64c77366379b35b4e9abe74e5b3e72c9f3d58c,0x21c383122408d15fc68cfa3c6792243b9325d4a92de54a6b2e532972d84c96b664c593661e9b3480f,0x8101fc182fa1c3771223a8b11cc58ae2346691e3328f1d8488eb24485726428932530d,0xf9ebd7ef9e3f7eee04075060398305c4282d21c367121b289118c588b62c5591a2a68d1910e,0x3e7aedfbf7501fb68101ac180d20c1670a0af870d64486ae24453162228b14e8c,0x5eb57305eb593058cd92b68cd3b56891ab53ed9a9d6ed4d89],
#[0x15aad5af5ea02,0xaf5ea01,0xa74e954a946b559f5eb4eaf5e685,0x52a546a549f56acdaf5e604,0x509f3e8d09d4a94da74e654a92ead5935ab48af5e388,0x4f9f368d1994a8cba74e554a922ad48d5aac5af5e208,0x9f3e6509f2a8d1934a947a74e354a916ad5835ab40af5df89,0x4d9b3274e973e7caa13e4d1a3229528d4e9c5a94e254a90ead5815eb3faf5df0c,0x264c97366ca9d3644f9f1e8508b468c4a546153a5069d38152a3fab55dd6aaeab56715eb37af5db0f,0x952644a951e5cb8d326459b3224d9b0e74d833e7c0a141e51a2ee951754a939a749b53a6d6a536152a2fab50d11,0x1223c693262ca951264b83326409b35fcf9cee7cf7542833a341951a2c6951574a928a748e8e,0x2345891a343911e0c9910254a7f2e53c9931dcd9ade74d5f3a72d9f3d60b,0x22c5871a3418f1e04992fe549792a53b972dd4c96e264c6f366339b3594e9a9e74e493e7219f3ce0f,0x850604588fe2c57d1e33b8f1dd488ee24486f264b5952994b94ae5cb55325a4993108d,0x7efdf4080f20c1770e13a870dc4488de2c469162b38d158468cbe3c757223a29120e8d,0x3f7cedfbf7501fb78101ac180d20c1670a0b0870974486b224457162258b1510c,0x78f1d3d78e5f3d70fdf377efdb407eca040630602f8305642829e1c2490e1a0890cd0d,0x58b15ad58a57ad4ec172560bd231608993042c989e64c8d89],
#[0xb162b01,0x15ebd5b162a02,0x2b55a75ebd2b162883,0x55ab4eb55a55ebd1b162804,0x2951a14e9cfa94e755a936b56995ebcbb162507,0x1468cfa74e6d4a932ad5955ebc9b162386,0x13e7cda342651a32e952954e9c9a9523d5ab16b56895ebc3b16208a,0x4e9b327cf9746849a346452a51e9d28d4e9c5a952255ab06bd77f62bbdb161e0c,0x13264b9b3654e9b267cf91468c5a54a1d3a706a547f56a3cad55dd7aceabd77362bb5b161a0e,0x4c992e6cc95366c99f3a3cf9f1a8d1894a941a74e054a8fead47756abaad55c56acdebd76b62bb2b161810,0x4b952664b91326479b3634e9b127ce873e7c2a13e051a2fe9517b4a93ca74ddd4a6e2a546f56a30ab556d6aaa6b564d5eb22af5ce14,0x23c78d264c5952624a950e5cb83326409b35fce9cee7cf75427b3a341951a2c2951554a927a748d8f,0x2345891a343911e0c9910254a7f2e53c9931dcd9ade74d5f3a72d9f3d60b,0x4487062c4811a33f8f1de4890ee4c9752a537972d94c96be64c5b366229b34e8c,0x21c2811623f8b15f478cee3c775223b99121c4990de4c96b2a4b3952994b94b25cb57325a7993118f,0x203f7d0203c8305dc386ea24371122378b11ac58ad2345651a3308f196478eae4474b224229320c8f,0x7cf5d3e7ce5fbe70fdfb780fd9c080ca0c063060b085055c384a21c34d121a28910e8d,0x3a72e1d3a6eedd3576eda3c76c9e3c62f5e307cf57be7cb5fbf5901f9f8100d0c,0x6eddab870d1d3966e9d3276e983b76bde3b56f1e287af13be7a95f3e44fdf207efcd0d],
#[0x162c57b366a02,0x2bd7ad62c55b366983,0x57ad56c58a966c52b366884,0x2bd6a962c53b366783,0xa9529d5ab46b56a162c4fb366605,0x152a52ab528d5ab42c579f62c4eb366606,0x51a33e9519d4e9cda952656ab2abd79362c47b366188,0x27cf9d468cda54a653a72ea549556a48ab563d7ad1ac578b62c44b365f8b,0x13e74c9f3e5d09f2a8d1934a947a74e354a716a548956ac1ad5a057aefec587d66c35b365a0e,0x26cd973e7c9a342351a316952894e942a74e0d4a902ad47d56abdaf59dd7aeeac586f66c22b364f0f,0x264b95326499b3644e9b1a7cf8b468c1a74dfd4a8eead46d56ab5ad59957acc2bd75d62ba9b16138f,0x992e4cc99226cc8f366c69d362cf9f1284f83468c0a545fd2a4fa9d2794e9bba951d55aacab56595eb2aaf5d391,0x932644a951e64c8b366439b3614e9b027cf7f468bba549bd3a4d29d367529aca95158d,0x23458b1e3448f1e1c99306549812e53f972df4c96f264c77366ba9d359cf9cca7cf63427a1a140d8f,0x890e1458b063c77f223bd9121e4992ee54a752e536972dacc96ce64c653662c9b3558d,0x4181021c27f0e1be890dec488f22c5771a33a8f19bc78eda4476922433932194992c2549592a52b9728d90,0x8305fc488ee2c475162b98d19ac78cce3c765223ae912164990ae4c9532a49f9528b0d,0x1fbf7701fb88101bc182d6141650e130870d7c486b624459162298b1538b,0x1d3970e9d3776edabc78c9f3c60f9eaf7cf973f7cb5fbf5901fa18100d8b,0x3568cdbb564ddb3170dd83970b5d3a58edd2a76ed388,0x3264c59b260cd9ae68cd6b568b1bb556ddb2970dd3b9708dd3842e9c9f74e8d8c],
#[0xaf5ead8b152cd8a566cd1b56a785,0x15ebd4b1629d9b146cd9a16accfb56a706,0x156ad4af5e9d8af4ac58a366ccfb56a686,0x152a52ab52857af3ec589b66ccbb56a486,0x53a74aa54a35ab4faf5e758b136cd9956acc8b56a388,0x28509f4684ea54a6d3a732a549756ac9ad5a457af1ec588d66cc1b569f0b,0x4f9d3a7cf9b468cca54a5d3a72aa539352a48ab56356ad16bd78962bc3b162159b0facd97b6acb8b569b90,0x4d9b3274d973e7caa142451a31e9528d4e9c5a94e1d4a90aad4815ab3faf59f57aef6c587766c30b365710,0x264c97366ca9d3644f9f1e8508b468c4a74a0d3a702a547f56abbad55cd6ace2bd66f5ebb5b16190f,0x4b972664c91366c69f3a24f9f0e85081468bfa549f53a6eea537552a38ab51955aac2b56575eb27af5d210,0x254a932e54899323cd9b1674d853e7c1a345fd2a4ee9d375529b5a951a55a8b2ad5575aa9fad58c0f,0x24c88f2a4c6952a2cb971264c87366419b3604e9afe7ce7d3e7bca13dd50a0e68d071468b7a549953a4b69d3595299fa950b93,0x8b162468b0e346851e3c1912204a92fe54a7d2e5bb9931d4d9ad674e593e72b9f3d48d,0x870e0c489023457f1a33e8f19e488eee4c9752a4b69529acb94ca5cb613262c9b30e0d,0x8301fc182fa243771623a8b15cc68ad6346691e3b2911d6c890b24c857264a89524e0d,0x3f7efa03f7b0203c8305dc384ea1c373121b88911bc588d62c5691a2b18d198478cb23c757223a49121010,0x7cf5d3e7ce5fbe70fdfb780fd9c080ca0c063060af85055c384a21c34b121a28910e8d,0xddab670ddab970d1d3a66edd3176ed83c76ade3c54f5e287cf13be7a99f3e48fdf227efce8e,0x64c98b364c19b35cd19ad6ad16376aadbb652e1ba770e1239708dd3842e9c9f74e8d8d,0x60bd63260ad93154c992966c93b36691a3346d1a1f6ad0e89],
#[0x15ab53af5e958b146cd99d6ed4cb76e586,0xa9529d5a94ab56a35ebd0b1627d9b136cd9996ad4ab76e489,0x53a746a549f5ebcdb162659b126cd9916ad45b76e208,0x14a951a74a854a93eb559b5ebccb1625d9b31ed5a8b6ed43b76e10a,0x13e74e9f3e6d1a332952974e9caa94e4d4a922ad58d5ab45af5e258af0ac588366c3eb365edab2e2d5a6f6ed33b76d912,0x27cf99468caa54a453a71ea548b56a43ab56156ad06bd78162c3fb365bdab2b2d5a576ed1fb76ca8f,0x264c97366ca9d3a44f9f1e8d08b468c4a546153a706a547f56abbad55d56ace6bd76f62bb3b16190f,0x992e4cc99226cc8f366c69d362cf9f1284f83468c0a549fd3a4f29d37752a3aab55956acb2bd6575eba7b15c791,0x932644a951e5ca8d326459b361ce9d027cf7f468bba545c52a4de9d369529ada95160d,0x24c98f2a546972a2cc99126cd833e73f9f3df51a0ea8d1734a8b4a5499d3a4c29d35f529a7a95118f,0x11e3c59322249930e54a832e5c09931fcd9af274d733a7389f3dbd09eba8d059468aba544a8e,0x89120c58b023467f1e3be9325dca92ea54a712e534972d9cc96ca64c61366289b3528d,0x1060bf8505f4384f61c379162bb8d15cc68ce23c66b1e3b4912194990be4c95b2a4a9952938e,0xf9f3d7ef9e3f7eee04075060398305c4282d61c2690e1b3891194588ba2c5591a2a78d1920e,0x3f7cedfbf7501fb78101b4180d20c1670a0b0870974486b224457162258b1510c,0x3970e1d3a6eedd3576eda3c76c9e3c60f5e2f7cf173e7ab5fbe58fdfab80fce0c,0x64c18b264c19b25ed19ad6ad16366aadbb552ddba770dd2b97089d383ee9c9c74e8b0d,0xad3aa56a54ac569d62c48b56225eb0faf5a7582d36c171960bc98a,0x119f429109f4a84ea544713a3369d2184e94607],
#[0x2a54a556a51ab56857af3ec589d66cccb56a4dbb522ddb8f72dc5b97220b,0x52a346952a1529cfa952755ab36bd79962c4ab3663dab512ddb8372dbfb971f0c,0xa346853a73ea549b5aaccaf5e5d8b12acd98d6acc3b56a15bb506ddb8172dbcb971d8d,0x4f9f3684f99468cba54a553a726a548f56a45ab56256ad0ebd78362c40b365ddab2ced5a656ed2cb76d590,0x26cd993e74b9f3e550a1268d1914a8c7a54a353a716a548956ac0af5dfd8aef2c587766cb2b564e0f,0x264c95366499b3644f9d1a7cf8b42843a342151a306952814e9bfa94de54a8eead47156ab7ad55a56accebd76562bacb161593,0x254a932e54899323cd9b1674d853e7c1a341fd1a2fa952774e9baa94dad4a8d2ad5575aa9fad58a8f,0x49931e5498d2a545972e24c990e6cc83366c09d35fcf9cfa7cf7b427baa141cd1a0e28d16f4a8b3a549953a4ba9d359529a1a950d94,0x49911a5498b2a544972a1cb970a64c83366bf9d35e4f9eee8506b46834a3459d2a2b6952594e927a74d210,0x468d163c6891e3c3911e1499306549812e53f972df4c98f26cd753a6b49d399cf9eca84f454281ea340990,0x4387022c57f1a2bc8f1ddc88eea44873264b79525a4a94ce5cb59325a9993138c,0x203f7f0203e8301ec182f21c2771223a8b15bc68ace346651e3308f1d7488eae4485326424932508f,0x3e7aedfbf7501fb68101ac180d20c1670a0af870d64486ae24453162228b14f0c,0x78edd3c78e5f3c70fdf377efdac07eca040610602e8305642829a1c2470e19f890c98d,0x6ed5ab86ed1cb866e9d3276e97bb76b5e3b52f1e267af12be7889f3d42f9f1d7ef8d8d,0xbd6ac62bd5b160a993052c992766c92336685a333ed1a196ad0a0a,0x111c408cf9f487cea440712a236991954e8c987],
#[0x52a53ea549b56acbaf5e558af26c589166cc4b5660dab502ddb7f72e3abb75a8c,0x1468cfa546753a736a54995aacaaf5e4d8b11ecd9876ad3fb76df5cb6e2e5c6f76e33bb7590e,0x4e9d327cf97468c9a54a3d3a71aa538b52a44ab560d6ab02bd77f62bbeb161ed9b0d2cd9676aca5b569110,0x26cd973e7c9a342351a316952894e943a74e154a902ad47d56abdaf59dd7aeeac586f66c23b364f8f,0x25ca93325c899323cd9b1a74d893e7c3a13e051a2fe9517b4a93ca74ddd4a6e2a546f56a30ab55756aaaab564f5eb23af5cf93,0x12644895263ca951a5cb8b326449b360cf9efe85077468baa545b52a4d69d365529aba95148e,0x478f1a4488b264c4952a1cb970664b813663f9b35f4f9cea7cf73427b2a1418d1a0c28d15b4a8a5a549110,0x8f1e2c891124c887264c2952a0cc98fe6cd773a7379f3dad09eb28505746829a34538d,0x1162c38d1a0c78f024c97f2a4bc9529dcb96ea64c71366339b3594e9a9e74e4b3e7229f3ce8e,0x4182fe1417d0e13d870de4588ee2c5751a2b88d19bc78cd63c769223b2912184990ba4c9592a4a79529290,0x7cf5ebf7cf1fbf770203a8301cc182e21c2690e1b3891194588ba2c5591a2a78d1920d,0xeddba78edb3d78d5f3d68fdf337efd9407eb20405706027830528a,0x1d3970e9d3776e9abb76d1e3b64f5e307cf57be7cb5fbf5901f9f8100c0b,0x3264c59b260d19af68d16b56ab1bb656ddba970dd3b97095d3846e9ca174e8f8c,0x951244e911274a814253ea131e529ceaa4e6d5a734ad41456a448a],
#[0x4f9f368d1994e94aa74e4d4a722a548f56ac5af5a257af0ec588366c3cb365ddab2dad5a6b6ed32b76d810,0x992e5cc992a6cd933a7479f3e351a1128d1874a941a74a053a6fea547d56abaad55bd6acd6bd76962bb0b161791,0x12e5c9993244d9b1a74e893e7c3a13e051a2fe9517d4a93da74ddd4a6e2a546f56a30ab557d6aaaeb56515eb24af5d092,0x911e3c9931a54a8b2e5c399320cd99026cd7f3a73c9f3ddd09ede8506d46835a345a52a2c29525b4e92ba74d391,0x23468b1e3c491221ca930654a812e5bf9931f4d9aee74d6b3e7349f3d9d09ea68504d46823a344f8f,0x45890e2c5851a3418f1a04890fe4c97d2a53b9729d4b96e664b6f326369b3194d9ac274d473a71f9f38c90,0x44870a2c5831e3bf911dec890f24c9772a53a972dacc96ce64c653662c9b3558c,0x4183021c37f1223e8b11e468aee346751e3388f1dbc88ed64486926433932594a92b654a592e522972cf10,0x1fbe76fdfba80fdbc080da0c1690a0b087097c486b224457162268b1510b,0x3a70e5d3a70edd3676edabc78c9ebc62f9eb07cf97bf7cb5fbf5901fa38100f8c,0x19b264d19b16ad17b56ab5bb658e1bab72e14ba709dd394ce9d2476e8e0b,0x305ebd9305ac992c66cd5b466a9ab44ed5aa46cd51376a81bb63addb9b70dc78c,0x1e2070f98367cc9a3e68ca0366109b2c84e104470688],
#[0x4c992a6cc93366c89f3a34f9f1684f8742842a3460d2a5029d37f529bca951dd5a8e2ad56f5aab4ad599d7accabd76362bacb161594,0x4a95265ca91326479b362ce9b0e74e853e7c1a345fd2a4ee9d375529b5a951a55a8b2ad5575aaa1ad58d90,0x24478d264c5952a24c970664c81366bf9f39dcf9eea84f6942833a345952a2ae952534e91fa74cc0f,0x11a2c58d1a2478f0e4c9832a53f9729f4b96f664b793263b9b35d4e9cca7ce633e7b0a13cd8e,0x224387122428b160c68b023c77f223be9121ec990f2549772a53a9729bcb96d664b69326339b3560f,0x224483162408d19fc78cf63c7792643b9325d4a92e254a6f2e533972d94c96c264c5d366259b3510f,0x1060bf8505f4384f61c379162bb8d15cc68ce23c66b1e3b4912194990be4c95b2a4a9952938e,0x78eddbe7ce9fbe72fdfb880fda4080ce0c065060b1850564384ae1c351121a5891110d,0xe1bb772e1b3a74d5dba66eddb278ed73d78b1f3e56fdf297efd38a,0x64c183264bd9b25ad19ac6ad15b56aa1bb54eddb256edd1b86e85c3838e5c1b74e0a8d,0x2f58b182f56c982964c53b264999b248d199f68d0a88],
#[0x11a2c58d1a2478f0e4c9832a53f972df4c96f264c77366ba9d359cf9cca7cf614279ea14078e,0x870e0c489022c57f1a33e911ddc990ea4c9732a53597298cb96c264b593262b9b30d0d,0x8305fc282f61c2791223b8b15d468cde3c6691e3b3911d8c890c24c9592a4a5952910d,0xfdf3d7efde407eee0c075060b98505ac386d224367122328b118458ab6345531a3278f18d8e,0x1fbf7701fb88101bc182d6141650e130870d7c486b624459162298b1538b,0x1d3a72edd3876edbbc76d1ebc66fdf327efd8407eaa0404f060228304e8b,0x305cb982f5ac98ac66c95b366a1a334ed1a256ad12356a85b353edda9c6ed8b0c,0x7c99e3e58e9f327109b3684e194470c223a5911e268cf11467c80a],
#[0x4182fe1417d0e13d870de4588ee2c5751a2b88d19bc78cd63c769223b291218c990be4c9592a4a89529310,0x3f7efa04077060ba8505bc386d624369122338b119458ac2346571e3228f1cf0c,0x78f1d3d78e5f3d70fdf377efdb407eca040630602f8305642829e1c2490e1a1890cd8d,0xeddba78edb3d78d5f3d68fdf337efd9407eb20405706027830528a,0x366ad1bb666e5c3274e18ba72c1d3a5eedd2c76ed5bc7691e3c3ef5e1d7cf0a8c,0x4a89227468d3a4449d2a1529cfaa4e715a736ad41856a4a89],
#[0x3a74e5dba70eddb778eda3d78cdf3e64fdf307efd7c07e9e0404b0601f8304b0c,0xd5a336ed99386ec1c385ee5c2e74e16ba74b1dba56edda778ecb0a,0xcd93268cd83468bdab45cddaac70dd5ba709dd394ae9d2376e8c0a,0x152752ad3a856a93ab569962b4ab16225ab0fae58757ac36bd69a60b460b],
#[0x5eb16305ead8b052c982864c53b264999b248d199f68d0a09,0x56a552b54a55ab50b15a758b12ad589172c44bd6215eb4fb05a7582e38c179b62bc78d],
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
#[]
]
private def cut (k : ℕ) := (limitCodes[k]?.getD 0) &&& 127
private def stop (k : ℕ) := (limitCodes[k]?.getD 0) >>> 7
private def payload (k l : ℕ) : ℕ := ((tileRows[k]?.getD #[])[l-cut k]?).getD 0
private def decode (word : ℕ) : List ℕ :=
  (List.range (word &&& 127)).map (fun j => (word >>> (7+21*j)) &&& 2097151)

private def tailBounds (k : ℕ) : Prop :=
  k+1 ≤ cut k ∧ cut k ≤ stop k ∧ stop k ≤ 120 ∧
    (cut k=k+1 ∨ value k (cut k-1) (k-2) (k-1) < 873813333) ∧
    (stop k=120 ∨ 875211434 ≤ value k (stop k) 0 1)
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ok58 : (indices 118 119).all rowOK=true := by decide +kernel

private theorem row_checked (k : ℕ) (lo : 2 ≤ k) (hi : k < 119) : rowOK k=true := by
  by_cases bound : k<4
  · exact List.all_eq_true.mp ok0 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<6
  · exact List.all_eq_true.mp ok1 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<8
  · exact List.all_eq_true.mp ok2 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<10
  · exact List.all_eq_true.mp ok3 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<12
  · exact List.all_eq_true.mp ok4 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<14
  · exact List.all_eq_true.mp ok5 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<16
  · exact List.all_eq_true.mp ok6 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<18
  · exact List.all_eq_true.mp ok7 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<20
  · exact List.all_eq_true.mp ok8 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<22
  · exact List.all_eq_true.mp ok9 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<24
  · exact List.all_eq_true.mp ok10 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<26
  · exact List.all_eq_true.mp ok11 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<28
  · exact List.all_eq_true.mp ok12 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<30
  · exact List.all_eq_true.mp ok13 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<32
  · exact List.all_eq_true.mp ok14 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<34
  · exact List.all_eq_true.mp ok15 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<36
  · exact List.all_eq_true.mp ok16 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<38
  · exact List.all_eq_true.mp ok17 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<40
  · exact List.all_eq_true.mp ok18 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<42
  · exact List.all_eq_true.mp ok19 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<44
  · exact List.all_eq_true.mp ok20 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<46
  · exact List.all_eq_true.mp ok21 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<48
  · exact List.all_eq_true.mp ok22 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<50
  · exact List.all_eq_true.mp ok23 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<52
  · exact List.all_eq_true.mp ok24 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<54
  · exact List.all_eq_true.mp ok25 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<56
  · exact List.all_eq_true.mp ok26 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<58
  · exact List.all_eq_true.mp ok27 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<60
  · exact List.all_eq_true.mp ok28 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<62
  · exact List.all_eq_true.mp ok29 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<64
  · exact List.all_eq_true.mp ok30 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<66
  · exact List.all_eq_true.mp ok31 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<68
  · exact List.all_eq_true.mp ok32 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<70
  · exact List.all_eq_true.mp ok33 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<72
  · exact List.all_eq_true.mp ok34 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<74
  · exact List.all_eq_true.mp ok35 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<76
  · exact List.all_eq_true.mp ok36 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<78
  · exact List.all_eq_true.mp ok37 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<80
  · exact List.all_eq_true.mp ok38 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<82
  · exact List.all_eq_true.mp ok39 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<84
  · exact List.all_eq_true.mp ok40 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<86
  · exact List.all_eq_true.mp ok41 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<88
  · exact List.all_eq_true.mp ok42 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<90
  · exact List.all_eq_true.mp ok43 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<92
  · exact List.all_eq_true.mp ok44 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<94
  · exact List.all_eq_true.mp ok45 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<96
  · exact List.all_eq_true.mp ok46 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<98
  · exact List.all_eq_true.mp ok47 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<100
  · exact List.all_eq_true.mp ok48 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<102
  · exact List.all_eq_true.mp ok49 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<104
  · exact List.all_eq_true.mp ok50 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<106
  · exact List.all_eq_true.mp ok51 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<108
  · exact List.all_eq_true.mp ok52 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<110
  · exact List.all_eq_true.mp ok53 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<112
  · exact List.all_eq_true.mp ok54 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<114
  · exact List.all_eq_true.mp ok55 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<116
  · exact List.all_eq_true.mp ok56 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : k<118
  · exact List.all_eq_true.mp ok57 k ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  exact List.all_eq_true.mp ok58 k ((mem_indices _ _ _).mpr ⟨by omega,hi⟩)


private def emitted : List ℕ := (indices 2 119).flatMap (fun k =>
  (indices (cut k) (stop k)).flatMap (fun l => emitRuns k l (decode (payload k l)) 0))

private def ordered (q : ℕ) : Prop :=
  ∃ i j k l : ℕ, i<j ∧ j<k ∧ k<l ∧ l<120 ∧ w i+w j+w k+w l=q

private theorem complete (q : ℕ) (lo : 873813333≤q) (hi : q<875211434) (yes : ordered q) : q∈emitted := by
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
    873813333 ≤ q ∧ q < 875211434 ∧ ordered q := by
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
  let offset := value - 873813333
  (state.1 ||| 2 ^ offset, if state.1.testBit offset then state.2 else state.2 + 1)

private def tracks (state : ℕ × ℕ) (s : Finset ℕ) : Prop :=
  (∀ q, q ∈ s ↔ 873813333 ≤ q ∧ state.1.testBit (q - 873813333) = true) ∧
    state.2 = s.card

private theorem tracks_empty : tracks (0, 0) ∅ := by
  constructor <;> simp

private theorem tracks_push (state : ℕ × ℕ) (s : Finset ℕ) (value : ℕ)
    (valid : tracks state s) (lo : 873813333 ≤ value) : tracks (pushBit state value) (insert value s) := by
  constructor
  · intro q
    change q ∈ insert value s ↔ 873813333 ≤ q ∧
      (state.1 ||| 2 ^ (value - 873813333)).testBit (q - 873813333) = true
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
    · have bit : state.1.testBit (value - 873813333) = false := by
        cases test : state.1.testBit (value - 873813333) with
        | false => rfl
        | true => exact (seen ((valid.1 value).mpr ⟨lo, test⟩)).elim
      simp [pushBit, bit, valid.2, Finset.card_insert_of_notMem seen]

private theorem tracks_fold (xs : List ℕ) (state : ℕ × ℕ) (s : Finset ℕ)
    (valid : tracks state s) (bounded : ∀ q ∈ xs, 873813333 ≤ q) :
    tracks (xs.foldl pushBit state) (xs.toFinset ∪ s) := by
  induction xs generalizing state s with
  | nil => simpa using valid
  | cons x xs ih =>
    have low := bounded x (by simp)
    have tail : ∀ q ∈ xs, 873813333 ≤ q := fun q h => bounded q (List.mem_cons_of_mem x h)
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def block118 : List ℕ := eval% (indices 118 119).flatMap rowEmissions
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block118Eq : (indices 118 119).flatMap rowEmissions = block118 := by decide +kernel

private def lowPoints := block2 ++ block4 ++ block6 ++ block8 ++ block10 ++ block12 ++ block14 ++ block16 ++ block18 ++ block20 ++ block22 ++ block24 ++ block26 ++ block28 ++ block30 ++ block32 ++ block34 ++ block36 ++ block38 ++ block40 ++ block42 ++ block44 ++ block46 ++ block48 ++ block50 ++ block52 ++ block54 ++ block56 ++ block58 ++ block60 ++ block62 ++ block64 ++ block66 ++ block68 ++ block70 ++ block72 ++ block74 ++ block76 ++ block78 ++ block80 ++ block82 ++ block84 ++ block86 ++ block88 ++ block90 ++ block92 ++ block94 ++ block96 ++ block98 ++ block100 ++ block102 ++ block104 ++ block106 ++ block108 ++ block110 ++ block112 ++ block114 ++ block116 ++ block118
private def points := lowPoints ++ ([] : List ℕ)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem indexSplit : indices 2 119 = indices 2 4 ++ indices 4 6 ++ indices 6 8 ++ indices 8 10 ++ indices 10 12 ++ indices 12 14 ++ indices 14 16 ++ indices 16 18 ++ indices 18 20 ++ indices 20 22 ++ indices 22 24 ++ indices 24 26 ++ indices 26 28 ++ indices 28 30 ++ indices 30 32 ++ indices 32 34 ++ indices 34 36 ++ indices 36 38 ++ indices 38 40 ++ indices 40 42 ++ indices 42 44 ++ indices 44 46 ++ indices 46 48 ++ indices 48 50 ++ indices 50 52 ++ indices 52 54 ++ indices 54 56 ++ indices 56 58 ++ indices 58 60 ++ indices 60 62 ++ indices 62 64 ++ indices 64 66 ++ indices 66 68 ++ indices 68 70 ++ indices 70 72 ++ indices 72 74 ++ indices 74 76 ++ indices 76 78 ++ indices 78 80 ++ indices 80 82 ++ indices 82 84 ++ indices 84 86 ++ indices 86 88 ++ indices 88 90 ++ indices 90 92 ++ indices 92 94 ++ indices 94 96 ++ indices 96 98 ++ indices 98 100 ++ indices 100 102 ++ indices 102 104 ++ indices 104 106 ++ indices 106 108 ++ indices 108 110 ++ indices 110 112 ++ indices 112 114 ++ indices 114 116 ++ indices 116 118 ++ indices 118 119 := by decide +kernel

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
  have through59 := joinEmissions through58 block118Eq
  exact (congrArg (fun xs : List ℕ => xs.flatMap rowEmissions) indexSplit).trans through59

private def support (q : ℕ) : Prop := ordered q ∨ q ∈ ([875840834,876394345] : List ℕ)

private theorem highInSlice (q : ℕ) : q ∈ ([] : List ℕ) ↔ 873813333 ≤ q ∧ q<875211434 ∧ q ∈ ([875840834,876394345] : List ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    exact False.elim h
  · intro h
    omega

private theorem law (q : ℕ) : q∈points ↔ 873813333 ≤ q ∧ q<873813333+1398101 ∧ support q := by
  have memberships : q∈lowPoints ↔ (873813333 ≤ q ∧ q<875211434 ∧ ordered q) := by
    rw [← emissionsEq]
    exact ⟨sound q,fun h => complete q h.1 h.2.1 h.2.2⟩
  change _ ↔ 873813333 ≤ q ∧ q<875211434 ∧ support q
  rw [points,List.mem_append,memberships,highInSlice]
  unfold support
  tauto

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
private def state59 : ℕ × ℕ := eval% block118.foldl pushBit state58
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state59Eq : block118.foldl pushBit state58 = state59 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state60 : ℕ × ℕ := eval% (([] : List ℕ)).foldl pushBit state59
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state60Eq : (([] : List ℕ)).foldl pushBit state59 = state60 := by decide +kernel

private theorem joinBitmap {left right : List ℕ} {start middle finish : ℕ × ℕ}
    (first : left.foldl pushBit start = middle) (second : right.foldl pushBit middle = finish) :
    (left ++ right).foldl pushBit start = finish :=
  List.foldl_append.trans ((congrArg (right.foldl pushBit) first).trans second)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem foldPoints : points.foldl pushBit state0 = state60 := by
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
  have joined60 := joinBitmap joined59 state60Eq
  exact joined60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem finalCount : state60.2 = 8060 := by decide +kernel

private theorem distinct : points.toFinset.card = 8060 := by
  have bounded : ∀ q ∈ points, 873813333 ≤ q := fun q h => ((law q).mp h).1
  have certificate := tracks_fold points state0 ∅ tracks_empty bounded
  rw [foldPoints, Finset.union_empty] at certificate
  exact certificate.2.symm.trans finalCount

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2
  have computed := relative_count support points 873813333 1398101 8060 1390041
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
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 873813333 + offset at total
    rw [← weight_eq i (by omega),← weight_eq j (by omega),← weight_eq k (by omega),← weight_eq l cap] at total
    exact total
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 873813333 + offset
    rw [weight_eq i (by omega),weight_eq j (by omega),weight_eq k (by omega),weight_eq l cap] at total
    exact total

end Grid85
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := Grid85.answer
