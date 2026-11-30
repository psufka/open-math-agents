import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

namespace Ordered85Grid
open Finset
open scoped Classical

private def primesTable : Array ℕ := #[ 7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673]
private def points : List ℕ := (((List.range 378).foldl (fun (s : ℕ × List ℕ) i => let x := s.1 + ((0x90db6000d846a7d130c700d92b0682044a0ff0243fc1099f0fe4144d08314e0a81e86104c11cc08390c20343e03202a0ec1501a0cc0e8198060e4138019ba0a21a00ba0b0d80709e88402e1e03b15f0440245d02a01e0185303a0662d0da0220d81995106d0a401c078080761ac0a0342340a4368a62101940087627e5081b8bf1940f822882130be41304004c7b4348a000c1b4ae0520e23941d033036728528880761c81e0370740cc2c15f08025c1b0492323943ba8b0a61a4188792287201e8f30fa2743a02c13e5b06d04511a1103382808a0c81d09d0f01d89e8041562d43981b2265044a82e1ca0e8198aa1f40a0550360820b45d1713c216496a10018580bc2b71b03b01f1051540d01a80e52e055441321001741e9061421c81008614a28040c550266d004a4a2201dc6281c12e2401b0dd1681c4b10fc0562746581500228008a85352bd8111432263482e94321801c13847160184c186c15421c1391c0b42e40c8c31001941d02401e1041d82f0560b8060330221d41003a01809d9882428f2c0120650d03a00b8713222510c84603e1480301107e030412230743a58c89418a3057285c0161f8ce0210ca1c03181219017c4725d02c1a0070240fc16c360810da1485088600e3480e8c31ca0e81980a0ca0a97b05b10c0088199d1581018881c3aa024082960ae3708901c4301ec278d609c6d036116134970631b30c65c010873 >>> (11*i)) &&& 2047); (x,x::s.2)) (0,[])).2)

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

private def validPoint (i j k l : ℕ) : Bool :=
  if k < l ∧ 864026624 ≤ value i j k l ∧ value i j k l < 864092160 then
    points.contains (value i j k l-864026624)
  else true

private def pointGrid (i j a b left right : ℕ) : Bool :=
  if left=right then true else
    (indices a b).all (fun k => (indices left right).all (validPoint i j k))

private theorem grid_sound (i j a b left right k l : ℕ)
    (valid : pointGrid i j a b left right = true) (kLo : a ≤ k) (kHi : k < b)
    (lLo : left ≤ l) (lHi : l < right) (kl : k < l)
    (lo : 864026624 ≤ value i j k l) (hi : value i j k l < 864092160) :
    value i j k l-864026624 ∈ points := by
  have different : left ≠ right := by omega
  unfold pointGrid at valid
  rw [if_neg different] at valid
  have row := List.all_eq_true.mp valid k ((mem_indices _ _ _).mpr ⟨kLo,kHi⟩)
  have item := List.all_eq_true.mp row l ((mem_indices _ _ _).mpr ⟨lLo,lHi⟩)
  unfold validPoint at item
  rw [if_pos ⟨kl,lo,hi⟩] at item
  exact List.contains_iff_mem.mp item

private def bounds (i j a entry : ℕ) : Prop :=
  a < endK entry ∧ endK entry ≤ 118 ∧ leftL entry ≤ rightL entry ∧ rightL entry ≤ 119 ∧
    (leftL entry=0 ∨ value i j (endK entry-1) (leftL entry-1) < 864026624) ∧
    (rightL entry=119 ∨ 864092160 ≤ value i j a (rightL entry))

private instance (i j a entry : ℕ) : Decidable (bounds i j a entry) := by
  unfold bounds
  infer_instance

private def certifyRuns (i j : ℕ) : List ℕ → ℕ → Bool
  | [], a => decide (118 ≤ a ∨ 864092160 ≤ value i j a (a+1))
  | entry::next, a =>
      decide (bounds i j a entry) &&
       (pointGrid i j a (endK entry) (leftL entry) (rightL entry) &&
          certifyRuns i j next (endK entry))

private theorem runs_sound (i j : ℕ) (runs : List ℕ) (a k l : ℕ)
    (valid : certifyRuns i j runs a = true) (left : a ≤ k) (kl : k < l) (cap : l < 119)
    (lo : 864026624 ≤ value i j k l) (hi : value i j k l < 864092160) :
    value i j k l-864026624 ∈ points := by
  induction runs generalizing a with
  | nil =>
      have last : 118 ≤ a ∨ 864092160 ≤ value i j a (a+1) := of_decide_eq_true valid
      have cutoff := last.resolve_left (by omega)
      have wa := mono a k left (by omega)
      have wl := mono (a+1) l (by omega) cap
      unfold value at cutoff hi
      omega
  | cons entry rest ih =>
      change (decide (bounds i j a entry) &&
        (pointGrid i j a (endK entry) (leftL entry) (rightL entry) &&
          certifyRuns i j rest (endK entry))) = true at valid
      obtain ⟨cert,check⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨grid,continuation⟩ := Bool.and_eq_true_iff.mp check
      have bounds' : bounds i j a entry := of_decide_eq_true cert
      obtain ⟨first,last,window,len,lower,upper⟩ := bounds'
      by_cases inside : k < endK entry
      · have loL : leftL entry ≤ l := by
          by_contra! small
          have cutoff := lower.resolve_left (by omega)
          have wk := mono k (endK entry-1) (by omega) (by omega)
          have wl := mono l (leftL entry-1) (by omega) (by omega)
          unfold value at cutoff lo
          omega
        have hiL : l < rightL entry := by
          by_contra! large
          have cutoff := upper.resolve_left (by omega)
          have wk := mono a k left (by omega)
          have wl := mono (rightL entry) l large cap
          unfold value at cutoff hi
          omega
        exact grid_sound i j a _ _ _ k l grid left inside loL hiL kl lo hi
      · exact ih (endK entry) continuation (by omega)

private def codeRows : Array (Array ℕ) := #[
#[0x65cb93366c79f3e2d1a30ebd78366cbdb76dddfbedf0e15f8f1a3cb8d0e5ca7f3e737a7495d7ac5edda110,0x65cb93366c79f3e2d1a30ebd78366cbdb76dddfbedf0e15f8f1a3cb94fe7ce6f4e92baf58bdbac2edda090,0x3366c79f3e2d1a30ead5835ebbfb365edbb6e6fdf6f870afc78d1e5ca7f3e737a7495d7ac4edda08f,0x3366c79f3e2d1a30ead5835ebbfb365edbb6e6fdf6f870afc78d1e5ca7f3e737a7495d7ac4edda08f,0x3366c79f3e2d1a30ead5835ebbfb365edbb6e6fdf6f870afc78d1e5ca7f3e737a7495d7ac4edda08f,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870afc78d1e5ca7f3e737a7495d7ac4edda090,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870afc78d1e5ca7f3e737a7493d7ac4edda090,0x19b363cf9f16ad58366cbdb76dcddbadefdf6b870adc78d1e5ca7f3e737a7493d7ac3edda08e,0x19b363cf9f16ad58366cbdb76dcddbadefdf6b870adc78d0e5ca7f3e737a7493d7ac3edda08e,0x19b363cf9f16ad58366cbdb76dcddbadefdf6b870adc78d0e5ca7f3e737a7493d7ac3edda00e,0x3366c79f3e2d3a706ad57f66cbdb76dcddbadefdf6b870abc78d0e5ca7f3e737a7493d7ac3edda00f,0x3366c79f3e2d3a706ad57f66cbdb76dcddbadefdf6b870abcb94fe7ca6f3e733a7491d7ac2edda00f,0x19b363cf9f169d38356abfb365eddbadefdf6b870abcb94fe7ce674e923af485d7ac1edda00e,0x32e5c79f3e2d3a706ad57f5ebbdb365ddbb6deedd6b7efb3c3855e5ca7f3e733a7491d7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca773e733a748fd7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca6f3e733a748fd7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca6f3e733a748fd7ac0edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbdfbecf0e1538f19fcb94de7ca673e72fa748dd7ac0edd9f8f,0x193263cf9f169d3835ebbdb365ddbb6defdf67870a9c78cfe5ca6f3e72fa748dd7abfedd9f0e,0x64c98f366c59f3e1d3a706bd77b66cbbb76dbdfbecf0e1538f09fc78cee5ca6f3e72fa748dd7abfedd9e10,0x3264c79b362cf9f0e9d3835ebbdb365ddbb6defdf67870a9c78cee5ca6f3e72ba748dd7abfedd9e0f,0x193263cd9b167cf874e9c1af5ded9b2e6ddb6b76eb3bf7d8e1c29f2e5379f395d3a45ebd5f8e,0x64c98f366c59f3e1d1a3069d37f5eabdaf5ddd9b2deddb6b76eb3bf7d8e1c29f1e33797299cf9c9e9d2210,0x193263cd9b167cf87468c1ab55ed7aeeecd96f6edb3bf7d8e1c29f1e33797299cf9c9e9d218e,0x193263cd9b167cf87468c1ab55ed7aeeecd96f6edb3bf7d8e1c2971e33797299cf9c9e9d218e,0x66cd8b468c1ab55ed7aeeecd96f6edb3bf7d8e1c2971e33397297cf9c8e9d210c,0xcb97166cd87468c1a74ded7aaeebd77366cb7b76d9dfbec70e1478f197cb94ae7ce30d,0xc993166cd87468c1a74ded5aaeebd77366cb5bb758dfbebf0e1438f195cb949e7ce30d,0x3264c59b361cf9f069d37b56ab9af5dbd9b2ceddb6376eafbf756dfbeaf0e13f8f195cb948e7ce28f,0x193262cb970e7cf834e9bdab55cd7aedecd9676edb1bb757dfbeaf0e13f8f193cb948e7ce20e,0xc993165cb873e7c1a74ded5aae6bd76f66cb3b76d8ddbabefdf578709fc78c9e5ca38d,0xc78f164c9873e7c1a345ed3a6eebd76f66cb3b76d8ddbaaefdf538709dc78c8e5ca30d,0x63c78b264c39f3e0d1a2f69d37756ab7af5dad9b2c6ddb5f7efa9c384de3c638c,0x63c78b264c39f3e0d1a2f69d37356ab7af5dad9b2c6ddb5b76ea9bf7d3e1c268c,0x63c78b3e7c1a33ded1a2ee9d37356ab5af5d9d9b2c6ddb5776ea9bf7d3e1c260c,0x31e3c39b360cf9efe8d1774e9b7af5d9d9b2c6ddb5776ea7bf7d2e1c260b,0x31e3c39b360cf9ef68d1774e9b7af5d9d9b2c6ddb5376ea7bf7d1e1c258b,0x3162c39b360cf9ef68d1734e9b5ab559d7aec6cd95b6eda7bb751dfbe80b,0x3162c3972e0cd9afe7cf7b468b7a74dad7aec6cd9576eda7bb751dfbe78b,0x18b161c993065c97f3e7bda345bd3a6cebd76366ca9b76d2dfbe78a,0x18b161c993066cd7b3e7bba345ad3a6c6ad55f5ebadb3653dbb678a,0xc78f064c97f366bd9f3ddd1a2d69d36356aafaf5d5d9b2989,0x63c7832e5bd9b35dcf9ede8d1674e9b1af5d4d9b2888,0x18f1e0c992f66cd773e7b7a74d8d7aea06,0x62c583264bd972ddcd9ae67cf6f468b1a74d6d7ae988,0x3162c19325ecb96e66cd6f3e7b5a3458d3a6a87,0x18b160c78ef64c977366b79f3d9d1a2b86,0x1870e0c58af63c777264b99b35acf9ec06,0x30e1c18b15ec78eee4c96f2e5b59b359cf9ec07,0x1870e0c58af63c777264b79b359cf9ec06,0xc182fe2c57b1e3b99325bcb96c85,0x60c17f0e1bd8b15dc78ed04,0x3060bf870ddc58ad83,0x18305ec386e02,0xc182f01,0xc182f01,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
#[0x3366c79f3e2d1a30ead5835ebbfb365edbb6eefdf6f870afc78d1e5ca7f3e737a7495d7ac5edda08f,0x3366c79f3e2d1a30ead5835ebbfb365edbb6e6fdf6f870afc78d1e5ca7f3e737a7495d7ac4edda08f,0x3366c79f3e2d1a30ead5835ebbfb365edbb6e6fdf6f870afc78d1e5ca7f3e737a7495d7ac4edda08f,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870afc78d1e5ca7f3e737a7495d7ac4edda090,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870afc78d1e5ca7f3e737a7495d7ac4edda090,0x3366c79f3e2d5ab06bd77f66cbdb76dcddbadefdf6b870adc78d1e5ca7f3e737a7493d7ac4edda08f,0x19b363cf9f16ad58366cbdb76dcddbadefdf6b870adc78d0e5ca7f3e737a7493d7ac3edda08e,0x3366c79f3e2d5ab06cd97b6edb9bb75bdfbed70df5b870abc78d0e5ca7f3e737a7493d7ac3edda00f,0x19b363cf9f16ad58366cbdb76dcddbadefdf6b870abc78d0e5ca7f3e737a7493d7ac3edda00e,0x3366c79f3e2d3a706ad57f66cbdb76dcddbadefdf6b870abc78d0e5ca7f3e737a7493d7ac2edda00f,0xcd9b1e7cf8b4e9c1ab55fd9b2f6edd6f7efb5c3855e5ca7f3e733a7491d7ac1edda00d,0x19b363cf9f169d38356abfb365edbb6deedd6b7efb3c3855e5ca7f3e733a7491d7ac1edda00e,0x1972e3cf9f169d3835ebbdb365ddbb6deedd6b7efb3c3855e5ca7f3e733a748fd7ac1edd9f8e,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca773e733a748fd7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca6f3e733a748fd7ac1edd9f8f,0x1972e3cf9f169d3835ebbdb365ddbb6defdf67870a9c78cfe5ca6f3e733a748dd7ac0edd9f8e,0x193263cf9f169d3835ebbdb365ddbb6defdf67870a9c78cfe5ca6f3e72fa748dd7ac0edd9f0e,0x193263cf9f169d3835ebbdb365ddbb6defdf67870a9c78cfe5ca6f3e72fa748dd7abfedd9e8e,0x3264c79b362cf9f0e9d3835ebbdb365ddbb6defdf67870a9c78cee5ca6f3e72fa748dd7abfedd9e0f,0x3264c79b362cf9f0e9d3835ebbdb365ddbb6defdf67870a9c78cee5ca6f3e72ba748bd7abfedd9e0f,0x193263cd9b167cf874e9c1af5ded9b2e6ddb6b76eb3bf7d8e1c29f2e5379f395d3a45ebd5f8e,0x3264c79b362cf9f0e8d1834e9bfab55ed7aeeecd96f6edb5bf7d8e1c29f1e33797299cf9c9e9d220f,0x193263cd9b167cf87468c1ab55ed7aeeecd96f6edb3bf7d8e1c2971e33797299cf9c9e9d218e,0x3264c79b362cf9f0e8d18356abdaf5ddd9b2deddb677efb1c3852e3c6672e52f9f293cf9c8e9d218f,0x66cd8b468c1ab55ed7aeeecd96f6edb3bf7d8e1c2971e33397297cf9c8e9d208c,0x197262cd9b0e8d1834e9bdab55dd7aee6cd96f6edb3bb758dfbebf0e1478f197cb94ae7ce30e,0x193262cd9b0e7cf83468bfa74ded5aaeebd77366cb5bb758dfbebf0e1438f195cb949e7ce30e,0x3264c5972e1cf9f069d37b56ab9af5dbd9b2ceddb6376eafbf7d5e1c27f1e32b97291cf945e7ce20f,0x193262cb970e7cf834e9bdab55cd7aedecd9676edb1bb757dfbeaf0e13f8f193cb947e7ce20e,0xc993165cb873e7c1a74ded5aae6bd76f66cb3b76d8ddbab6fdf578709fc78c9e5ca38d,0xc78f164c9873e7c1a345ed3a6eebd76f66cb3b76d8ddbaaefdf538709dc78c8e5ca30d,0x63c78b264c39f3e0d1a2f69d37756ab7af5dad9b2c6ddb5f7efa9c384de3c638c,0x63c78b264c39f3e0d1a2f69d37356ab7af5dad9b2c6ddb5b76ea9bf7d3e1c268c,0x31e3c39f3e0d1a2ee9d37356ab5af5d9d9b2c6ddb5776ea9bf7d3e1c260b,0x31e3c39b360cf9efe8d1774e9b7af5d9d9b2c6ddb5776ea7bf7d2e1c260b,0x31e3c39b360cf9ef68d1774e9b7af5d9d9b2c6ddb5376ea7bf7d1e1c258b,0x3162c39b360cf9ef68d1734e9b5ab559d7aec6cd95b6eda7bb751dfbe80b,0x3162c3972e0cd9afe7cf7b468b7a74dad7aec6cd9576eda7bb751dfbe78b,0xc58b0e4c9833e7bda345bd3a6cebd76366ca9b76d2dfbe789,0x18b161c993066cd7b3e7bba345ad3a6c6ad55f5ebabb3653dbb678a,0xc78f064c97f366bd9f3ddd1a2ce9d36356aafaf5d5d9b2989,0x63c783264bd9b35dcf9ede8d1674e9b1af5d4d9b2888,0x31e3c19325ecd9aee7cf6f468b1a74d7d7aea07,0x62c583264bd972ddcd9ae67cf6f468b1a74d6d7ae988,0x3162c19325ecb96e66cd6f3e7b5a3458d3a6a87,0x18b160c78ef64c977366b79f3d9d1a2b86,0x1870e0c58af63c777264b99b35acf9ec06,0x30e1c18b15ec78eee4c96f2e5b59b359cf9ec07,0x1870dfc58af63c777264b79b359cf9ec06,0xc182fe2c57b1e3b99325bcb96c85,0x60c17f0e1bd8b15dc78ed04,0x3060bf870ddc58ad83,0x18305ec386e02,0xc182f01,0xc182f01,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
#[0x3366c79f3e2d1a30ead5835ebbfb365edbb6e6fdf6f870afc78d1e5ca7f3e737a7495d7ac4edda08f,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870afc78d1e5ca7f3e737a7495d7ac4edda090,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870afc78d1e5ca7f3e737a7495d7ac4edda090,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870afc78d1e5ca7f3e737a7495d7ac4edda090,0x3366c79f3e2d5ab06bd77f66cbdb76dcddbadefdf6b870adc78d1e5ca7f3e737a7493d7ac4edda08f,0x19b363cf9f16ad58366cbdb76dcddbadefdf6b870adc78d0e5ca7f3e737a7493d7ac3edda08e,0x19b363cf9f16ad58366cbdb76dcddbadefdf6b870abc78d0e5ca7f3e737a7493d7ac3edda00e,0x3366c79f3e2d5a706ad57f66cbdb76dcddbadefdf6b870abc78d0e5ca7f3e737a7493d7ac3edda00f,0x3366c79f3e2d3a706ad57f66cbdb76dcddbadefdf6b870abc78d0e5ca7f3e737a7493d7ac2edda00f,0x19b363cf9f169d38356abfb365eddb6deedd6b7efb3c3855e5ca7f3e733a7491d7ac1edda00e,0x19b363cf9f169d38356abfb365edbb6deedd6b7efb3c3855e5ca7f3e733a7491d7ac1edda00e,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870abc78cfe5ca773e733a748fd7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca773e733a748fd7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca6f3e733a748fd7ac1edd9f8f,0x193263cf9f169d3835ebbdb365ddbb6defdf67870a9c78cfe5ca6f3e72fa748dd7ac0edd9f8e,0x193263cf9f169d3835ebbdb365ddbb6defdf67870a9c78cfe5ca6f3e72fa748dd7ac0edd9f0e,0x193263cf9f169d3835ebbdb365ddbb6defdf67870a9c78cfe5ca6f3e72fa748dd7abfedd9e8e,0x3264c79b362cf9f0e9d3835ebbdb365ddbb6defdf67870a9c78cee5ca6f3e72ba748dd7abfedd9e0f,0x3264c79b362cf9f0e9d3835ebbdb365ddbb6defdf67870a9c78cee5ca6f3e72ba748bd7abfedd9e0f,0x193263cd9b167cf874e9c1af5ded9b2e6ddb6b76eb3bf7d8e1c29f2e5379f395d3a45ebd5f8e,0x3264c79b362cf9f0e8d1834e9bfab55ed7aeeecd96f6edb3bf7d8e1c29f1e33797299cf9c9e9d220f,0x193263cd9b167cf87468c1ab55ed7aeeecd96f6edb3bf7d8e1c2971e33797299cf9c9e9d218e,0xcd9b167cf87468c1ab55ed7aeeecd96f6edb3bf7d8e1c2971e33397297cf9c8e9d218d,0x66cd8b468c1ab55ed7aeeecd96f6edb3bf7d8e1c2971e33397297cf9c8e9d208c,0x193262cd9b0e8d1834e9bdab55dd7aee6cd96f6edb3bb758dfbebf0e1478f197cb94ae7ce30e,0x193262cd9b0e7cf83468bfa74ded5aaeebd77366cb5bb758dfbebf0e1438f195cb949e7ce30e,0x193262cb970e7cf834e9bdab55cd7aedecd9676edb1bb757dfbeaf0e13f8f195cb948e7ce20e,0x193262cb970e7cf834e9bdab55cd7aedecd9676edb1bb757dfbeaf0e13f8f193cb947e7ce20e,0x193262cb970e7cf834e8bda74ddd5aae6bd76f66cb3b76d8ddbab6fdf578709fc78c9e5ca38e,0xc78f164c9873e7c1a345ed3a6eebd76f66cb3b76d8ddbaaefdf538709dc78c8e5ca30d,0x31e3c593261cf9f068d17b4e9bbab55bd7aed6cd9636edafbf7d4e1c268b,0x63c78b264c39f3e0d1a2f69d37356ab7af5dad9b2c6ddb5b76ea9bf7d3e1c268c,0x31e3c39f3e0d1a2ee9d37356ab5af5d9d9b2c6ddb5776ea9bf7d3e1c260b,0x31e3c39b360cf9efe8d1774e9b7af5d9d9b2c6ddb5376ea7bf7d2e1c260b,0x31e3c39b360cf9ef68d1774e9b7af5d9d9b2c6ddb5376ea5bf7d1e1c258b,0x3162c39b360cf9ef68d1734e9b5ab559d7aec6cd95b6eda7bb751dfbe80b,0x3162c3972e0cd9afe7cf7b468b7a74dad7aec6cd9576eda7bb751dfbe78b,0xc58b0e4c9833e7bda345bd3a6cebd76366ca9b76d1dfbe789,0x18b161c993066cd7b3e7bba345ad3a6c6ad55f5ebabb3653dbb678a,0xc78f064c97f366bd9f3ddd1a2ce9d36356aafaf5d5d9b2989,0x63c783264bd9b35dcf9ede8d1674e9b1af5d4d9b2888,0x31e3c19325ecd9aee7cf6f468b1a74d7d7aea07,0x62c583264bd972ddcd9ae67cf6f468b1a74d6d7ae988,0x3162c19325ecb96e66cd6f3e7b5a3458d3a6a87,0x18b160c78ef64c977366b79f3d9d1a2b86,0x1870e0c58af63c777264b99b35acf9ec06,0x30e1c18b15ec78eee4c96f2e5b59b359cf9ec07,0x1870dfc58af63c777264b79b359cf9ec06,0xc182fe2c57b1e3b99325bcb96c85,0x60c17f0e1bd8b15dc78ed04,0x3060bf870ddc58ad83,0x18305ec386e02,0xc182f01,0xc182f01,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
]

private def lookup (i j : ℕ) : ℕ :=
  ((codeRows[i-36]?.getD #[])[j-(i+1)]?).getD 0

private def decode (packed : ℕ) : List ℕ :=
  (List.range (packed &&& 127)).map fun k => (packed >>> (7+21*k)) &&& 2097151

private def checkPair (i j : ℕ) : Bool :=
  certifyRuns i j (decode (lookup i j)) (j+1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36_0 : (indices 37 45).all (checkPair 36) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36_1 : (indices 45 53).all (checkPair 36) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36_2 : (indices 53 61).all (checkPair 36) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36_3 : (indices 61 69).all (checkPair 36) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36_4 : (indices 69 77).all (checkPair 36) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36_5 : (indices 77 85).all (checkPair 36) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36_6 : (indices 85 93).all (checkPair 36) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36_7 : (indices 93 101).all (checkPair 36) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36_8 : (indices 101 109).all (checkPair 36) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36_9 : (indices 109 117).all (checkPair 36) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36_10 : (indices 117 119).all (checkPair 36) = true := by decide +kernel

private theorem row36 (j : ℕ) (lo : 36 < j) (hi : j < 119) : checkPair 36 j = true := by
  by_cases bound : j < 45
  · exact List.all_eq_true.mp block36_0 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 53
  · exact List.all_eq_true.mp block36_1 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 61
  · exact List.all_eq_true.mp block36_2 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 69
  · exact List.all_eq_true.mp block36_3 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 77
  · exact List.all_eq_true.mp block36_4 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 85
  · exact List.all_eq_true.mp block36_5 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 93
  · exact List.all_eq_true.mp block36_6 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 101
  · exact List.all_eq_true.mp block36_7 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 109
  · exact List.all_eq_true.mp block36_8 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 117
  · exact List.all_eq_true.mp block36_9 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  exact List.all_eq_true.mp block36_10 j ((mem_indices _ _ _).mpr ⟨by omega,hi⟩)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37_0 : (indices 38 46).all (checkPair 37) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37_1 : (indices 46 54).all (checkPair 37) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37_2 : (indices 54 62).all (checkPair 37) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37_3 : (indices 62 70).all (checkPair 37) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37_4 : (indices 70 78).all (checkPair 37) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37_5 : (indices 78 86).all (checkPair 37) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37_6 : (indices 86 94).all (checkPair 37) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37_7 : (indices 94 102).all (checkPair 37) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37_8 : (indices 102 110).all (checkPair 37) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37_9 : (indices 110 118).all (checkPair 37) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37_10 : (indices 118 119).all (checkPair 37) = true := by decide +kernel

private theorem row37 (j : ℕ) (lo : 37 < j) (hi : j < 119) : checkPair 37 j = true := by
  by_cases bound : j < 46
  · exact List.all_eq_true.mp block37_0 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 54
  · exact List.all_eq_true.mp block37_1 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 62
  · exact List.all_eq_true.mp block37_2 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 70
  · exact List.all_eq_true.mp block37_3 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 78
  · exact List.all_eq_true.mp block37_4 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 86
  · exact List.all_eq_true.mp block37_5 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 94
  · exact List.all_eq_true.mp block37_6 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 102
  · exact List.all_eq_true.mp block37_7 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 110
  · exact List.all_eq_true.mp block37_8 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 118
  · exact List.all_eq_true.mp block37_9 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  exact List.all_eq_true.mp block37_10 j ((mem_indices _ _ _).mpr ⟨by omega,hi⟩)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38_0 : (indices 39 47).all (checkPair 38) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38_1 : (indices 47 55).all (checkPair 38) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38_2 : (indices 55 63).all (checkPair 38) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38_3 : (indices 63 71).all (checkPair 38) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38_4 : (indices 71 79).all (checkPair 38) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38_5 : (indices 79 87).all (checkPair 38) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38_6 : (indices 87 95).all (checkPair 38) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38_7 : (indices 95 103).all (checkPair 38) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38_8 : (indices 103 111).all (checkPair 38) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38_9 : (indices 111 119).all (checkPair 38) = true := by decide +kernel

private theorem row38 (j : ℕ) (lo : 38 < j) (hi : j < 119) : checkPair 38 j = true := by
  by_cases bound : j < 47
  · exact List.all_eq_true.mp block38_0 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 55
  · exact List.all_eq_true.mp block38_1 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 63
  · exact List.all_eq_true.mp block38_2 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 71
  · exact List.all_eq_true.mp block38_3 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 79
  · exact List.all_eq_true.mp block38_4 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 87
  · exact List.all_eq_true.mp block38_5 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 95
  · exact List.all_eq_true.mp block38_6 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 103
  · exact List.all_eq_true.mp block38_7 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 111
  · exact List.all_eq_true.mp block38_8 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  exact List.all_eq_true.mp block38_9 j ((mem_indices _ _ _).mpr ⟨by omega,hi⟩)

private theorem pair_covered (i j : ℕ) (lo : 36 ≤ i) (hi : i < 39)
    (ij : i < j) (cap : j < 119) : checkPair i j = true := by
  have rows : i = 36 ∨ i = 37 ∨ i = 38 := by omega
  rcases rows with rfl|rfl|rfl
  · exact row36 j ij cap
  · exact row37 j ij cap
  · exact row38 j ij cap


set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
  dsimp only [OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4]
  intro i j k l left right ij jk kl cap lo hi
  have wi := weight_eq i (by omega)
  have wj := weight_eq j (by omega)
  have wk := weight_eq k (by omega)
  have wl := weight_eq l cap
  have qEq : value i j k l = rowWeight i+rowWeight j+rowWeight k+rowWeight l := by
    unfold value
    rw [wi,wj,wk,wl]
  have holds := pair_covered i j left right ij (by omega)
  have hit := runs_sound i j (decode (lookup i j)) (j+1) k l holds (by omega) kl cap
    (by rw [qEq]; exact lo) (by rw [qEq]; exact hi)
  rw [qEq] at hit
  exact hit

end Ordered85Grid
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := Ordered85Grid.answer
