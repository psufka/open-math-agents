import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
#[0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0xcd9b267cf8f468c3af5e0d9b2f6ddb7776eb9bf7dbe1c2c71e14f8f1a5cb951e7ce7f4e92faf58ddbb44efdd611,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd590,0x66cd933e7c5a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd590,0x66cd933e7c5a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd590,0x66cd933e7c5a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd590,0x3366c99f3e2d1a30ebd78366cbdb76dddfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd58f,0x3366c99f3e2d1a30ebd78366cbdb76dddfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd58f,0x66cb93366c79f3e2d1a30ebd78366cbdb76dddfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd590,0xcb97266cd8f3e7c5a3461d7af06cd97b6edbbbf7dbe1c2c71e34b972a3cf9cfe9ce5f4e92baf58bdbb44efdd511,0x65cb93366c79f3e2d1a30ebd78366cbdb76dddfbedf0e1638f1a5cb951e7ce774e92baf58bdbb44efdd490,0xcb97266cd8f3e7c5a3461d7af06cd97b6edbbbf7dbe1c2c71e34b972a3cf9cee9d2575eb17b7689dfb28efdd391,0x65cb93366c79f3e2d1a30ebd78366cbdb76dddfbedf0e1638f1a5cb951e7ce774e92baf58bdbb43efdd390,0x32e5c99b363cf9f168d1875ebc1b365edbb6eefdf6f870b1c78d2e5ca8f3e73ba7495d7ac5edda18f,0x32e5c99b363cf9f168d1875ebc1b365edbb6eefdf6f870afc78d2e5ca873e737a7495d7ac5edda18f,0x32e5c99b363cf9f168d1875ebc1b365edbb6eefdf6f870afc78d2e5ca873e737a7495d7ac5edda18f,0x32e5c99b363cf9f168d1875ebc1b365edbb6eefdf6f870afc78d1e5ca873e737a7495d7ac5edda18f,0x32e5c99b363cf9f168d1875ebc1b365edbb6eefdf6f870afc78d1e5ca873e737a7495d7ac5edda18f,0x65cb93366c79f3e2d1a30ebd78366cbdb76dddfbedf0e15f8f1a3cb94fe7ce6f4e92baf58bdbac2edda090,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870afc78d1e5ca7f3e737a7495d7ac4edda090,0xcd9b1e7cf8b468c3ab560d7aefecd97b6edb9bb75bdfbed70e15f8f1a3cb94fe7ce6f4e72ba7493d7ac4edda091,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870afc78d1e5ca7f3e737a7493d7ac4edda090,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870adc78d1e5ca7f3e737a7493d7ac4edda090,0x19b363cf9f16ad58366cbdb76dcddbadefdf6b870adc78d1e5ca7f3e737a7493d7ac3edda08e,0x19b363cf9f16ad58366cbdb76dcddbadefdf6b870adc78d1e5ca7f3e737a7493d7ac3edda08e,0x3366c79f3e2d3a706ad57f66cbdb76dcddbadefdf6b870abc78d0e5ca7f3e737a7493d7ac2edda00f,0x19b363cf9f169d38356abfb365edbb6deedd6b7efb3c3855e5ca7f3e733a7491d7ac1edda00e,0x3366c79f3e2d3a706ad57f5ebbdb365ddbb6deedd6b7efb3c3855e5ca7f3e733a7491d7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca773e733a748fd7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca773e733a748fd7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca6f3e733a748fd7ac0edd9f8f,0x1972e3cf9f169d3835ebbdb365ddbb6defdf67870a9c78cfe5ca6f3e733a748dd7ac0edd9f8e,0x193263cf9f169d3835ebbdb365ddbb6defdf67870a9c78cfe5ca6f3e72fa748dd7ac0edd9f0e,0x3264c79b362cf9f0e9d3835ebbdb365ddbb6defdf67870a9c78cee5ca6f3e72ba748dd7abfedd9e0f,0x3264c79b362cf9f0e9d3835ebbdb365cdbb6d6edd677efb1c3853e3c66f2e5339f395d3a45ebd5f0f,0x3264c79b362cf9f0e8d1834e9bfaf5ded9b2e6ddb6b76eb3bf7d8e1c29f1e33797299cf9c9e9d220f,0x3264c79b362cf9f0e8d1834e9bfaf5ded9b2e6ddb6b76eb3bf7d8e1c29f1e33797299cf9c9e9d220f,0x193263cd9b167cf87468c1ab55ed7aeeecd96f6edb3bf7d8e1c29f1e33797299cf9c9e9d218e,0xcb97166cd87468c1a74ded7aeeecd96f6edb3bf7d8e1c28f1e33397295cf9c7e9d208d,0xcb97166cd87468c1a74ded7aaeebd77366cb7b76d9dfbec70e1478f197cb94ae7ce30d,0x193262cd9b0e7cf83468bfa74ded5aaeebd77366cb5bb758dfbebf0e13f8f195cb949e7ce28e,0xc993166cd873e7c1a345fd3a6f6bd77366cb5bb758dfbeb70e13f8f195cb949e7ce28d,0x193262cb970e7cf834e9bdab55cd7aedecd9676edb1bb757dfbeaf0e13f8f195cb948e7ca28e,0x193262cb970e7cf83468bda74ddd5aae6bd76f66cb3b76d8ddbab6fdf578709fc78c9e5ca38e,0x63c78b264c39f3e0d1a2f69d3775ebb7b3659dbb6c6edd577efa9c384de3c638c,0x31e3c593261cf9f068d17b4e9bbab55bd7aed6cd9636edafbf7d4e1c268b,0x31e3c593261cf9f068d17b4e9b9af5dad9b2c6ddb5b76ea9bf7d3e1c268b,0x63c78b3e7c1a33ded1a2ee9d37356ab5af5d9d9b2c6ddb5776ea9bf7d3e1c260c,0x31e3c39b360cf9ef68d1774e9b7af5d9d9b2c6ddb5376ea7bf7d2e1c260b,0x31e3c39b360cf9ef68d1734e9b7ab559d7aec6cd95f6eda9bb752dfbe88b,0x3162c39b360cf9ef68d1734e9b5ab559d7aec6cd95b6eda7bb751dfbe80b,0x18b161c993065cb7f3e7bda345bd3a6cebd76366cabb76d2dfbe78a,0x3162c393260cd9af67cf77468b5a74d9d5aac6bd75f66ca9b76d1ddba78b,0x18b161c993066cd7b3e7bba345ad3a6c6ad55f5ebadb3653dbb680a,0xc78f065cb7b366bb9f3dcd1a2ce9d36356aabaf5d4d9b2889,0x31e3c1972decd9aee7cf6f468b3a74d8d7aea07,0x18b160c78efe4c97b2e5bb9b35ccf9ede8d1634e9afab554d7ae98a,0x3162c19325ecb96ee6cd733e7b5a3458d3a6b07,0x18b160c78ef64c977366b79f3d9d1a2c06,0x30e1c18b15fc78ef64c9732e5b79b35acf9ec87,0x30e1c18b15ec78eee4c96f2e5b59b359cf9ec07,0x30e1c18b15ec78eee4c96f2e5b59b359cf9ec07,0xc386fe2c57b1e3b99325bcd9ac85,0x60c17f0e1bd8b15dc78ed84,0x3060bf870ddc58ad83,0x18305fc386e02,0xc182f01,0xc182f01,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
#[0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a7cb951e7ce7f4e92faf58ddbb44efdd610,0xcd9b267cf8f468c3af5e0d9b2f6ddb7776eb9bf7dbe1c2c71e14f8f1a5cb951e7ce7f4e92faf58ddbb44efdd611,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd610,0x66cd933e7c7a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd590,0x66cd933e7c5a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd590,0x66cd933e7c5a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd590,0x66cd933e7c5a3461d7af06cd97b6edbbbb75cdfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd590,0x3366c99f3e2d1a30ebd78366cbdb76dddfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd58f,0x3366c99f3e2d1a30ebd78366cbdb76dddfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd58f,0x66cb93366c79f3e2d1a30ebd78366cbdb76dddfbedf0e1638f1a5cb951e7ce7f4e92faf58ddbb44efdd590,0xcb97266cd8f3e7c5a3461d7af06cd97b6edbbbf7dbe1c2c71e34b972a3cf9cfe9ce5f4e92baf58bdbb44efdd511,0x65cb93366c79f3e2d1a30ebd78366cbdb76dddfbedf0e1638f1a5cb951e7ce774e92baf58bdbb44efdd490,0xcb97266cd8f3e7c5a3461d7af06cd97b6edbbbf7dbe1c2c71e34b972a3cf9cee9d2575eb17b7689dfb28efdd391,0x65cb93366c79f3e2d1a30ebd78366cbdb76dddfbedf0e1638f1a5cb951e7ce774e92baf58bdbb43efdd390,0x32e5c99b363cf9f168d1875ebc1b365edbb6eefdf6f870b1c78d2e5ca8f3e73ba7495d7ac5edda18f,0x32e5c99b363cf9f168d1875ebc1b365edbb6eefdf6f870afc78d2e5ca873e737a7495d7ac5edda18f,0x32e5c99b363cf9f168d1875ebc1b365edbb6eefdf6f870afc78d2e5ca873e737a7495d7ac5edda18f,0x32e5c99b363cf9f168d1875ebc1b365edbb6eefdf6f870afc78d1e5ca873e737a7495d7ac5edda18f,0x32e5c99b363cf9f168d1875ebc1b365edbb6eefdf6f870afc78d1e5ca873e737a7495d7ac5edda18f,0x65cb93366c79f3e2d1a30ebd78366cbdb76dddfbedf0e15f8f1a3cb94fe7ce6f4e92baf58bdbac2edda090,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870afc78d1e5ca7f3e737a7495d7ac4edda090,0xcd9b1e7cf8b468c3ab560d7aefecd97b6edb9bb75bdfbed70e15f8f1a3cb94fe7ce6f4e72ba7493d7ac4edda091,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870afc78d1e5ca7f3e737a7493d7ac4edda090,0x66cd8f3e7c5a3461d5ab06bd77f66cbdb76dcddbadefdf6b870adc78d1e5ca7f3e737a7493d7ac4edda090,0x19b363cf9f16ad58366cbdb76dcddbadefdf6b870adc78d1e5ca7f3e737a7493d7ac3edda08e,0x19b363cf9f16ad58366cbdb76dcddbadefdf6b870adc78d1e5ca7f3e737a7493d7ac3edda08e,0x3366c79f3e2d3a706ad57f66cbdb76dcddbadefdf6b870abc78d0e5ca7f3e737a7493d7ac2edda00f,0x19b363cf9f169d38356abfb365edbb6deedd6b7efb3c3855e5ca7f3e733a7491d7ac1edda00e,0x3366c79f3e2d3a706ad57f5ebbdb365ddbb6deedd6b7efb3c3855e5ca7f3e733a7491d7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca773e733a748fd7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca773e733a748fd7ac1edd9f8f,0x32e5c79f3e2d3a706bd77b66cbbb76dbddbad6fdf67870a9c78cfe5ca6f3e733a748fd7ac0edd9f8f,0x1972e3cf9f169d3835ebbdb365ddbb6defdf67870a9c78cfe5ca6f3e733a748dd7ac0edd9f8e,0x193263cf9f169d3835ebbdb365ddbb6defdf67870a9c78cfe5ca6f3e72fa748dd7ac0edd9f0e,0x3264c79b362cf9f0e9d3835ebbdb365ddbb6defdf67870a9c78cee5ca6f3e72ba748dd7abfedd9e0f,0x3264c79b362cf9f0e9d3835ebbdb365cdbb6d6edd677efb1c3853e3c66f2e5339f395d3a45ebd5f0f,0x3264c79b362cf9f0e8d1834e9bfaf5ded9b2e6ddb6b76eb3bf7d8e1c29f1e33797299cf9c9e9d220f,0x3264c79b362cf9f0e8d1834e9bfaf5ded9b2e6ddb6b76eb3bf7d8e1c29f1e33797299cf9c9e9d220f,0x193263cd9b167cf87468c1ab55ed7aeeecd96f6edb3bf7d8e1c29f1e33797299cf9c9e9d218e,0xcb97166cd87468c1a74ded7aeeecd96f6edb3bf7d8e1c28f1e33397295cf9c7e9d208d,0xcb97166cd87468c1a74ded7aaeebd77366cb7b76d9dfbec70e1478f197cb94ae7ce30d,0x193262cd9b0e7cf83468bfa74ded5aaeebd77366cb5bb758dfbebf0e13f8f195cb949e7ce28e,0xc993166cd873e7c1a345fd3a6f6bd77366cb5bb758dfbeb70e13f8f195cb949e7ce28d,0x193262cb970e7cf834e9bdab55cd7aedecd9676edb1bb757dfbeaf0e13f8f195cb948e7ca28e,0x193262cb970e7cf83468bda74ddd5aae6bd76f66cb3b76d8ddbab6fdf578709fc78c9e5ca38e,0x63c78b264c39f3e0d1a2f69d3775ebb7b3659dbb6c6edd577efa9c384de3c638c,0x31e3c593261cf9f068d17b4e9bbab55bd7aed6cd9636edafbf7d4e1c268b,0x31e3c593261cf9f068d17b4e9b9af5dad9b2c6ddb5b76ea9bf7d3e1c268b,0x63c78b3e7c1a33ded1a2ee9d37356ab5af5d9d9b2c6ddb5776ea9bf7d3e1c260c,0x31e3c39b360cf9ef68d1774e9b7af5d9d9b2c6ddb5376ea7bf7d2e1c260b,0x31e3c39b360cf9ef68d1734e9b7ab559d7aec6cd95f6eda9bb752dfbe88b,0x3162c39b360cf9ef68d1734e9b5ab559d7aec6cd95b6eda7bb751dfbe80b,0x18b161c993065cb7f3e7bda345bd3a6cebd76366cabb76d2dfbe78a,0x3162c393260cd9af67cf77468b5a74d9d5aac6bd75f66ca9b76d1ddba78b,0x18b161c993066cd7b3e7bba345ad3a6c6ad55f5ebadb3653dbb680a,0xc78f065cb7b366bb9f3dcd1a2ce9d36356aabaf5d4d9b2889,0x31e3c1972decd9aee7cf6f468b3a74d8d7aea07,0x18b160c78efe4c97b2e5bb9b35ccf9ede8d1634e9afab554d7ae98a,0x3162c19325ecb96ee6cd733e7b5a3458d3a6b07,0x18b160c78ef64c977366b79f3d9d1a2c06,0x30e1c18b15fc78ef64c9732e5b79b35acf9ec87,0x30e1c18b15ec78eee4c96f2e5b59b359cf9ec07,0x30e1c18b15ec78eee4c96f2e5b59b359cf9ec07,0xc386fe2c57b1e3b99325bcd9ac85,0x60c17f0e1bd8b15dc78ed84,0x3060bf870ddc58ad83,0x18305fc386e02,0xc182f01,0xc182f01,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
]

private def lookup (i j : ℕ) : ℕ :=
  ((codeRows[i-3]?.getD #[])[j-(i+1)]?).getD 0

private def decode (packed : ℕ) : List ℕ :=
  (List.range (packed &&& 127)).map fun k => (packed >>> (7+21*k)) &&& 2097151

private def checkPair (i j : ℕ) : Bool :=
  certifyRuns i j (decode (lookup i j)) (j+1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_0 : (indices 4 12).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_1 : (indices 12 20).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_2 : (indices 20 28).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_3 : (indices 28 36).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_4 : (indices 36 44).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_5 : (indices 44 52).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_6 : (indices 52 60).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_7 : (indices 60 68).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_8 : (indices 68 76).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_9 : (indices 76 84).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_10 : (indices 84 92).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_11 : (indices 92 100).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_12 : (indices 100 108).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_13 : (indices 108 116).all (checkPair 3) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3_14 : (indices 116 119).all (checkPair 3) = true := by decide +kernel

private theorem row3 (j : ℕ) (lo : 3 < j) (hi : j < 119) : checkPair 3 j = true := by
  by_cases bound : j < 12
  · exact List.all_eq_true.mp block3_0 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 20
  · exact List.all_eq_true.mp block3_1 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 28
  · exact List.all_eq_true.mp block3_2 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 36
  · exact List.all_eq_true.mp block3_3 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 44
  · exact List.all_eq_true.mp block3_4 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 52
  · exact List.all_eq_true.mp block3_5 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 60
  · exact List.all_eq_true.mp block3_6 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 68
  · exact List.all_eq_true.mp block3_7 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 76
  · exact List.all_eq_true.mp block3_8 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 84
  · exact List.all_eq_true.mp block3_9 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 92
  · exact List.all_eq_true.mp block3_10 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 100
  · exact List.all_eq_true.mp block3_11 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 108
  · exact List.all_eq_true.mp block3_12 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 116
  · exact List.all_eq_true.mp block3_13 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  exact List.all_eq_true.mp block3_14 j ((mem_indices _ _ _).mpr ⟨by omega,hi⟩)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_0 : (indices 5 13).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_1 : (indices 13 21).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_2 : (indices 21 29).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_3 : (indices 29 37).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_4 : (indices 37 45).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_5 : (indices 45 53).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_6 : (indices 53 61).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_7 : (indices 61 69).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_8 : (indices 69 77).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_9 : (indices 77 85).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_10 : (indices 85 93).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_11 : (indices 93 101).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_12 : (indices 101 109).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_13 : (indices 109 117).all (checkPair 4) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4_14 : (indices 117 119).all (checkPair 4) = true := by decide +kernel

private theorem row4 (j : ℕ) (lo : 4 < j) (hi : j < 119) : checkPair 4 j = true := by
  by_cases bound : j < 13
  · exact List.all_eq_true.mp block4_0 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 21
  · exact List.all_eq_true.mp block4_1 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 29
  · exact List.all_eq_true.mp block4_2 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 37
  · exact List.all_eq_true.mp block4_3 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 45
  · exact List.all_eq_true.mp block4_4 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 53
  · exact List.all_eq_true.mp block4_5 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 61
  · exact List.all_eq_true.mp block4_6 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 69
  · exact List.all_eq_true.mp block4_7 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 77
  · exact List.all_eq_true.mp block4_8 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 85
  · exact List.all_eq_true.mp block4_9 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 93
  · exact List.all_eq_true.mp block4_10 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 101
  · exact List.all_eq_true.mp block4_11 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 109
  · exact List.all_eq_true.mp block4_12 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  by_cases bound : j < 117
  · exact List.all_eq_true.mp block4_13 j ((mem_indices _ _ _).mpr ⟨by omega,bound⟩)
  exact List.all_eq_true.mp block4_14 j ((mem_indices _ _ _).mpr ⟨by omega,hi⟩)

private theorem pair_covered (i j : ℕ) (lo : 3 ≤ i) (hi : i < 5)
    (ij : i < j) (cap : j < 119) : checkPair i j = true := by
  have rows : i = 3 ∨ i = 4 := by omega
  rcases rows with rfl|rfl
  · exact row3 j ij cap
  · exact row4 j ij cap


set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3]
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
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := Ordered85Grid.answer
