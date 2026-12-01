import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  decide (i < j ∧ 864026624 ≤ value k l i j ∧ value k l i j < 864092160)

private def emitGrid (k l a b left right : ℕ) : List ℕ :=
  if left=right then [] else
  (indices a b).flatMap fun i =>
    ((indices left right).filter (validPoint k l i)).map (value k l i)

private theorem grid_iff (k l a b left right q : ℕ) :
    q ∈ emitGrid k l a b left right ↔
      ∃ i j : ℕ, a ≤ i ∧ i < b ∧ left ≤ j ∧ j < right ∧ i < j ∧
        864026624 ≤ q ∧ q < 864092160 ∧ value k l i j=q := by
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
    (leftL code=0 ∨ value k l (endK code-1) (leftL code-1) < 864026624) ∧
    (rightL code=k ∨ 864092160 ≤ value k l a (rightL code))

private instance (k l a code : ℕ) : Decidable (spanOK k l a code) := by
  unfold spanOK
  infer_instance

private def runsOK (k l : ℕ) : List ℕ → ℕ → Bool
  | [], a => decide (k ≤ a+1 ∨ 864092160 ≤ value k l a (a+1))
  | x::rest, a => decide (spanOK k l a x) && runsOK k l rest (endK x)

private def emitRuns (k l : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::rest, a => emitGrid k l a (endK x) (leftL x) (rightL x) ++ emitRuns k l rest (endK x)

private theorem runs_complete (k l : ℕ) (xs : List ℕ) (a i j : ℕ)
    (valid : runsOK k l xs a=true) (lo : a ≤ i) (ij : i < j) (jk : j < k) (cap : k < 119)
    (inLeft : 864026624 ≤ value k l i j) (inRight : value k l i j < 864092160) :
    value k l i j ∈ emitRuns k l xs a := by
  induction xs generalizing a with
  | nil =>
      have last : k ≤ a+1 ∨ 864092160 ≤ value k l a (a+1) := of_decide_eq_true valid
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
    ∃ i j : ℕ, i<j ∧ j<k ∧ 864026624 ≤ q ∧ q < 864092160 ∧ value k l i j=q := by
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

private def limitCodes : Array ℕ := #[0,0,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15350,15350,15350,15350,15350,15350,15350,15350,15222,15222,15222,15222,15222,15222,15222,15222,15222,15222,15222,15221,15221,15221,15220,15220,15219,15219,15219,15219,15218,15216,15216,15216,15088,15087,14959,14959,14958,14957,14956,14827,14825,14824,14823,14694,14693,14564,14563,14434,14432,14432,14430,14430,14299,14298,14299,14172,14045,13918,13791,13792,13409,13282,13283,13156,13029,13158,13287,13416,13545,13674,13803,13932,14061,14190,14319,14448,14577,14706,14835,14964,15093,15222,0]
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
#[0x8d1a24891082],
#[0x2244851a2409121f4a94e84],
#[0x1122429119f4890f2548712a536992994c98c07],
#[0x10a03e8509e4484ea244711a336912184a90687],
#[0x101f3c8509d4488da344691a330911954890a07],
#[0xf9e3c7cf9d4284da242611222e8d110468c687],
#[0xf9e3a7cf9c407cda140690a132890944488987],
#[0x1a3060d192e6cd16366ca84],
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
#[0x6edda81],
#[0xddbb570e1982],
#[0x366cd5bb768e1c3372e5904],
#[0xe1c3774e9a82,0x6ad59b76ec9c3860e5caf74e9705],
#[0x376ed1c3866e9d3276ed684,0x3366c9a3460d5aaf6edd63870adcb950e9d2776ecd88],
#[0x78f1d01,0xd5ab46edd9b870c9d3a60eddac78f1086,0xc993166cd83466bda345cd5aac6edd5b8709dcb948e9ca374e910a],
#[0x7af5d01,0x356ad1bb764e1c3172e183a74bddbb56f1d9d78f0e08,0x64c98b366bda345ad5aac6cd95b76ea5c384ae5ca274e8f89],
#[0x1e3c74f5eb87cf9b83,0xd1a336cd99376ec5c385ee9d2c76ed386,0x64c983468b1ab556d9b276edd2b86e81c383ee5c1a72e4c89],
#[0x74e9cbb76e1e3c68f5eb37efd905,0xc993166cd7b568b1ab556d9b2a6edd4387091cb942e9c9e74e8e8a,0x16ad58bd7ab60c1532649d9b340d199868d0b07],
#[0x1f3e7afdfbc8101d03,0x3a72e5d3a70eddb678f193d7ac5f3e60fdfad8101108,0x3060bd9325acd9ab68cd53468a5ab54ed9b226edcf88,0x162c56b56a75cb92af5e9183044c589d64c8d87],
#[0x8305f81,0x10203e8305e02,0x1fbf77020378305a03,0x376ed9cb96ae9d3476ed93c78b1ebd56f9f297efd288,0x172e56bd7aa60bd430609d9314ac992466cce87,0x9d3254e9d22850894a942ad59f58ac406],
#[0x1060bf8509e02,0x407efa0407b060bb8509d04,0x7cf9dbf7eea0406d060b48509785,0x6eddb3870d5cb968e9d3376ed8bc78adebd50f9f277efd109,0xb162b5ab54af5e9d8304ac58a264c9086,0x4a951a64a893a742a141d52a4daa526552a30ad51556aca09],
#[0x1060bf870dd82,0xfdfbe8101e4182ee141750a139870dc06,0xf1e3b7efdd4080d20c1650a12c870d586,0x6cd5ab76ed1c3866e9d3276e973b76b5e3c4ef5ea27cf8f89,0x56ad52c589d6ac48b56a35cb90af5c817af3ec179d60c0e09,0x8509f4488ea4466d22434952144a94986],
#[0x8101f4182f214277121ba8911c85,0xfdfbe8101dc182ea1426d0e1b58911986,0x78f1d3e7ce1fbf6f0203283056c2829a1424b0e1a2890c689,0x6ad59b76ec9c3860e5cae74e96bb74addbb54f1d9578f0a09,0x9d3a652a1229528d52a44ad5a158b0d86],
#[0x1122438b16082,0xfdfbe8305dc284e21c36f122358b15906,0x3d7af1fbf77020398301bc182da1c3651222f8b15588,0xeddba78f1abe7cd1fbf650202c8305386,0x66cd93468c1ab55addbac70e1539729dd3a4aedd1376ec909,0x1f3c70f9f3680f9a4080ca140610a12e890924488788],
#[0x43870a24483162c08d19f84,0x7cf9ebf7ef204075060b98709a4386ce24465162ad8d19309,0x3e7cedfbf750203583059c284b61c3591222a8b14f88,0x1d3a72eddb77af593e7cc1fbf5d01fa48101187,0x19325ecd9ac68d15b56aa5b364addba470e0e87],
#[0x870e0c489022c57f1a33e8f1dd85,0x1fbf77020388305ac284ca1c3611222c8b15387,0x3d7ae9f3e70fdfb7810194182be1424f0e1a58910e08,0x3870ddcb96ce9d3576ed9bc78b5ebd58f9f2b7efd488,0x17af58c58ab64c95336695a3442d5a196ad4c07],
#[0x9122301,0x870e0458afe346791e3bb9121d05,0x7cf9dbf7eea0406b060b385096c386b224355122298b14f89,0xeddba78f1c3d7addf3e6cfdfb581017c182b21423f0e116870ca8a,0x1bb66cddbb572e5a3a74cddbb60f1e2b7af53be7a99f3e4afdf217efd00b,0x2c58ad6ad54b972860c13b1628d93244cd91566cca08],
#[0x1224469326282,0x23c78d224459326203,0x20c1811223f8b15e468cee3c775224369325a07,0x1e3c74f5eb97cf9c3f7ede040650602f8305742849e1c349121998910c0b,0x1d3a72eddb878f1a3d7acdfbf650202a8305107,0x6ad5a366ccdbb764e1c3172e583a74bddbb56f1d9e78f0e89,0x2b569d62c44b569b5cb4584],
#[0x1264c7952a302,0x478f1a4488b264c4952a104,0x8d1a2c78f1244887264c1952a005,0x1060bf8509ec386f22c5771a3378f1da488eca44863264ad952938a,0x1dbb72f1e357af1a3e7ccdfbf650202b8305207,0x1c386ee5cb674e9abb76cde3c5cf9f2c7efd487,0x3366c5a345ed5aad6cd96376eadc3852e5ca674e9208,0x3e7cea1426d1212e891164688685],
#[0x12a549972e402,0x48911e4c98d2a545972e184,0x8f1e2c891124c9872a541972df85,0x8d1a2478f0e4c9832a53f972df05,0x10203f8305f4488ee2c5731a3358f1d94890b24c9532a4969528a8a,0x1d3a72eddb678f193d7ac5f3e60fdfad8101107,0x376ed5c3868e9d3376ed83c78adebd4ef9f257efcf88,0x3162c19325ecd9ac68d15b568a9ab552d9b266ed92b76e91c383ee5c1472e498c],
#[0x9932501,0x9932501,0x254a912e5c69932283,0x8f1e349931654a872e5c19932005,0x11a3448f1e1c9930654a7f2e5be9931d86,0x1162c48f1e0c992fe54a7d2e5bb9931d06,0xfdfbe8305dc284e61c371122368b159c68cba3c6551e3a99120d8a,0x376ed5c3868e9d3376ed83c78adebd4ef9f257efcf88,0xd1a336ad59376ec1c385ae9d2c76ed386,0x2d5aad72d54bd7a960c13b1609593148c992366ccd88],
#[0x9b36581,0x25cb95326499b36383,0x4a95265cb91326479b36284,0x122447932634a95165cb89326439b36006,0x8d1a2c78f1244885264c1952a04b96fe64c7b3663b9b35d09,0x458b0e346831e3c09325fca94ee5cb75326379b35908,0x870e1458b063c77f2243c9325dca94ea5cb6b326329b35589,0x1fbf77020388305ac284ca1c3611222d8b15487,0x1a3364d1a316ad18356abdb365addbac70e15b972a5d3a4eedd1e76ece8b,0x3060b993258cd9ab68d13b56a91b353ed9b1e6edcd88,0x8d12248910a54a7d3253a9931c4e9cd86],
#[0x9d3a601,0x264c97366ca9d3a403,0x4b972664c91366c69d3a204,0x952a4cb972264c8f366c59d3a105,0x24488f264c6952a2cb970e64c83366c09d39e87,0x8d162c68d123c787264c19529fcb96fa64c79366ba9d39909,0x1122438d160c68d024487f264bd9529dcb96e264c6b366b09d38d8a,0x89120c58b023467f1e3be9325dca94e65cb67326319b35389,0x3e7cedfbf75020378305a4284be1c35b1222b8b15208,0x64c98b366c1a345ed5aac6edd5b8709dcb84ae5ca474e9189,0x60c163264ad9b34cd1a226ad4d85,0xf9e3c7cf9d4284da242611222e8d111468c707],
#[0x9f3e681,0x26cd993a74a9f3e483,0x4c992a6cd913a7469f3e284,0x952a44c991a6cd893a7419f3e005,0x1264c8952a3cb971664c89366c19f3df86,0x478f164c9892a541972e04c98fe6cd793a7399f3db88,0x1162c38d1a0c78f024c97f2a53b972dd4c98de6cd653a7249f3cd8a,0x870e0c489022c57f1a33e8f1ddc992ea54a6b2e5b09931609,0x1060c08911fc58af6346771e3ba9121bc992d254a612e5a79930d8a,0x1dbb74f1e377af5abe7cd1fbf670202c8305487,0x5ab15ad5aa972d52b972860c13b160918b146c992266cca89,0x992a54e9d229528552a3ead51e56ace86],
#[0x1427cfa142702,0x13e7cda142602,0x26cd973e7c9a142303,0x972e54c99266cd8f3e7c5a142085,0x24c9912a547972e34c99166cd873e7c0a141e07,0x24c98f2a546972e2cc99126cd833e7bfa141d07,0x8f1e2c891124c9872a5419931fcd9aee74e6f3e7b5a141589,0x1122438b160c68d024487f264bd9529dcb96e264c6b366b09d38d8a,0x870e0458afe346791e3bb9121d4992de54a692e5ac9931489,0x20c1810e1bf8911f458aee346751e3b8911dac890d24c9652a52d972d08b,0xeddb978f1abe7ccdfbf650202b8305206,0xad5aa58b14ad5a9572e46bd7a260c0fb160698b130c989264c878a,0x468d0a448812a53e9929c4e9cd85],
#[0x14284ea346682,0x13e7cea346682,0x4f9d367cf994284ba346504,0x13264b9b3654e9d227cf8f42845a346206,0x25cb93326489b3634e9d127cf8742840a345f87,0x93263ca951a5cb8b326449b360ce9cfe7cf7d4283aa345c89,0x932634a95165cb87326419b35fce9cf27cf7742836a345a09,0x8d1a2478f0e4c9832a53f972df4c98ee6cd753a7329f3d809,0x89120c58b023467f1e3be9325dca94e25cb67326309b35309,0x1060c0870dfc488fa2c5771a33a8f1dc4890d24c9652a52c972cf8a,0x1060bf8509e4488ee2c5751a3368f1d9c890be4c9572a4a1952900a,0xe5cb774e9b3b76cde3c5ef9f2c7efd586,0x2448892a442952a04c98fa74e754282aa541252a4788],
#[0x1468cfa54a702,0x27cf9d468cda54a603,0x4f9f3a8509b468cca54a584,0x4f9f3285095468c9a54a404,0x13264a9b364cf9f1a85089468c3a54a086,0x4a95265cb8f326469b362cf9f068507f468bea549d88,0x24488f264c6952a2cb970e64c83366c09d39e4f9eee8506f468b5a54980b,0x23c78d264c5952a1cb970664c81366bf9d39dcf9eea85065468b0a54938b,0x1162c48d1a1c78f06448812a53f972ddcc98ea6cd6b3a72c9f3d58a,0x10a14189120458afe3467b1e3bb9121d4992e254a692e5af993158a,0x1060bf8509ec386f224477162ba8d19bc78ed244863264ac952930a,0x8101f4182f2142771223a8b15bc68cca3c75d224299325089,0x6eddab870d1cb966e9d3276ed83c78a5ebd4af9f237efcd89,0x243c7922034990184c88b2648405],
#[0x1468d0a74e782,0x50a13e8d19d4a94da74e604,0x27cf9b468cca74e503,0x9f3e6d0a1328d1974a94aa74e485,0x1366cc9d3a5cf9f2a8d1914a946a74e286,0x972e54c99266cd8f3a7459f3e250a1068d1814a93fa74de89,0x1264c8952a3cb971a64c8b366c39d3a04f9efe8d1774a938a74da0a,0x23c78d22445932624a950e5cb83326409b35f4f9eea85065468afa54920b,0x11e3c59122249930a54a833263f9b35dce9cde7cf6b4282ba34538a,0x1122438b160c68d024487f264bd9529dcb96e264c6b366b09d38d0a,0x1060c0870dfc488fa2c5791a33b8f1dc4890d64c9672a52d972d10a,0x10203e8305e4386ea24473162b58d199478eb24484f2641d9324e0a,0x7efdf4080ee0c1750a137870dac488d22c5631a32b8f1d089,0xd5ab26cd98376ebdc3858e9d2b76ed206],
#[0xa952901,0x14e9d1a952782,0x28d19f4e9cda952603,0x9f3e751a336952994e9caa952485,0x13a74d9f3e651a32a952934e9c7a952306,0x13e7cca142551a3269528f4e9c6a952286,0x4d9b2e74e933e7c8a142351a316952894e9c1a952008,0x12a549972e3cc991a6cd8b3e7c1a141fd1a2fa952774e9baa951a0a,0x48911e4c98d2a545972e1cc99066cd813a73c9f3ddd0a0de8d16b4a930a74d58c,0x11a3458f1e249930654a812e5bf9931e4d9aea74e673e7b2a14100a,0x1162c48d1a1c78f06448812a53f9931dcd9ada74d5b3a72c9f3d58a,0x21c383122408b15fc68cfa44777264ba9529acb96c264c59366119b3468b,0x8101fc182fa1c3771223a8b15c468cd23c7612242b9325309,0x3e7cf1fbf770203a8305c4386ce24463162ac8d19108,0x1ebd76fdfba8101ac182ce1c359122298b14e87,0xbd72d60c163264ad9b34ed1a246ad4f86],
#[0x29d3a552a51ab56783,0x2952a352a4fab56683,0xa1427d2a5369d39952a4bab56485,0x9f3e6d1a3329d39552a48ab56285,0x13e7cca3464d2a51e9d38d52a45ab56086,0x4d9b3274e973e7caa346452a51a9d38b52a43ab56008,0x99325cd9b2a7cf8f42845a346252a5069d38152a3fab55d89,0x24c9912a547972e34c99166cd873e7c0a141e51a2ee952734e9b5a95178b,0x8f1e349931654a892e5c1993204d9afe74e773e7baa1419d1a2ca952534e913a74c90d,0x1162c48d1a1c78f06448812a53f9931dcd9ade74d5d3a72d9f3d60a,0x22c5871a3418f1e04992fe54a772e5ba992dc4c98de6cd653a7259f3ce8b,0x1060c08911fc58afa346771e3ba9121bc992d654a652e5ab993108a,0x1fbf7d0203c8305dc284ea1c371122378b15a468cbe3c7572239f9120f0b,0x3e7cedfbf75020368305a4284be1c3591222b8b15108,0x78f1d3d7ae1f3e6efdfb6810194182b61414b0a124870d089,0x162c56b56a75cb532f5e9583046c589f64c8e87],
#[0xad5aa01,0xad5aa01,0x53a74aa54a156acfad5a684,0xa54a853a73ea549d56acdad5a605,0x13e7cea54a6d3a732a549556ac9ad5a386,0x4f9f3685099468cba54a553a726a548f56ac5ad5a208,0x9b3664f9f2e85093468c8a54a3d3a716a548956ac1ad59f89,0x4d9b327cf95468c7a74a2d3a712a548356abfad59f08,0x264c95366c99d3a3cf9f1a85089468c3a54a0d3a702a547d56abaad59b8b,0x932644a951e64c8b366c29f3dfd1a2ee9526f4e9b3a951609,0x8f1e34891164c9892a543972e0cc98fe6cd7d3a73a9f3dcd09ec685061468ada54910d,0x22c5891a3428f1e0c891024c97f2a53e972ddcc98ea6cd693a72b9f3d38b,0x224487162c18d1a04890fe4c97b2a53b972dc4c98d66cd613a6999d38c0b,0x830604488fe2c5791a33b8f1dcc890d64c9672a52f972d209,0x7efdf4080ee0c1750a137870db4488d22c5651a32c8f1d209,0x3c78edf3e74fdfb98101a4182ca142590e1ab8911288,0x76edd3c78ddebd6cf9f357efda4080b60c1570a0988508b09,0x2a52a552a50ad5a758b12ad5a7d72e36bd71a5ebcc08],
#[0x15ab54af5e982,0x156ad4af5e982,0x29d3a352a4faf5e683,0x1468d0a74e7d4a936ad5995ab4baf5e506,0x4f9f3a8d19b4a94ca74e5d4a92aad58f5ab46af5e288,0x9d3a6cf9f3284f97468caa54a4d3a722a548d56ac4af5e089,0x9b3664f9f2a8d18f4a945a74e254a906ad57f5ab3eaf5de09,0x4d9b2e7cf93468c6a54a253a70ea548156abeaf5dd88,0x13264a9b3644e9b1a7cf8b468c1a74dfd4a8eead56d5ab32af5d80a,0x49931e54a8d2e5c499321cd9b0674e7f3e7bea141d51a2e2952654e9ada950f8c,0x23c78b223c491221c9930a54a833263f9b35dce9cda7cf694282ba34528b,0x1122438d1a0c890fe4c97b2a53b9729ccb96e264c6b366b09d38d8a,0x10e1c289120c58b023467f1e3be9325dca94ea5cb69326329b3540a,0x8305fc284f61c379162bb8d19c478ed244865264ad9529389,0x7cf9e3f7eee04075060b785099c386ca24461162ac8d18f89,0x3b76e9e3c70f5eb77cf9b3f7cd5fbf690202f830164182ae1423f0e114870c98c,0x3a74e5dbb6ef1e337cf993f7ebe0404b060178304b08,0x468d0a448812a53e9929c4e9cd85],
#[0x162bd6b162a82,0x15ebd5b162a02,0x15ebd4b162982,0xa9529d5ab4ab56a35ebd0b162785,0x54a94ead5a35ab50b162784,0xa54a7d4a936ad5975ebcab162405,0x4f9f3a9529b4e9cca952555ab26b568f5ebc6b162288,0x9f3e651a32a952914e9c7a9522d5ab0eb56835ebc0b161f89,0x4d9b3274e953e7c9a1423d1a31a9528b4e9c4a9520d5aafeb56795ebbbb161d0c,0x4c992a6cd933e7c6a1421d1a30a952814e9bfa951e55aae6b56695ebb2b16160c,0x12e5ca99324cd9b1e7cf8b468c1a549fd3a6faa547756ab5ad558d6acc2bd65b5ebacb16120e,0x4a95225cb8d326459b3624e9d067cf814283da345dd2a4ea9d36d52a30ab54e0c,0x8f1e2c8910e54a833263f9b35dce9cd67cf6942829a345209,0x2244871a3419121fc992f654a772e539972dc4c98d66cd613a69c9d38d8b,0x20c1811223f8b15ec68cee3c775224369325a4a94c25cb4f3259a9930c0b,0x1060bf8509f4386f62c5771a3388f1dac890ca4c85f264ae952940a,0xf9f3d7ef9e3f7eee04075060b88509a4386ce24465162ac8d1920a,0x1d3a72eddb878f1a3d7acdfbf650202a8305107,0xddbb474e993b76b1e3c4af5e9f7cf8d86,0x68d19356ac1b365cddbad70e163972add3954e9d2976ed089],
#[0x162c56b366982,0x2b56ab62c54b366883,0x2bd7a962c53b366783,0x56ad4ebd7a562c51b366704,0xa74e954a946bd79f62c4db366505,0x14e9d2a9528d5ab3eb569d62c4db366506,0x50a13a9529b4e9cca952555ab26bd78f62c45b366008,0x4f9f368d1994e9caa952455ab16bd78962c41b365e08,0x26cd993e7caa3463d2a5169d38952a41ab55fd6acfabd77962c3ab36560b,0x993254d9b2674e8f3e7c6a142251a30e952834e9c0a951f55aaeab566f5ebb4b16180d,0x952a4cb972264c8f366c69f3e1d1a2fe952794e9bba951bd5aabab564f5eb1eaf5ce8d,0x254a932e5c7993234d9b167cf834283fa345f52a4ee9d37352a33ab5538b,0x48911e4c98d2a545972e1cc99066cd813a73d9f3ddd0a0de8d16b4a930a74d58c,0x1162c48f1e0c992fe54a7b2e5bb9931d4d9ad274d573a72a9f3d28a,0x10a141870e0458afe346791e3bb9121d4992e254a692e5ad993158a,0x8101fc182f61c3771223a8b15bc68cce3c7612242b9325209,0xfdfbe8305dc284e21c36f122358b159c68cb63c74f22392912078a,0xf1e3a7af5c3e7cddfbf6d01fb281018c180b60c1590a124870d08a,0x1bb768e1c3374e993b76b5e3c4cf5ea17cf8e87,0x19325ecd9ac68d15b56aa5b364addba470e0e87,0xbd72b5ebd53060a18b14cc992566cce86],
#[0x57af52c58a766cd0b56a704,0xab56a57af4ec58a566ccfb56a685,0x156a53ab56957af46c58a166ccdb56a606,0x14e9d1a952855ab3ec589b66ccab56a306,0x29d3a352a4fab52757af36c589966cc9b56a307,0x27cf9d468cda54a653a72ea549556ac7ad5a357af16c588966cbfb569d0b,0x4f9f3685097468caa54a4d3a722a548d56ac4ad5a157af06c588166cbab56990c,0x9b365cf9f268508d468c5a54a253a706a548156abdad59dd7aeeac586f66c1eb364e8d,0x13264a9b3644f9f168d1834e9bfa951dd5aad6b56655ebafb16138a,0x254a932e5c7993234d9b127cf834283ea345e52a4ea9d37152a32ab5520b,0x1264c8952a3cc99166cd873a7409f3dfd1a2ee9526f4e9b4a95160a,0x478f1a4c98b2a543972e0cc99026cd7f3a73b9f3dd50a0ca8d063468b0a54938c,0x1122438b160c68d023c77f2243e9325e4a94ee5cb6f326349b3568a,0x20c1810e1bf8911f458af2346771e3398f1dc4890d64c9672a52e972d18b,0x3f7efa0c1770a138870dbc488d62c5651a32c8f1d388,0x1f3e78fdfbb8101d4180e20c16f0a133870d94486c624461162ac8d1910b,0x3a74e5dbb70f1e347af59bf7eca04053060228305088,0x68d193568c5ab560d9b2f6ed97376eb5c3858e9d2b76ed109,0x17af56c17a960c1431609d8b14cc992566ccf07,0x50a13a9529952a4aad5a458b0f85],
#[0x2a54a756ad2af5e8d8b13ecd99b6ad4bb76e507,0x2a54a556ad0af5e7d8b136cd9976ad49b76e387,0x14a950a74e7d4a93aad59b5ab4caf5e5d8b12acd98d6ad43b76e08a,0xa346853a73ea549b56accad5a5d8b12acd98b6ad41b76e009,0x9f3e6d0a12e8d1954a949a74e454a91aad5895ab42af5e0d8b102cd9756ad32b76d58d,0x4d9b3274e973e7caa346452a51a9d38b52a43ab56056acfebd77d62c3bb36580c,0x4c992a6cd913a7469f3e2d0a10a8d1834e9bfa951dd5aadeb56655ebb0b16150c,0x254a932e5c7993234d9b167cf834283fa345f52a4ee9d37352a33ab5538b,0x91223c9931a54a8b2e5c4993214d9b0274e7d3e7bca141c51a0de8d16d4a932a74d60d,0x12244693262ca951264c83366bf9f3ddd0a0d28d1654a92ba74d08a,0x2346891e3c393260ca94fe5cb7d3263b9b35d4e9cca7cf6142792a14078b,0x10a1408911fc58afa346771e3ba9121c4992d654a652e5ab993120a,0x8101f4182ee1c375122388b15ac68cca3c759224279324d89,0x78f1dbf7eea04069060b2850964386ae2444f162128b14789,0x76edd3c78e1ebd6ef9f367efdac080be0c1590a11f870ca89,0xd9b346edd9b972c9d3a60eddac78f11bd7871ebd36f9e917cf870a,0x16ad56b972a5ebd4b0609d8b14ac992466ccd87,0x1c386ce9d3478e973e7ca84],
#[0xa74e954a946ad59f5ab4eb1626d9b32ad5a8f6edc5b972089,0x28d1a14a94fa74e754a936ad5995ebcab1624d9b316d5a836edbfb971d8b,0x51a33e9529d4e9cda952655ab2eb56955ebc9b162459b312d5a816edbfb971d0c,0x27cf994284aa3464d2a51e9d38d52a45ab560d6ad02c587f66cb5b56948b,0x4d99326cd973a74a9f3e4d1a31a9528b4e9c3a9520d5aafebd77762c39b36538c,0x4b972664c91366c69f3e250a1028d17f4a93ea74ddd4a8eaad5655ab2baf5d38c,0x1264c8952a3cc99166cd873a7409f3dfd1a2ee9526f4e9b4a95160a,0x8f1e349931654a892e5c1993204d9afe74e773e7baa1419d1a2ca952534e912a74c78d,0x23c78b264c4952a0cb970264c7f366bc9d35cce9ce27cf6f4282da34558b,0x8b162478f064c97f2a53e972ddcc98ea6cd693a72b9f3d389,0x8509fc386fa24479162bb8d19d478eda44867264b09529589,0x1fbe7cfdfbd8101dc182ea1c36b122338b158468aae346551e31e8f1ce8b,0x76edd3c78ddebd6cf9f357efda4080b60c1570a0998508c09,0x74e9cbb76dde3c66f5eb27cf98bf7ebe03f4b020248300589,0x3366c9a3460d5aaf6edd63870adcb950e9d2776ecd88,0x9d3a652a1229528d52a44ad5a158b0d86],
#[0xa3427d1a33a9d39b52a4cab56556ad22bd78f62c46b3660dab4feddb7772e34bb7568d,0x50a13a9529b4e9cca952555ab26bd78f62c45b36605ab4f2ddb7572e32bb7548c,0x26cd993e7caa3463d2a5169d38952a41ab55fd6acf6bd77762c3ab36558b,0x4c992e6cd933a7479f3e351a312952834e9c0a951f55aaeab566f5ebb4b16180c,0x952a44c971a64c8b366c49d3a0cf9f028507b468bba549d53a6dea546356a1fab54f0d,0x24c98d2a545972e1cc99066cd7f3a73c9f3ddd0a0da8d1694a92da74d38b,0x468d163c7892244293260ca95025cb7f3263d9b35dce9cd27cf6742825a344e0c,0x11a3448f1e14891064c9812a53f972de4c98ee6cd713a7309f3d68a,0x10e1c289120c58b023467f1e3be9325dca94ea5cb69326329b3548a,0x1fbf7d0203d8305dc386ea24471162b58d199478eb24474b22424932070b,0x3c78edfbf7502034830594284b21c357121a78911308,0x3870ddcb96ce9d3576ed9bc78b5ebd58f9f2b7efd488,0x376ed1d3964e9d3176ed63c7695e3c48f5e9f7cf8d88,0x2d5ab17af56c182a64c93b364859b340d199a68d0c08],
#[0x9d3a6cf9f328d1954a949a74e3d4a91aad5875ebc1b161fd9b0e6cd9716ad2db76d18d,0x12e5ca99324cd9b1e7ce8b3e7c4a1420d1a3029527f4e9bda951dd5aad2b565f5ebacb160f8e,0x254a91326469b3624e9d067cf814283ea345e52a4ea9d36f52a32ab5508b,0x4891164c9892a542972e04c98fe6cd7b3a73a9f3dc50a0be8d1594a89da548e0c,0x22c5891a3438f1e0c8910254a7f325bb9931d4d98da6cd6b3a72c9f3d58b,0x224483162c08d19fc78ef644877264ba9529c4b96ce64c61366259b3520b,0x10a0c1870e0458afe346791e3bb9121d4992de54a692e5ad993150a,0x20407f060be870ddc488ea2c473162b88d19a478eca4485926428932538b,0xeddba78f1c3d7addf3e6cfdfb5810184182b21423f0e119870cc0a,0x366cd5bb768e1c3374e993b76b9e3c4ef5ea27cf8f88,0x60c163264ad9b34ad1a216ad4d85,0xad5aa58b13ad5a8d72e42bd79f60c0e06],
#[0x972e4cc99226cd8d3a7449f3e1d0a1028d17f4a93ea74ddd4a8e6ad5635ab2baf5d28d,0x49932254a8f2e5c699322cd9b0e74e813e7bfa345dd2a2e29526f4e9b4a95160c,0x11e3c59122249930a54a833263f9b35dce9cde7cf6b4282ba34538a,0x22c5871a3418f1e04992fe54a792e5ba992dccc98e26cd673a7279f3d10b,0x21c283122408b15fc68afa3467b1e3bb9121d4992e254a6b2e5af993158b,0x1060c08911fc58afa346771e3ba9121bc992d254a632e5a99930f8a,0x8101f4182ee1c375122388b15ac68cca3c759224279324d89,0x1dbb74f1e357af5a3e7ccdfbf650202b8305287,0x356acdbb764e1c3072e573a74b5dbb54f1d9078f0688,0x162c56b56a85eb93af5e9983048c58a164c8f87,0x13a74aa542352a512b54855ab40b159858b0b07],
#[0x22c5891a3418f1e04992fe54a792e5ba9931ccd9ace74e513e7249f3d18b,0x1060c0870dfc488fa2c5771a33a8f1dc4890d64c9652a52d972d10a,0x1fbf7d0203c8305dc384ea1c373122378b15a468cc23c757223a2912108b,0x1ebd76fdfba8101ac182ce1c359122288b14e07,0x3c78e9ebd70f9f377efdb4080ca0c15b0a125870d088,0xddbb670e1aba74d1dbb64f1dac78f15bd7aa9f3e4efdf247efd18a,0x15ab52b16255ab502e5c757af36c179360c0907],
#[0x101fbe8101ec182ee1c375122388b15ac68cca3c759224259324a8a,0x3e7cedfbf75020368305a4284be1c35b1222b8b15188,0x74e9cbb76dde3c66f9f327efd7c07e9a0404b060198304c09,0x70e1bb972d9d3a6aeddb378ed73c78b5ebd58f9f2b7efd489,0x64c98b366c1a345ad5aac6edd5b8709dcb848e5ca374e9089],
#[0x376ed9cb968e9d3376ed8bc78adebd4ef9f267efd088,0xc58b064c97b366b1a3456d5aaa6cd93376e95c383ee5c1572e4a0a,0x2f5eb183056c58aa64c94b36691a343ed5a136ad4808,0x3464c9b3460d9b2e70d913870685],
#[0x13a74aa142352a512b54855ab40b159758b0b07,0x74e9c3e7cda03e610a02c850954484486],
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
    (cut k=k+1 ∨ value k (cut k-1) (k-2) (k-1) < 864026624) ∧
    (stop k=119 ∨ 864092160 ≤ value k (stop k) 0 1)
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

private theorem complete (q : ℕ) (lo : 864026624≤q) (hi : q<864092160) (yes : ordered q) : q∈emitted := by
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
    864026624 ≤ q ∧ q < 864092160 ∧ ordered q := by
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
  let offset := value - 864026624
  (state.1 ||| 2 ^ offset, if state.1.testBit offset then state.2 else state.2 + 1)

private def tracks (state : ℕ × ℕ) (s : Finset ℕ) : Prop :=
  (∀ q, q ∈ s ↔ 864026624 ≤ q ∧ state.1.testBit (q - 864026624) = true) ∧
    state.2 = s.card

private theorem tracks_empty : tracks (0, 0) ∅ := by
  constructor <;> simp

private theorem tracks_push (state : ℕ × ℕ) (s : Finset ℕ) (value : ℕ)
    (valid : tracks state s) (lo : 864026624 ≤ value) : tracks (pushBit state value) (insert value s) := by
  constructor
  · intro q
    change q ∈ insert value s ↔ 864026624 ≤ q ∧
      (state.1 ||| 2 ^ (value - 864026624)).testBit (q - 864026624) = true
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
    · have bit : state.1.testBit (value - 864026624) = false := by
        cases test : state.1.testBit (value - 864026624) with
        | false => rfl
        | true => exact (seen ((valid.1 value).mpr ⟨lo, test⟩)).elim
      simp [pushBit, bit, valid.2, Finset.card_insert_of_notMem seen]

private theorem tracks_fold (xs : List ℕ) (state : ℕ × ℕ) (s : Finset ℕ)
    (valid : tracks state s) (bounded : ∀ q ∈ xs, 864026624 ≤ q) :
    tracks (xs.foldl pushBit state) (xs.toFinset ∪ s) := by
  induction xs generalizing state s with
  | nil => simpa using valid
  | cons x xs ih =>
    have low := bounded x (by simp)
    have tail : ∀ q ∈ xs, 864026624 ≤ q := fun q h => bounded q (List.mem_cons_of_mem x h)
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

private theorem law (q : ℕ) : q∈points ↔ 864026624≤q ∧ q<864026624+65536 ∧ support q := by
  have memberships : q∈lowPoints ↔ (864026624≤q ∧ q<864092160 ∧ ordered q) := by
    rw [← emissionsEq]
    exact ⟨sound q,fun h => complete q h.1 h.2.1 h.2.2⟩
  change _ ↔ 864026624≤q ∧ q<864092160 ∧ support q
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
private theorem finalCount : state58.2 = 378 := by decide +kernel

private theorem distinct : points.toFinset.card = 378 := by
  have bounded : ∀ q ∈ points, 864026624 ≤ q := fun q h => ((law q).mp h).1
  have certificate := tracks_fold points state0 ∅ tracks_empty bounded
  rw [foldPoints, Finset.union_empty] at certificate
  exact certificate.2.symm.trans finalCount

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
  have computed := relative_count support points 864026624 65536 378 65158
    law distinct (by decide)
  refine (congrArg Finset.card ?_).trans computed
  ext offset
  simp only [mem_filter]
  apply and_congr Iff.rfl
  apply not_congr
  unfold support ordered
  
  constructor <;> rintro ⟨i,j,k,l,ij,jk,kl,cap,total⟩ <;>
    refine ⟨i,j,k,l,ij,jk,kl,cap,?_⟩
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 864026624 + offset at total
    rw [← weight_eq i (by omega),← weight_eq j (by omega),← weight_eq k (by omega),← weight_eq l cap] at total
    exact total
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 864026624 + offset
    rw [weight_eq i (by omega),weight_eq j (by omega),weight_eq k (by omega),weight_eq l cap] at total
    exact total

end Grid85
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := Grid85.answer
