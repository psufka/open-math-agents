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
  decide (i < j ∧ 869619029 ≤ value k l i j ∧ value k l i j < 871017130)

private def emitGrid (k l a b left right : ℕ) : List ℕ :=
  if left=right then [] else
  (indices a b).flatMap fun i =>
    ((indices left right).filter (validPoint k l i)).map (value k l i)

private theorem grid_iff (k l a b left right q : ℕ) :
    q ∈ emitGrid k l a b left right ↔
      ∃ i j : ℕ, a ≤ i ∧ i < b ∧ left ≤ j ∧ j < right ∧ i < j ∧
        869619029 ≤ q ∧ q < 871017130 ∧ value k l i j=q := by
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
    (leftL code=0 ∨ value k l (endK code-1) (leftL code-1) < 869619029) ∧
    (rightL code=k ∨ 871017130 ≤ value k l a (rightL code))

private instance (k l a code : ℕ) : Decidable (spanOK k l a code) := by
  unfold spanOK
  infer_instance

private def runsOK (k l : ℕ) : List ℕ → ℕ → Bool
  | [], a => decide (k ≤ a+1 ∨ 871017130 ≤ value k l a (a+1))
  | x::rest, a => decide (spanOK k l a x) && runsOK k l rest (endK x)

private def emitRuns (k l : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::rest, a => emitGrid k l a (endK x) (leftL x) (rightL x) ++ emitRuns k l rest (endK x)

private theorem runs_complete (k l : ℕ) (xs : List ℕ) (a i j : ℕ)
    (valid : runsOK k l xs a=true) (lo : a ≤ i) (ij : i < j) (jk : j < k) (cap : k < 119)
    (inLeft : 869619029 ≤ value k l i j) (inRight : value k l i j < 871017130) :
    value k l i j ∈ emitRuns k l xs a := by
  induction xs generalizing a with
  | nil =>
      have last : k ≤ a+1 ∨ 871017130 ≤ value k l a (a+1) := of_decide_eq_true valid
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
    ∃ i j : ℕ, i<j ∧ j<k ∧ 869619029 ≤ q ∧ q < 871017130 ∧ value k l i j=q := by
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

private def limitCodes : Array ℕ := #[0,0,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15350,15350,15350,15350,15350,15350,15350,15350,15350,15350,15222,15222,15222,15222,15222,15222,15222,15221,15221,15220,15220,15219,15219,15219,15218,15217,15216,15216,15216,15215,15087,14959,14959,14957,14956,14955,14826,14825,14823,14695,14694,14692,14563,14434,14433,14432,14431,14430,14300,14298,14299,14300,14173,14046,13791,13792,13409,13410,13283,13156,13029,13158,13287,13416,13545,13674,13803,13932,14061,14190,14319,14448,14577,14706,14835,14964,15093,15222,0]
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
#[0xa13a750a1202],
#[0x284c994a74aa542352a5104],
#[0x4e953294e9552748a94a254a8f85],
#[0x4e912274a894a642a53a0549cfab4e755a936ad51556ac709],
#[0x90fa24a850a6467d3a33c9d21d4e94da84a594262aa5313529c78a],
#[0x8cfa14884fa544753a3369d2184e94706],
#[0x111c4288ea0467cfa43e792203a9109c4a88da644613232e9d1954e9090b],
#[0x426cfa1387911d3a88f1c487cda440612212c950944a88689],
#[0x1f2670f993680d1a406cca1366109c2688e124474608],
#[0x3c44d9f2868f95307cb163e60a9f345101a2480d91426c609],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[0xe5c3772e5a82],
#[0x376ad9c376ae5c3474e9984],
#[0x70ddbb970d9d3a6aedd3376ed905,0x6ad1a366acdc3764e5c3074e17ba72b9d3a5aedd2b76ed509],
#[0x1bb76ce5c3574e5a3a74cddbb64f1dac78f1587,0x3568cdbb564ddbb070dd7b970b5d3a58edd2976ed388],
#[0x7af5d81,0x6ed9b386ed5d3868e9d3376e993b76c1e3c56f5e297af5389,0xd19b36ad59366ac5bb660ddbaf70dd73a70b1d3a56edd2776ed20a],
#[0xf9ebb7cf9d02,0x376ad5c3768e5c3374e993b74c1dbb5af1da978f13bd7895f3c46f9ea27cf8f8c,0x1a3364d1a316ad18366abdbb65ae1bac74e15ba72a5d3a4eedd2276ece8b],
#[0x1dbb74f1db978f1c3e7addf3e6cfdf357efda07,0x1a3366d5a326ad58b76ac1bb65eddbae70dd6ba70b1d3a56edd2676ed18b,0x19305ec98ad66c963466ada3452d5a286cd52b76a8dbb642ddb9f70dcd8b],
#[0x1fbf7d01fbc8101d83,0x1dbb74f1db77af1abe7cd1fbe66fdfb28101607,0x66c993466c1ab45eddaac70dd5ba709dd394ae9d2476e8d89,0x17ac5ac57ac64c55b264a99b24ecd9a568cd2346885ab43ed5a986cd468b],
#[0x8305f81,0x7cf9ebf7cf1fbf770603a8305c05,0x3a70e5d3a70edd3676edabc78c9ebc62f9eb07cf97bf7cb5fbf5901fa38100f8c,0x305ebd8b05cc982d64c963466adab44ed5aa46cd51b76a85bb63eddb9b70dca0c,0xb15ab5ab13af58957ad48c172260bd0b15e7d8b03cc981c64c4a0a],
#[0x1060c08509f82,0x20c07f060be8509d83,0x3e78f5f3e78fdfbb8101d4180e20c16f0a0b48509988,0x3a70e1d3a6eedd3576eda3c76c9ebc60f9e2f7cf573f7cb1fbf5701f9f810098c,0x182d5cc17ad64c563364ada334ed1a256ad12356a7db353cdda9b6ed890b,0x56a552b56a562b4eb16255ab122e58897ac42bd6a060b4f305c7582f36c579362c088d],
#[0x21417f0e13e870de83,0x4080fe0c07d060bc870dd84,0x3d78f1fbf7701fb98101c4180da0c16b0e132870d808,0x72e1bba70d9d3a6aeddb378ed7bc78b5f3d58fdf2b7efd389,0x5eb563160ad93054c992766c92b36689a3342d1a1b6ad0c89,0x2a4e9d5a74cad42556a522b568d62b44b161d5ab0d08],
#[0x20c17f0a0bc8911d83,0x3f7efa03f7b0203c8305dc384ea1c373121b88911b88,0x7cf5dbf7eea0406b06033830594282ba1c359121ab8911409,0x6eddab970d1d3966e9d3276e983b76bde3b56f1e297af13be7a95f3e44fdf207efcd8d,0x162b56b162a5ab142f589d7ad4ac172460bd1b160859303ec989b64c8c0b,0x90fa34a851254485322409d21f4e94ea84c6d4a634a5398549c88a],
#[0x1162448b16182,0x20407d0603c8505dc486ea24471162378b15a87,0xfdf3e7efdec080ee0c1750a0b7870dac486d224467162318b1580a,0x78f1d3d78e5f3d70fdf377efdac07eca040630602f8305642829e1c2490e1a0890cd0d,0x1ab466ddb326edd8b86ec1cb85ee9c2e74e56ba74b1dba56edda878ecd8b,0x274a994a64aa93a4569d1ab50895a942ad59f58ace88,0x240081400282],
#[0x44890e2c4851a2c18d1a004,0x1fbf7d060bb8505cc384e21c36f121b68911ac588ce2c5651a2ae8d1960b,0x7cf5e3f7eee03f75020398305bc282ce1c365121b089117c588b22c5571a2a18d18e0d,0x3b76e9e3b6ef9e357cf9a3f7ece040590602a8305388,0xd19b26ad18356ab9b355addbac72e15ba70a5d3a4eedd1f76ecd0a,0x21368119f3e90f9d4a84da5446932228991934e8c788],
#[0x21c385162c18f1df83,0xfdf3d7efde407eee0c075060b98505ac386d224367122328b118458ab6345531a3278f18d8e,0x3f7cedfbf7501fb78101ac180d20c1670a0b087096c386b224457162248b1508c,0x74e9cbb76dde3b66f9eb27ef983f7eba03f4f020248300e09,0x193160c992f66c96b466b1ab456d5aa96cd54376a9dbb64addba470dd1387079cb83ae9c1b74e478f],
#[0x1122418b160468cfe3c67d1e3bc9121d86,0x7cf5e3f7eee03f75020398305bc282ce1c365121b089117c588b22c5571a2a18d18d8d,0x3c76edfbe74fdfb880fda4080ce0c065060b1850564384ae1c353121a6891118c,0x3970e1d3a6eedd3576eda3c76c9e3c60f5e2f7cf173e7ab5fbe58fdfab80fce0c,0x305abd82e5cc17ad64c963364ad9b352d19a86ad12b56a85b353edda9d6ed8c0c],
#[0x9326381,0x1224469326282,0x85060c487022c57f1a2bd8d19e478eee44875264389325b89,0x7cf9dbf7eea03f6d020358301a4182ce1415f0e12d870d64486ae24453162238b14f8d,0xeddba78edcbc78e1f3d6ef9f367ef9abf7ed203f610202f830164182ae141470e11e870c90e,0x6ed9b386ed5d3868e9d3376e993b76c1e3b58f1e2b7af153e7a9df3e4afdf247efcf8d,0xbd62b5eb55305aa182f4ec582664c12b2628d93244cd91e66cc78a],
#[0x1264c8952a382,0x24488d264c5952a203,0x24478b264c4952a083,0x1060c0890dfc488fa2c4791a2bb8d19d478ce63c771223b59121a4990ce4c9652a4af952960e,0x3c76e9ebc70f9f377ef9b3f7ed603f650203083016c182b2141490e121870cd8c,0x74e9cbb74e1dbb6ef1db478f19be7ac9f3e62fdf307efd7c07e9e0404b0601e830490d,0x6ad19b76cc9c3760e5c2e74e16ba74b1dba56edda778eca89,0x284a994a74aad3a456a11ab52895aa42b159f58b0a08],
#[0x972e481,0x24c98f2a546972e283,0x8f1e34991164c9892a543972e085,0x11e3c5911e249910e4c9852a541972df86,0x21417f0e13e870dec486f22c5771a2ba8d19c478cda3c76b223b3912194990c24c95f2a4ab952948f,0x76edd3c76ddebc6af9f347ef99bf7eca04059060298305389,0x1cb870e9d3776e9abb76d1e3b62f1e307af17be7ab5fbe58fdfab80fcd8b,0x3466c9ab460d5aaf6cd57376ab5c3758e5c2b74e153a72a1d3a4eedd2176ecd8c,0x8cfa248810a442812a23e9919d4e8ce27486d3a532a1292509830a],
#[0x9932501,0x254a93325c79932303,0x932234a95165ca872e5c29932085,0x23c68b1e3c491221c9910a54a83325bf9931f07,0x8d1a2478d0e3c78522441932604a94fe5ca7b2e5bc9931d89,0x20407f0603e8305e4384ee24475162388b15bc68ad2346671e3308f1d7c88eae4485526425932510f,0x1cb870e9d3776e9abb76d1e3b62f1e307af17be7ab5fbe58fdfab80fcd8b,0xd9ab56edda386ecdd3964e9d3176e97bb76b1e3b4ef1e257af11be7885f3d3ef9f1b7ef880e,0xc172f60bd73160b593258cd92b66cd53466a5a344ed5a266ad51b66a85bb53eddb1b6edcb0e],
#[0x13264a9b36402,0x25ca95326499b36383,0x12644895263ca951a64b8b326449b36086,0x478f1644889264c3952a0cb950264c7f3663c9b35d88,0x22c5891a2c38d1a1478f06448812a4bf9529f4c96ee64c75366369b35a8b,0x1122438b121468d063c6812243f9321f4992f654a772e53a972dc4c96de64c6b366329b3580e,0x7ef9ebf7ef203f77060ba8709ac386d224367122328b118458aba345551a3278f18e8d,0x1ab468ddab370dd93a70c1d395ee9d2d76e963b76ade3b40f1e1b7af098b,0x3364c59b360d19af6ad16b66ab1bb656ddbaa70dd4b97099d3848e9ca374e908c,0x2b4ea55ab4eb15a558b112d588172c3abd69b60b4988],
#[0x13a6cd9d3a602,0x4d99326cd973a6ca9d3a484,0x992e54c99266cc91366c79d3a285,0x4b972664c91366c69d3a204,0x1264c7952a34b971664c89366c19d39f86,0x8f1e2c88f124c887264c2952a0cc98fe6cd773a6b79d39b09,0x458b12345851e3c1911e04992fe5497d2a53d972ddcc98ea6cd693a6ab9d3950c,0x89121c58b0634681223bf9121f4992f254a772e538972dbcc96d664c693662f9b3568d,0xf9ebd7ef9e3f7eee04075060388305bc282d21c267121b2891184588b62c5591a2a58d1910e,0x3568cdbb564ddbb070dd7b970b5d3a58edd2976ed388,0x3260c593260cd92e68d16356aadb3552ddb276edd2b86e91cb83ee9c1c74e4c0c,0x284c994a74aad3a456a11ab52895aa42b159f58b0a88],
#[0x26cd993a6cb9f3e503,0x992e5cc992a6cd933e7479f3e305,0x254a932e54899323cd9b1674d873a7429f3e087,0x12a548992e34c99166cd893a7419f3e006,0x488f1a4c98b2a544992e0cc99026cd7f3a73b9f3dd08,0x458b12346871e3c1912204a94fe64b773263a9b31b4d9ad674d5b3a72c9f3d58c,0x870a14589062c5811e33f8f1df488ef24c9772a4ba9529ccb96d264c653662b9b3538d,0x214183121c08b15fc68af6346791e3bb9121d4990e24c96f2a4b59529a4b94be5cb5b325ab993150f,0x7af1d3e7ae5fbe70fdfb780fd9c080ca0c061060af8505543849e1c3491219f8910d0d,0x305abd82e5cc17ad64c963364ad9b352d19a86ad12b56a85b353edda9d6ed8d0c,0x58ad5ad589d72c4abd6a460b51305c8582f40c581d64c0d89],
#[0x13e7cea142682,0x4d9b327cf95427c8a142384,0x13264a9b364ce9b1e7cf8d427c4a142186,0x12a549972e3cc991a6cd8b3e7c1a141f86,0x932644a951e5cb8d326459b361cf9d027cf7f427bca141d89,0x478f1a4c88b264c4952a1cb970664b813663f9b35f4f9cea7cf73427b2a14188c,0x1162c48d161478f0644781264bf9525f4a94f65cb773263a9b35a4e9aae74e553e7279f3d28e,0x224483162c08d19fc78cfa3c7792643b9325d4a92e254a6f2e533972d94c96c264c5f366259b3510f,0x10e1408b15fc68af23c777223ba9121c4990de4c96b2a4b3952994b94b25cb57325a7993120e,0x1e3b74f5e387cf9bbf7cd9fbf6b01fb1810184182b2141490e121870cd8b,0x305eb193056c98a964c9433649da3346d1a1e6ad0e08,0x152752ad3a856a93ab569962b4ab16225ab0fae58757ac36bd69a60b458b],
#[0xa346781,0x1427cea346682,0x27cf9b4684ca346583,0x9b365cf9d267cf9142846a346285,0x25cb95326499b363cf9d167cf8946841a346007,0x49932254a8f2e54699322cd9b0e74e813e7bfa345d88,0x1264c7952a34c971264c87366c19d39fcf9efa8507546839a345c0a,0x23c68b1e3c491221c9910a54a83325bf9931f4d9aee74d6d3a7359f3da509eae8504f46825a34510f,0x44890e2c5831a3408f1dfc890fa4c8792a53b972dbcc96d664c693662e9b3560c,0x21c2811623f8b15f478cee3c775223b99121c4990de4c96b2a4b3952994b94b25cb57325a7993120f,0x20c0810e13f870df4486f624479162bb8d19d478ede4476922433932194992c2549592a52b9728d8f,0x3a74e5dba70eddb778eda3d78cdf3e64fdf317efd7c07ea20404d0601f8304c8c,0x15a754ad42956a542c569d62c46b56215cb0faf58757ad38c169960b8b0b,0x426cfa2387911d3a88f1c487cda440652212e950954a88789],
#[0x1468d0a54a782,0x14284ea54a682,0x27cf9d468cda54a603,0x9f3a6cf9f3285097468caa54a485,0x4c992e6cd953a7489f3e3d1a1168d1894a8c2a54a088,0x972e4cc99226cd8d3a7449f3e1d0a1028d17f4a8bea549e89,0x24c98f2a546972e2cc99126cd833e73f9f3df51a0ea8d1734a8b4a54998b,0x1223c7932634a95165cb87326419b3204d9afe74e793e7bba13dbd1a0d68d1694a8afa54968e,0x8d162c68d123c787264c19529fcb96fa64b793263b9b35d4e9cca7ce633e7b0a13ce0d,0x89120c58b023467f1e3be9325dca92ea54a712e534972d9cc96ca64c61366289b3528d,0x4183021c37f1223e8b11e468aee346751e3398f1dc488ed64486926433932594a92ba54a592e523972cf90,0x8305fc284f224477162ba8d15bc68cda3c767223b0912174990b24c9572a4a49528f8d,0xe9cb774e9b3b74d1dbb66f1db078f17bd78b5f3e58fdf2b7efd50a,0x4a85225448d3a3449d2215094fa94e7552736ad39956a0989],
#[0x14a950a74e782,0x1468cfa74e682,0x9f3e751a336952994e94ba74e505,0x4f9f368d1994a8cba74e504,0x13e74c9f3e5d09f2a8d1934a947a74e306,0x13264a9b324cd9b227ce8d3e7c5a13e1d1a10a8d1834a940a74df8a,0x12a4c9952a44b971e64c8d366459b3624f9f0684f7f4283ea341ed1a2f2951774a93aa74dc0e,0x12644695262ca95125ca85326419b35fcf9eee8506b46834a3459d2a2b6952594e927a74d20e,0x8f1e34891164c9892a4c3952a14b950664b813263f9b35f4f9cea7cf71427b2a141851a0be8d1594a8a4a548f91,0x22c5891a2c28f1e0c88f024c97f2a4be9529ecb96ee64c75366349b359ce9aae74e533e7279f3d28f,0x870e0458afe345791e3bb911dd4890e24c86f264b695259ca94ca5cb59325a8993128d,0x8305fc282f224477162ba8d15b468cd63c6671e3b2911d7c890b64c9572a4a19528d8d,0x3f7efa03f7b0203c8305dc386ea24371122378b11ac58ad2345651a3308f196478eae4474b224229320a90,0x376ad1c3766e9c3274e58ba74c1dba5aeddac78ed2bc7889ebc40f9e1c7cf4d8c],
#[0x29d2a5529d1a952803,0x14a94fa952682,0x4f9f3a8d19b4e9cca952504,0x13e7cda13e651a32e952954e9c9a952386,0x13a6cd9f3e651a32a952934e9c7a952306,0x4d9b327ce953e7c9a3423d1a31a9528b4e9c4a952088,0x972e4cc972264c8f366c69d3a24f9f0e84f81468bfa545ed2a4f29d377529b8a951b8d,0x24c98f2a546972a2cc99126cd833e73f9f3df51a0ea8d1734a8b4a5499d3a4c29d35f529a7a95120f,0x11e3c59122249910e4c9852a5419931fcd9aee74e6f3e7369f3dad09eb2850574682aa34538e,0x23458b1e3448f1e1c99306549812e53f972df4c96f264c77366ba9d359cf9cca7cf614279fa140c0f,0x870e14589062c5811e33f8f1df488ef24c9772a53a9729acb96d264c653662b9b3540d,0x4182fe1417d0e13d870de4588ee2c5751a2b88d19bc78cd63c769223b2912184990ba4c9592a4a79529290,0x3f7efa0c077060ba8505c4384de1c36d121b58911a458aca346591e3278f1d20c,0xf9ebc7efddc07eea04073060378305b4282ce1c365121b089117c588b22c5571a29f8d18c8e,0x64c58b264c19b25ed19ad6ad16366aadbb552ddba770dd2b97089d383ee9c9d74e8d0d],
#[0x2a54a556a50ab56783,0x29d3a352a4fab56683,0x51a33e9d39b52a4cab56504,0x27cf9d4684da54a653a52e9d39552a49ab56387,0x4e9b367cf99468caa54a4d3a71ea538d52a45ab56188,0x9f3a64f9f2e84f95468c9a54a3d3a71aa538b52a44ab56089,0x4d992e6cd953e7499f3e450a11a8d18b4a944a74a153a706a548156a3dab55e0c,0x12a549972e3cc991a6cd8b3e7c1a141fd1a2fa952774e93aa74dcd4a6d2a546756a2aab5538e,0x1223c7932634a95165cb87326419b3204d9afe74d7b3a73c9f3ddd09ede8506d46835a345a52a2c29525d4e92ba74d412,0x11a3458f1a2478f0e44785264c1952604b94fe5cb7d3263c9b35d4e9cce7cf65427a2a140e8e,0x458b12346871e3c1912204a94fe64b773263a9b31bcd9ad674d5b3e72c9f3d58c,0x870e0c489022c57f1a33e911ddc990ea4c9732a53597298cb96c264b593262b9b30d0d,0x20407f0603e8305ec386ee24475162388b15bc68ad2346671e3318f1d8488eb24485726427932520f,0x7cf1ebe7cf1fbf770203a8301c4182de141690e133890d94488c22c5591a2a48d18f8d,0x7cf5dbf7eea03f6b0203483019c182ca1415b0e12c870d5c486aa2444f1621f8b14c0d,0xbd6ad62c163264ad9b250cd9a668cd2b46889ab442d5a9b6cd4b8a],
#[0xad5aa01,0x29d3a552a51ad5a783,0x52a5469d3a152a4fad5a684,0x28d09f468cea74e6d4a932ad4955aac9ad5a407,0x4f9f3a84f9b468cca54a5d3a72aa549356ac6ad5a288,0x9f3e651a12a8d1934a948a74e3d4a916ad4855aac1ad5a009,0x274d993e7cba3424d1a3229518f4e946a74e2d4a912ad48356ac0ad59f8b,0x264c97366ca9f3a44f9f1e8d18b4a8c3a54a153a706a547f56abbad59d0b,0x254a912e547993234d9b127ce833e7c0a13df50a0f68d079468bba549d53a6dea546556a23ab54f8f,0x24488d264c5952a24b950a64c83366bf9f3ddd09ed68506946833a345952a2b2952574e925a74d08f,0x2346891e3438f1e14891064c9812a53f9729ecb96f264c77366399b35c4e9aca74e613e72f9f3d68f,0x8b162478f064c97f2a4be9529ecb96ee64c75366349b359ce9aae74e533e7279f3d20d,0x870e0458afe345791e3bb911dd4890e64c96f2a4b495299cb94b65cb59325a9993138d,0x407efa0407b0603c8505dc386ea24373122388b11b458ad6346651e32d8f1d6488e9e4484b2641e9324910,0x7efddc07ee20406f060368305ac282ca1c2630e1b0890d6c488b22c455162a78d1480d,0x78eddbe7ae9f3e72fdf387efdbc07ece0c065060b085055c384a61c34f121a38910f8d,0x5ab16305aad82e54c17a964c13b2629593248cd92168ccd89],
#[0xaf5ea01,0x15eb54af5e982,0xa74a954a746a54a156acfaf5e685,0x14a8d0a74e7d4a93aad59b5eb4caf5e586,0x4f9f3a9519b4e9cca952555a926ad5915ab47af5e308,0x13e7cda342651a32e952954e9c9a9523d5ab16b55895eb43af5e10a,0x26cd993e7cba1424d1a3229518f4e946a74e2d4a912ad48356ac0af5df8b,0x26cd993e7caa13e451a31e9d28b4e9c4a94e154a906ad57f5ab3eaf5de0b,0x264c95366c99d3a3cf9f1a85089468c3a54a0d3a5029d37f52a3eab55d56aadeb566b5eb34af5d98f,0x24c9912a547992e2cc99126cc85366c19f3dfd1a0ee8d1754a8b7a549b53a4ce9d365529aca95158f,0x23c68d22445932624a930e54a852e541972e04c98fe6cc7d366bd9d39d4f9ce67cf71427b1a141851a0ba8d1594a8a2a548e93,0x8b162468b0a3c783223c09325fca92fa54a7b2e5bb9931d4d9ad274e573e7279f3d28d,0x1122438b160c68d024477f2243e9321ec992f254a772e538972dbcc98d66cc61366ae9d34d8e,0x4183022437f1223e8b11e468aee346751e3398f1dc488ed64486926433932594a92be54a5b2e524972d090,0x3f7efa0c077060ba8709bc386d624469162328b158c68ab2346571e3258f1d08c,0x3c76edfbe74fdfb880fda4080ce0c065060b1850564384ae1c351121a6891110c,0x1dbb74f1e377af1b3e7ad5fbe68fdfb380fd74080b20c057060a98504d8b,0x152752ad3a856a93ab569962b4ab16225ab0fae58717ac36bd69960b440b],
#[0x15ebd6b162a82,0x15ab55b162a02,0x55ab4eb56a562bd1b162804,0x54a94ead5a55ebd1b162784,0x28d1a14e9cfa9526d5ab32b569762bcab162487,0xa3427d1a33a9d39b52a4cab56556ab26bd6915ebc7b162309,0x4f9f368d0974a8caa74a4d3a722a538f52a46ab56256ab0eb56855ebc1b16200c,0x4d9b3274d973e7caa342451a31e9528d4e9c5a9521d5a902b567f5ebbeb161d8c,0x4c992e6cd953a6c89f3e3d0a1168d1894e941a74e054a8fead5775aabaad59c57acdebd76d62bb3b161910,0x264c95366c99f3e3509f128d087468c2a5460d2a5029d37f529bda951e55a8eaad5715aab5ad59a57accebd76562badb161613,0x254a932e54899323cd9b1674d853e7c1a341fd1a2fa952774e9baa94dad4a8d2ad5575aa9fad58a0f,0x11e34691222c99312549852a541972e04c98fe6cc7d366bc9d39d4f9ce67cf71427b0a1417d1a0b68d1594a8a1a548d92,0x8b162468b0a3c783223c09325fca92fa54a7b2e5bb9931d4d9ad274e573e7279f3d28d,0x10a0c1890e0458afe3457b1a33c8f1ddc890ea4c871264b79529a4b94be5cb5b325ab993148e,0x4183022437f1223e8b15e468cee3c6751e3b9911db4890d64c869264b3952584a94ba5ca4f2e5a3992ca90,0x7efdf4182ee141710e1b7890dac488d22c467162b28d156c68cb23c64f1e3a5911c70d,0xeddba78edcbc78e1f3d6ef9f367ef9abf7ed203f610202f830164182ae141450e11e870c88e,0x386eddcb86ce9cb574e9a3b74cddbb64f1dad7af163e7aadf3e54fdf287efd30c,0x1ab568ddb3370dd93970c5d3960e9d2f76e963b76ade3b44f1e1e7af0d8b],
#[0x162c57b366a02,0x2bd7ab62c54b366903,0x162c54b366882,0x55ab52bd7a762c52b366784,0xa952955ab46c579f62c4eb366605,0xa94e954a946bd79f62c4db366585,0xa3467d3a736a549956acaad5a4d7af22c578f62c46b366089,0x4f9f3a8d09b4a8cca54a5d3a72aa549356a47ab56357af16c578962c43b365f8c,0x26cd993e74b9f3e550a1268d1914a8c7a54a353a716a548956a41ab56057aefec577962c3bb36590f,0x99325cd9b2a7ce913e7c7a3462d2a50e9d38352a3fab55dd6aceabd6735ebb8b161a0d,0x12e54a99324cd9b1e74e8b3e7c4a1420d1a3029527f4e93da74de54a8eaad5675aaafad596d7acb2bd75762b9fb160a92,0x972a4cc972264c8f366c69d3624f9d0e7cf85468bfa549e53a6eea546f56a2fab556d6aa9eb564b5eb21af5cd91,0x1264c7952a34b971664c89366c19f3dfd09eee8d1754a8b5a549a53a4ca9d361529a7a95128e,0x8d1a2478d0a44883264c09529fcb96f264c77366389b35bce9ac274e5f3e72d9f3d60d,0x224483162c08d19fc78cfa3c77b2643b9325d4a92e654a712e533972d94c96c664c5f366279b3520f,0x1060bf8505ec386f22c477162ba8d15c468cde3c769223b2912184990b64c9592a4a7952920e,0x407efe0407d0603d8305e4384ee24475162378b15b468ace346651e3308f1d6c88eae44851264249324f90,0x7cf1dbf7eea03f6b0203483019c182ca1415b0e12c870d5c486aa2444f1621f8b14b0d,0xe1bb772e1b3a74d5dba66eddb278ed73e78b1f3e56fdf297efd38a,0xd19b26ad18356abdbb55ae1bac72e15ba70a5d3a4eedd2076ecd8a,0x305ebd8b05cc982d66c963466adab44ed5aa46cd51b76a85bb63eddb9b70dcb0c],
#[0x56ab56c58a966cd1b56a784,0x57ad52c58a766ccfb56a684,0xad569d7af4ac58a366cceb56a605,0x29d3a552a51ad5a7d7af3ac589b66ccab56a407,0x53a74aa53a352a50ab567d6ab3ac589b66ccab56a388,0x4f9f3a9519b4e9cca952555a926ad5915ab47af5e358b116cd9816acbcb569d8c,0x4f9f368d1994a94aa74e4d4a722a548f56ac5ad5a257af0ec588366cbbb569a8c,0x1366cc9f3e551a11e8d18d4a945a74e254a906ad57f5aabdad59e57aeeec587566c2cb36558e,0x993254d9b2674d8f3e7c6a142251a30e952834e9bfa94df54a8f6ad5755aab6ad59ad7acd2bd76762bafb161691,0x12a549972e44c991e6cd8b3a7439f3a14f9f068d17f4a8bca749dd3a6eaa536f52a35ab516d5aab2b554b5ab21af58d12,0x4a932654a912e5c7993234d99166cd893e7419f3e0509efe8507d4683da345e52a2ee952754e938a74dbd4a6cea546556a25ab55114,0x911e3c9931a54a8b2e5c399320cd99026cd7f3a73c9f3ddd09ede8506d46835a345a52a2be9525b4e92ba74d391,0x22c489162c38d1a0c78f024c97f2a53c972dd4c96e664c71366339b3594e9aa274e4d3e7249f3cf8f,0x4387022c57f1a2bc8f1ddc88eea44873264b79525a4a94ce5cb59325a9993138c,0x407efe0407d060bc8505dc486ea24473162378b15b468ace346651e32f8f1d6c88eaa4484f264229324e90,0x7efdf4180ee0c1750a0b88709bc386da2436b122348b159468ab2346571e3278f1d18d,0x3b76e9e3b72f1e387cf5bbf7cd5fbf6901fb081017c180b20c1570a0a28708e8c,0x1b3568ddbb372e193a70c5d3a60eddac78ed23c7881ebc3cf9e187cf490b,0x305ebd8b05cc982d66c963466adab44ed5aa46cd51b76a85bb63eddb9c70dcc0c,0xb562b5cb14af58a182e4ec17a562c1232608d93140c991f66c8d0a],
#[0x55ab4eb56a562bd1b162859b336d5a996ed4bb76e508,0x54a94ead5a35aad0b1627d9b332d5a956ed49b76e408,0x14a951a74e854a93eb559b5ebccb1625d9b122cd98f6ad45b76e18a,0x14a950a94e7d4a93aad59b5ebccb162559b11ecd98d6ad44b76e08a,0x13e7cda346652a52a9d393529c8a9523d5ab16b56895ebc3b1620d9b2eed5a6b6ed30b76d78e,0x4f9d327cf97427caa3464d2a51e9d38d529c5a952255ab06b56815ebbfb161f59b0d6cd9696aca7b569290,0x1325cb993254d9b267ce8f3e7c6a342251a30e952834e940a94dfd4a8faad5755aab7ad59b57acd6bd76962bb0b161792,0x4b952664b91326479b3634e9b127ce873e7c2a13e051a2fe9517b4a93ca74ddd4a6e2a546f56a30ab556d6aaa6b564d5eb22af5ce14,0x24c891264c7952a34b971664c89366c19f3dfd0a0ee8d1754a8b5a549a53a4ca9d363529aba95138f,0x122447932634a95165cb89325c3993214d9b0274d7d3a73d9f3de50a0e28d06f468b6a545952a4c69d2594e9aba94cb12,0x23c68b223c491221c9910a54a83325bf9931f4d9aee74d6d3e7359f3da509eae8505146826a34518f,0x870e0c489023457f1a33e8f19e488eee4c9752a4b79529acb94ca5cb613262c9b30e8d,0x1060bf8505e4488ee2c5751a2b68d19ac78cce3c765223af912164990ae4c9552a49f9528d0e,0x7af1e3f7eee03f73020388301bc182d61c2650e1b0890d7c488b22c457162a88d14d8d,0x3c76edfbe74fdfb880fda4080ce0c065060b1850564384ae1c353121a6891118c,0x70ddbba70d5d3a68eddb278f163e7aadf3e50fdf277efd209,0x60bd7b160b593258cd92b66cd53466a5a344ed5a266ad51b66a85bb53eddb1c6edcb8d,0x9d1a64e912a84a914a746a93a2569d0ab527d5aa38ad59b58acc8a,0xc002e680163600a83],
#[0xa94e954a946bd79f62c4db3665dab326d5a916edc7b972209,0x51a3429d39f52a4dad56657af2ec589566cc6b5661dab50adda836edc0b971e0c,0xa346853a53e9d39d52a4dab56656ab2ebd79562c49b3662dab506dda816edbfb971d8d,0x13a74d9f3e6509f2e8d1954a949a74a453a71ea548d56a44ab561d7af06c587f66c3ab365cdab2c2d5a5f6ed27b76d292,0x26cd993e7caa142451a31e9518d4e9c5a94e1d4a90ab557f5ab3eaf59ed7aef2c587766c2fb36568f,0x4c972a64c93366489b363cf9f168d1834e93fa74df54a8eead56b5aab2ad598d7acbebd75b62ba7b161210,0x95264ca95225cb8f326469b3624f9d067cf814283ea341ed1a2f2951774a93aa749c53a6dea546556a25ab55111,0x1223c7932634a95165cb87326419b3204d9afe74d7b3a73c9f3ddd09ede8506d46835a345a52a2c29525d4e92ba74d412,0x23c78d264c5952624a950e5cb83326409b35fce9cee7cf75427b3a341951a2c2951574a927a748d8f,0x8d1a2478d0a44883264c09529fcb96f264c77366389b35bce9ac674e613e72f9f3d60d,0x4183022447f1623e8b15ec68cee3c775223b79121b4990d64c9692a4b2952984b94a65cb4f3259f9930b90,0xfdfbe80fdec080f20c1770e13a870dc4488de2c5691a2b08d197c78cb23c757223a39120f8e,0x78eddbe7ae9f3e72fdf387efdbc07ece0c065060b085055c384a61c34f121a38910f8d,0x1dbb74f1db778f1b3e7ad5fbe68fdfb380fd6c080b20c057060a88504a8b,0xd5a346cd59b86ec9cb860e9c2f74e573a74b5dbb56f1d9f78f0a0a,0x162b56b162a5ab142f589d7ad4ac172460bd1b160859303ec989b64c8c0b,0xa80265800f2e00483],
#[0x51a33e9519d4e9cda952656ab2abd79362bc8b1623d9b112cd9876ed3fb76df5cb6e6e5c7176e33bb75910,0x51a33e9d39b52a4cab56556ad26bd79162bc7b162359b306d5a7f6ed3cb76dddcb6d6e5c6976e30bb75790,0x4d9b327ce973e7caa13e4d1a3229528d4e9c5a94e254a90ead5815eb3faf5df58b0eecd86566cb1b564690,0x99325cd9b2a74d933e7c8a3462d2a50e9d38352a3fab55dd7aceabd77162bb5b161a0d,0x4a95265ca91326479b362ce9b0e74e853e7c1a345fd2a4ee9d375529b5a951a55a8b2ad5575aaa0ad58d90,0x49931e54a8d2e545992e24c990e6cd833a73f9f3df50a0ea8d073468b8a5499d3a4be9d35b529a4a950f90,0x23c78b2644493261ca95065ca813263f9b31e4d9aee74d733a7389f39bcf9eda84f5b4282ca34558f,0x23468b1e3c4911e1c8910a4c9832a540972dfcc96fa64c7b3663b9b35d4e9ad674e693e7339f3d9509e9e850474681fa344c13,0x89121c68b06346812243f9321ec992f254a772e539972dc4c98d66cc61366af9d34d8d,0x8301fc182fa243771623a8b15cc68ad6346691e3b2911d6c890b24c857264a89524e8d,0x7af1e3f7eee03f73020388301b4182d61c2650e1b0890d74488b22c457162a78d14c0d,0x74e9cbb76dde3b66f9eb27ef983f7eba03f4f020248300e09,0x1c376ee9cb574e9a3b74cddbb64f1dad7af163e7aadf3e54fdf287efd28b,0x3260bd9315acd92c68cd5b468a5ab450d5aa66cd52b76a8dbb642ddb9f70dce0c,0x3e58e9f307109b3684e184470ba23a5911e248cf0e467c689],
#[0x4f9f3684f99468cba54a553a726a548f56a45ab56256ad0ebd68562bc1b162059b2eed59676ad32b76d610,0x264c95366499b3644f9d1a7cf8b42843a342151a306952814e9bfa94de54a8eead47156ab7ad55a56accebd76562bacb161593,0x254a932e5c899323cd9b1674d873a7429f3e0d1a2fe952774e9baa951ad5a8b2ad5575aaa2ad58e8f,0x9122349931654a89326419b35fcf9cee7cf75427b4a1419d1a2ca952574e921a74ce0d,0x11a2c58f1a2478f0e4c9832a53f972df4c96f264c77366ba9d359cf9cca7cf614279fa140a0e,0x44870e24485162c18d1a0478efe4477d2243d9321e4a92ee54a752e537972db4c96d264c673662d9b35610,0x224483162c08d19fc78cfa3c77b2643b9325d4a92e254a6f2e533972d94c96c264c5f366279b3518f,0x4182fe1c27d121bc8b15dc68ae6346711e3b5912194990c24c95d2a4ab952938c,0x3c78edfbe74fdfb880fda4080ce0c1650a0ac87095c386a62434f122238b1088c,0x72e1bba70d9d3a6aeddb378ed7bc78b5f3d58fdf2b7efd389,0x64c583264bd9b25cd19ac6ad15b66aa5bb54eddb266edd2b86e8dcb83ee9c1b74e4a0d,0x2f5ab18b056c982a64c93b36495a3342d1a1b6ad0c08],
#[0x4b972a64c93366c79f3e2d1a3069527f4e9bea951dd5a8d6ad5695aab2ad59857acb6bd75962ba5b161110,0x2549932a548972e3cc991a6cc8b366c49f3e0d09efe8507d4683da345e52a2ee952754e938a74dbd4a6cea546556a27ab55193,0x8f1e34891164c9892a4c3952a14b950664b813263f9b35f4f9cea7cf71427b2a141851a0be8d15b4a8a4a549011,0x2345891a343911e0c9910254a7f2e53c9931dcd9ade74d5f3a72d9f3d60b,0x10e14289120c58b023467f1e3be9325dca92ea54a712e534972d9cc96ca64c61366299b3538e,0x21c283122408b15fc68afa3467b1e3bb9121d4990e64c9712a4b59529a4b94c25cb5d325ac993158f,0x1060bf8505e4488ee2c5751a2b68d19ac78cce3c765223af912164990ae4c9552a49f9528d0e,0x3c76e9e3c72f9e387ef9bbf7ed603f650203083016c182b21414b0e122870ce8c,0xddbb570dda3a72cdd3a64edd3076ed7bc76ade3c50f5e277cf12be7a91f3e44fdf1f7efcc8e,0x17ad5cc172d64c163264ad9b254d19a768d12356889ab53cd9a9b6ed4b0b,0x162b56b16295cb13af5a9582d48c172360bd1315e819303ec989a64c8a0b],
#[0x468b12346871e342911e0c9910254a7f2e53c9931dcd9ade74d613a72e9f3d60c,0x10e1408b15fc68af23c777223ba9121c4990de4c96d2a4b3952994b94b25cb57325a7993128e,0x10203f8305f4486ee24475162398b15c468cd23c6651e3b0911d64890ae4c853264a6952478e,0x7cf1e3f7eee03f75020388301bc182da141670e1b2890d84488ba2c5571a29f8d18a8d,0x7cf5dbf7eea03f6b0203483019c182ca1415b0e12c870d5c486aa2444f1621f8b14c8d,0x1d3970e9d3776edabc76c9e3c62f5e307cf57be7cb5fbf5901fa18100d8b,0xb962c60bd5b15ea58b050c982764c533264959b244cd99d68cce0a],
#[0x8301fc182fa244771623a8b15cc68cd63c765223ad912164990ae4c9532a49e952890d,0x7cf5ebf7cf1fbf770203a8301c4182de141690e133890d94488c22c5591a2a58d1908d,0x1dbb74f1e377af1b3e7ad5fbe68fdfb380fd74080b20c057060a98504d8b,0xe9d3976edbbc78cdf3d64f9f317ef983f7ebe03f4f020248300e8a,0x68d19b66ac9bb562ddb3070dd7ba72b1d3a56edd2776ed289,0x1f2c7901a3a84d9c4470da23a6911e2c8cf95487c708],
#[0x1d3870e9d3776e9abb76d1e3b64f5e307cf173e7ab5fbe58fdfab80fce8b,0x68cd93468c5ab460d5aaf6cd57376ab5c3758e5c2b74e153a72a5d3a4eedd2176ece0d,0x64c183264bd9b25ad19ac6ad15b56aa1bb54eddb256edd1b86e85c3838e5c1b74e0a8d,0x991a54e912274a8d42544a53a1569cfab50715a936ad51756ac98a],
#[0xb15ab58b14ae589d7ad4ac16a460b91b05e899303ec989a64c898a,0x4e953284c954a748a93a3569d12b52855aa3ead59e58ace09],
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
    (cut k=k+1 ∨ value k (cut k-1) (k-2) (k-1) < 869619029) ∧
    (stop k=119 ∨ 871017130 ≤ value k (stop k) 0 1)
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

private theorem complete (q : ℕ) (lo : 869619029≤q) (hi : q<871017130) (yes : ordered q) : q∈emitted := by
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
    869619029 ≤ q ∧ q < 871017130 ∧ ordered q := by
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
  let offset := value - 869619029
  (state.1 ||| 2 ^ offset, if state.1.testBit offset then state.2 else state.2 + 1)

private def tracks (state : ℕ × ℕ) (s : Finset ℕ) : Prop :=
  (∀ q, q ∈ s ↔ 869619029 ≤ q ∧ state.1.testBit (q - 869619029) = true) ∧
    state.2 = s.card

private theorem tracks_empty : tracks (0, 0) ∅ := by
  constructor <;> simp

private theorem tracks_push (state : ℕ × ℕ) (s : Finset ℕ) (value : ℕ)
    (valid : tracks state s) (lo : 869619029 ≤ value) : tracks (pushBit state value) (insert value s) := by
  constructor
  · intro q
    change q ∈ insert value s ↔ 869619029 ≤ q ∧
      (state.1 ||| 2 ^ (value - 869619029)).testBit (q - 869619029) = true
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
    · have bit : state.1.testBit (value - 869619029) = false := by
        cases test : state.1.testBit (value - 869619029) with
        | false => rfl
        | true => exact (seen ((valid.1 value).mpr ⟨lo, test⟩)).elim
      simp [pushBit, bit, valid.2, Finset.card_insert_of_notMem seen]

private theorem tracks_fold (xs : List ℕ) (state : ℕ × ℕ) (s : Finset ℕ)
    (valid : tracks state s) (bounded : ∀ q ∈ xs, 869619029 ≤ q) :
    tracks (xs.foldl pushBit state) (xs.toFinset ∪ s) := by
  induction xs generalizing state s with
  | nil => simpa using valid
  | cons x xs ih =>
    have low := bounded x (by simp)
    have tail : ∀ q ∈ xs, 869619029 ≤ q := fun q h => bounded q (List.mem_cons_of_mem x h)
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
private def points := lowPoints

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

private theorem law (q : ℕ) : q∈points ↔ 869619029≤q ∧ q<869619029+1398101 ∧ support q := by
  have memberships : q∈lowPoints ↔ (869619029≤q ∧ q<871017130 ∧ ordered q) := by
    rw [← emissionsEq]
    exact ⟨sound q,fun h => complete q h.1 h.2.1 h.2.2⟩
  change _ ↔ 869619029≤q ∧ q<871017130 ∧ support q
  rw [points,memberships]
  constructor
  · exact fun h => ⟨h.1,h.2.1,Or.inl h.2.2⟩
  · rintro ⟨lo,hi,h|eq⟩
    · exact ⟨lo,hi,h⟩
    · omega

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

private theorem joinBitmap {left right : List ℕ} {start middle finish : ℕ × ℕ}
    (first : left.foldl pushBit start = middle) (second : right.foldl pushBit middle = finish) :
    (left ++ right).foldl pushBit start = finish :=
  List.foldl_append.trans ((congrArg (right.foldl pushBit) first).trans second)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem foldPoints : points.foldl pushBit state0 = state58 := by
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
private theorem finalCount : state58.2 = 7427 := by decide +kernel

private theorem distinct : points.toFinset.card = 7427 := by
  have bounded : ∀ q ∈ points, 869619029 ≤ q := fun q h => ((law q).mp h).1
  have certificate := tracks_fold points state0 ∅ tracks_empty bounded
  rw [foldPoints, Finset.union_empty] at certificate
  exact certificate.2.symm.trans finalCount

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
  have computed := relative_count support points 869619029 1398101 7427 1390674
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
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 869619029 + offset at total
    rw [← weight_eq i (by omega),← weight_eq j (by omega),← weight_eq k (by omega),← weight_eq l cap] at total
    exact total
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 869619029 + offset
    rw [weight_eq i (by omega),weight_eq j (by omega),weight_eq k (by omega),weight_eq l cap] at total
    exact total

end Grid85
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := Grid85.answer
