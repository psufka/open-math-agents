import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
  decide (i < j ∧ 891988650 ≤ value k l i j ∧ value k l i j < 893386752)

private def emitGrid (k l a b left right : ℕ) : List ℕ :=
  if left=right then [] else
  (indices a b).flatMap fun i =>
    ((indices left right).filter (validPoint k l i)).map (value k l i)

private theorem grid_iff (k l a b left right q : ℕ) :
    q ∈ emitGrid k l a b left right ↔
      ∃ i j : ℕ, a ≤ i ∧ i < b ∧ left ≤ j ∧ j < right ∧ i < j ∧
        891988650 ≤ q ∧ q < 893386752 ∧ value k l i j=q := by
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
    (leftL code=0 ∨ value k l (endK code-1) (leftL code-1) < 891988650) ∧
    (rightL code=k ∨ 893386752 ≤ value k l a (rightL code))

private instance (k l a code : ℕ) : Decidable (spanOK k l a code) := by
  unfold spanOK
  infer_instance

private def runsOK (k l : ℕ) : List ℕ → ℕ → Bool
  | [], a => decide (k ≤ a+1 ∨ 893386752 ≤ value k l a (a+1))
  | x::rest, a => decide (spanOK k l a x) && runsOK k l rest (endK x)

private def emitRuns (k l : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::rest, a => emitGrid k l a (endK x) (leftL x) (rightL x) ++ emitRuns k l rest (endK x)

private theorem runs_complete (k l : ℕ) (xs : List ℕ) (a i j : ℕ)
    (valid : runsOK k l xs a=true) (lo : a ≤ i) (ij : i < j) (jk : j < k) (cap : k < 120)
    (inLeft : 891988650 ≤ value k l i j) (inRight : value k l i j < 893386752) :
    value k l i j ∈ emitRuns k l xs a := by
  induction xs generalizing a with
  | nil =>
      have last : k ≤ a+1 ∨ 893386752 ≤ value k l a (a+1) := of_decide_eq_true valid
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
    ∃ i j : ℕ, i<j ∧ j<k ∧ 891988650 ≤ q ∧ q < 893386752 ∧ value k l i j=q := by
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

private def limitCodes : Array ℕ := #[0,0,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15479,15479,15479,15479,15479,15479,15479,15478,15478,15478,15350,15350,15350,15350,15350,15350,15350,15350,15350,15220,15220,15220,15220,15219,15218,15218,15217,15216,15216,15216,15215,15215,15215,15085,14956,14955,14954,14953,14823,14823,14822,14820,14691,14562,14560,14432,14432,14430,14298,14299,14300,14301,14302,13919,13920,13665,13538,13283,13284,13157,13158,13287,13416,13545,13674,13803,13932,14061,14190,14319,14448,14577,14706,14835,14964,15093,15222,15351,0]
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
#[0xa53a852a5382],
#[0x294ea15284ea94a654a9284],
#[0xa12a6529d2ab4e915a944ad52156acf86],
#[0x13a3489d2234e951284a8542640a539f549cf2b4e755a836ad49a56a890b],
#[0x12a148951234e8d12748853a53ea129e5298ea94e7152736ad39856a088b],
#[0x48851a544893a3429d21f4e94f284a714a736a9396569c909],
#[0x121f44910a14a85026447d3233c9d19d4e90e274a6d4252aa1312529870b],
#[0xc17af60c1702,0x21368119f3e90f9d4a84da5446932228991934e8c688],
#[0x182f5ec582d62c5603,0x4270fa2387911d3a8cf9c487cda4406922130950954a88909],
#[0x17ad5ac582c64c9583,0x6c01a3800c1d0054e8b26747923c3c89e2040f121e7c90c3e4c58a],
#[0xbd6ac62c15b260a99324ecd92566cd086],
#[0xb562c5eb55b05aa982f52c982764c5232648d9b240cd99b68ccc0a],
#[0x162c56b562a5cb14305a9d82e4cc17a562c11b260899313ec991d66c8a8b],
#[0x2c56ad62c54b56295eb13af5a9982d4ac17a462bd131608593040c989c64c8d8c],
#[0x2b54a962b52b16265ab12ae588d7ac44bd6a160b8fb05e758af30c581664c060c],
#[0x15a752ad42856ad3ac569962c46b56215cb0faf58717ad36c169560b898b],
#[0x549d42b529d5ab4ab15a458b10ad587d72c36bd6165eb4989],
#[0x2748913a544a1321529902a4e7d5a73aad49b56a8a08],
#[0x3600d1c0060e802c744943a3499e2048f12207c98d3e50489],
#[0xf1dbb78f1d02,0x1dbb74f1db678f1a83],
#[0x7af5d01,0x76e9d3b76e1e3b6af5e347af5985],
#[0x3c78e9ebc72f9eb87cf9b84,0xe9d3976e9c3b76dde3b68f5e337cf9906],
#[0xedd3a76edc3c76d5ebc68f9eb37efd906,0x1c376ee5c3674e5aba74d1dba66eddb278ed6bd78b1f3e56fdf297efd38b],
#[0x3f7cf5fbf7901fbb8101d04,0x3a72e5d3a70edd3776edabc76cdebc64f9e317cf983f7cbdfbf5b01fa5810108c,0x6eddab970d1d3966e9d3276e983b76bde3b56f1e297af13be7a95f3e44fdf207efcd8d],
#[0x8305f81,0x3f7eee03f71020378305a84,0x70ddbba70d5d3a68eddb278f163e7aadf3e50fdf277efd209,0xd5a336ed99376ec5c3760e5c2f74e16ba74b1dba56edda778ecc8a],
#[0x20c17f0a0be8509e83,0x1fbe76fdfba8101bc180d60c1690a0b08509787,0x6eddb386ed5d3968e9d3376e993b76c5e3b58f5e2b7cf143e7a9df3e4cfdf247efd08d,0x68d19b66ac9bb562ddbb070dd7ba72b1d3a56edd2776ed289],
#[0x10e141870e002,0x20c17f0a0bc870dd83,0x7cf5dbf7eea03f6b0203483019c182ca1415b0e12c870d589,0x6ed5ab86ed1cb866e9d3276e97bb76b5e3b52f1e267af12be7889f3d42f9f1d7ef8d8d,0x3466c9a3462d5a306ad57b66ab9bb55ae1bac74e15ba72a5d3a4eedd2276ece0c],
#[0x8912081,0x10e1408911f82,0x8101fc180fa0c1790e1bb8911d05,0x7af1d3e7ae5f3e70fdfb780fd9c080ca0c061060ae85054c3849e1c3491219f8910c0d,0x1ab468d5ab36edd9386ec5cb860e9c2f74e56ba74b1dba56edda978ece8b,0xc98b164c983364bda335ad5a2c6cd55b76aa9bb650ddba770dd2b97089d383ee9c9d74e8d0e],
#[0x2141830e1c08b15f83,0x830604386fe2437d1223d8b15d85,0x7efdf407ef20c1770a0ba8709c4486de2446b162348b15989,0x3b76e9e3b6ef9e357cf9a3f7ece040590602a8305388,0x19b264d19b168d183568bdab55addb2c70dd5b970a5d394ee9d2576e8e8b,0xbd6ad64c163264ad9b252cd9a668cd2b46889ab442d5a9b6cd4c8a],
#[0x830604488fe2c47d162bc8d19d85,0x20c17f0a0be870de4588ee2c5751a2b88d19b87,0x7ef9f3f7ef604077060ba8505b4384d61c369121b3891194588c22c55f1a2ab8d1940d,0xe9d3976edbbc78cdf3d64f9f317ef983f7ebe03f4f020248300e8a,0xc983064c57b264b99b25ad19ac6ad15b56aa1b354eddaa66ed92376e8dc3742e5c1b74e098e,0x5ab15af58a57ad50c172760bd332609193142c991f66c8d89],
#[0x11a3458f1e202,0x830204384fe1c37d121bd8911e458aee346751e3378f1db09,0x4080fe0c17d0e1bb8911d458ae2346691e3328f1d808,0x7cf1e3f7eee03f75020388301bc182da141670e1b2890d84488ba2c5571a29f8d18a8d,0x1d386ee9cb674e9abb74d1dbb66f1db078f173d78b5f3e58fdf2b7efd50b,0x2e58b582f58c98ab64c94b3649da3348d5a1f6ad4a08,0x549d42b529d5aa4cb15a558b10ad587d72c36bd6185eb4a89],
#[0x468d123c6871e3c29122084,0x1060bf8505ec386f22c477162ba8d15c468cde3c769223b2912180a,0x4080fa0c0790a0bb890dd4488e22c46d162b58d199478cb63c759223a7912128c,0x3f7cedfbf7501fb78101b4182d2141610e12f870d6c486b224457162268b1518c,0x6eddb3970d5d3968e9d3376e993b76c5e3b58f5e2b7cf14be7aa1f3e4efdf257efd10d,0xb962b5eb152f5aa582d50c17a762bd332609593144c992166c8e8a,0x13a34a9d2244e951a94c894a742ad39f56a0eab52715aa34ad59658ac70b],
#[0x1162c48d161c68d0a3c783224409325f86,0x20407f0603e8305ec386ee24475162388b15bc68ad2346671e3318f1d8488eb24485726427932520f,0x1fbf7d0603b8305d4282e21c36f121b58911a458aca346591e3278f1d20b,0x78eddbe7ae9f3e72fdf387efdbc07ece0c065060b085055c384a61c34f121a38910f8d,0x1b3568ddb3372e193a70c5d3960e9d2f76ed63c7691e3c3ef5e1d7cf0b0b,0x549d4ab4ea15a94ead52658ad2ac58856ac3ebd61b5eb4b89,0x1e1e70f98367cc9a3e68ca0366109b2c84e0f4470608],
#[0x12a4c9952a402,0x1264c8952a382,0x44890e345831a340911dfc890fa4c87b264bc9529d88,0x7efdf4182ee141730e138870dbc488d62c467162b28d156c68cb23c6531e3a6911cc0d,0x7cf5e3f7eee03f75020398305bc282ce1c365121b089117c588b22c5571a29f8d18d0d,0x76edd3c76ddebc6af9f347ef99bf7eca04059060298305389,0x1a3364d5a306cd56b76eb1c3756e5c2a74e143a729dd3a4aedd1f76ec98b,0x4270fa2387911d3a8cf9c487cda4406922130950954a88909],
#[0x972e481,0x2549912a547972e303,0x49931e54a8d2e545972e204,0x43870a2c5831e3bf911dec890f24c9772a53a972da88,0xfdf3e7efde4080ee0c1750e135870da4486ce24465162308b157c68aae3464f1e31f8f1c98e,0x1fbe76fdfba80fdbc080da0c1690a0b087097c486b224457162258b1510b,0x3a74e5dba70eddb778eda3c78cdf3e64fdf307efd7c07e9e0404b0601f8304b0c,0x64c18b264c19b25ed1a2c6ad55b66aa5bb550ddb276edd2b86e91cb840e9c1d74e4d0d],
#[0x9932501,0x254a93325c79932303,0x93263ca951a5ca8b325c49932185,0x912234a931654a892e5429932085,0x21c283122408b15fc68afa3467b1e3bb9121d4990e64c9712a4b59529a4b94c25cb5d325ac993158f,0x1fbe76fdfba80fdbc080da0c1690a0b087097c486b224457162258b1510b,0x78edd3c78e5f3c70f9f377ef9b3f7ed603f650203083016c182b21414b0e122870ce8d,0x70ddb3970d5d3a68eddb278ed63e78adf3d52fdf277efd189,0x5ab16305cad82f54c57a864c13b264959b244cd99d68ccd89],
#[0x13664b9b36502,0x25ca95326499b36383,0x12644895263ca951a5cb8b326449b36086,0x23c78d264c5952624a950e5cb83326409b35f87,0x11e3c59122249930e54a833263f9b35d86,0x4181021c27f0e1be890dec488f22c5771a33a8f19bc78eda4476922433932194992c2549592a52b9728d90,0xeddba7af1bbe7cd5fbe68fdfb380fd7c080b20c057060aa8504e0a,0x3a70e5d3a70edd3676edabc78c9ebc62f9eb07cf973f7cb5fbf5901fa28100e8c,0x68cd9b568c9bb560ddb2f6edd6b970b1d3a56edd2576ed109,0x951244c8d1a748893a542a531f529cf2a4e715a736ad41656a498a],
#[0x1366cc9d3a502,0x4c992e6cd953a6c99d3a404,0x4b972664c91366c69d3a204,0x1264c7952a34b971664c89366c19d39f86,0x8f1e34891164c9892a543972e0cc970264c7f366be9d39d09,0x11e345911e248910e4c8852a541992dfcc98fa6cd773a6b69d39a8a,0x8305fc384fa24379162bb8d15cc68ce23c66b1e3b4912194990c24c95b2a4aa952938d,0xeddba78edb3d78d5f3d68fdf337efd9407eb20405706027830528a,0xe9cb774e9b3b74d1dbb66f1db078f17bd78b9f3e58fdfab80fca0a,0x1a3364d5a306cd56b76eb1c3756e5c2a74e143a729dd3a4aedd1f76eca0b,0x44750a43e7d2213a9509c4a88da64469323329d1964e90a09],
#[0x9f3e681,0x26cd993a74b9f3e503,0x4c992e6cc95366c99f3e384,0x4c992a6cd913a7469f3e284,0x12a548992e34c99166cd893a7419f3e006,0x8f1e3499316549892a543972e0cc99026cd7f3a73b9f3dd09,0x8d162c78d123c787264c1952604b94fe5cb7d325bc9931dcd9aea74d673e7329f3d80d,0x1162c48d161c68d0a3c783224409525fca94fa5cb773263a9b31acd9ad274d593e72b9f3d40e,0xfdfbe80fdec080f20c1770e13a870dc4488de2c5691a2b08d197c78cb23c757223a39120f8e,0x1bb76ce5c3574e5a3a74cddbb64f1dac7af15be7aa5f3e4efdf257efd10b,0x6ad19b76cc9c3760e5c2e74e16ba74b1dba56edda778eca89,0x2e58b182f56c582964c53b264959b244cd99e68cce88],
#[0x27cf9b427cca142583,0x26cd993e7caa142403,0x993254d9b2674e8f3e7c6a142205,0x1325ca99324cd99226cd8f3e7c5a142086,0x932644a951e5cb8d326459b361cf9d027cf7f427bca141d89,0x8f1e34891164c9892a4c3952a14b950664b813263f9b35f4f9cea7cf73427b2a14180d,0x2346891e3438f1e14891064c9812a53f9729ecb96f264c77366399b35c4e9aca74e613e72f9f3d68f,0x4589122c5871e3418f1e04992fe5497b2a53c9729dcc96ea64c73366349b359ce9aae74e4f3e7269f3d110,0x3f7efa0c1770e138870dbc488d62c467162b28d156c68cb23c6511e3a6911cb0c,0x6ed9ab86ed1d3866e9d3276e983b76b9e3b54f5e277cf123e7a8df3e40fdf1d7efc58d,0x6ad19366ac1bb55eddb2e6edd6b970b1d3a56edd2576ed109,0x162c56b562a5cb14305a9d82e4cc17a562c11b260899313ec991d66c8a0b],
#[0x14284fa346702,0x13e7cca346502,0x4d9b2e7cf9346846a346284,0x972e54c99266cd8f3e7c5a346085,0x4b972664b91326479b3634e9d127cf87427c0a345f88,0x24c98f2a546972a2cc971264c87366c19f39fcf9efa8507546839a345c0b,0x8f1a2c78f12448872644295260ca950264b7f3263e9b35dce9ada74e6b3e7349f3d9d09eaa8504f46825a345091,0x4589122c5871e3418f1e04992fe5497b2a53c9729dcc96ea64c71366349b359ce9aaa74e4f3e7259f3d090,0x44870e24485162c18d160478efe4477d2243d9321e4a92ee54a752e537972db4c96d264c673662d9b35610,0x7cf5e3f7eee03f75020398305bc282ce1c365121b089117c588b22c5571a2a18d18e0d,0x1a3366d5a326ad58b76ac1bb65eddbae70dd6ba70b1d3a56edd2776ed18b,0x64c183262b99325acd9ac68d15b568a9b354eddaa56ed91b76e85c373ee1c1772e0b0d,0x13a44a9d2a450951a94e8952742ad39f56a0f2b52755aa36ad59958aca0b],
#[0x1468d0a54a782,0xa54a781,0x27cf9d468cda54a603,0x4e9d327cf97468c9a54a384,0x264c97366ca9f3a44f9f1e8d18b4a8c3a54a107,0x4b972664c91366c69f3a24f9f0e8d081468bfa549f08,0x952a4cc971e64c8d366c59d3614f9f068d07f468bea549d89,0x24478f264c6952a2cb970e64c83366409b35fce9cf27cf77427b7a141b51a0d68d1694a8b0a54970f,0x11a3448f1e1c991064c9812a53f9729f4b96f664c773663a9b35cce9cca7ce633e7afa13cd8e,0x224487162c18d1a0488efe4487d2643d9325e4a94ee5ca712e5b7992dacc98d26cc61366ae9d34d0f,0x224483162c08d19fc78cfa3c77b2643b9325d4a92e254a6f2e533972d94c96c264c5f366279b3518f,0x7cf9dbf7eea03f6d020358301a4182ce1415f0e12d870d64486ae24453162238b14f8d,0x64c98b364c19b35ed19ae6ad16376aadbb652ddba870dd3b97091d3844e9ca074e8e8d,0x60b563260ad93150c992766c92b36689a3342d1a1c6ad0d89,0xf123a7ca9c406cda1366909c2a88e144474907],
#[0x2952a34e950a74e783,0x14a94fa74e682,0x1468cfa74e682,0x9f3e750a1368d1994a94ba74e505,0x9b3664f9f2a8d18f4a945a74e205,0x993254d9b267cf8d427c4a3421d1a30a951834a940a74df89,0x254a932e5c7993234d9b167cf834283fa341f51a2f6952774e93aa74dc0b,0x49932254a8f2e54699322cd9b0e74e813e7bfa345dd2a2e29526f4e935a74da0c,0x8f1e34891164c9892a4c3952a14b950664b813263f9b35f4f9cea7cf73427b2a141851a0be8d15b4a8a4a549091,0x22c5891e3418f1e04992fe5497d2a53c972ddcc96ea64c73366349b359ce9aae74e533e7279f3d20f,0x224483162408d19fc78cf63c7792243b9325d4a92e254a6f2e533972d94c96c264c5b366249b3508f,0x21c2811623f8b15f478cee3c775223b99121c4990de4c96b2a4b3952994b94b25cb57325a7993118f,0x3b76e9e3b72f1e387cf5bbe7cd9fbf6b01fb081017c182b2141470e11f870ca8c,0x60b563260ad93150c992766c92b36689a3342d1a1b6ad0d09,0x529d42b529d5ab4ab15a458b102d587972c36bd6155eb4809],
#[0x14e9d1a952782,0x28d1a14e9cfa952683,0xa13e7d0a13a9529b4e9cca952585,0x9f3e751a3369d2994e9cba952505,0x13e7cda1425d1a32a952934e9c8a952306,0x13264b9b3654f9d227cf8f46845a346252a30e952854e9c1a951f8a,0x25cb93326489b3634f9d127cf8742840a345fd2a4fa9d377529baa951c0b,0x1264c7952a34b971664c89366c19f3dfd09eee8d1754a8b5a549a53a4ca9d361529a9a95138e,0x24488f264c6952a2cb970e64c83366c09d35ecf9cf27cf7742837a345ad2a2c29525f4e92ba74d48f,0x23458b1e3448f1e1c99306549812e53f972df4c96f264c77366ba9d359cf9cca7cf63427a1a140d8f,0x870a14589062c5811e33f8f1df488ef24c9772a4ba9529ccb96d264c653662b9b3538d,0x20c181121bf8911f458af2346771e33a8f1dc488eda4486b264b3952584a94b65ca4d2e5a2992c70f,0x8305fc282f61c2791623b8b15d468cde3c6691e3b3911d8c890c24c9592a4a7952918d,0x3970e1d3a6eedd3576eda3c76c9e3c60f5e2f7cf173e7ab5fbe58fdfab80fcd8c,0x9d1a54e912274a8d42644a53a1569cfab50755a936ad51856aca8a],
#[0xab56981,0x152a53ab56882,0x2952a352a4fab56683,0x14a8cfa54a754a736a549956a4bab56506,0x27cf9d468cda74a653a72ea549556a48ab56387,0x27cf9d4284da346652a52e9d39552a49ab56307,0x27cf99468caa54a453a71ea548b56a42ab56087,0x4c992a6cd933a7479f3e350a1128d1874a941a74a053a6fea537d52a3dab55d0c,0x4a95265ca91326479b362ce9b0a7cf83468bfa549dd3a6eaa536b52a34ab5558c,0x24488f264c6952a2cb95125cb87325c299320cd9b0274d7d3e73c9f3ddd09ee28506f46836a345ad2a2c6952614e92ca74d593,0x1223c693262ca951264b83326409b35fce9cee7cf75427b3a341951a2c6951574a927a748e0e,0x458b12346871e3c1912204a94fe64b773263a9b31bcd9ad674d5d3e72c9f3d58c,0x10e14189120458afe3457d1a33d911ddc990ea4c9712a535972984b96be64b593262b9b30a0e,0x20c17f0a0be8709ec386f22c5771a2b88d19bc78cd63c769223b291218c990be4c9592a4a9952938f,0x203f7f0203e8301ec182f21c2771223a8b15bc68ace346651e3308f1d7488eae4485326425932508f,0x1bb56ce1bb572e1a3a72cdd3a64edd3176ed83c76ade3c52f5e287cf13be7a95f3e48fdf227efce0f,0x1c006ce8030743163c44a9f2650f94267ca913e58308],
#[0x156ad3ad5a902,0x54a94aad4a356ad0ad5a784,0xa54a854a73ea549d56acdad5a605,0x1468cfa546753a736a549956acaad5a486,0x9f3e751a336952994e94ba94e554a926ad58f5aac6ad5a289,0x27cf9b468cca5465d3a72aa549156ac6ad5a287,0x4f9f3284f95468c9a54a3d3a71aa548b56ac1ad5a008,0x4c992a6cc93366c89f3a34f9f168508746842a3460d2a5029d37f529bca951dd5a8e2ad56f5aab4ad59990,0x952a4cb971e64c8d366459b3624f9f0684f7f4683ea345e52a2ee952754e939a74dc54a6cea546556a27ab55211,0x49911a5498b2a544972a1cb970a64c83366bf9d35e4f9eee8506b46834a3459d2a2b6952594e927a74d210,0x8f1e34891164c9892a4c3952a14b950664b813263f9b35f4f9cea7cf73427b2a141851a0be8d15b4a8a4a549011,0x1162c48d161478f0644781264bf9525f4a94f65cb773263a9b35a4e9aae74e553e7279f3d28e,0x21c381162bf8d15e478eee44775224399325bca94ce5cb59325a9993130b,0x1060bf8505e4488ee2c5751a2b68d19ac78cce3c765223af91216c990b24c9572a4a29528e8e,0x203f7d0203c8305dc386ea24371122378b11ac58ad2345651a3308f196478eae4474b224229320c0f,0x376ad1c3766e9c3274e58ba74c1dba5aeddac78ed33c788debc42f9e1d7cf4d8c],
#[0x54a94ead5a55eb51af5e804,0x53a74aa54a35ab4faf5e704,0x1468d0a74e7d4a936ad5995ab4baf5e506,0x50a13e8d19d4a94da74e654a92ead5935ab48af5e388,0x4f9f368d1994a8cba74e554a922ad48d5aac5af5e208,0x27cf9b427cca3465d2a52a9d39352a47ab522d5ab12b56875eb42af5e08b,0x26cd993a74b9f3e551a1228d18f4a946a74e2d4a90ead5815ab3faf5df0b,0x12e5ca99324cd9b1e7ce8b3e7c4a3420d1a3029527f4e93ea74de54a6eea547556a34ab559d6aac2b565b5eb2caf5d592,0x1264c8952a3cb951a64c8b366c39d3a04f9efe8d1774a8b8a549bd3a4d29d367529ada95160e,0x478f1a4488b264c4952a1cb970664b813663f9b35f4f9cea7cf73427b2a1418d1a0c28d15b4a8a5a549110,0x11e3c5911e249910e4c9852a5419931fcd9aee74d6f3e7359f3da509eae8505546827a34528e,0x1122438d160c68d024487f2643d9325e4a94ee5ca732e5b8992db4c98d66cc61366af9d34e0e,0x4183022437f1223e8b11e468aee346751e3398f1dc488ed64486926433932594a92ba54a592e524972cf90,0x407efa0407b0603c8505dc386ea24373122388b11b458ad6346651e32d8f1d6488e9e4484b2641f9324a90,0x7efdf4080ee0c1750a0b7870dac486d224467162328b158468aae346551e3228f1ce8d,0xd5a326cd58376abdbb65cddbad72e163a72add3a54edd2576ed10a],
#[0x15ebd4b162982,0x15ebd4b162982,0x14e9d2a94e8d4a942ad59f5aaceb162686,0x14a950a94e7d4a93aad59b5ebccb162506,0xa13e752a5369d399529cba952555ab26bd68f5ebc6b162289,0x27cf9b4684ca3465d2a52a9d393529c8a9523d5ab16b56895ebc3b16208b,0x4e9b327cf9746849a346452a51e9d28d4e9c5a952255ab06bd77f62bbdb161e0c,0x9b3664f9f2a84f91468c7a546353a716a538552a41ad55fd6acfabd67b5ebbcb161d8d,0x992e5cd992a6cd933e7479f3e351a1128d1874a941a74e054a6fea547d56abaad59bd7acd6bd76962bb1b161811,0x1264c8952a3cb951a64c8b366439b3614e9b027cf7f468bba545c52a4de9d2694e9b3a95160e,0x478f1a4488b264c4952a1cb970664b813663f9b35f4f9cea7cf73427b2a1418d1a0c28d15b4a8a5a549110,0x1162c48d161c68d0a3c783224409525fca94fa5cb773263a9b31acd9ad274d593e72b9f3d38e,0x44890e2c4851a2c18d1a04890fe4c87d264bd9529dcb94ea5cb71325b79931acd98c66cd613a69f9d38d10,0x4183022447f1623d8b15e468cee3c6751e3b9911db4890d64c869264b3952584a94be5ca4f2e5a4992cd10,0x1fbf7d0603b8305d4282e21c36f121b58911a458aca346591e3278f1d20b,0x1ebc76fdf3a7efdcc07ed604069060b2870964386ae2434f122258b10d8b,0x3b76e9e3b70f5e377cf5b3f7cd5fbf6901fb081016c180b20c1570a09f8708c0c,0x15a954ad52956ad42c569d62c4ab56235cb10af5a7d82d38c171b60bcd0b],
#[0xb366b81,0x162c57b366a02,0x162c57b366a02,0x2bd7ab62c54b366903,0xab52a57ad4ebd7a562c51b366785,0x55ab4ebd6a562c51b366684,0x52a346952a152a4fab566d7af32c579762c4ab366388,0xa5467d2a53aa539b52a4cab525d6ad2abd79362c48b366209,0x9f3e6d1a3329d39552a48ab52356ab16bd78962c41b365e09,0x4f9f3284f95468c9a54a3d3a71aa548b56ac1ad5a058aefec587d66c35b365a0c,0x26cd973e7c9a342351a316952894e942a74e0d4a902ad47d56abdaf59dd7aeeac586f66c22b364f0f,0x4c992e6cd953a7489f3e3d1a1168d1894a8c2a74e0d4a8fead5775aabaad59cd7ace2bd76f62bb3b161910,0x4b972664c91366c69f3e251a1029517f4a93ea74ddd4a6eaa547356a32ab558d6aab2b56575eb28af5d310,0x24488d264c5952a24b950a64c83366bf9f3ddd09ed68506946833a345952a2b2952574e925a74d08f,0x2346891e3438f1e14991064c9812a53f9729f4b96f264c773663a9b35c4e9aca74e633e7309f3d78f,0x10e14289120c58b023467f1e3be9325dca92ea54a712e534972d9cc96ca64c61366299b3538e,0x214183121c08b15fc68af6346791e3bb9121d4990e24c96f2a4b59529a4b94be5cb5b325ab993148f,0x203f7f0203e8301ec182f21c2771223a8b15bc68ace346651e3308f1d7488eae4485326424932508f,0x3d78edfbf7501fb58101a4180ce0c1650e12c870d5c486a62444f1621d8b1478c,0x1d3a72eddb778f19be7ac9f3e62fdf307efd7c07e9e0404b0601d830460b,0xe1bb774e1aba74d1dba66eddb27af163e7aadf3e52fdf277efd28a],
#[0x2c58af66cd4b56a903,0x57af5ac58ab66cd3b56a884,0x56ad56c58a966cd1b56a784,0x156ad3ad56957af46c58a166ccdb56a606,0x152a53ab56957af46c589f66ccdb56a586,0xa346853a73ea549b56accad5a5d8af2ac589366cc5b56a089,0x51a13e8d19d4e94da94e654a92ead4955aac9af5a457af1ec588d66cc1b569f8c,0x27cf9b4684ba346553a5269d391529c7a952355ab12b55875ab42af5e0d8b102cd87766cbab56990f,0x26cd993a6cb9f3e551a1228d18f4a946a74e2d4a90ead4815ab3faf59f57aef6c587766c30b36578f,0x264c97366ca9d3644f9f1e8508b468c4a74a0d3a702a547f56abbad55cd6ace2bd66f5ebb5b16190f,0x264c95366c99f3e351a10e8d1854a940a74dfd4a8f2ad47356ab8ad55ad6acd2bd6675ebb2b16160f,0x254a93325c7993234d9b1674d853e7c1a341fd1a2fa952774e9baa94dad4a8d2ad45756aa9ad54e0f,0x11e346911e2c99312549852a541972e04c98fe6cc7b366bc9d35d4e9ce67ce713e7b7a13d850a0ba8d1594a89fa548a92,0x8b162478f064c97f2a4be9529ecb96ee64c75366349b359ce9aae74e533e7279f3d20d,0x214183121c08b15fc68af6346791e3bb9121d4990e24c96f2a4b495299cb94ba5cb59325ab993140f,0x830604486fe2447d1623c8d15dc78cea3c7712243593259ca92be54a5b2e525972d10d,0x3f7efa0c077060ba8505c4384de1c36d121b58911a458aca346591e3278f1d20c,0x1dbb74f1db87cf5bbf7cd5fbf6901fb081017c180b20c1570a0a18708d8b,0x1c376ee9cb574e9a3b74cddbb64f1dad7af163e7aadf3e52fdf277efd28b,0x1ab468ddab370dd93a70c1d395ee9d2e76e963b76ade3b42f1e1c7af0c0b],
#[0xb15ea58b14ecd9a36ad4fb76e685,0x156ad4af5e9d8b14acd99f6ad4db76e606,0x54a94aad5a15ebcfb162759b132cd9976ad49b76e388,0x14e9d2a9528d7ad3ebd79d62c4db3625d9b32ad5a916ed47b76e30a,0xa3427d1a33a9d29b529cca9525d5a92ab55935eb48af5e3d8b11acd9836ad3fb76dd8d,0x27cf9d4284da346652a52e9d39552a49ab56357ad16bd78962c43b361fd9b2fad59756ad39b76da0f,0x1366cc9d3a5cf9f2a84f93468c8a54a353a716a548756ac0af59fd7aefac587766c32b36580e,0x264c97366ca9d3a44f9f1e8d08b468c4a546153a706a547f56abbad59d57ace2bd76f62bb4b16198f,0x1325c9993244d991e6cd8d3a6c59f3e2509f068d1814a93fa749e53a6eea547556a33ab55956acb2bd6575eba7b15c892,0x12a549972e44c991e6cd8b3a7439f3a14f9f068d17f4a8bca749dd3a6eaa536f52a35ab516d5aab2b554b5ab22af58d12,0x49931e54a8d2e545992e24c990e6cd833e73f9f3df51a0ea8d1714a8b4a5499d3a4c29d35d529a5a951090,0x468b1234687223c1932204a94fe64c77366379b35b4e9abe74e5b3e72c9f3d58c,0x890e0c589023467f1e33d8f1de4890ee4c9752a537972d94c96be64c5b366239b34f8d,0x8305fc282f224477162ba8d15bc68cd63c767223b0912174990b24c9572a4a39528f8d,0x10203e8301e4282ee24375122388b11b458ad6346651e32d8f1d6488e9e4484b2641f9324b0e,0x3c78edfbe74fdfb880fda4080ce0c1650a0ac87095c386a62434f122248b1098c,0x70ddb3a70d5d3a68eddb278f163e78adf3d54fdf277efd189,0x19b264d19b068d17b568b9bb558e1bab72e13ba7099d394ae9d2376e8c0b,0x17ad5cc17ad64c563364ada334ed1a256ad12356a7db353cdda9b6ed888b],
#[0x55ab4ebd6a562c51b3666dab532dda976edcab972408,0x14e9d2a9528d6ab3eb569d62c4db36655ab51eddb8d72dc2b97208a,0x14e9d1a952855ab3ec579b62c4cb362559b326d5a8d6edc5b97208a,0x27cf9d468cda74e654a92aad5915aac7af5e358b116cd88166cbfb569ddbb4eaddb7372daeb97160f,0x4f9f3685099468cba54a553a726a548f56ac5ad56257ad0ebd78562c41b365ddab2d2d5a676ed2fb76d610,0x9b3264d9b2e74e953e7c9a13e3d1a31a9528b4e944a74e1d4a906ad57f5aabcaf5ddd8aeeac587366c29b365391,0x264c95366c99f3e350a10e8d085468c1a54a053a6fea547956a39ab55c56acd2bd6675ebb2b16160f,0x254a932e54899323cd9b1674d853e7c1a341fd1a2fa952774e9baa94dad4a8d2ad5575aa9fad58a8f,0x4a952264b8d326459b3624e9d067cf81427bda341e51a2ee952754e937a74db54a6caa546156a1fab54d10,0x912234a931654a892e54299320cd9afe7cf77427b5a341a51a2ce952594e926a74d18d,0x1162438b161468d063c6812643f9325f4a94ee5cb75326379b3194d9ac674d493a7209f38d8e,0x850604588fe2c57d1e33b8f1dd488ee24486f264b5952994b94ae5cb55325a4993108d,0x203f7d0203c8305dc386ea24371122378b11ac58ad2345651a3308f196478eae4474d224229320d0f,0xfdf3e7efdec080ee0c1750a0b78709ac486d224467162318b158468aae346531e3218f1cd8e,0x1dbb74f1e377af1b3e7ad5fbe68fdfb380fd6c080b20c057060a98504d0b,0x1ab468d5ab36edd9386ec5cb860e9c2f74e56ba74b1dba56edda978ece8b,0x17ad5cc172d64c163264ad9b252d19a768d11b56889ab53cd9a9b6ed4a8b,0x58ad5ad589d72c4abd6a460b51305c8582f40c581d64c0d89],
#[0xa54a8d3a742a549f5ab4db15e658b12ecd89166cc7b56a2dbb70ee5c7f76e3dbb75e0d,0x52a346952a152a4fab566d7af32c579762c4ab3663dab512ddb8372e3fbb75d8c,0x27cf9b468cca74a553a726a549156ac5af5a257af0ec588366c3cb365ddab2dad5a6b6ed32b76d80f,0x9f3e650a12a8d1934a947a74e354a916ad5835ab40b15dfd8b0facd96b6acaab56938d,0x99325cd992a6cd933e7479f3e351a312952834e9c0a94dfd4a8faad47756abaad59bd7acd6bd76962bb2b161811,0x25cb93325c899323cd9b1a74e893e7c3a13e051a2fe9517d4a93ca74ddd4a6e2a546f56a30ab557d6aaaeb564f5eb24af5d093,0x12644895263ca951a64b8b326449b360cf9efe85077468baa545b52a4d69d365529aba95148e,0x49911e4c98d2a545972e24c970e64c85366419b3604e9afe74e7d3e73d9f3de509eea85071468b7a549953a4b69d3595299da950694,0x11e3c5911e249910e4c9852a5419931fcd9aee74d6f3a7369f39acf9ed28505746827a34528e,0x1121c189120468afe3467d1e33c9121dc992ea5496f2a536972d94c96ba64c59366219b34d8e,0x1060bf8505e4488ee2c5751a2b78d19ac78cce3c765223b0912174990b24c9572a4a39528f8e,0x7cf1e3f7eee03f75020388301bc182da141670e1b2890d84488ba2c5571a29f8d18a8d,0x1ebc76fdf3a7efdcc07ed604069060b2870964386ae2434f122258b10d8b,0xe1bb772e1b3a74d5dba66eddb278ed6bd78b1f3e56fdf297efd38a,0x62c17b260b99315acd92c68cd5b468a5ab44ed5aa56cd52376a89bb640ddb9e70dcd8d,0x14254ca53a5569d22b52895aa42b159f58b0a07,0xe80367439a3a34c9e2460f922e7ca163e54a9f2c50f98247cc8d3e6838b],
#[0x50a13a9529b4e9cca9525d5ab26b55915ebc7b15e358b116cd9836acbeb569e5bb6eee5c6576e2bbb75510,0x9b3664f9f2a8d18f4a945a74e254a906ad57f5aabead59ed7acf2c577762c3ab36560d,0x99325cd992a6cd933e7c7a13e2d1a312952834e9c0a951fd5a8eead5755aab8ad59bd7acdabd76b62bb2b161891,0x2549932a548972a3cc991a6cd893e7419f3e050a0fa8d1794a93aa749c53a6dea546556a24ab5508f,0x911e3c9931a54a8b2e5c399320cd99026cd7f3a6bd9d39e4f9eee8506f46835a345a52a2c29525f4e92ba74d491,0x23468b1e3c491221ca930654a812e5bf9931f4d9aee74d6b3e7349f3d9d09ea68504d46823a344f8f,0x2346891e3438f1e14991064c9812a53f9729ecb96f264c773663a9b35c4e9aca74e633e7309f3d70f,0x21c385162c18f1dfc890f24c9772a53a9729acb96d264b67326329b3558b,0x10203e8301e4282ee24375122388b11bc58ad6346651e32d8f1d6488ea24484d2641f9324d0e,0x7cf5dbf7eea03f6b0203483019c182ca1415b0e12c870d5c486aa2444f1621f8b14c0d,0xe9cb774e9b3b74d1dbb66f1db078f17bd78b5f3e58fdf2b7efd50a,0x6ed5ab86ed1cb866e9d3276e97bb76b5e3b50f1e267af12be7889f3d42f9f1d7ef8d8d,0x305cb193056c98a864c93b36495a3344d1a1c6ad0d88],
#[0x9b3264d9b2e74d953e7c9a13e3d1a31a9518b4a944a74e1d4a906ad47f56abeaf5ddd8aee6c587166c27b365291,0x264c95366c99f3e3509f128d087468c2a5460d2a5029d37f529bda951e55a8eaad5715aab5ad59a57accebd76562badb161613,0x1264c8952a3cb971a64c8b366c39d3a04f9efe8d1774a8b8a549bd3a4d69d369529aea95160e,0x9122349931654a89326419b35fcf9eee84f6946833a345952a2b2952574e922a74ce0d,0x11a2c58d1a2478f0e4c9832a53f9729f4b96f664b793263b9b35d4e9cca7ce633e7b0a13ce0e,0x1162c48d161c68d0a3c783224409525fca94fa64b773263a9b31b4d9ad674e593e72b9f3d50e,0x890e0c589023467f1e33d8f1de4890ee4c9752a537972d94c96be64c5b366239b34f8d,0xfdfbe8305dc282e61c2710e1b7890db4488d62c467162b28d157468cb23c6551e3a7911cd8e,0x3d78e9f3d72f9f387efdbc080ca0c061060ae85054c3849e1c3471219f8910a8c,0x376cd9c376ae9c3474e99bb74c9dbb60f1e2b7af14be7a9df3e4afdf237efcf8c,0xd5ab36edd9386ec1cb85ee9c2e74e56ba74b1dba56edda978ecd8a,0x162b56b162a5ab142f589d7ad4cc172460bd1b160859303ec989b64c8c8b],
#[0x9122349931654a89326419b35fcf9eee8506946833a345952a2b2952574e923a74cf8d,0x22c5891e3418f1e04992fe5497d2a53c9729dcc96ea64c73366349b359ce9aae74e513e7279f3d18f,0x870e0c489023457f1a33e8f19e488eee4c9752a4b69529acb94ca5cb613262c9b30e8d,0x8305fc282f61c2791223b8b15d468cde3c6691e3b3911d8c890c24c9592a4a6952910d,0x8101fc180f60c1790e13b8911d458ade346671e3308f1d7c88eae4485326425932508d,0x1fbf7701fb88101bc180d60c1690a0b2870984386ba24459162278b1528b,0x6cd5ab76cd1c3766e9cb274e98bb74b5dbb58f1da778f123d7889f3c3ef9e9d7cf8b0d,0x60bd63260ad93152c992866c93b36691a3346d1a1f6ad0e89,0x3400b1c00302],
#[0x4487062c4811a33f8f1de4890ee4c9752a537972d94c96be64c59366229b34e8c,0x1060bf8505f4384f624379162bb8d15cc68ce23c66b1e3b4912194990be4c95b2a4aa952938e,0x3f7efa04077060ba8505bc386d624369122338b119458ac2346571e3238f1cf0c,0x7cf5e3f7eee03f75020398301bc182da141670e1b2890d84488ba2c5571a29f8d18b8d,0xedd3a76edcbc78d5f3c68f9f337efd9407eb20405706027830520a,0x3260bd9315acd92c68cd5b468a5ab450d5aa66cd52b76a8dbb642ddb9f70dce0c,0x119f429109f4a84ea54471323369d19a4e90c07],
#[0x7ef9dbf7eea03f6f020368301ac182d2141610e12f870d6c486b224457162278b1518d,0x3a74e5dba70eddb778eda3d78cdf3e64fdf307efd7c07ea20404b0601f8304b0c,0xe9c3774e5b3a74d5dba68eddb378ed83d78b5f3d58fdf2b7efd48a,0xcd93168cd83568b5b3558ddbab70dd4b9709dd384ae9ca374e908a],
#[0xd5ab36edd9386ec1cb85ee9c2e74e56ba74b1dba56edda978ecd8a,0x19b264d19b16ad17b56ab5bb658e1bab72e14ba709dd394ce9d2476e8e0b,0x2b4ea95a852ad4a858ad3ac58916ac44b961f5eb0eaf5a7182d34c171760bc78c],
#[0x56a552b54a55ab50b15a758b12ad589172c44bd6215eb4fb05c7582f36c579162c060d],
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
    (cut k=k+1 ∨ value k (cut k-1) (k-2) (k-1) < 891988650) ∧
    (stop k=120 ∨ 893386752 ≤ value k (stop k) 0 1)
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

private theorem complete (q : ℕ) (lo : 891988650≤q) (hi : q<893386752) (yes : ordered q) : q∈emitted := by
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
    891988650 ≤ q ∧ q < 893386752 ∧ ordered q := by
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
  let offset := value - 891988650
  (state.1 ||| 2 ^ offset, if state.1.testBit offset then state.2 else state.2 + 1)

private def tracks (state : ℕ × ℕ) (s : Finset ℕ) : Prop :=
  (∀ q, q ∈ s ↔ 891988650 ≤ q ∧ state.1.testBit (q - 891988650) = true) ∧
    state.2 = s.card

private theorem tracks_empty : tracks (0, 0) ∅ := by
  constructor <;> simp

private theorem tracks_push (state : ℕ × ℕ) (s : Finset ℕ) (value : ℕ)
    (valid : tracks state s) (lo : 891988650 ≤ value) : tracks (pushBit state value) (insert value s) := by
  constructor
  · intro q
    change q ∈ insert value s ↔ 891988650 ≤ q ∧
      (state.1 ||| 2 ^ (value - 891988650)).testBit (q - 891988650) = true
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
    · have bit : state.1.testBit (value - 891988650) = false := by
        cases test : state.1.testBit (value - 891988650) with
        | false => rfl
        | true => exact (seen ((valid.1 value).mpr ⟨lo, test⟩)).elim
      simp [pushBit, bit, valid.2, Finset.card_insert_of_notMem seen]

private theorem tracks_fold (xs : List ℕ) (state : ℕ × ℕ) (s : Finset ℕ)
    (valid : tracks state s) (bounded : ∀ q ∈ xs, 891988650 ≤ q) :
    tracks (xs.foldl pushBit state) (xs.toFinset ∪ s) := by
  induction xs generalizing state s with
  | nil => simpa using valid
  | cons x xs ih =>
    have low := bounded x (by simp)
    have tail : ∀ q ∈ xs, 891988650 ≤ q := fun q h => bounded q (List.mem_cons_of_mem x h)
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
private def points := lowPoints ++ ([892792731,892600937] : List ℕ)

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

private def support (q : ℕ) : Prop := ordered q ∨ q ∈ ([891149205,889909734,892792731,890510358,891862655,890523293,892600937,890167858,891572676] : List ℕ)

private theorem highInSlice (q : ℕ) : q ∈ ([892792731,892600937] : List ℕ) ↔ 891988650 ≤ q ∧ q<893386752 ∧ q ∈ ([891149205,889909734,892792731,890510358,891862655,890523293,892600937,890167858,891572676] : List ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    omega
  · intro h
    omega

private theorem law (q : ℕ) : q∈points ↔ 891988650 ≤ q ∧ q<891988650+1398102 ∧ support q := by
  have memberships : q∈lowPoints ↔ (891988650 ≤ q ∧ q<893386752 ∧ ordered q) := by
    rw [← emissionsEq]
    exact ⟨sound q,fun h => complete q h.1 h.2.1 h.2.2⟩
  change _ ↔ 891988650 ≤ q ∧ q<893386752 ∧ support q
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
private def state60 : ℕ × ℕ := eval% (([892792731,892600937] : List ℕ)).foldl pushBit state59
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state60Eq : (([892792731,892600937] : List ℕ)).foldl pushBit state59 = state60 := by decide +kernel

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
private theorem finalCount : state60.2 = 7628 := by decide +kernel

private theorem distinct : points.toFinset.card = 7628 := by
  have bounded : ∀ q ∈ points, 891988650 ≤ q := fun q h => ((law q).mp h).1
  have certificate := tracks_fold points state0 ∅ tracks_empty bounded
  rw [foldPoints, Finset.union_empty] at certificate
  exact certificate.2.symm.trans finalCount

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3
  have computed := relative_count support points 891988650 1398102 7628 1390474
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
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 891988650 + offset at total
    rw [← weight_eq i (by omega),← weight_eq j (by omega),← weight_eq k (by omega),← weight_eq l cap] at total
    exact total
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 891988650 + offset
    rw [weight_eq i (by omega),weight_eq j (by omega),weight_eq k (by omega),weight_eq l cap] at total
    exact total

end Grid85
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := Grid85.answer
