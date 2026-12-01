import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
  decide (i < j ∧ 893386752 ≤ value k l i j ∧ value k l i j < 894784853)

private def emitGrid (k l a b left right : ℕ) : List ℕ :=
  if left=right then [] else
  (indices a b).flatMap fun i =>
    ((indices left right).filter (validPoint k l i)).map (value k l i)

private theorem grid_iff (k l a b left right q : ℕ) :
    q ∈ emitGrid k l a b left right ↔
      ∃ i j : ℕ, a ≤ i ∧ i < b ∧ left ≤ j ∧ j < right ∧ i < j ∧
        893386752 ≤ q ∧ q < 894784853 ∧ value k l i j=q := by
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
    (leftL code=0 ∨ value k l (endK code-1) (leftL code-1) < 893386752) ∧
    (rightL code=k ∨ 894784853 ≤ value k l a (rightL code))

private instance (k l a code : ℕ) : Decidable (spanOK k l a code) := by
  unfold spanOK
  infer_instance

private def runsOK (k l : ℕ) : List ℕ → ℕ → Bool
  | [], a => decide (k ≤ a+1 ∨ 894784853 ≤ value k l a (a+1))
  | x::rest, a => decide (spanOK k l a x) && runsOK k l rest (endK x)

private def emitRuns (k l : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::rest, a => emitGrid k l a (endK x) (leftL x) (rightL x) ++ emitRuns k l rest (endK x)

private theorem runs_complete (k l : ℕ) (xs : List ℕ) (a i j : ℕ)
    (valid : runsOK k l xs a=true) (lo : a ≤ i) (ij : i < j) (jk : j < k) (cap : k < 120)
    (inLeft : 893386752 ≤ value k l i j) (inRight : value k l i j < 894784853) :
    value k l i j ∈ emitRuns k l xs a := by
  induction xs generalizing a with
  | nil =>
      have last : k ≤ a+1 ∨ 894784853 ≤ value k l a (a+1) := of_decide_eq_true valid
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
    ∃ i j : ℕ, i<j ∧ j<k ∧ 893386752 ≤ q ∧ q < 894784853 ∧ value k l i j=q := by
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

private def limitCodes : Array ℕ := #[0,0,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15480,15479,15479,15479,15479,15479,15479,15479,15478,15478,15478,15350,15350,15350,15350,15350,15350,15350,15350,15349,15348,15220,15220,15219,15218,15218,15217,15216,15216,15216,15215,15215,15215,15086,15084,14955,14954,14953,14823,14823,14822,14820,14691,14690,14560,14432,14432,14430,14298,14299,14300,14301,14302,13919,13920,13665,13538,13283,13284,13157,13158,13287,13416,13545,13674,13803,13932,14061,14190,14319,14448,14577,14706,14835,14964,15093,15222,15351,0]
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
#[0xa94a954a9382],
#[0x2b4e9d5a84cad4a556ad204],
#[0x4e913274a954a748ad3a256a10ab527d5aa3cad59d58acd89],
#[0x9d2254e952294e8952742ad39f56a0f2b52755aa36ad59858ac98a],
#[0x991254e912274a894a742a939f569cf2b50715a936ad51656ac90a],
#[0x4a89226448d3a4449d2a05098fa94e755a736ad41556a4709],
#[0x487d12542853233e9d21d4e94da84a5942628a5312529c689],
#[0xc583062c5682,0x90fa14a84fa54479323389d21b4e94a86],
#[0x305ab982f5ac98ac64c9584,0x1f2a74f983884d9b4270c22385d11d2a88f11467c608],
#[0xbd62d60bd63262ad93254cd92766cd286,0xd8034700143a00883],
#[0x5eb56305ead8b054c982964c93b364919b340d199f68d0c09],
#[0x17ac56bd6aa60b54b05ca18b04ec982564c51b264899b23ecd99568cc60b],
#[0x5ab15ae58a97ad52c17a762c12b2609193144c992066c8d89],
#[0x162b56b16295ab13ae58997ad4ac172360bd131607d9303ac989864c860b],
#[0x2b54a95ab52b15a858b132d589572c46bd6225eb50b05c7d82f38c579762c0a8c],
#[0xad42a56a54ab54a162b4eb16245ab11ae58857ad3ec171b60bcb0a],
#[0x9d22650952a94e9152746ad3a256a10ab52815aa3ead59d58acd8a],
#[0x1f2c74f983884d9b4470c223a5911e248cf0f467c688],
#[0x1dbb74f1db778f1b03,0xc8030680173600a83],
#[0xf1dbb7af5d02,0x3b76e9e3b6cf5e357af5a04,0x2c0091800382],
#[0x1f3c74f9eb97cf9c03,0xedd3976edc3c76d5ebc68f9eb37cf9906],
#[0xeddba78edb3d78d5f3d68fdf337efd906,0xe9c3774e5b3a74d5dba68eddb378ed83d78b5f3d58fdf2b7efd48a],
#[0x1fbe7cfdfbd8101d83,0xe9d3976edbbc76d1e3c66f9eb27cf98bf7cc1fbf5f01fa7810128a,0x6ed9b386ed5d3968e9d3376e993b76c1e3b58f5e2b7cf143e7a9df3e4afdf247efd00d],
#[0x1060408305f82,0xf5e3c7efddc07eea04071060378305a86,0x72e1bba74d5dba66eddb278ed7be78b1f3e56fdf2a7efd389,0x6ad1a366acdc3764e5c3074e57ba74b5dbb56f1d9f78f0c89],
#[0x10a0bf8509f02,0xfdfbb80fdc4080de0c16b0a0b28509806,0x70ddbba70d5d3a68eddb278f163e7aadf3e50fdf277efd209,0xd5a336ed99376ec5c3760e5c2f74e16ba74b1dba56edda778ecc0a],
#[0x870e081,0x4182fe1417b0e13c870dd84,0x7cf9dbf7eea03f6d020358301a4182ce1415f0e12d870d609,0x6eddab970d1d3966e9d3276e983b76bde3b56f1e297af13be7a95f3e44fdf217efcd8d,0x6ad19366ac1bb55eddb2e6edd6b970b1d3a56edd2576ed109],
#[0x8912081,0x10e1c08911f82,0x4080fe0c17d121bb8911d04,0x78eddbe7ae9f3e72fdf387efdbc080ce0c065060b085055c384a61c34f121a48910f8d,0x1ab568ddab370dd93970c5d3960e9d2f76e963b76ade3b44f1e1d7af0d8b,0x19b262d19af68d16b66ab1bb656ddbaa70dd4397095d3848e9ca274e8f8b],
#[0x21c283121c08b15f83,0x830604486fe2447d1623c8b15d85,0x3f7efa03f7b0203c8305dc384ea1c371122378b15a08,0x1dbb74f1db87af1bbe7cd5fbe68fdfb380fd7c080b20c057060aa8504e0b,0x1a3364d1a316ad18366abdbb55ae1bac74e15ba72a5d3a4eedd2276ece8b,0x305abd82e5cc17ad64c963364ad9b352d19a86ad12b56a85b353edda9d6ed8c8c],
#[0x4283022447f162be8d19d84,0x1060bf8709f4486f22c5771a2b98d19c06,0x3f7efa04077060ba8505bc384da1c36b121b489119c588ca2c5611a2ac8d1958c,0x1d3a72edd3876edbbc76d1ebc66fdf327efd8407eaa0404f060228304e8b,0x193062c993066c97b366b5ab458d5aab6cd55376aa5bb64eddba670dd2b97085d383ee9c9b74e898f,0x5ab162f5aad82d54c17a964c13b264919b242cd99b68ccc09],
#[0x11a3458f1e202,0x4183021c37f121be8911ec58aee346751e3388f1db88,0x4180fe0c17d121bb8b11d458ae23456b1a3348f1d908,0xf9f3c7efddc080ea0c071060b78505a4384ce1c365121b1891184588b22c5571a2a38d18f8e,0x3970e1d3a6eedd3576eda3c76c9e3c60f5e2f7cf173e7ab5fbe58fdfab80fce0c,0x17ad5cc172d64c163264ad9b254d19a768d1235688dab53ed9a9c6ed4c0b,0x15a854ad4a956a942c569d62c4ab56235cb10af5a7d82d38c171b60bcc0b],
#[0x2346891e3c39122083,0x1060bf8505f4384f61c379162bb8d15cc68ce23c66b1e3b4912190a,0x101fbf8101f4180f60c1790e13b8911d4588de2c56d1a2b38d199478cbe3c75b223ab912138e,0x1fbf7701fb88101bc180d60c1690a0b2870984386be24459162288b1530b,0x1c376ee9cb574e9a3b74cddbb64f1dad7af163e7aadf3e52fdf277efd28b,0xb562c60b95b05ea98b050c982764c533264959b244cd99d68cce0a,0x274a994a74aa93a4569d1ab52895ab3eb159d58b0708],
#[0x8b162468d0e3c783224409325f85,0x4180fe0c17d121bb8b11d458ae23456b1a3348f199478ec6448592642a932538c,0x1fbf7d01fbc8305dc282e61c2710e1b7890db4488d62c467162b28d157c68cb23c6551e3a7911ce0f,0x3c78edfbe74fdfb880fda4080ce0c1650a0ac87095c386a62434f122238b1060c,0x6cd5ab76cd1c3766e9cb274e98bb74b9dbb58f1da778f123d7889f3c3ef9e9d7cf8b0d,0x15a954ad52956ad42c569d62c4ab56235cb10af58817ad3ec169d60bcd8b,0x426cfa1387911d3a88f1c487cda440612212c950944a88609],
#[0x1264c8952a382,0x44890e2c4851a3418f1a04890fe4c87d264bd9529d88,0x3f7efa03f79060bb8505d4384e61c371121b78911ac588d22c5671a2af8d196c78cae3c7532239f9120c10,0x7cf1ebe7cf1fbf770203a8301c4182de141690e133890d94488c22c5591a2a48d18f8d,0x1dbb74f1e377af1b3e7ad5fbe68fdfb380fd74080b20c057060a98504d8b,0x3468c9ab462d5ab06cd57b76ab9bb65ae1bac74e15ba72a9d3a50edd2376ecf8c,0x90fa14a84fa54479323389d21b4e94a86],
#[0x972e481,0x12a548972e302,0x24c98f2a546972e283,0x1121c28b160c68b023c77f223be9121eca92ee54a752e537972da8a,0x3f7efa04077060ba8505bc386d624369122338b119458ac2346571e3238f1cf8c,0x1fbf7701fb88101bc180d60c1690a0b2870984386be24459162288b1528b,0xedd3976edc3c78d1f3c66fdf327efd8407eae0404f060238304f8a,0x64c98b364c19b35ed19ae6ad16376aadbb652ddba870dd3b97091d3844e9ca074e8e8d,0xd00326c0183800903],
#[0x1325cb9932502,0x254a932e5489932383,0x49931e54a8d2e5c59932204,0x932234a95165ca872e5c29932085,0x43870624481162bf8d19f488eee4c875264b99525b4a94d65ca652e5b0993160c,0x1fbf7701fb88101bc180d60c1690a0b2870984386be24459162288b1528b,0x1ebc74f9f387ef9bbf7eda040650602f83056c2829e1c24b0e1a2890ce8b,0x1c376ee5c3674e5aba74d1dba66eddb278ed6bd78b1f3e56fdf297efd38b,0xc16ac62c15b260a993150c992766c92b36689a3342d1a1b6ad0d0a],
#[0x9b36581,0x25cb95326499b36383,0x1264c8952a3cc971664c89366429b36086,0x1223c693262ca951264b83326409b35f86,0x478f164c889264c3952a0cb950264c7f3663c9b35d88,0x1060c0870dfc486fa2447b162bb8d19d478ce23c76f22434932594a92b654a592e521972cd8e,0x1dbb74f1db87cf5bbf7cd5fbf6901fb081017c180b20c1570a0a18708e0b,0x3a74e5dba6eeddb678ed9be78c9f3d62f9f307ef97bf7eb603f4b020228300b0c,0x68d19b66ac9bb562ddbb070dd7ba72b1d3a56edd2776ed289,0x9d1a64e912a74a914a646a53a2569d0ab527d5aa38ad59b58acc0a],
#[0x1366cc9d3a502,0x26cc97366ca9d3a483,0x1325c9993244d991e6cd8d3a6c59d3a206,0x1264c7952a34b971664c89366c19d39f86,0x11e3c693222c9931254a872e5c1993204d98fe6cd7d3a6bb9d39d0a,0x8f1e2c891124c887264c2952a0cc98fe6cd773a6b79d39b09,0x10a0bf870df4488f22c5771a2ba8d19cc78cde3c76b223b3912194990c64c9612a4ab952950e,0x1dbb74f1db778f1b3e7ad5fbe68fdfb380fd6c080b20c057060a7850470b,0x3a70e1d3a6eedd3576eda3c76c9ebc60f9e2f7cf573f7cb1fbf5701f9f8100a0c,0x3468c9ab462d5ab06cd57b76ab9bb65ae1bac74e15ba72a9d3a50edd2376ecf8c,0x90fa34a8512544853a43e9d29c5094da84c694a630a5396549c50a],
#[0x9f3e681,0x26cd993e74b9f3e503,0x4c992e6cd953a6c89f3e384,0x993254d99266cd913e7469f3e285,0x2549932a548972a3cc991a6cd893e7419f3e007,0x488f1a4c98b2a544992e0cc99026cd7f3e73b9f3dd08,0x468d163c789223c293260ca95025cb7f325bd9931e4d9aea74d693a7339f3d90c,0x458b12346871e3c1912204a94fe64b773263a9b31bcd9ad674d5b3e72c9f3d58c,0x101fbe8101ec182ee1c375121b88911bc588d62c5691a2b28d198478eb24474f224239320d8e,0x1c376ee9cb574e9a3b74cddbb64f1dad7af163e7aadf3e52fdf277efd28b,0xd5a346cd59b86ec9cb860e9c2f74e573a74b5dbb56f1d9f78f0a8a,0x305cb193056c98a964c93b36499a3344d1a1d6ad0d88],
#[0x13e7cda142602,0x4d9b3274d973e7caa142404,0x1325cb993254d9b267ce8f3e7c6a142206,0x13264a9b3644e9b1a7cf8b427c2a142086,0x952644a951e5cb8d326459b3224d9b0e74d833e7c0a141e09,0x23c78d26445932624a950e5cb83326409b31fcd9afa74d773e7baa14190b,0x11a3448f1e1c991064c9812a53f9729f4b96f664c773663a9b35cce9cca7ce613e7afa13cd8e,0x1162c48d161478f0644781264bf9525f4a94f65cb773263a9b31acd9ad274e573e7289f3d30e,0x1fbf7d01fbc8305dc282ea1c371121b78911ac588d22c5671a2af8d196c78cae3c7512239f9120b0f,0x6ed5b386ed5cb868e9d3376e993b76c1e3b56f1e2a7af14be7a9df3e48fdf227efce8d,0x3466cdb3564ddb3070dd7ba72b1d3a56edd2776ed288,0x17ac56bd6aa60b54b05ca18b04ec982564c51b264899b23ecd99468cc28b],
#[0x14684fa346702,0x274d9b3e7cca346503,0x13664c9b365ce9b2a7cf93427c7a346306,0x1325ca99324cd99226cd8f3e7c5a346086,0x25cb93326489b3634f9d127cf8742840a345f87,0x49931e54a8d2e5c5993224d9b067cf7f4683aa345c88,0x23c78b223c493221c9930a54a833263f9b35dce9ade74e6d3e7359f3da509eae8505546827a34528f,0x1162c48d161478f0644781264bf9525f4a94f65cb773263a9b35a4e9aae74e553e7279f3d28e,0x89121c58b0634681223bf9121f4992f254a772e538972dbcc96d664c693662f9b3568d,0x7cf5ebf7cf1fbf770203a8301c4182de141690e133890d94488c22c5591a2a58d1908d,0x3568cdbb564ddbb070dd7b970b5d3a58edd2976ed388,0x64c18b264c19b25cd19ac6ad15b56aa9b3552ddb276edd2b86e91cb83ee9c1b74e4b0d,0x284a994a74aad3a456a11ab52895aa42b159f58b0a08],
#[0x1468d0a54a782,0x146850a54a782,0x284f9d4a8cda54a603,0x9f3a64f9f2e84f95468c9a54a385,0x13264b9b3654e9b267cf91468c5a54a186,0x1325c9993244d991e6cd8d3a6c59f3e2509f068d1814a8bfa549f0a,0x952a4cb952264c8f366c59d361ce9d0a7cf83468bfa549d89,0x91223c9931a54a8b2e544972e1cc970a64c83366c09d35f4f9cf27cf77427b8a141bd1a0da8d16b4a8b1a549811,0x23458b1e3448f1e1c99306549812e53f972df4c96f264c77366ba9d359cf9cca7cf63427a1a140d8f,0x44890e2c4851a2c18d1a04890fe4c87d264bd9529dcb94ea5cb71325b79931acd98c66cd613a69f9d38d10,0x10e14289120c58b023467f1e3be9325dca92ea54a712e534972d9cc96ca64c61366299b3538e,0x7ef9dbf7eea03f6f020368301ac182d2141610e12f870d6c486b224457162278b1518d,0x3364c9a3360d1a2e6ad16b76ab1bb756e1baa72e13ba7095d3948e9d2276e898c,0x5eb56b160b193256cd92768cd2b46885ab440d5a9b6cd4a09,0x22387d11d3c8cf1d467ce24406d22134950974a88a08],
#[0x14a951a74e802,0x14a94fa74e682,0x1468cfa74e682,0x9f3e751a136951994a94ba74e505,0x26cd993e7caa13e451a31e9518d4e945a74e207,0x4c992a6cd933a6c79f3e350a1128d1874a941a74df88,0x12a549992e3cc991a6cd8b3a6c29f3e0d1a0fe8d17d4a93ba74dd0a,0x952644a951e5cb8d326459b3224d9b0e7ce813e7bfa13de51a2ee951754a938a74da8d,0x23c78d26445932624a950e5cb83326409b31fcd9afa74d773e7baa141951a0c28d15f4a8a7a54920f,0x1162c48d161478f0644781264bf9529f4b96ee64c75366359b35a4e9ab274e573e7299f3d38e,0x1122418b160468cfe3c67d1e3bd9321dc992ea549732a538972d9cc96c664c61366279b3520e,0x4387022c57f1a2bc8f1ddc88eea44873264b79525a4a94ce5cb59325a9993138c,0x78edd3c78e5f3c70fdf377efdac07eca040610602e8305642829e1c2470e19f890c98d,0x5eb56b160b193256cd92768cd2b46885ab440d5a9a6cd4989,0xad3aa56a54ac569d62c48b56225cb102f587d7ad3cc171b60bca8a],
#[0x14e9d1a952782,0x28d1a14e9cfa952683,0xa1427d1a13a9529b4e9cca952585,0x4f9f3a8d19b4e9cca952504,0x27cf9b4684ba546553a5269d391529c7a952307,0x4c992e6cd953a6c99f3e451a316952874e9c1a951f88,0x992e4cc99226cc8f366c69d362cf9f1284f8346840a545fd2a4fa9d2794e9bba951d0d,0x12644895263ca951a5cb8b326449b360cf9efe85077468baa545b52a4d69d365529aba95148e,0x24488f264c6952a2cb95125cb87325c299320cd9b0274d7d3a73d9f3de509ee28d06f468b5a545952a4c29d2594e9aba94c813,0x468d163c789223c293260ca95025cb7f325bd9931e4d98ee6cd753a6b49d399cf9eca84f4942821a340d90,0x21c385162c18f1dfc890f24c9772a53a9729acb96d264b67326329b3558b,0x4183022447f1623d8b15e468cee3c775223b79121b4990d24c9672a4b1952984b94a25cb4d3259d9930710,0x20c17f0a0be8709ec386f22c5771a2b88d19bc78cd63c769223b291218c990be4c9592a4a9952938f,0x1d3970e9d3776edabc78c9f3c60f9eaf7cf973f7cb5fbf5901fa18100d8b,0x274a994a74aa93a4569d1ab50895a942ad59f58ace88,0xc002a680143600883],
#[0xab56981,0x152a53ab56882,0x52a5469d2a152a4fab56684,0x29529f52a4dab56583,0x9f3e751a3369d39952a4aab56405,0x4f9f3a8d09b4a8cca54a5d3a72aa549356a47ab56308,0x4f9f328d1954a8c9a54a453a71ea548b56a43ab56108,0x4c972e64c95366c99f3a3cf9f1a8d089468c3a54a0d3a702a537f52a3eab55d0c,0x12a549972e44c991e6cd8b3a6c39f3a14f9f068d17f4e93ba74dd54a6daa546b56a2cab5558e,0x122447932634a95165cb89325c3993214d9b0274e7d3e73d9f3de509ee68507146837a345b52a2ca952634e9aca94cd92,0x9122349931654a89326419b35fcf9cee7cf75427b4a1419d1a2ca952574e921a74ce0d,0x2345891a343911e0c9910254a7f2e53c9931dcd9ade74d613a72e9f3d60b,0x21c383122408d15fc68cfa3c6792243b9325d4a92de54a6b2e532972d84c96b664c593661f9b34a0f,0x21417f0e13e870dec486f22c5771a2ba8d19c478cda3c76b223b3912194990c24c95f2a4ab952948f,0x20407f0603e8305ec386ee24475162388b15bc68ad2346671e3328f1d8488eb24485726427932528f,0x6eddb3970d5d3968e9d3376e993b76c5e3b58f5e2b7cf14be7aa1f3e4efdf257efd10d,0x1f2a78f983a80d9c4270da2386911d3088f15467ca08],
#[0x156ad3ad5a902,0x54a74ea54a556ad1ad5a784,0xa5468d2a542a549f56acdad5a605,0x1468cfa54a753a736a54995aacaad5a486,0x27cf9d468cda54a653a72ea549556ac7ad5a307,0x9f3a7509f368d1994a94ba74e554a726a549156ac6ad5a289,0x9f3e650a12a8d1934a8c8a74a3d3a71aa548b56ac1ad5a009,0x264c95366c99f3e3509f128d087468c2a5460d2a5029d37f529bda951e55a8eaad5715aab5ad59a0f,0x12a549972e3cc991a6cd8b3e7c1a141fd1a2fa952774e93aa74dcd4a6d2a546756a2aab5538e,0x488f1e4c98d2a545972e1cc99066cc81366bf9d39e4f9eee84f6f46835a345a52a2be9525b4e92aa74d390,0x23c78d26445932624a950e5cb83326409b31fcd9afa74d773e7baa141951a0c28d15f4a8a7a54920f,0x1162c48d161c68d0a3c783224409525fca94fa5cb773263a9b31acd9ad274d593e72b9f3d38e,0x214183121c08b15fc68af6346791e3bb9121d4990e24c96f2a4b495299cb94be5cb59325ab993148f,0x1060bf8505ec384f224477162ba8d15bc68cda3c6691e3b3911d84890be4c9592a4a5952910e,0x10203e8301e4282ee24375122388b11b458ad6346651e32d8f1d6488ea24484b2641f9324c0e,0x6ed5ab86ed1cb866e9d3276e97bb76b5e3b50f1e267af12be7889f3d42f9f1d7ef8d8d],
#[0x2a54a756ad2af5e883,0x53a74aa54a35eb4faf5e704,0x1468d0a74e7d4a936ad5995eb4baf5e506,0xa3427d1a33a9d29b529cca9525d5a92ab55935eb48af5e389,0x13e74e9f3e6d1a332952974e9caa94e4d4a922ad58d5ab45af5e20a,0x13e7cda142651a32e952954e9c9a9523d5ab16b55895eb43af5e10a,0x4d9b327ce973e7caa13e4d1a3229528d4e9c5a94e254a90ead5815eb3faf5df0c,0x12e5ca99324cd9b1e7cf8b468c1a549fd3a6faa547756a35ab55a56aac6b56615eb2daf5d60e,0x49932254a8f2e5c699322cd99126cd873e7409f3dfd09ef28d1774a8b9a549c53a4d69d369529afa951690,0x11e3c693222ca931254a872e5c1993204d9afe74d773e7baa141951a0c68d1614a8a7a54928e,0x11e3c59122249930e54a833263f9b35dce9ae274e6f3e7369f3dad09eb2850574682aa34538e,0x89121c5890a346831e3409121fc990fa4c97b2a53b9729d4b96e664b6f326369b3194d9ac274d453a71c9f38791,0x4183022447f1623d8b15e468cee3c6751e3b9911db4890d64c869264b3952584a94ba5ca4f2e5a4992cc10,0x80fdfc080fa0c07b060bc8709dc486ea24473162378b15b468ace346651e32f8f1d6c88eae4484f264239324f91,0x1fbf7d0603b8305d4384de2436b122348b159468ab2346571e3258f1d10b,0x3466cdb3564ddb3070dd7ba72b1d3a56edd2776ed288],
#[0x162bd4b162982,0x15ebd4b162982,0xa74e954a946ad59f5ab4eb162685,0x2951a34a950a9527d5ab36bd79962bcbb162507,0xa142752a5369d39952a4bab564d6ab22bd78f62bc6b162289,0x9f3e6d1a3329d2954e9c9a952455ab16bd6895ebc3b162089,0x4f9d327cf97468c9a54a3d3a71aa538b52a44ab560d6ab02bd77f62bbeb161e8c,0x1366cc9d365cf9f2a8d091468c7a54a353a716a538752a42ab52056acfebd67d5ebbdb161d8e,0x4c992e6cd953e7c7a13e2d1a312952834e9c0a951fd5a8eead5755aab8ad59bd7acdabd76b62bb2b161890,0x1264c8952a3cb971a64c8b366c39d3a04f9efe8d1774a8b9a549c53a4d69d369529aea95160e,0x11e3c693222ca931254a872e5c1993204d9afe74d773e7baa141951a0c68d1614a8a7a54928e,0x458b12346871e3c1912204a94fe64b773263a9b31b4d9ad674d5b3a72c9f3d58c,0x1162438b161468d063c6812643f9325f4a94ee5cb75326379b3194d9ac674d493a71f9f38d8e,0x4183022447f1623e8b15ec68cee3c775223b79121b4990d64c9692a4b2952984b94aa5cb4f325a09930d10,0x1fbf7d01fbc8305dc282e61c2710e1b7890db4488d62c467162b28d157c68cb23c6551e3a7911ce0f,0x1f3d76fdfba8101ac180ce0c1650a0ae870d64486ae2444f162218b14d8b,0x3b76e9e3b72f5e387cf5bbe7cd9fbf6b01fb1810184182b2141490e11f870cc0c,0x162b56b56275cb12af58917ad46c16a260b90b05e7d8af3ac581c64c0d8b],
#[0x166c58b366b82,0x2c58af66c55b366a03,0x162c57b366a02,0xaf5ab58af56c58a966c53b366905,0xab56a57af4ec57a562c51b366785,0xad569d7af4ac58a366c4eb366685,0x14a951a9527d5ab36bd79962c4bb366386,0x29529f52a4dab565d7ad2abd79362c48b366207,0x13e74e9f3e6d1a332951974e9caa94e4d4a922ad58d5ab45af5e258af0ac588366c3eb365e0e,0x4f9f3285095468c9a546453a51e9d38d52a45ab560d7ad02c587f66c36b365a8c,0x1366cb9f3e4d1a31a952894e943a74e154a706a548156abeaf5ddd8aee2c586f66c26b36510e,0x264c97366ca9f3a44f9f1e8d18b4a8c3a54a153a706a547f56abbad59d57ace6bd77162bb4b16198f,0x264b93326489b323cd9b1a74d8b3e7c4a13e0d1a3029527f4e93ca74ddd4a8eaad46756ab2ad556d6acb2bd6575eba8b15cb13,0x932234a931654a892e543972e14c99066cd7f3a6bc9f3ddd09eda8506b46834a3459d2a2b6952594e927a74d291,0x8d162c68d123c787264c19529fcb96fa64b793263b9b35d4e9ace7ce653e7b0a13ce8d,0x870e14589062c5811e33f8f1df488ef24c9772a53a9729acb96d264c653662b9b3548d,0x10e14189120458afe3457d1a33d911ddc990ea4c9712a535972984b96be64b593262b9b30a0e,0x20407f0603e8305ec386ee24475162388b15bc68ad2346671e3328f1d8488eb24485726427932520f,0x3e7aedfbf7501fb68101ac180d20c1670a0af870d64486ae24453162228b14e8c,0x1d3a72edd3876edbbc76d1f3c66fdf327efd8407eae0404f060228304e8b,0x3970ddd386ce9d3576ed9bc76bdf3d58fdf2b7efd388],
#[0x2c58af66cd4b56a903,0x57af5ac58ab66cd3b56a884,0x56ad56c58a966cd1b56a784,0x156ad3ad5a958af46c58a166ccdb56a606,0x152a53ab56957af46c589f66ccdb56a586,0x1468d0a74e7d4a936ad5995eb4bb162559b11acd98b6acc2b56a08a,0x1468cfa74e6d4a932ad5955ab49af5e458af1ec588d66cc1b569f8a,0x13e7cda13e651a32e951954e9c9a9523d5a916ad5895ab43af5e0d8b102cd9776acb3b56990e,0x1366cc9d3a5cf9f2a84f93468c8a54a353a716a548756ac0af59fd7aefac587766c32b36580e,0x264c97366ca9d3a44f9f1e8d08b468c4a546153a706a547f56abbad55d56ace6bd76f62bb3b16190f,0x13264a9b364ce9b1e7cf8d427c4a3461d2a306952814e9bfa94df54a8f2ad47556ab9ad59ad7acd2bd76762bafb161612,0x254a932e54899323cd9b1674d873a7429f3e0d1a2fe952774e9baa951ad5a8b2ad5575aaa2ad58e0f,0x11e3c691222c99312549872a542972a0cc970264c7f3663e9b35ecf9cea7cf71427b2a141851a0ba8d1594a8a3a548f92,0x1162c48d161478f0644781264bf9529f4b96ee64c75366359b35a4e9ab274e573e72a9f3d38e,0x21c283122408b15fc68afa3467b1e3bb9121d4990e64c9712a4b59529a4b94c25cb5d325ac993158f,0x20c1811223f8b11ec58af2346771e3ba911dbc890d64c869264b395258ca94be5ca4f2e5a5992ce8f,0xfdfbe8305dc282e61c2710e1b7890db4488d62c467162b28d157468cb23c6551e3a7911cd8e,0x3c76e9ebc70f9f377ef9b3f7ed603f650203083016c182b21414b0e121870cd8c,0x72e1bba70d9d3a6aeddb378ed7bc78b5f3d58fdf2b7efd389,0xddab46edd9ba70c9d3a60eddac78ed2bc7885ebc3ef9e1b7cf4c0a],
#[0x58b152cd9a36ad4fb76e684,0x156ad4af5e9d8b14acd99f6ad4db76e606,0xa952955a946ad5a162bcfb162759b332d5a936ed48b76e389,0x54a74aa54a35ebcfb1626d9b32ed59936ad48b76e388,0x51a33e9d39b52a4cab56556ad26bd79162bc7b162359b306d5a7f6ed3cb76dd8c,0x27cf9d4684da546652a52e9d39552a49ab523d5ab1abd78b62bc4b1621d9b2fed5a756ed35b76da0f,0x26cd993e74b9f3e550a1268d1914a946a74e2d4a712a548756ac0af5dfd8aef2c587766cb2b564d8f,0x13264b9b3654f9d227cf8f468c5a5461d2a50a9d38352a3fab55dd6aceabd6735ebb8b161a0e,0x972a54c99266cd8f3a7459f3e250a1068d1814a93fa749ed3a6f2a547556ab3ad557d6acb2bd75762b9eb160891,0x12e549972e44c991e6cc8d366c59d3624f9d0e7cf85468bfa549e53a6eea546f56a2fab556d6aa9eb564b5eb1faf5cd12,0x93263ca951a5cb8b326449b360cf9efe84f77468baa549a53a4ca9d361529a7a95128d,0x8d1a2478d0a44883264c09529fcb94f264c77366389b35bce9ac274e5f3e72d9f3d60d,0x224483162c08d19fc78cfa3c77b2643b9325d4a92e254a6f2e533972d94c96c264c5f366279b3518f,0x1060bf8505ec384f22c477162ba8d19bc78cd23c767223b2912184990b64c9592a4a7952918e,0x407efe0407d0603d8305e4384ee24475162378b15b468ace346651e32f8f1d6c88eae4484f264239324f90,0x7cf1dbf7eea03f6b0203483019c182ca1415b0e12c870d5c486a62444f1621f8b1498d,0xe1bb772e1b3a74d5dba66eddb278ed73d78b1f3e56fdf297efd38a,0x1a3364d5a306ad57366ab5bb758e5c2b74e14ba729dd3a4cedd1f76ecc0b,0x305ebd8af5cc982d64c963466adab44ed5aa46cd51376a85bb63cddb9b70dc98c],
#[0xab569d7af4ac58a366c4eb3666dab532ddb9772dc9b972409,0x29d3a552a51ad5a7d7ad3ac589b66ccab56645ab51eddb8d72dc3b97210b,0x14e952a94e8d4a942ad59f62c4db36655ab31ed5a8d6edc5b97208a,0x9f3e751a3369d39952a4aab56456ad1ebd78d62c45b36605ab4eeddb7572db0b97170d,0x27cf9b4684ca3465d2a52a9d39352a47ab562d6ad12bd78762c41b365ddab2d6d5a696ed30b76d78f,0x1366cc9f3a54f9f268508f468c6a54a2d3a712a548356abfad59e57aeeec587566c2bb36548e,0x264c95366c99d363cf9f1a84f8946843a346152a306952814e9bfa94df54a8f2ad47556ab9ad55ad6acd2bd76762baeb161613,0x4a95265cb91326479b362ce9b0e7ce853e7c1a345fd3a4ee9d375529b6a951ad5a8b2ad5575aaa3ad58f90,0x4a932654a912e547993234d9b127ce833e7c0a13df50a0f68d1794a93aa749c53a6dea546556a24ab54f90,0x24c88d2a545972a1cb970a64c83366bf9d35e4f9eee84f6d42835a345a52a2be952594e928a74d30f,0x22c5871a3418f1e04992fe549792a53b972dd4c96e264c6f366339b3594e9a9e74e493e7219f3cd8f,0x10e1408b15fc68af23c777223ba9121c4990de4c96b2a4b3952994b94b25cb57325a7993120e,0x10203e8301e4282ee24375122388b11b458ad6346651e32d8f1d6488ea24484d2641f9324d0e,0x3f7efa0c077060ba8709bc386d624469162328b158c68ab2346571e3258f1d08c,0x3b76e9e3b70f5e377cf5b3f7cd5fbf6901fb081016c180b20c1570a09f8708d0c,0x1ab568ddab370dd93970c5d3960e9d2f76e963b76ade3b44f1e1d7af0d8b,0x60b97b05eb98b05ac992c66c95b466a5a344ed5a256ad51366a85bb53eddb1b6edca8d,0x58b15ad58a57ad4ec172560bd231608993042c989d64c8d89],
#[0x53a5469d3a152a4faf5a6d8b132cd9916ad45b76a25bb70ee5c7f76e3ebb75e8c,0x2952a352a4fab566d7af32c589766cc7b56a25bb50addb8372e3fbb75d8b,0x4f9f368d1994e9caa952455a91ab558b5ebc4b1620d9b2f2d596f6ad36b76d90c,0x13e7cca342551a326951914e947a74e354a916b55835eb40b161fd9b0decd96b6acabb56950e,0x99325cd9b2a7cf8f427c5a346252a5069d38152a3fab55dd6aae2bd66f5ebb5b16190d,0x972e4cc99226cd8d3e7449f3e1d1a1028d17f4a93ea74ddd4a6eaa547156a32ab55856aab2b56575eb27af5d211,0x1264c8952a3cc99166cc85366c19f3dfd1a0ee8d1754a8b7a549b53a4ce9d365529aca95158e,0x1264c7952634a95165cb89326439b360ce9cfe7ce7d3e7bda141d51a0e28d16f4a8b3a549953a4be9d35b529a2a950e92,0x8f1e2c891124c9872a5419931fcd9aee74d713a7379f39b4f9ed684f594682ba34538d,0x224483162408d19fc78cf63c7792643b9325d4a92e254a6f2e533972d94c96c264c5d366259b3508f,0x8305fc282f61c2791223b8b15d468cde3c6691e3b3911d8c890c24c9592a4a6952918d,0xf9f3c7efddc080ea0c071060b78505a4384ce1c365121b1891184588b22c5571a2a38d18f8e,0x1f3d76fdfba8101ac180ce0c1650a0ae870d64486ae2444f162218b14d8b,0xe9c3774e5b3a74d5dba68eddb378ed83d78b5f3d58fdf2b7efd48a,0x3260c19315ec992e68cd63568adb354eddaa66ed92376e89c3742e5c1b74e068c,0x2b4e9d5a84cad4a556ad22c568d62c3eb561b5cb0988,0xf983c80d9d426ce223a6d11e308cf97487c907],
#[0x509f3e8d09d4a94da74e654a92ead5935ab48af5e3d8b11acd9836ad3eb76dddcb6cee5c6576e2cbb75590,0x4d9b327cf95427c8a3463d2a31a9d28b4e9c4a94e154a906b557f5ab3eaf59ed7aef2c587766c2fb365610,0x4c992e6cd953a6c89f3e3d0a1168d1894e941a74e054a8fead5775aab9ad59c57acdebd76d62bb3b161910,0x952a4cb971e64c8d366459b3624f9f0684f7f4683ea345e52a2ee952754e939a74dc54a6cea546556a27ab55211,0x24488f264c6952a2cb95125cb87325c299320cd9b0274d7d3a73d9f39e4f9eee84f7146837a345ad2a2ca952614e92ca74d593,0x23c68b223c491221c9910a54a83325bf9931f4d9aee74d6f3e7359f3da509eae8505346827a34518f,0x11a2c58d1a2478f0e4c9832a53f9729f4b96f664b793263b9b35d4e9cca7ce633e7b0a13cd8e,0x1121c28b160c68b023c77f223bd9121e4992ee54a752e536972dacc96d264c673662c9b3558e,0x203f7f0203e8301ec182f21c2771223a8b15bc68ace346651e3308f1d6c88eae44851264249324f8f,0x7cf9dbf7eea03f6f020358301a4182ce1415f0e12d870d64486ae24455162248b14f8d,0x1d3870e9d3776e9abb76d1e3b64f5e307cf173e7ab5fbe58fdfab80fce8b,0x6eddab970d1d3966e9d3276e983b76bde3b56f1e287af13be7a95f3e44fdf207efcd8d,0x5eb56b160b193256cd92868cd2b46889ab442d5a9b6cd4a89],
#[0x4d9b3274e953e7c9a1423d1a31a9528b4e944a74e1d4a906ad57f5aabcaf5ddd8aeeac587366c2bb365390,0x993254d9b2674d8f3e7c6a142251a30e952834e9bfa94df54a8f6ad5755aab6ad59ad7acd2bd76762bafb161691,0x4a932254a8f2e5c699322cd99126cd873e7409f3dfd09ef28d1774a8baa549c53a6d6a536152a2eab50a10,0x9122349931654a892e54299320cd9afe7cf77427b5a141a51a2ce952594e925a74d10d,0x11a3458f1a2478f0e4c9832a4c09729fcb96fa64c79366ba9d359cf9cca7cf63427a1a140e0e,0x22c5891a343911e0c9910254a7f3263b9b31bcd9ada74d5f3e72c9f3d58b,0x224483162c08d19fc78cfa3c77b2643b9325d4a92e254a6f2e533972d94c96c264c5f366279b3518f,0x3f7efa03f79060bb8505d4384e61c371121b78911b4588d22c5671a2b08d197478cae3c755223a19120d90,0x78eddbe7ae9f3e72fdf387efdbc07ece0c065060b085055c384a61c34f121a38910f8d,0x70ddb3970d5d3a68eddb278ed63e78adf3d52fdf277efd189,0x1ab468ddab370dd93a70c1d395ee9d2e76e963b76ade3b42f1e1b7af0b8b,0xb562b5cb152f58a57ad50c17a762bd2b2609193142c991f66c8d8a],
#[0x912234a931654a892e54299320cd9afe7cf77427b5a341a51a2ce952594e926a74d18d,0x1162c48d161478f0644781264bf9529f4b96ee64c75366359b35a4e9ab274e573e7299f3d38e,0x890e0c589023467f1e3bc9121dc992ea5496f2a536972d94c96be64c59366229b34e8d,0x4182fe1417d0e13d870de4588ee2c5751a2b88d19bc78cd63c769223b291218c990ba4c9592a4a89529310,0x20407f0603e8305ec386ee24475162388b15bc68ad2346671e3328f1d8488eb24485726427932528f,0x7af1e3f7eee03f73020388301b4182d61c2650e1b0890d74488b22c457162a78d14b0d,0x6ed9ab86ed1cb866e9d3276e983b76b5e3b52f1e277af12be788df3d44f9f1f7ef8e0d,0x2f58b982d5ac982c64c95b364a59b34ed19a668d11b56889ab53ad9a9b6ed490c,0x1b0068e002a740143a1871d1634e8c187468b3a38308],
#[0x224483162c08d19fc78cfa3c7792643b9325d4a92e254a6f2e533972d94c96c264c5f366259b3510f,0x21417f0e13e870dec488f22c5771a2ba8d19cc78cde3c76b223b3912194990c24c95f2a4ab952950f,0x3f7efa0c077060ba8505c4384de2436b122348b159468ab2346571e3268f1d18c,0x7cf9e3f7eee04075060388305bc282d21c267121b2891184588b22c5571a2a48d18f8d,0x76edd3c76ddebc6af9f347ef99bf7eca04059060298305389,0x64c183264bd9b25ad19ac6ad15b56aa1bb54eddb256edd1b86e85c3838e5c1b74e0a8d,0x24428d2a244991a14e90fa74a754a636a539a549ca08],
#[0x1fbf7701fb88101bc182d6141650e130870d7c486b624459162298b1538b,0x1dba72eddb878edabc78d1f3d66fdf327efd8407eae04051060238304f8b,0x1cb870e9d3776e9abb76d1e3b62f1e307af17be7ab5fbe58fdfab80fcd8b,0x19b264d19b168d183568bdab55addb2c70dd5b970a5d394ee9d2576e8e0b],
#[0x1ab468ddab370dd93a70c1d395ee9d2e76e963b76ade3b42f1e1b7af0b0b,0x68cd93468c5ab460d5aaf6cd57376ab5c3758e5c2b74e153a72a5d3a4eedd2176ece0d,0x15ab54b15a958b13ad589572c48bd6a260b8fb05e758af36c581a64c0a8b],
#[0xb15ab5ab13ae58957ad48c172260bd0b15e798b03ac981b64c488a],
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
    (cut k=k+1 ∨ value k (cut k-1) (k-2) (k-1) < 893386752) ∧
    (stop k=120 ∨ 894784853 ≤ value k (stop k) 0 1)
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

private theorem complete (q : ℕ) (lo : 893386752≤q) (hi : q<894784853) (yes : ordered q) : q∈emitted := by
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
    893386752 ≤ q ∧ q < 894784853 ∧ ordered q := by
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
  let offset := value - 893386752
  (state.1 ||| 2 ^ offset, if state.1.testBit offset then state.2 else state.2 + 1)

private def tracks (state : ℕ × ℕ) (s : Finset ℕ) : Prop :=
  (∀ q, q ∈ s ↔ 893386752 ≤ q ∧ state.1.testBit (q - 893386752) = true) ∧
    state.2 = s.card

private theorem tracks_empty : tracks (0, 0) ∅ := by
  constructor <;> simp

private theorem tracks_push (state : ℕ × ℕ) (s : Finset ℕ) (value : ℕ)
    (valid : tracks state s) (lo : 893386752 ≤ value) : tracks (pushBit state value) (insert value s) := by
  constructor
  · intro q
    change q ∈ insert value s ↔ 893386752 ≤ q ∧
      (state.1 ||| 2 ^ (value - 893386752)).testBit (q - 893386752) = true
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
    · have bit : state.1.testBit (value - 893386752) = false := by
        cases test : state.1.testBit (value - 893386752) with
        | false => rfl
        | true => exact (seen ((valid.1 value).mpr ⟨lo, test⟩)).elim
      simp [pushBit, bit, valid.2, Finset.card_insert_of_notMem seen]

private theorem tracks_fold (xs : List ℕ) (state : ℕ × ℕ) (s : Finset ℕ)
    (valid : tracks state s) (bounded : ∀ q ∈ xs, 893386752 ≤ q) :
    tracks (xs.foldl pushBit state) (xs.toFinset ∪ s) := by
  induction xs generalizing state s with
  | nil => simpa using valid
  | cons x xs ih =>
    have low := bounded x (by simp)
    have tail : ∀ q ∈ xs, 893386752 ≤ q := fun q h => bounded q (List.mem_cons_of_mem x h)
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
private def points := lowPoints ++ ([894197549,894679980] : List ℕ)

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

private def support (q : ℕ) : Prop := ordered q ∨ q ∈ ([895661327,894197549,897178731,895588926,896288128,895483934,894679980,896888752,896084798] : List ℕ)

private theorem highInSlice (q : ℕ) : q ∈ ([894197549,894679980] : List ℕ) ↔ 893386752 ≤ q ∧ q<894784853 ∧ q ∈ ([895661327,894197549,897178731,895588926,896288128,895483934,894679980,896888752,896084798] : List ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    omega
  · intro h
    omega

private theorem law (q : ℕ) : q∈points ↔ 893386752 ≤ q ∧ q<893386752+1398101 ∧ support q := by
  have memberships : q∈lowPoints ↔ (893386752 ≤ q ∧ q<894784853 ∧ ordered q) := by
    rw [← emissionsEq]
    exact ⟨sound q,fun h => complete q h.1 h.2.1 h.2.2⟩
  change _ ↔ 893386752 ≤ q ∧ q<894784853 ∧ support q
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
private def state60 : ℕ × ℕ := eval% (([894197549,894679980] : List ℕ)).foldl pushBit state59
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem state60Eq : (([894197549,894679980] : List ℕ)).foldl pushBit state59 = state60 := by decide +kernel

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
private theorem finalCount : state60.2 = 8238 := by decide +kernel

private theorem distinct : points.toFinset.card = 8238 := by
  have bounded : ∀ q ∈ points, 893386752 ≤ q := fun q h => ((law q).mp h).1
  have certificate := tracks_fold points state0 ∅ tracks_empty bounded
  rw [foldPoints, Finset.union_empty] at certificate
  exact certificate.2.symm.trans finalCount

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1
  have computed := relative_count support points 893386752 1398101 8238 1389863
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
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 893386752 + offset at total
    rw [← weight_eq i (by omega),← weight_eq j (by omega),← weight_eq k (by omega),← weight_eq l cap] at total
    exact total
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 893386752 + offset
    rw [weight_eq i (by omega),weight_eq j (by omega),weight_eq k (by omega),weight_eq l cap] at total
    exact total

end Grid85
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := Grid85.answer
