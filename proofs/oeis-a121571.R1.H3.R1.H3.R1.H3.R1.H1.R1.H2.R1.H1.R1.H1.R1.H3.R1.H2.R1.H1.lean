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
  decide (i < j ∧ 872415232 ≤ value k l i j ∧ value k l i j < 873813333)

private def emitGrid (k l a b left right : ℕ) : List ℕ :=
  if left=right then [] else
  (indices a b).flatMap fun i =>
    ((indices left right).filter (validPoint k l i)).map (value k l i)

private theorem grid_iff (k l a b left right q : ℕ) :
    q ∈ emitGrid k l a b left right ↔
      ∃ i j : ℕ, a ≤ i ∧ i < b ∧ left ≤ j ∧ j < right ∧ i < j ∧
        872415232 ≤ q ∧ q < 873813333 ∧ value k l i j=q := by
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
    (leftL code=0 ∨ value k l (endK code-1) (leftL code-1) < 872415232) ∧
    (rightL code=k ∨ 873813333 ≤ value k l a (rightL code))

private instance (k l a code : ℕ) : Decidable (spanOK k l a code) := by
  unfold spanOK
  infer_instance

private def runsOK (k l : ℕ) : List ℕ → ℕ → Bool
  | [], a => decide (k ≤ a+1 ∨ 873813333 ≤ value k l a (a+1))
  | x::rest, a => decide (spanOK k l a x) && runsOK k l rest (endK x)

private def emitRuns (k l : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::rest, a => emitGrid k l a (endK x) (leftL x) (rightL x) ++ emitRuns k l rest (endK x)

private theorem runs_complete (k l : ℕ) (xs : List ℕ) (a i j : ℕ)
    (valid : runsOK k l xs a=true) (lo : a ≤ i) (ij : i < j) (jk : j < k) (cap : k < 120)
    (inLeft : 872415232 ≤ value k l i j) (inRight : value k l i j < 873813333) :
    value k l i j ∈ emitRuns k l xs a := by
  induction xs generalizing a with
  | nil =>
      have last : k ≤ a+1 ∨ 873813333 ≤ value k l a (a+1) := of_decide_eq_true valid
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
    ∃ i j : ℕ, i<j ∧ j<k ∧ 872415232 ≤ q ∧ q < 873813333 ∧ value k l i j=q := by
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

private def limitCodes : Array ℕ := #[0,0,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15350,15350,15350,15350,15350,15350,15350,15350,15350,15350,15222,15222,15222,15222,15222,15221,15221,15220,15220,15219,15219,15219,15218,15217,15216,15216,15216,15216,15087,15087,14959,14957,14956,14956,14827,14825,14824,14695,14694,14692,14691,14562,14433,14432,14431,14430,14300,14298,14299,14300,14173,14046,13919,13792,13537,13410,13283,13156,13029,13158,13287,13416,13545,13674,13803,13932,14061,14190,14319,14448,14577,14706,14835,14964,15093,15222,15351,0]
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
#[0x152752a942854a9383],
#[0x549d3ab50955a948ad52356ad105],
#[0x2748953a548a5323529d12b4e855a93ead59b58acc08],
#[0x4e912274a894a642a53a0549cfab4e755a936ad51556ac689],
#[0x2646913a4469d2a1529cfaa4e755a736ad41a56a4b08],
#[0x4a851a544893a3429d2204e94fa84c714a736a9398569ca09],
#[0x90fa14a84fa54479323389d21b4e94a86],
#[0x44750a23c8121f3e9101e4a84ea6446d323349d1984e90a89],
#[0x3a30e1f2c6cf98347cc993e68c20345d01b2c84d954270609],
#[0xc002c680153600983],
#[],
#[],
#[],
#[],
#[],
#[0xe5c3872e5b82],
#[0x1c376ee9cb574e9a03],
#[0x3970e1d3a6eedd3576eda04,0x1bb568e1bb374e193a72c5d3a60edd2d76ed607],
#[0x1cb86ee9c3674e9abb74d1dbb66f1daf78f1687,0xd5a346ed59b86ec9d3860e9caf74e973b74b1dbb56f1da178f0d8a],
#[0xf5e3c7af5d82,0x70ddbb970d9d396ae9d3476e99bb76c9e3b5af5e2c7af5589,0x1ab468d9ab36edd9386ec5cb860e9c2f74e56ba74b1dba56eddaa78ece8b],
#[0x7cf9d81,0xddbb670e1aba72d1d3a66edd3276ed8bc76b1ebc56f9e297cf938a,0xd1a336cd59376ac5bb760e1baf72e16ba72b1d3a56edd2876ed28a],
#[0x3d78e9f3c72f9f387efdb84,0xd5ab36edd9386ec1cb85ee9c2e74e56ba74b1dba56edda978ecd8a,0x64c18b264c19b25ecd9ad6ad16366aadbb552ddba770dd2b97085d383ee9c9b74e8a0d],
#[0x1fbf7d01fbd8101e03,0x3b76e9e3b70f9e377cf5b3f7cd5fbf6901fb08101688,0x6ad19366ac1bb55eddbad72e163a72add3a52edd2476ed009,0x305ebd9305ac992c66cd5b466a9ab44ed5aa46cd51376a85bb63addb9b70dc90c],
#[0x8305f81,0x3f7cf9fbf7b0203b8305d04,0x3a74e5dba70eddb778eda3d78cdf3e64fdf317efd8407ea60404d060208304d0c,0xc98b064c97b364b5a3358d5a2b6ad54b66aa1bb54eddb266edd2386e8dcb83ee9c1b74e498e,0xb962b5eb55305aa182f4ec582664c12b2628d93244cd91d66cc70a],
#[0x1060c08509f82,0x20c17f0a0bd8509e03,0xfdf3d7efde407eee0c075060b98509a86,0x1d3a72edd3776edb3c76cdf3c64f9eb17ef983f7eb603f4d020238300d0b,0x18b060c982f64c573264b59b258d1a2b6ad14b56a9db354cddaa46ed91b76e85c373ee1c1472e098f,0x2c58ad6ac54bd6a760b53305c9582f48c57a362c113260859313ec991c66c868c],
#[0x1060c0870df82,0x20c07f060be870dd83,0x7cf1ebe7cf1fbf770203a8301c4182de141690e133870d909,0x3a70e1d3a6eedd3576eda3c76c9ebc60f9e2f7cf573f7cb1fbf5701f9e810080c,0xbd6ae60bd6b262b19b256d19a76ad12356a7db353adda9b6ed878a,0x56a552b54a55ab50b15a758b12ad589172c44bd6215eb4fb05c7582f36c579062c060d],
#[0x8305fc282fa1c27b0e1bc8911d85,0x101fbf8101f4182f214177121ba8911c86,0x3f7eee0406f060358305a4282c61c2610e1ae8911608,0x70ddb3a70d5d3a68eddb278f163e7aadf3e50fdf277efd209,0xb562c5eb55b05ca982f52c982764c52b264919b242cd99b68ccd0a,0x4e913274a954a748ad3a256a10ab527d5aa3cad59d58acd89],
#[0x20407f0603e8305ec386ee24475162388b15b87,0x3f7efa0c1770a0b8870dbc486d624469162338b15908,0x78eddbe7ae9fbe72fdfb881019c180ca0c1610a0ab850954384a61c34f121a48910f8d,0x1b3568ddbb372e193a70c5d3a60eddac78ed23c7885ebc3ef9e1a7cf4a0b,0x569d4ab549d5ab4cb15a558b112d588172c3abd69b60b4889,0x7c99d3e54e20366d09b3488e154474986],
#[0x1162c38d1a082,0x3f7efa03f7b0203c8305dc384ea1c373121b88911bc588d62c5691a2b28d1980c,0x7cf9ebf7ef203f770603a8305c4282d61c2690e1b3891194588be2c5591a2a78d1928d,0x3b76e9e3b72f1e387cf5bbf7cd5fbf6901fb081017c180b20c1570a0a28708e0c,0xd19b36ad59366ac5bb660ddbaf70dd6ba70b1d3a56edd2776ed20a,0x951244c8d1a748893a542a131f5298f294e755a736ad41656a490a],
#[0x890e1c4890a2c5831a3408f1df85,0x3f7efa04077060ba8709bc386d624469162328b158c68ab2346571e3258f1d08c,0x7efddc07ee20406f060368305ac282ca1c2630e1b0890d6c488b22c455162a78d1440d,0xedd3a76edc3c76d5ebc68f9eb37efd9407eae0405506025830510a,0x66c98b366c1a335ed5a2d6cd56376cadbb754e1ba870e13397095d3848e9ca274e900d,0x1d006ce8c34747993c48c1f265cf942c7ca953e58a1f2e4cf98247cc8f3e6860c],
#[0x21c285162418b160478cfe3c77d223bc9121d87,0xf9f3d7efde407eee0c075060b88505ac384d21c367122328b117c58ab23454f1a3258f1878e,0x1f3d76fdfba80fdb4080d60c1670a0af870d64486ae24453162228b14e8b,0x74e5cba74e1dba6eeddb678ed9bd78c9f3d62f9f307ef97bf7eb603f4b020228300a8d,0x3260c19315ec992e68cd63568adb354eddaa56ed92376e89c373ee1c1a72e0c8c],
#[0x9326381,0x1223c79326302,0x21c383122408d15fc68cfa3c679223bb9325d07,0x1fbf7701fb88101bc180d60c1690a0b2870984386be24459162288b1530b,0x3d78e9f3c72f9f387efdbc080ca0c061060ad8505443849a1c3471219d891078c,0xe1bb772e1b3a74d5dba66eddb278ed73e78b1f3e56fdf297efd38a,0x305cb193056c98a964c93b36495a3344d1a1d6ad0d88],
#[0x12a4c8952a382,0x126446952a282,0x8f1e34891164c9892a4c3952a105,0x4183022447f1623e8b15ec68cee3c775223b79121b4990d64c9692a4b2952980c,0x7cf1d3e7ae5fbe70fdfb780fd9c080ca0c061060af8505543849e1c349121a18910d8d,0x76e9d3b76e1e3b6af5e347cf99bf7eca04057060268305109,0x1b3568ddb3372e193a72c1d3a5eedd2c76ed5bc768de3c3ef5e1c7cf098b,0x15a752ad42856ad3ac569962c46b56215cb0faf58757ad36c169660b8a0b],
#[0x24c9912a547972e283,0x488f1a4c98b2a544972e084,0x11e3c59322249930e54a832e540972df86,0x1060c0870dfc486fa2447b162bb8d19d478ce23c76f223b491219c992ca54a592e51f972cd0e,0x3b76e9e3b70f9e377cf5b3f7cd5fbf6901fb0810174180b20c1570a0a18708d8c,0x74e5cba74e1dba6eeddb578ed9bd78c9f3c62f9f307ef97bf7eb603f4b02021830080d,0x68cd9b66ac9bb660ddbaf70dd73a72b1d3a56edd2776ed289,0x9d2254e952294e8952742ad39f56a0f2b52755aa36ad59858aca0a],
#[0x254a932e5c89932383,0x24488f264c6952a2cb95125cb87325c29932087,0x8f1e2c891124c9872a5419931f85,0x8d162c78d123c787264c1952604a94fe5cb7d325bc9931d89,0x8301fc182fa243771623a8b15cc68ad6346691e3b2911d6c890b24c857264a89524e8d,0x74e5cba74e1dba6eeddb578ed9bd78c9f3c62f9f307ef97bf7eb603f4b02021830068d,0x376ad9c376ae9c3474e99bb74c9dbb60f1e2b7af14be7a9df3e48fdf227efcf0c,0x3260c19325ecd92d68cd63568adab550ddaa76ed92b76e8dc3744e5c1c74e0a8c],
#[0x13264a9b36482,0x25cb95326499b36383,0x1264c8952a3cb951a64c8b366439b36106,0x8f1a34891164c9892a4c2952a0cb970264c7f3663e9b35e89,0x11a2c48d1a1c78d0a44883264c09529fcb94f264c77366389b35b8a,0x1162c38d1a0c78f024c97f2a4bc9529dcb96ea64c71366339b3590a,0x1fbf7d0603b8305d4384de2436b122348b159468ab2346571e3258f1d10b,0x366ad5bb668e1bb374e593a74c5dba5ceddac78ed3bc7891ebc46f9e9f7cf8c8c,0x3466c9ab460d5aaf6cd57376ab5c3758e5c2b74e153a72a1d3a4eedd2176ecd8c,0x162b56b16285ab13af58957ad48c16a360b91305e858b03ec981c64c4a0b],
#[0x1366cc9d3a502,0x4c992a6cc93366c89d3a304,0x4b952a64c93366c79d3a284,0x4993225498f2a546992e2cc99126cc85366c19d39f88,0x11e3c59322249930e54a832e5409931fcd98f26cd773a6b99d39c0a,0x22c5891a3438f1e0c8910254a7f325bb9931d4d98de6cd6b3a6ad9d3960b,0x22c487162c28d1a0c78d024487f264be9529dcb94ea5cb73325b79931b4d98ca6cd613a6a29d38e8f,0x1fbe7cfdfbc8101dc182ea1416d0e135870da4486ce24465162308b157c68aae3464f1e31f8f1ca8f,0x1ab468ddab370dd93a70c1d395ee9d2e76e963b76ade3b42f1e1b7af0c0b,0x19b264d19b068d173568b5b3558ddbab70dd4b9709dd384ae9ca474e910b,0xad42956a542c569d62c46b56215cb0faf58757ad36c169860b8a8a],
#[0x26cd993e74b9f3e503,0x4c992e6cd953a6c89f3e384,0x25ca932e5c899323cd9b1a74d893e7439f3e107,0x2549932a548972e3cc991a6cc8b366c49f3e087,0x24488d264c5952a24b950a64c83366bf9f3dd87,0x8d1a2478d0a44883264c09529fcb94f264c77366389b35bce9ac274e5f3e72d9f3d60d,0x1121c28b160c68b023c77f223be9121e4a92ee54a752e537972dacc96d264c673662c9b3558e,0x21c383122408d15fc68cfa3c6792243b9325d4a92de54a6b2e532972d84c96b664c593661f9b34a8f,0x3c78edfbe74fdfb980fda4080ce0c1650a0ac87095c386a62434f122248b10a8c,0x193060c98af64c973466b1ab456d9aa76ed52b76c91bb744e1ba072e0d0b,0x5cb15af58a97ad52c17a762c12b2609193144c992166c8e89],
#[0x13e7cea142682,0x4d9b3274d973e7caa142404,0x1325cb9b3254d9b267ce8f3e7c6a142206,0x4a95265cb91326479b362ce9b0e74e853e7c1a141f88,0x4a952264b8d326459b3624e9d067cf81427bda141e08,0x1223c693262ca951264b83326409b35fcf9cee7cf75427b3a14190a,0x458b12346871e3c1912204a94fe64b773263a9b31b4d9ad674d5b3a72c9f3d58c,0x10e1428b120c58b023c67f1e3be911de4992ee549752a5399729acb96d264c653662b9b3538e,0x10e141890e0458afe3457d1a33c8f1ddc890ea4c9712a4b59529a4b94be5cb5b325ab993150e,0x7cf1d3e7ae5fbe70fdfb780fd9c080ca0c061060af8505543849e1c349121a08910d8d,0xc16af60b97315eb593258cd92b66cd4b466a1a344cd5a256ad51366a81bb53addb1b6edc68e,0xb15ab5ab13ae58957ad48c172260bd0b15e798b03ac981b64c480a],
#[0xa346781,0x28509f4684ea346683,0x13e7cda346602,0x9b3264d9b2e74d953e7c9a346305,0x1325ca99324cd99226cd8f3e7c5a346086,0x12a4c8952a3cb971a64c8b366449b361ce9b067cf814283ca345d8a,0x49931e54a8d2e5c5993224d9b067cf7f427bba345d08,0x478f1644889264c3952a0cc98fe6cd773a6b89f39bcf9ed684f594682ba34540c,0x44890e2c4851a2c18f1a04890fe4c87d264bd9529dcb94ea5cb71325b79931acd98ca6cd613a6a19d38d90,0x10a0c1890e0458afe3457b1a33c8f1ddc890ea4c871264b79529a4b94be5cb5b325ab993148e,0x20c181121bf8911f4588f2345771a33a8f19cc78ee24486b26433932594a92be54a5b2e525972d08f,0xedd3a76edcbc78d5f3c68f9f337efd9407eb20405706027830520a,0xb15ab58b14ae589d7ad4ac16a460b91b05e899303ec989a64c898a,0x4a851a544893a4429d29f5094ea84c714a736a9398569ca89],
#[0x1468d0a54a782,0x28509f468cea54a683,0x27cf9d468cda54a603,0x4f9f368d1974a8caa54a484,0x13264b9b3654e9b267cf91468c5a54a186,0x1325c9993244d991e6cd8d3a6c59f3e2509f068d1814a8bfa549f0a,0x24c8912a4c7952a34b971664c89366c19f3dfd0a0ee8d1754a8b6a549a8b,0x24488f264c6952a2cb971264b87326429b3604e9afa74e7b3e7bca141c51a0de8d16d4a8b2a54980f,0x468d163c789223c293260ca95025cb7f325bd9931e4d98ee6cd753a6b49f399cf9eca84f4b42821a340e90,0x43870a2c5831e3bf911dec890f24c9772a53a972dacc96ce64c653662c9b3558c,0x20c1811223f8b11f458af2346771e3ba911dbc890da4c9692a4b2952984b94a65cb4f3259f9930a8f,0x1060bf8505f4384f61c379162bb8d15cc68ce23c66b1e3b4912194990be4c95b2a4a9952938e,0x3a70e5d3a70edd3676edabc78c9ebc62f9eb07cf973f7cb5fbf5901fa28100e8c,0x284a994a74aad3a456a11ab52895aa42b159f58b0a08,0xd00306c0163800403],
#[0x14a951a74e782,0x29519f4a94ea74e683,0x4f9f3a8d19b4a94ca74e584,0x9f3e7509f368d1994a94ba74e505,0x9f3e651a12a8d1934a948a74e385,0x993254d9b2674d8f3e7c6a13e251a30e951834a940a74df89,0x12a549992e3cc991a6cd8b3a6c29f3e0d1a0fe8d17d4a93ba74dd0a,0x24488f264c6952a2cb970e64c83366c09d35ecf9cf27cf7742837a345ad2a2c29525f4e92ba74d48f,0x23c78d264c5952624a950e5cb83326409b35fce9cee7cf75427b3a341951a2c2951534a927a748b0f,0x1162c48d1a1c78f06448812a4bf9529f4c96ee64c75366369b35ace9ab674e593e72b9f3d50e,0x21c283122408b15fc68afa3467b1e3bb9121d4990e64c9712a4b59529a4b94c25cb5d325ac993158f,0x20c17f0a0be870de4588ee2c5751a2b88d19bc78cd63c769223b2912184990b64c9592a4a7952928f,0x80fdfc080fa0c07b060bc8709dc486ea24473162378b15b468ace346651e32f8f1d6c88eae4484f264239324f91,0x6eddab86ed1d3966e9d3276e983b76bde3b56f5e277cf12be7a91f3e42fdf1f7efcb8d,0xc8030680173600a83],
#[0x14e9d2a952882,0x51a1429529f4e9cea952684,0xa13e752a5369d399529cba952505,0x27cf9b4684ca3465d2a52a9d393529c8a952387,0x13e7cda1425d1a32a952934e9c8a952306,0x4d9b327cf95427c8a3463d3a5169d389529c2a952088,0x25cb93326489b323cd9b1a7cf8946840a545fd2a4fa9d377529baa951c8b,0x12644895263ca951a5cb8b326449b360cf9efe85077468baa545b52a4d69d365529aba95148e,0x488f164c889264c3952a0cb970264c7f3663d9b35e4e9aea7ce713e7b7a13d7d0a0b68d059468aba544d90,0x23468b1e3c4911e1c8910a4c9832a540972dfcc96fa64c7b3663b9b35d4e9ad674e693e7339f3d9509e9e850494681fa344d13,0x890e1458b06345811e3bf911df4890f6549772a53a9729bcb96d664b69326339b3560d,0x10a0bf870df4486f624479162bb8d19d478cde3c76b223b3932194992c2549592a52b9728a0e,0x3f7efa03f79060bb8505d4384e61c371121b78911b4588d22c5671a2b08d197478cae3c753223a19120d90,0xf9ebd7ef9e3f7eee04075060398305c4282d61c2690e1b3891194588ba2c5591a2a78d1920e,0xcd93268cd83568bdbb658e1bab70e143a709dd394ae9d2476e8d8a],
#[0x2a54a556a51ab56803,0x29d3a352a4fab56703,0xa3467d2a33a9d39b52a4cab56505,0x13e7cea3466d2a5329d39752a4aab56386,0x4f9d367cf994284ba346552a5269d39152a46ab56208,0x4f9f328d095468c9a54a453a71ea548b56a42ab56088,0x4d9b2e7cf93468c6a54a253a70ea538352a40ab55f08,0x952a4cb972264c8f366c59d361ce9d0a7cf83468bfa549dd3a6eaa546b56a2cab5558d,0x93223c9931a54a8b2e5c4992e1cc990a6cc83366c09d39f4f9cf67cf79427b9a141c51a2de952654e9aca94cd91,0x23468b1e3c491221ca930654a812e5bf9931f4d9aee74d6b3e7349f3d9d09e9e8504b46822a344e8f,0x8d1a2478d0a44883264c09529fcb96f264c77366389b35bce9ac274e5f3e72e9f3d60d,0x1122418b120468cfe3c67b1e3bc9121dc992ea549712a537972d94c96be64c5b366249b34f8e,0x8305fc488ee2c475162b98d19ac78cce3c765223ae912164990ae4c9532a49f9528c0d,0xfdf3d7efde407eee0c075060b98709ac386d224367122328b118458aba345531a3278f18e0e,0x3f7cedfbf75020378301ac182d2141610e12f870d6c486b224457162278b1520c,0x315ebd8b05cc982d66c963466adab44ed5aa56cd52376a89bb63eddb9c70dcc0c],
#[0x15aad5ad5aa02,0x2a53a552a51ad5a783,0x29d3a352a4fad5a683,0xa3467d3a736a549956acaad5a485,0x9f3e751a136951994a94ba74e554a926ad48f56ac6ad5a289,0x13a6cd9f3e651a32a951934a948a74e3d4a71aa548b56ac3ad5a08a,0x27ce993e7cba13e551a3269528f4e9c6a94e2d4a912ad5835aac0ad59f8b,0x9b325cd9b2a74e933e7c8a13e351a316951894a943a74e0d4a702a547f56abcad59d8d,0x254a932e5c7993234d9b167cf834283fa341f51a2f6952774e93aa74dc54a6d2a546756a29ab5538f,0x911e3c9931a54a8b2e5c399320cd99026cd7f3a73c9f3ddd09ede8506d46835a345a52a2c29525b4e92ba74d391,0x23458b1e3448f1e1c99306549812e53f972df4c96f264c77366ba9d359cf9cca7cf63427a0a140d8f,0x22c5891a2c38d1a1478f06448812a4bf9529f4c96ee64c75366369b35ace9ab674e593e72b9f3d50f,0x21c283122408b15fc68afa3467b223bb9321d4992e25496b2a534972984b96be64b593262b9b3080f,0x10203f8301f4182f21c3771223a8b11c458ade345691a3338f198478ebe4485726426932510e,0x7cf9e3f7eee04075060388305bc384ce1c365121b1891184588b22c5571a2a28d18f0d,0x3d78edfbf7501fb58101a4180ce0c1650e12c870d5c486a62444f1621d8b1450c,0xbd62d60bd63262ad93254cd92766cd2b46691a3442d5a1f6ad4b8a],
#[0xaf5ea01,0xaf5ea01,0xa74e954a946ad59f5ab4eaf5e685,0xa5468d2a542a549f56acdaf5e605,0x28509d4a94da74e654a92ead5935aac8af5e387,0x4f9f368d1994e94aa74e4d4a922ad58b5eb44af5e188,0x13e74c9f3e5d1a3269528f4e9c6a94e2d4a912ad5835aac0af5df8a,0x4d9b3274d973e7caa342451a31e9528d4e9c5a9521d5a902b567f5eb3eaf5de8c,0x13264b9b3654f9f1e84f8b468c4a54a0d3a702a547f56a3bab55d56aae2b566f5eb36af5da8e,0x24c9912a547972e34c99166cd873e7409f3dfd09ef28d1774a8b9a549c53a4d69d369529afa95160f,0x23c78d264c5952624a950e5cb83326409b35fce9aee7cf75427b3a141951a0c68d1614a8a8a54928f,0x458b12346871e3c1912204a94fe64b773263a9b31bcd9ad674d5b3e72c9f3d58c,0x1162438b161468d063c6812643f9325f4a94ee5cb75326379b3194d9ac674d493a7219f38e0e,0x20c1811223f8b11f458af6346771e3ba9121bc990d64c9692a4b2952984b94aa5cb4f325a19930d8f,0x7efdf407ef20c1770a0ba8709c4486de2446b162b38d157c68cb63c6571e3a7911ce8d,0xf9ebb7efdd4080d60c1670a0ae870d64486ae24451162228b14e0a,0x1e3b74f5e387cf9bbf7cd9fbf6b01fb1810184182b2141490e120870cd8b,0xb15ab5ab13ae58957ad48c172260bd0b15e798b03ac981b64c480a],
#[0x162bd6b162a82,0x15ebd5b162a02,0x2ad5a75eb52b162883,0xab529d5ab4abd7a362bd0b162785,0x1468d0a74e7d4a936b56995ebcbb162506,0x28d19f4e9cda952655ab2abd6935ebc8b162387,0x27cf9b4284ca3465d2a52a9d39352a47ab562d6ab12bd6875ebc2b16208b,0x9b3664f9f2e85093468c8a5463d2a51a9d38b52a44ab520d5ab02bd77f62bbcb161d8d,0x264c97366ca9f3a44f9f1e8d18b4a8c3a54a153a706a547f56abbad59d57ace6bd77162bb4b16198f,0x1325cb993254d9b2674e8f3e7c6a342251a30e952834e940a94dfd4a8faad5755aab7ad59b57acd6bd76962bb0b161792,0x12a549972e44c991e6cc8d366c59d3a1cf9d0a7cf83468bfa545e53a6eea536f52a36ab516d5aab2b554d5ab23af58e12,0x23c78d26445932624a950e5cb83326409b31fcd9afa74d773e7baa141951a0c28d15f4a8a7a54920f,0x458b12346871e3c1912204a94fe64b773263a9b31bcd9ad674d5b3e72c9f3d58c,0x21c383122408d15fc68cfa3c679223bb9325d4a92de54a6b2e532972d84c96b664c593661d9b3478f,0x2141811223f8b15f468cee3c775223b89121bc990d64c9692a4b295298cb94ae5cb53325a39930f8f,0x3f7efa04079060bb8709d4386e22446f162b48d158468cbe3c757223a29120e8c,0x3d78e9f3c72f9f387efdbc080ca0c061060ad8505443849a1c3451219d891060c,0x72e1c3a74dddbb68f1db17af17be78b5fbe58fdfab80fcd09,0x6ed5ab86ed1cb866e9d3276e97bb76b5e3b50f1e267af12be7889f3d42f9f1d7ef8d0d],
#[0x162c57b366a02,0xaf5eb58af56c58a966c53b366905,0x2b56ab62c54b366883,0x56ad52c57a762c52b366784,0xa9529d5ab46b55a162c4fb366605,0x2a54a556ad0af5e7d8af3ac589b66c4cb366587,0xa3467d3a736a549956acaaf5a4d7af22c588f66c43b366109,0x13e7cea3466d2a5329d39752a4aab563d6ad1abd78b62c44b365f8a,0x9d3a64f9f2e8d1934a947a74e354a912ad5835aac0af5dfd8aefac587966c34b36598d,0x13664b9b3654f9d267cf9142846a3462d2a312952874e9c1a952055a8f6ad5795ab3baf5dd58aedec586b66c1eb364792,0x972e54c99266cc91366c79f3e2d1a3069d27f4e9bea951dd5a8d6ad5695aab2ad59857acbabd75962ba7b161191,0x972e4cc99226cd8d3e7449f3e1d1a1028d17f4a93ea74ddd4a6eaa547156a32ab55856aab2b56575eb27af5d211,0x1264c8952a3cc971664c89366429b360cf9efe8d077468baa545bd2a4d69d2674e9b2a95158e,0x8d1a2478f0e4c883264c09529fcb94fa5cb7b3263b9b35d4e9cca7ce633e7b0a13cd8d,0x43870a2c483162c08f1dfc88ef24c9772a53a9729acb96d264c653662b9b3548c,0x21417f0e13e870dec486f22c5771a2ba8d19cc78cda3c76b223b3912194990c24c95f2a4ab952948f,0x10603f8305f4486ee24475162398b15c468ad6346691e3328f1d8c890b24c853264a79524b0e,0x7ef9dbf7eea03f6f020368301ac182d2141610e12f870d6c486b224457162278b1518d,0x3970e1d3a6eedd3576eda3c76c9e3c60f5e2f7cf173e7ab5fbe58fdfab80fcd8c,0xd19b36ad59366ac5bb660ddbaf70dd6ba70b1d3a56edd2776ed20a,0xc983164c583264bd9b25cd19ac6ad15b56aa9b3552ddb276edd2b86e8dcb83ee9c1b74e4a8e],
#[0x57ad56c58a966cd1b56a784,0x57af52c58a766cd0b56a704,0x2ad4a95eb53af5e958b146cd99f6accdb56a607,0x2a53a552a51af5e7d8b136cd9976acc9b56a407,0x29d3a552a51ad567d7ad3ac589b66ccab56a387,0xa13e7d0a13a9529b4e9cca9525d5ab26b55915ebc7b15e358b116cd9836acbeb569e0d,0x9f3e6d1a332951974e9caa952455a91ab558b5ebc4b15e158b106cd87b66cbcb569b8d,0x4d9b327cf95427c8a3463d2a31a9d28b4e9c4a94e154a906b557f5ab3eaf59ed7aef2c587766c2eb365610,0x4c992e6cc95366c99f3e3d09f168d1894a941a74e054a8fead47756abaad55c56acdebd76b62bb2b161810,0x25cb93325c899323cd9b1a74e893e7c3a13e051a2fe9517d4a93ca74ddd4a6e2a546f56a30ab557d6aaaeb564f5eb24af5cf93,0x12a549992e3cc991a6cd8b3e7c1a341fd1a2fa952774e9baa94da54a8cead45756aa8ad54c0e,0x24488f264c6952a2cb971264b87326429b3604e9afa74e7b3e7bca13dcd0a0e28d06f468b6a545952a4c69d2594e9aba94cb93,0x1162c48d161478f0644781264bf9529f4b96ee64c75366359b35a4e9ab274e573e7299f3d38e,0x10e14189120458afe3457d1a33d8f1ddc990ea4c9712a4b59529a4b94c25cb5f325ac993158e,0x8101fc182fa1c3771223a8b11cc58ae2346691e3328f1d8488eb24485726428932528d,0x3f7efa03f79060bb8505d4384e61c371121b78911b4588d22c5671a2b08d196c78cae3c753223a09120d10,0x1ebc74f9e397cf9c3f7ede040650602f83056c282a21c24b0e1a2890ce8b,0x6ed9ab86ed1d3866e9d3276e983b76b9e3b54f1e277af133e7891f3d44f9f1f7ef8e8d,0x64c18b264c19b25cd19ac6ad15b56aa9b3552ddb276edd2b86e91cb83ee9c1b74e4b0d,0x2f58b182f56c57aa64c14b2649d9b248d199f68d0a88],
#[0x2b55a75ebd2b1628d9b13acd99b6ad4cb76e587,0x2a54a75aad1af5a858b13ecd9996ad4ab76e487,0x29d3a352a4faf5a6d8b132cd9916ad45b76e207,0x14a951a9527d5ab36bd79962c4bb3663dab316d5a896ed42b76e08a,0x9f3e6d1a332951974e9caa952455a91ab558b5ebc4b1620d9b0f6cd9796ad37b76d90d,0x27cf994684aa3464d2a5229d28f4e9c6a9522d5a90ab55835eb40b161fd9b0decd96b6ad2bb768a8f,0x264c97366ca9d3644f9f1e8508b468c4a74a0d3a702a547f56abbad55cd6ace2bd66f5ebb5b16190f,0x972e4cc99226cd8d3e7449f3e1d1a1029517f4a93ea74ddd4a6eaa547356a32ab558d6aab2b56575eb27af5d291,0x932644a951e64c8b366439b3614e9b027cf7f468bba549bd3a4d29d367529aca95158d,0x49931e54a8d325c499321cd9b0674e7f3e7bea141d51a0e68d1714a8b3a549953a4be9d35b529a3a950f90,0x11e3c59122249930e54a832e5409931fcd98f26cd773a6b89f39bcf9ed6850594682ba34540e,0x224483162c08d19fc78cfa3c7792643b9325d4a92e254a6f2e533972d94c96c264c5f366259b3510f,0x1060bf8505ec386f22c477162ba8d15c468cde3c769223b2912184990b64c9592a4a7952920e,0x7cf1ebe7cf1fbf770203a8301c4182de141690e133890d94488c22c5591a2a48d1900d,0x1f3d76fdfba80fdb4080d60c1670a0ae870d64486ae24451162228b14e8b,0x1d386ee9cb674e9abb74d1dbb66f1db078f173d78b5f3e58fdf2b7efd50b,0x3260c19325ecd92d68cd63568adab552ddaa76ed92b76e91c3744e5c1c74e0b0c,0x529d42b509d5a94cad52558ad22c587d6ac3ab96195eb0989,0x21367d09c3a88e9c467cda43e612202a910934a84608],
#[0x152a52ab56857af3ec579d62c4db362659b32ed5a936edc7b97220a,0xa54a853a73ea549d56acdaf5a657af2ec589566c47b36635ab312d5a876edc1b971f0d,0x51a3429d39f52a4dab56657ad2ec589566c46b3662dab30ad5a836edc0b971d8c,0x4f9f368d0974a8caa74a4d3a722a538f52a46ab56256ab0eb56855ebc1b162059b0eecd9756ad32b76d590,0x26cd993a74b9f3e5509f268d1914a946a74e2d4a712a548756ac0af59fd7aefac587766c32b36580f,0x4c992a6cd913a7469f3e2d09f0e85085468c1a546053a6fea547756ab7ad559d7accabd76162babb161510,0x254a93325c7993234d9b167cf834283fa345f52a4ee9d2754e9b9a94da54a8cead45756aa7ad54a8f,0x93223c9931a54a8b2e5c4992e1cc990a6cd813a73e9f39ecf9ef284f7342838a341bd1a2da952654e9aca94cd91,0x24488d264c5952a24b950a64c83366bf9f3ddd09ed68506946833a345952a2b2952574e924a74d08f,0x11a2c58d1a2478f0e4c9832a53f972df4c96f264c77366ba9d359cf9cca7cf614279ea14078e,0x21c2811623f8b15f478cee3c775223b99121c4990de4c96b2a4b3952994b94b25cb57325a7993120f,0x10203e8301e4282ee24375122388b11bc58ad6346651e32e8f1d6488ea64484f264219324d8e,0x3d78edfbf7501fb58101a4180ce0c1650e12c870d5c486a62444f1621e8b1478c,0x3b76e9e3b72f1e387cf5bbe7cd9fbf6b01fb081017c182b2141470e11f870ca8c,0x376cd1c3766e9cb274e983b74b5dbb58f1da678f11bd7885f3c3af9e9b7cf870c,0xb562c5eb55b05ca982f52c982764c52b264919b242cd99b68ccc8a,0xf963c7cd1d406ce22386d11d3488f16467ca87],
#[0xa54a7d4a736a549956acbaf5a557af26c589166cc4b56a05bb6fee5c7576e35bb75a0d,0x1468cfa74e6d4a932ad5955eb49af5e458b11ecd88766cc2b569fdbb4faddb7972e37bb7590e,0x4e9b327cf9746849a346452a51e9d28d4e9c5a952255ab06bd77f62bbdb161e59b0cecd9656aca2b568e90,0x13664b9b3654f9d267cf9142846a3462d2a5129d2854e9c1a952055a8f6ad5795ab3baf5dd58aedec586b66c1fb364a92,0x12a549972e44c991e6cc8d366c59f3a1cf9f0a8d17f4a8bca74ddd4a6dea546d56a2eab55656aa9eb56495eb1faf5ca12,0x1264c7952a34b971664c89366c19f3dfd09eee8d1754a8b5a549a53a4ca9d363529a9a95138e,0x23c68d22445932624a930e54a852e541972e04c98fe6cc7d366bd9d39d4f9ce67cf71427b1a1417d1a0b68d1594a8a2a548e13,0x23c68b223c491221c9910a54a83325bf9931f4d9aee74d6f3e7359f3da509eae8505346827a34520f,0x22c487162c28d1a0c78f024c87f264be9529dcb96ea64b71326379b3594e9a9674e433e71d9f3c30f,0x1060bf8505ec384f224477162ba8d15bc68cda3c6691e3b3911d84890be4c9592a4a5952910e,0x3e7cf1fbf770203a8301c4182de141690e133890d94488c22c5591a2a48d18f8c,0xedd3a76edc3c76d5ebc68f9eb37efd9407eae0405506025830510a,0xe5c3874e5bba74d9dbb68f1db07af17be78b5fbe58fdfab80fcc0a,0xc983164c983364bda335ad5a2c6cd55b76aa5bb74ee1ba570e11397085d383ee9c9c74e8a8e,0x121f44910a14a85025447d3223c9d19d4e90e274a6942528a1311529848b],
#[0x27cf9b4684ca3465d2a52a9d39352a47ab562d6ad12bd78762c41b365ddab2d6d5a696ed30b76d78f,0x993254d9b2674d8f3e7c6a142251a30e951834a940a74dfd4a6faa547b56abaad59ad7acd2bd76762bafb161691,0x12e549992e44c991e6cd8d3a6c49f3a1cf9f0a8d17f4a8bda549e53a6eea546f56a2fab556d6aaa2b564b5eb21af5cd92,0x932234a931654a892e543972e14c99066cd7f3a6bc9f3ddd09eda8506b46834a3459d2a2b6952594e927a74d291,0x11a3458f1e2488f0e44885264c1952a04b96fe64b7d3263d9b31dcd9aea74e693e7339f3d9509e9a850474681fa344a92,0x44890e2c4851a2c18d1a04890fe4c87d264bd9529dcb94e65cb71325b69931acd98c26cd5f3a69f9d38a10,0x870e14589062c5811e33f8f1df488ef24c9772a53a9729acb96d264c653662b9b3548d,0x20c0810e13f890df4488f22c5771a33a8f1dbc88ed2448672643293258ca92b254a572e51e972c78f,0x7cf9dbf7eea03f6d020358301a4182ce1415f0a12d870d64486ae24453162228b14f0d,0x3a70e1d3a6eedd3576eda3c76c9ebc60f9e2f7cf573f7cb1fbf5701f9f810090c,0x66c98b366c1a335ed5a2d6cd56376cadbb754e1ba970e13b97099d3848e9ca374e908d,0x5eb57305eb593058cd92b68cd3b56891ab53ed9a9d6ed4d89,0xd00326c0183800803],
#[0x993254d9b2274d8d3e7c5a13e151a306951814e9bfa951dd5a8dead56d5aab3ad59957acc6bd75f62babb161411,0x12a549992e3cc991a6cd8b3a6c29f3e0d1a0fe8d17d4a93ba74dd54a8d2ad45756aa9ad54d8e,0x23c78d264c5952624a950e5cb83326409b35fce9cee7cf75427b3a341951a2c2951534a927a748c0f,0x2346891e3438f1e14991064c9812a53f9729ecb96f264c773663a9b35c4e9aca74e633e7309f3d70f,0x44870a2c5831e3bf911dec890f24c9772a53a972dacc96ce64c653662c9b3558c,0x890e0c489023467f1e3bc9121dc992ea5496f2a536972d94c96ba64c59366229b34e0d,0x1060bf8505ec386f22c477162ba8d15c468cde3c769223b2912184990b64c9592a4a7952920e,0x7cf5d3e7ce5fbe70fdfb780fd9c080ca0c063060af85055c384a21c34b121a28910e8d,0x70ddb3a70d5d3a68eddb278f163e78adf3d54fdf277efd209,0x3260bd9315acd92c68cd5b468a5ab450d5aa66cd52b76a8dbb642ddb9f70dce0c,0xbd6ab60b94b05ea18b04ec982664c5232648d9b23ecd99868cca8a],
#[0x468d123c6871e3c293220c9930254a7f2e53e972de4c98ee6cc75366b89d3594e9cc67ce613e7afa13c790,0x10e141890e0458afe3457d1a33c8f1ddc890ea4c873264b89525aca94d25ca612e5ad993158e,0x1060bf8505e4488ee2c5751a2b78d19ac78cce3c765223b091216c990b24c9572a4a29528e8e,0xf9ebd7ef9e3f7eee04075060398305c4384d21c367121b289118c588b62c5591a2a78d1918e,0x3f7cedfbf75020378301ac182d2141610e12f870d6c486b224457162278b1520c,0xe9d3976edbbc78cdf3d64f9f317ef983f7ebe03f4f020248300e8a,0x5eb56b160b193256cd92868cd2b46889ab442d5a9b6cd4b09,0x1b0068e0032740163a38a1e204cf12247c9903e50708],
#[0x8305fc282f61c2791223b8b15d468cde3c6691e3b3911d8c890c24c9592a4a6952910d,0xfdf3e7efde4080ee0c1750e135870da4486ce24465162308b157c68aae3464f1e31e8f1c88e,0x1e3b74f5e387cf9bbf7cd9fbf6b01fb1810184182b2141490e121870cd8b,0xedd3a76edc3c76d5ebc68f9eb37efd9407eae0405506025830510a,0x6ad1a366acdc3764e5c3074e57ba74b5dbb56f1d9f78f0c09,0x910224a850a544813a33e9d21d4e94da84a614262ca5315529ca0a],
#[0x3a74e5dba6eeddb678ed9be78c9f3d62f9f307ef97bf7eb603f4b020228300b0c,0x3466cdb3564ddb3070dd7ba72b1d3a56edd2776ed288,0x193262cd93068cd7b56ab1bb656ddba970dd3b97095d3846e9ca174e8f8b,0x15274ead3a656a52ab568d62b44b161d5ab0d07],
#[0xbd6ab60b94b05ea18b04ec982664c5232648d9b23ecd99868cca0a,0xa93a9569d42b549d5ab4cb15a558b112d587d72c38bd61b5eb4c8a],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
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
    (cut k=k+1 ∨ value k (cut k-1) (k-2) (k-1) < 872415232) ∧
    (stop k=120 ∨ 873813333 ≤ value k (stop k) 0 1)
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

private theorem complete (q : ℕ) (lo : 872415232≤q) (hi : q<873813333) (yes : ordered q) : q∈emitted := by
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
    872415232 ≤ q ∧ q < 873813333 ∧ ordered q := by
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
  let offset := value - 872415232
  (state.1 ||| 2 ^ offset, if state.1.testBit offset then state.2 else state.2 + 1)

private def tracks (state : ℕ × ℕ) (s : Finset ℕ) : Prop :=
  (∀ q, q ∈ s ↔ 872415232 ≤ q ∧ state.1.testBit (q - 872415232) = true) ∧
    state.2 = s.card

private theorem tracks_empty : tracks (0, 0) ∅ := by
  constructor <;> simp

private theorem tracks_push (state : ℕ × ℕ) (s : Finset ℕ) (value : ℕ)
    (valid : tracks state s) (lo : 872415232 ≤ value) : tracks (pushBit state value) (insert value s) := by
  constructor
  · intro q
    change q ∈ insert value s ↔ 872415232 ≤ q ∧
      (state.1 ||| 2 ^ (value - 872415232)).testBit (q - 872415232) = true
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
    · have bit : state.1.testBit (value - 872415232) = false := by
        cases test : state.1.testBit (value - 872415232) with
        | false => rfl
        | true => exact (seen ((valid.1 value).mpr ⟨lo, test⟩)).elim
      simp [pushBit, bit, valid.2, Finset.card_insert_of_notMem seen]

private theorem tracks_fold (xs : List ℕ) (state : ℕ × ℕ) (s : Finset ℕ)
    (valid : tracks state s) (bounded : ∀ q ∈ xs, 872415232 ≤ q) :
    tracks (xs.foldl pushBit state) (xs.toFinset ∪ s) := by
  induction xs generalizing state s with
  | nil => simpa using valid
  | cons x xs ih =>
    have low := bounded x (by simp)
    have tail : ∀ q ∈ xs, 872415232 ≤ q := fun q h => bounded q (List.mem_cons_of_mem x h)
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

private theorem highInSlice (q : ℕ) : q ∈ ([] : List ℕ) ↔ 872415232 ≤ q ∧ q<873813333 ∧ q ∈ ([875840834,876394345] : List ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    exact False.elim h
  · intro h
    omega

private theorem law (q : ℕ) : q∈points ↔ 872415232 ≤ q ∧ q<872415232+1398101 ∧ support q := by
  have memberships : q∈lowPoints ↔ (872415232 ≤ q ∧ q<873813333 ∧ ordered q) := by
    rw [← emissionsEq]
    exact ⟨sound q,fun h => complete q h.1 h.2.1 h.2.2⟩
  change _ ↔ 872415232 ≤ q ∧ q<873813333 ∧ support q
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
private theorem finalCount : state60.2 = 8692 := by decide +kernel

private theorem distinct : points.toFinset.card = 8692 := by
  have bounded : ∀ q ∈ points, 872415232 ≤ q := fun q h => ((law q).mp h).1
  have certificate := tracks_fold points state0 ∅ tracks_empty bounded
  rw [foldPoints, Finset.union_empty] at certificate
  exact certificate.2.symm.trans finalCount

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1
  have computed := relative_count support points 872415232 1398101 8692 1389409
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
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 872415232 + offset at total
    rw [← weight_eq i (by omega),← weight_eq j (by omega),← weight_eq k (by omega),← weight_eq l cap] at total
    exact total
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 872415232 + offset
    rw [weight_eq i (by omega),weight_eq j (by omega),weight_eq k (by omega),weight_eq l cap] at total
    exact total

end Grid85
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := Grid85.answer
