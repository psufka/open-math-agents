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
  decide (i < j ∧ 868220928 ≤ value k l i j ∧ value k l i j < 869619029)

private def emitGrid (k l a b left right : ℕ) : List ℕ :=
  if left=right then [] else
  (indices a b).flatMap fun i =>
    ((indices left right).filter (validPoint k l i)).map (value k l i)

private theorem grid_iff (k l a b left right q : ℕ) :
    q ∈ emitGrid k l a b left right ↔
      ∃ i j : ℕ, a ≤ i ∧ i < b ∧ left ≤ j ∧ j < right ∧ i < j ∧
        868220928 ≤ q ∧ q < 869619029 ∧ value k l i j=q := by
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
    (leftL code=0 ∨ value k l (endK code-1) (leftL code-1) < 868220928) ∧
    (rightL code=k ∨ 869619029 ≤ value k l a (rightL code))

private instance (k l a code : ℕ) : Decidable (spanOK k l a code) := by
  unfold spanOK
  infer_instance

private def runsOK (k l : ℕ) : List ℕ → ℕ → Bool
  | [], a => decide (k ≤ a+1 ∨ 869619029 ≤ value k l a (a+1))
  | x::rest, a => decide (spanOK k l a x) && runsOK k l rest (endK x)

private def emitRuns (k l : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::rest, a => emitGrid k l a (endK x) (leftL x) (rightL x) ++ emitRuns k l rest (endK x)

private theorem runs_complete (k l : ℕ) (xs : List ℕ) (a i j : ℕ)
    (valid : runsOK k l xs a=true) (lo : a ≤ i) (ij : i < j) (jk : j < k) (cap : k < 119)
    (inLeft : 868220928 ≤ value k l i j) (inRight : value k l i j < 869619029) :
    value k l i j ∈ emitRuns k l xs a := by
  induction xs generalizing a with
  | nil =>
      have last : k ≤ a+1 ∨ 869619029 ≤ value k l a (a+1) := of_decide_eq_true valid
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
    ∃ i j : ℕ, i<j ∧ j<k ∧ 868220928 ≤ q ∧ q < 869619029 ∧ value k l i j=q := by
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

private def limitCodes : Array ℕ := #[0,0,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15351,15350,15350,15350,15350,15350,15350,15350,15350,15350,15350,15350,15222,15222,15222,15222,15222,15222,15221,15221,15220,15220,15220,15219,15219,15219,15218,15217,15216,15216,15216,15087,15087,14959,14959,14957,14956,14955,14826,14825,14823,14695,14694,14692,14563,14434,14432,14432,14430,14430,14300,14298,14299,14172,14045,14046,13791,13792,13409,13410,13283,13156,13029,13158,13287,13416,13545,13674,13803,13932,14061,14190,14319,14448,14577,14706,14835,14964,15093,15222,0]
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
#[0x13a44c9d2a54e9d203],
#[0x4e913274a9542648a13a350a1005],
#[0x9d2254e952284a8d4a744a541f52a4e86],
#[0x4e8d2a748913a546a5322529d0aa4e7d5283aa949c54a8d09],
#[0x48851a54489323429d1a04e90fa74a754a736a9395569c709],
#[0x42710233e7d21f3a9101c4a84da544693222a991944e8c789],
#[0x21367d11c3a88e9c467cda43e612202a910944a84708],
#[0xf983c80d9d426ce223a6d11e308cf97487c907],
#[0x1e2070f98367cc9a3e68ca0366109b2c84e104470688],
#[0xd8032700133a00603],
#[0xc002a680143600883],
#[],
#[],
#[],
#[],
#[],
#[],
#[0xe1bb770e1b02],
#[0xe1bb772e5a82],
#[0xe9c3974e9c02,0x376cd5c3768e9c3374e9904],
#[0x386ed9d386ae9d3476ed904,0x6ad19b76ac9bb662e1bb072e173a70b5d3a58edd2a76ed389],
#[0x376ad9c376ae5c3474e99bb74c9dbb60f1dab78f1508,0x1a3366d5a326ad58b76ac1bb65eddbae70dd6ba70b1d3a56edd2776ed18b],
#[0x7af5d81,0x6ed9ab86ed1d3866e9d3276e983b76bde3b56f5e277af5209,0x6ad19366ac1bb55eddbad70e163a72add3a52edd2476ed009],
#[0xf5e3b7cf9d02,0x376cd1c3766e9cb274e983b74b5dbb58f1da778f123d7889f3c3ef9e9d7cf8a8c,0x3366c9a3362d1a306ad17b66ab5bb658e1bab72e14ba729dd3a4aedd1d76ec60c],
#[0xeddba78edc3d78ddf3c6cf9f357efda06,0x3468c9ab462d5ab06cd57b76ab9bb65ae1bac74e15ba72a9d3a50edd2376ecf8c,0x60b97b05eb98b05ac992c66c95b466a5a344ed5a256ad51366a85bb53eddb1b6edca8d],
#[0xfdfbe8101d82,0x3b74e9dbb72f1db57cf1a3e7ccdfbf6501fac8101588,0x3264c59b260d19af68d16b56ab1bb656ddba970dd3b97095d3848e9ca274e8f8c,0x2f5ab18b056c982a64c93b36495a3342d1a1b6ad0c08],
#[0x10603f8305f02,0xf9e3d7cf9e3f7eee04075060388305b86,0x3a70e1d3a6eedd3576eda3c76c9ebc60f9e2f7cf573f7cb1fbf5701f9f810098c,0xc16ae60bd6b262b19b256d19a768d12b56891b353edda9b6ed890a,0x56a552b56a562b4eb16255ab122e58897ac42bd6a060b4f305c7582f36c579462c088d],
#[0x1060408509f82,0x20407f060be8509d83,0x1f3d78fdfbb80fdd4080e60c16f0a0b38509907,0xe9cb774e9b3b74d1dbb66f1db078f17bd78b9f3e58fdfab80fc98a,0xbd62d62c163262ad93254cd92768cd2b46885ab43ed5a9a6cd490a,0x569d4ab549d5ab4cb15a558b112d588172c3abd69b60b4889],
#[0x4182fe1417d0e13d870de04,0x80fdfc080fa0c1790e13b870dd05,0x3f7eee03f71020378301ac182d2141650e130870d788,0x1c376ee9cb574e9a3b74cddbb64f1dad7af163e7aadf3e52fdf277efd28b,0x5ab16305cad82f52c982764c52b264919b244cd99c68ccd89,0x274a994264aa53a4569d1ab50895a942ad59f58ace88],
#[0x20c07f060be8911d83,0x3f7efa03f79060bb8505d4384e61c371121b78911b08,0x7af1dbf7eea03f6b02034830594384b21c357121a88911289,0x6ed5ab86ed1cb866e9d3276e97bb76b5e3b52f1e267af12be7889f3d42f9f1d7ef8d8d,0x162b54b16275ab12ae58917ac46bd6a260b50b05c8182f3ec581b64c0c0b,0x44750a23c8121f3e9101e4a84ea6446d323349d1984e90a89],
#[0x8b16181,0x203f7d0203d8305dc386ea24371122378b15a87,0x1fbe7afdfbc80fddc180ea0c1730e135870da4486ce24465162308b1570b,0xf1dba7af1c3e7cddfbf6b01fb1810184182b2141490e120870cd0a,0x68d19b66ac9bb562ddbb070dd7b970b5d3a58edd2876ed309,0x991a54e912274a8d42544a53a1569cfab50755a936ad51856aca8a],
#[0x224487162c18d1a003,0xfdfbe8301dc182ea141710e137870db4486d624469162b28d1960a,0x7af1e3f7eee03f73020388301bc182d61c2650e1b0890d7c488b62c457162a98d14e0d,0xedd3a76edcbc78d5f3d68fdf337efd9407eb20405706027830520a,0xcd93268cd83468bdab45cddaac70dd5ba709dd394ae9d2376e8d0a,0x1f2a78f983a7cd1c426cda2386911d3088f15467c988],
#[0x870a14589062c5811e33f8f1df05,0x7cf5ebf7cf1fbf770203a8301cc182e21c2690e1b3891194588b62c5591a2a78d1918d,0x1f3d76fdfba8101ac180ce0c1650a0ad870964486ae2444f162218b14d8b,0x1d3972e9d3876e9bbb76d5ebc64f9eb07cf97bf7cb9fbf5901fa4810100b,0x18b060c982f64c96b364b1a3356d1a2a6ad14b56a9db354addaa46ed91376e85c373ce1c1172e078f],
#[0x890e0c589023467f1e3bc9121d85,0x7af1e3f7eee03f73020388301bc182d61c2650e1b0890d7c488b62c457162a98d14d8d,0x7cf5d3e7ce5fbe70fdfb780fd9c080ca0c063060b085055c384a61c34f121a38910f8d,0x1d386ee9cb674e9abb74d1dbb66f1db078f173d78b5f3e58fdf2b7efd50b,0xbd6ad64c163264ad9b252cd9a668cd2b46889ab442d5a9b6cd4c0a],
#[0x1264479326302,0x1223c69326282,0x21c381162bf8d15e478eee44775224399325b87,0x7cf1dbf7eea03f6b0203483019c182ca1415b0e12c870d5c486a62444f1621f8b1498d,0x1dbb74f1db87af1bbe78d9f3e6afdfb480fd7c080b60c1570a09e870890b,0xddbb570dda3a72cdd3a64edd3076ed7bc76ade3c50f5e277cf12be7a91f3e44fdf1f7efcd0e,0xb162b5ab152f5a9d82d4cc17a562bd1b260899313ec991c66c878a],
#[0x1264c8952a382,0x24478d264c5952a203,0x478f164c889264c3952a084,0x20c1810e1bf890df4488f62c5771a33a8f19c478ede44869264b2952960b,0x3b76e9e3b70f9e377cf5b3f7cd5fbf6901fb0810174180b20c1570a0a18708d8c,0x74e5cba74e1dba6eeddb578ed9bd78c9f3c62f9f307ef97bf7eb603f4b02021830090d,0x68cd9b66ac9bb660ddbaf70dd73a72b1d3a56edd2776ed289,0x9d2254e952284a8d4a744a93a156a0fab52755aa36ad59958aca0a],
#[0x972e481,0x49931e54a8d2e545972e204,0x23c78d22445932624a930e54a852e541972e007,0x23c68b1e3c491221c9910a549832a540972df87,0x20c17f0a0be8709ec386f22c5771a2b88d19bc78cd63c769223b291218c990be4c9592a4a9952938f,0xedd3a76edcbc78d5f3c68f9f337efd9407eb20405706027830520a,0x1d386ee9cb674e9abb74d1dbb66f1db078f173d78b5f3d58fdf2b7efd48b,0x66c993366c5a3360d5a2f6ad56b76cb1c3756e1c2972e143a709dd394ce9d2476e8d8d,0x109b4088e9f467cea4426d2a132951154c88307],
#[0x9932501,0x254a932e5c79932303,0x912234a931654a892e5429932085,0x468d163c789223c3912214a930654a812e5bf9931f08,0x468b12346871e34291220c9930254a7f2e53c9931d88,0x407efe0407d060bc8505dc486ea24473162378b15b468ace346651e32f8f1d6c88eaa4484f264229324e90,0x1d386ee9cb674e9abb74d1dbb66f1db078f173d78b5f3d58fdf2b7efd48b,0x1bb568ddbb372e193a70c5d3a60eddac78ed2bc7885ebc3ef9e1b7cf4b0b,0x17ad5cc172d64c163264ad9b254d19a768d1235688dab53cd9a9b6ed4b0b],
#[0x13264a9b36402,0x4c972664c91366479b36304,0x93263ca951a5cb8b326449b36085,0x23c78b2244493221c9930a54a833263f9b35d87,0x1162c48d161478f0644781264bf9529f4b96ee64c75366359b35a0a,0x2244871a2c18d1a04890fe4c87b264bc9529dcb96e264c6b366309b3578b,0x3e7cf5fbf790603a8305c4282d61c2690e1b3891194588ba2c5591a2a78d1920c,0xd5a336ed99376ec5c3760e5c2f74e56ba74b1dba56edda878ecd8a,0x64c58b364c1a335ad5a2c6cd55b76aa9bb650ddba770dd339708dd3842e9c9f74e8d8d,0x15a74ead4a556a922b568d62b44b161d5ab0d87],
#[0x9d3a601,0x1366cb9d3a482,0x4b972a64c93366c79d3a284,0x4b972664c91366c69d3a204,0x24c98f2a546972a2cc971264c87366c19d39f87,0x23c68b1e3c491221c9910a549832a540992dfcc98fa6cd773a6b69d39a8b,0x1162448b161c78d063c781264bf9525eca94f25ca77325ba9931c4d98d26cd673a6aa9d3938e,0x44870e24485162c18d1a0478efe4477d2243d9321e4a92ee54a752e537972db4c96d264c673662d9b35610,0x3e7af1fbf770203a8305bc282ce1c365121b089117c588b22c5571a2a28d18e0c,0x1a3366d5a326ad58b76ac1bb65eddbae70dd6ba70b1d3a56edd2776ed18b,0x3260c19315ec992d68cd63568adb354eddaa56ed92376e89c373ee1c1972e0c0c,0x9d2254e952284a8d4a744a93a156a0fab52755aa36ad59a58aca8a],
#[0x1366cc9f3e502,0x4c992a6cd933a7479f3e304,0x12a549992e3cc991a6cd8b3a6c29f3e086,0x952644a951e5cb8d326459b3224d9b0e74d833e7409f3df89,0x8f1e3499116549892a543972e0cc99026cd7f3a6bb9f3dd09,0x1162c48d161c68d0a3c783224409525fca94fa5cb773263a9b31acd9ad274d593e72b9f3d38e,0x1122418b160468cfe3c67d1e3bd9325dca92e654a712e534972d9cc96ca64c61366279b3528e,0x4387022c57f1a33c8f1ddc890ea4c96f2a4b495299cb94b65cb59325aa993138c,0x78f1d3d78e5f3d70fdf377efdac07eca040630602f8305642829e1c2490e1a0890cd0d,0xbd6ad64c163264ad9b252cd9a768cd2b46889ab442d5a9b6cd4d0a,0x2b52a95aa52ad5a858ad3ac58956ac48b96215eb102f5a7d82d3ac171c60bcd8c],
#[0x27cf9d427cda142603,0x26cd993e7caa142383,0x4c992a6cd933e7c6a142184,0x4a95265cb8f326469b322cd9b127cf83427bfa141f08,0x932644a951e5ca8d326459b321cd9b0a74d813e7bfa141d89,0x23c68d22445932624a930e54a852e541972e04c98fe6cc7d366bd9d39d4f9ce67cf71427b1a14180f,0x4589122c5871e3418f1e04992fe5497b2a53c9729dcc96ea64c71366349b359ce9aaa74e4f3e7259f3d090,0x4487062c4811a33f8f1de4890ee4c9752a537972d94c96be64c59366229b34e8c,0x850604588fe2c57d1e33b8f1dd488ee24486f264b5952994b94ae5cb55325a4993108d,0x3b76e9e3b70f9e377cf5b3f7cd5fbf6901fb0810174180b20c1570a0a18708d8c,0xbd62c60bd5b160a593050c98a764c92b3648d9b33ed199e68d090a,0x2a4e9d5a74cad42556a522b568d62b44b161d5ab0d08],
#[0x14684fa346702,0x13e7cea346682,0x27cf9b4284ca346583,0x13664b9b3654e9d267cf91427c6a346286,0x25ca95326499b363ce9d167cf8942841a346007,0x932644a951e64c8b366439b3614e9b027cf7f4683ba345d09,0x126447952634a95165cb89326439b320cd9b0274d7f3e73e9f3de509eea8507346838a345b8e,0x23468b1e3c491221ca930654a812e5bf9931f4d9aee74d6b3e7349f3d9d09e9e8504b46822a344e8f,0x1121c389121458b06345811e3bf911df4890f6549772a53a9729bcb96d664b69326339b3560e,0x850604488fe2c57d1a33b8f1dd488ee24486f264b5952994b94ae5cb53325a49930f8d,0x21417f0e13e870dec488f22c5771a2ba8d19cc78cde3c76b223b3912194990c24c95f2a4ab952950f,0x3a74e5dba6eeddb678ed9be78c9f3d62f9f307ef97bf7eb603f4d020228300c8c,0x294ea15a84ead52556ad22c568d62c3eb561c5cb0b08,0x1e2470f98367cd1a4068ca0366109b2e84e124470788],
#[0x146850a54a782,0x284f9d4a8cda54a603,0x27cf9d468cda54a603,0x9d3a6cf9f3284f97468caa54a485,0x264c97366ca9d3644f9f1e8508b468c4a54a087,0x25ca93325c899323cd9b1a74d893e7439f3e1509f028d17f4a8bda549e0b,0x49931e54a8d2e545992e24c990e6cd833a73f9f3df50a0ea8d073468b8a54998c,0x12644695262ca95125ca872e5c299320cd9afe74d793e7bba141ad1a0d28d1674a8ada54960e,0x2346891e3438f1e14991064c9812a53f9729f4b96f264c773663a9b35c4e9aca74e633e7309f3d70f,0x224483162c08d19fc78cfa3c7792643b9325d4a92e254a6f2e533972d94c96c264c5f366259b3510f,0x1060c0870dfc486fa2447b162bb8d19d478ce23c76f223b491219c992ca54a592e51f972cb0e,0x1060bf8505e4488ee2c5751a2b68d19ac78cce3c765223ae912164990ae4c9552a49f9528d0e,0xe5c3774e1b3a74d5dba66eddb278ed7be78b1f3e56fdf2a7efd38a,0x467d1244085221409511f4e8cea7486d3a532a12935098689],
#[0x14a8d0a74e782,0x1468cfa74e682,0x9f3e751a136951994a94ba74e505,0x27cf9b468cca74e503,0x9d3a64f9f2e8d1934a947a74e305,0x4c992a6cd913a7469f3e2d09f0a8d1834a8c0a74df88,0x4a95225ca8f326469b3624f9d067cf81427bea141ed1a2f2952754e938a74db8c,0x12244693262ca951264c83366bf9f3ddd09ed68506946833a345952a2b2952574e924a74cf8e,0x8f1a34891164c9892a4c2952a0cb970264c7f3663e9b35e4e9cea7ce713e7b7a13d850a0be8d1594a89fa548c11,0x22c489162c38f1a0c78f024c97f2a4bd9529e4b94ee64b75326389b359ce9aa674e4f3e7259f3d08f,0x870a04588fe2c57d1e33b8f1dd4890e24c86d264b5952994b94b25cb57325a5993110d,0x8301fc182fa243771623a8b15c468ad6346691e3b2911d6c890b24c857264a79524d8d,0x1fbf7d0203c8305dc384ea1c371121b78911b4588d22c5671a2b08d197c78cae3c755223a29120e0f,0x1ab568ddab370dd93970c5d3960e9d2f76e963b76ade3b44f1e1d7af0d8b],
#[0x1529d3a952902,0x14e9d1a952802,0x52a33e9529d529cda952604,0x9f3e751a3369d2994e9cba952505,0x27cf9b4684ba546553a5269d391529c7a952307,0x27cf99468caa5464d2a5229d38f529c6a952287,0x9b3664e9d2a7cf9342847a346352a5169d2894e9c3a952089,0x972a4cb972264c8f366469b362ce9b127ce873e7c2a345fd2a4f29d377529b7a951b0d,0x49931e54a8d325c499321cd9b0674e7f3e7bea141d51a0e68d1714a8b3a549953a4be9d35b529a4a950f90,0x11e3c5911e248910e4c9852a5419931fcd9aee74d6f3e7359f3da509eae8505546827a34520e,0x11a3448f1e1c991064c9812a53f9729f4b96f664c773663a9b35cce9cca7ce613e7afa13cc0e,0x10e14289120c58b023467f1e3be9325dca92ea54a712e534972d9cc96ca64c61366289b3528e,0x8305fc282f61c2791223b8b15d468cde3c6691e3b3911d84890be4c9592a4a5952910d,0xfdfbe8101dc182ea1416f0e136870dac486d224467162328b158468ab2346571e3248f1cf8e,0x7af1e3f7eee03f73020388301b4182d61c2650e1b0890d7c488b22c457162a88d14c8d,0x3262c19325ecd92d68cd63568adab552ddaa76ed92b76e91c3744e5c1d74e0d0c],
#[0x2a53a552a51ab56783,0x29d3a352a4fab56683,0x51a33e9d39b52a4cab56504,0x4f9f3a8509b4a8cca54a5d3a72aa549356a47ab56308,0x4f9f328d1954a8c9a54a453a71ea548b56a43ab56108,0x274e993e7cba3464d2a51e9d38d52a44ab56087,0x99325cd9b2a74e933e7c8a13e351a316951894a943a74e0d4a702a547f56a3cab55d8d,0x952a4cb971e64c8d366459b3624f9f0684f7f4683ea345e52a2ee952754e939a74dc54a6cea546556a27ab55211,0x24c88d2a545972a1cb970a64c83366bf9d35e4f9eee84f6d42835a345a52a2ba952594e928a74d30f,0x8d162c68d123c787264c19529fcb96fa64b793263b9b35d4e9ace7ce653e7b0a13ce8d,0x1162c48d161c68d0a3c783224409525fca94fa5cb773263a9b31acd9ad274d593e72b9f3d38e,0x10e141890e0458afe3457d1a33c8f1ddc890ea4c873264b89525aca94d25ca612e5ad993158e,0x203f7f0203e8301ec182f21c2771223a8b15bc68ace346651e3308f1d6c88eae44851264249324f8f,0xf9ebc7efddc07eea04073060378305b4282ce1c365121b089117c588b22c5571a29f8d18d0e,0x1ebc76fdf3a7efdcc080d20c1650a0ac87095c386aa2434f122248b10c0b,0x60b963260ad93152c992766c9333668da3344d1a1d6ad0d89],
#[0x15aad5ad5aa02,0xad5aa01,0x29d3a552a51ad5a783,0xa54a8d3a542a549f5aacdad5a605,0x28509f468cea74a6d4a732a549756ac9ad5a407,0x9f3a74f9f368d1994a8cba74e554a726a549156ac6ad5a289,0x9f3e650a12a8d1934a8c8a74a3d3a71aa548b56ac1ad5a009,0x26cd993e74b9f3e550a1268d1914a946a74e2d4a712a548756ac0ad59f8b,0x4c992e6cd953a7489f3e3d1a1168d1894a8c2a74e0d4a8fead5775aabaad59c8c,0x4a952264b8d326459b3624e9b067cf81427bda141e51a2ee952754e937a74dad4a6caa546156a1fab54a90,0x911e349931654a89326419b35fcf9cee7cf75427b4a1419d1a2ca952574e921a74cd8d,0x8d1a2478d0a44883264c09529fcb94f264c77366389b35bce9ac274e5f3e72d9f3d60d,0x22c489162c38f1a0c78f024c97f2a4bd9529e4b94ee64b75326389b359ce9aa674e4f3e7249f3d08f,0x21c2811623f8b15f478cee3c775223b99121c4990de4c96b2a4b3952994b94b25cb57325a7993120f,0x7efdf407ef604079060bb8709d4386e624371122378b11ac58ad2345651a3308f196478eae4474b224219320911,0x1fbf77020378301ac182d2141630e130870d74486b224457162278b1520b,0x3d78e9f3d72f9f387efdbc080ca0c061060ae85054c3849e1c3471219f8910a8c,0x5ab15ae58a97ad52c17a762c12b2609193144c992066c8d89],
#[0xaf5ea01,0x15ab54af5e982,0x53a746a53a156acfaf5e684,0x1468d0a74e7d4a73aad49b5ab4caf5e586,0x27cf9d468cda74e654a92aad5915ab47af5e307,0x13e7cda13e651a32e952954e9c9a9523d5ab16b56875eb42af5e08a,0x4d9b327ce973e7caa13e4d1a3229528d4e9c5a94e254a90ead5815eb3faf5df0c,0x26cd993e7caa3423d1a31a9528b4e9c4a9520d5aafeb557d5eb3caf5dd8b,0x4c992a6cd933a6c79f3e3509f128d087468c2a5460d2a5029d37f529bea951e55a8eaad5735ab35af5d990,0x12644895263ca951a5cb8b326449b360cf9efe85077468baa545b52a4d69d365529aba95148e,0x911e2c99312549852a541972e04c98fe6cc7b366bc9d35d4e9ce67ce713e7b7a13d850a0b68d1594a89da548691,0x4589122c5871e3418f1e04992fe5497b2a53c9729dcc96ea64c71366349b359ce9aae74e4f3e7259f3d110,0x890e1c4890a2c5831a3408f1dfc890fa4c8792a53b972dbcc96d664c693662e9b3560d,0x1060c0870dfc486fa2447b162bb8d19d478ce23c76f22434932594a92b654a592e521972cd8e,0xfdf3e7efdec080ee0c1750a0b78709ac486d224467162318b158468aae346531e3218f1cd8e,0xf9eba7cf9cbf7ce1fbf6f01fb3810194180c60c1610a0ab85094c384a21c34d121a28910f0e,0x76edd3c76ddebc6af9f347ef99bf7eca04059060298305389,0x2a4e9d5a74cad42556a522b568d62b44b161d5ab0c88],
#[0x15ebd6b162a82,0x15aad5b162a02,0xab529d6ab4abd7a362bd0b162785,0xa9529d5ab4abd6a35ebd0b162785,0x28d1a14e9cfa9526d5ab32b56975ebcab162487,0x14284fa346753a536a539952a4bab52555ab26b56915ebc7b16230a,0x27cf9b4284ba346552a5269d39152a46ab56256ab0abd78362bc0b161f8b,0x4d9b327cf9542848a3463d2a31a9d38b529c3a952156aafebd67d5ebbcb161d8c,0x4c992e6cd953e7c7a13e2d1a312952834e9c0a951fd5a8eead5755aab8ad59bd7acdabd76b62bb2b161890,0x264c95366499b3644f9d1a7cf8b42843a342151a306952814e9bfa94de54a8eead47156ab7ad55a56accebd76562bacb161593,0x254a93325c7993234d9b167cf834283fa345f52a4ee9d2754e9b9a94da54a8cead45756aa7ad54a0f,0x24478b2644493261ca95065cb813263f9b35e4e9aea7ce713e7b7a13d7d0a0b68d059468aba544d8f,0x4589122c5871e3418f1e04992fe5497b2a53c9729dcc96ea64c71366349b359ce9aae74e4f3e7259f3d110,0x870e0458afe345791e3bb911dd4890e64c96f2a4b495299cb94b65cb59325a9993138d,0x4183021c37f1223e8b11e468aee346751e3398f1dc488ed64486926433932594a92ba54a592e523972cf90,0x3f7efa0c077060ba8709bc386d624469162328b158c68ab2346571e3258f1d10c,0x3b76e9e3b70f5e377cf1b3e7cd5fbf6901faf81016c182ae1413d0a112870888c,0x1c376ce5c3574e9a3b76c9e3b58f5e2b7cf153e7aa5f3e4efdf267efd18b,0x3568d1b3566ddbb270dd8b970c1d385ee9cae74e96bb74addbb54f1d9e78f090c],
#[0x162c57b366a02,0x2bd7ab62c54b366903,0x2c57a962c53b366883,0x55ab52bd7a762c52b366784,0x2a54a556a51ab56857af3ec589d66c4cb366587,0x29d3a552a51af5a7d7af3ac589b66c4bb366507,0x28d09f468cea74a6d4a732a549756a4aad564d7ad22bd78f62c46b36608b,0x27cf9d4284da346652a52e9d39552a49ab56357af16c588766c3fb365f0b,0x26cd993a74b9f3e5509f268d1914a946a74e2d4a712a548756ac0af59fd7aefac587766c32b36580f,0x4c992e6cd953a7489f3e3d1a1168d1894a8c3a54a153a706a547f56abbad59d57ace2bd76f62bb4b161990,0x264b93326489b323cd9b1a74d8b3e7c4a13e0d1a3029527f4e93ca74ddd4a8eaad46756ab2ad556d6acb2bd6575eba8b15ca93,0x254a932e5c899323cd991a6cd8b3a7439f3a14f9f068d17f4a8bca749dd3a6eaa536f52a35ab516d5aab2b554b5ab22af58d93,0x49931e54a8d2e545992e24c990e6cd833e73f9f3df51a0ea8d1714a8b4a5499d3a4c29d35f529a5a951110,0x468b1234687223c1932204a94fe5ca793263b9b35bce9abe74e5b3e72c9f3d58c,0x1122418b120468cfe3c67b1e3bc9121dc992ea549712a537972d94c96be64c5b366249b34f8e,0x1060bf8709e4488ee2c5751a2b78d19b478cd23c767223b091217c990b24c9572a4a49528f8e,0x10203e8301e4282ee24375122388b11b458ad6346651e32d8f1d6488ea24484b2641f9324c8e,0x1e3c76fdf3a7efdcc080d20c1650a0ac87095c386aa2434f122248b10b0b,0x70ddb3a70d5d3a68eddb278f163e78adf3d54fdf277efd209,0x66c993466c1ab45eddaac70dd5ba709dd394ae9d2476e8d89,0x305cb982f5ac98ac66c95b366a1a334ed1a256ad12356a85b353edda9b6ed8a8c],
#[0x2c58a966cd1b56a783,0x56ad52c58a766ccfb56a684,0x156ad3af5e958b146cd89d66ccdb56a606,0x53a74aa54a35aacfaf5a758b136cd9956acc8b56a388,0x14e952a74e8d4a942ad59f62bcdb162659b12acd9936acc7b56a30a,0x27cf9d468cda74e654a92aad5915ab47af5e358b116cd88166cbfb569d8b,0x13e7cda342651a32e952954e9c9a9523d5ab16b56895eb43af5e158b106cd9776acb5b569a0e,0x26cd993e74a9f3e4d0a11e8d18d4a945a74a253a70ea548356abfad55e57aeeec587566c2bb36540f,0x264c95366c99f3e3509f128d087468c2a5460d2a5029d37f529bda951e55a8eaad5715aab5ad59a57accebd76562badb161613,0x254a932e54899323cd9b1674d873a7429f3e0d1a2fe952774e9baa951ad5a8b2ad5575aaa1ad58e0f,0x952a44b951e64b8d326459b3624e9d067cf81427bea141ed1a0f28d1774a93aa74dbd4a6caa546356a22ab54e91,0x932234a931654a892e543972e14c99066cd7f3a6bc9f3ddd09eda8506b46834a3459d2a2b6952594e927a74d291,0x22c5871a3418f1e04990fe4c97d2a4bc9529dcb96ea64b71326379b3594e9a9a74e453e71f9f3cb8f,0x21c2811623f8b15f478cee3c775223b99121c4990de4c96b2a4b3952994b94b25cb57325a7993118f,0x203f7d0203d8301e4182ee1c375121b98911c4588da2c56b1a3328f196c78eb24474f224249320e8f,0x7efdf4080ee0c1750a0b78709b4386d624369122338b119458ac2346571e3238f1cf8d,0x76edd3c76e1ebc6ef9f357efda407ebe0405b060ab8504e89,0x1ab468ddab370dd93a70c1d395ee9d2d76e963b76ade3b40f1e1b7af090b,0x305cb982f5ac98ac66c95b366a1a334ed1a256ad12356a85b353edda9c6ed8b0c,0xb15ab58b14ae589d7ad4ac172460bd13160819303ec989b64c8a8a],
#[0x2ad5a75ab52af5e8d8b142cd99b6ad4cb76e507,0x152a53ab568d8b13ecd9996ad4ab76e406,0x2952a34e950a9527d5ab36bd79962c4bb3663dab316d5a896ed43b76e10b,0x2951a14e9cfa952755a936bd6995ebcbb162559b31ad59896ad43b76e08b,0x4f9f368d099468cba54a553a726a548f56ac5ad5a257ad0ebd78562c41b365ddab2d6d5a696ed2fb76d690,0x274e993e7cba3464d2a51e9d38d52a44ab560d6ab02bd77f62bbeb161e59b0d2cd9676aca5b56908f,0x993254d9b2674d8f3e7c6a142251a30e952834e9bfa94df54a8f6ad5755aab6ad59ad7acd2bd76762bafb161691,0x12a549972e44c991e6cc8d366c59d3a1cf9d0a7cf83468bfa545e53a6eea536f52a36ab516d5aab2b554d5ab23af58e12,0x1264c7952a34b971664c89366c19f3dfd09eee8d075468b9a549a53a4c69d361529a7a95128e,0x24488f264c6952a2cb95125cb87325c299320cd9b0274d7b3e73c9f3ddd09ee28506f46836a345ad2a2c69525f4e92ba74d513,0x23468b1e3c491221ca930654a812e5bf9931f4d9aee74d6b3e7349f3d9d09ea28504b46823a344f8f,0x10e14189120458afe3457d1a33d8f1ddc990ea4c9712a4b59529a4b94c25cb5f325ac993158e,0x8301fc182fa243771623a8b15c468ad6346691e3328f1d8c890b24c855264a79524d0d,0x1fbf7701fb88101bc180d60c1690a0b2870984386be24459162288b1528b,0x7cf5d3e7ce5fbe70fdfb780fd9c080ca0c063060b085055c384a61c34d121a38910f8d,0x6ed9b386ed5d3968e9d3376e993b76c1e3b58f5e2b7cf143e7a9df3e4afdf247efd00d,0x17ad5cc172d64c163264ad9b254d19a768d1235688dab53ed9a9c6ed4b8b,0x4a89227468d3a4449d2a1529cfaa4e715a736ad41856a4a09],
#[0x53a74aa54a35eb4faf5e758b136cd89766ccab56a45bb51eddb8d72dc4b97218c,0xa346853a73ea549b56accaf5a5d8b12acd88d66cc5b56615ab506ddb8172dbcb971d8d,0x28d0a14a94fa74e754a936ad5995ebcab1624d9b316d5a836edbfb971d8b,0x9d366cf9f328d1954a949a74e3d4a71aa548b56ac3af5a0d7af02c587f66c39b365c5ab2bed5a596ed25b76d091,0x26cd993e7caa13e451a31e9d28b4e9c4a94e154a906ad57f5ab3eaf59e58aeeec587566c2db36560f,0x972e54c99266cd8f3e7c5a3460d2a4fe9d27d4e9bda951dd5a8d6ad5695aab1ad597d7acb6bd75962ba4b161091,0x12a548972a3cc971a64c8b366c49d3a0cf9f0284f7d4283da341e51a2ee952754e937a74db54a6caa546156a22ab54e12,0x24c88d2a545972a1cb970a64c83366bf9d35e4f9eee84f6d42835a345a52a2ba952594e928a74d28f,0x23c78d26445932624a950e5cb83326409b31fcd9afa74d773e7baa141951a0c28d15f4a8a7a54928f,0x2345891a343911e0c9910254a7f2e53c9931dcd9ade74d613a72e9f3d60b,0x4183022447f1623d8b15e468cee3c6751e3b9911db4890d64c869264b3952584a94ba5ca4f2e5a4992cb90,0x1fbf7d01fbc8305dc282ea1c271121b78911ac588d22c5671a2af8d196c78cae3c7512239f9120a8f,0x3d78e9f3d72f9f387efdbc080ca0c061060ae85054c3849e1c3491219f8910b0c,0xeddba78edb3d78d5f3d68fdf337efd9407eb20405706028830528a,0xd5a336ed59376cc5c3760e5c2e74e16ba74b1dba56edda778eca0a,0x162b54b16275ab12ae58917ac46bd6a260b50b05c8182f3ec581b64c0c0b],
#[0xa3467d3a736a549956acaaf5e4d8b11ecd9876ad3fb769f5bb6f6e5b7172e37bb7590d,0x51a13e8d19d4e94da94e654a92ead4955aac9af5a457af1ec588d66cc1b569fdbb6eee5c6976e2fbb75610,0x1366cc9d365cf9f2a8d091468c7a54a353a716a548756a40ad59fd7aefac587766c31b36578e,0x4c992e6cd953e7489f3e3d1a1168d1894a8c3a54a153a706a547f56abbad59d57ace2bd76f62bb4b161990,0x254a93325c7993234d9b1674d853e7c1a341fd1a2fa952774e9baa94da54a8cead45756aa8ad54d8f,0x49911e5498d2a545972e24c990e6cc83366c09d35fcf9cfa7cf7b427baa141cd1a0e28d16f4a8b3a549953a4b69d3595299fa950c94,0x8f1e2c891124c9872a5419931fcd9aee74d713a7379f39b4f9ed684f594682ba34538d,0x23468b1e3c4911e149930654a812e5bf992decc98f26cd753a6b49d399cf9eca84f474281fa340c0f,0x89121c58b0634681223bf9121f4992f254a772e538972dbcc96d664c693662f9b3560d,0x8101fc182fa1c3771223a8b11cc58ae2346691e3328f1d8488eb24485726428932528d,0x1fbf7701fb88101bc180d60c1690a0b2870984386be24459162278b1528b,0x1d3972e9d3876e9bbb76d5ebc64f9eb07cf97bf7cb9fbf5901fa4810100b,0x1bb76ce5c3574e9a3b76c9e3b58f5e2b7cf153e7aa5f3e4efdf257efd10b,0xc172f60bd73160b593258cd92b66cd53466a5a344ed5a266ad51b66a85bb53eddb1b6edcb0e,0xd8034700183a00b1d0a50e8d26787923c4089e2240f121e7c98d3e5028b],
#[0x9f3e6d1a12e951954e949a74e454a71ea548d56ac4ad561d6ad0abd78362c40b361dd9b2ead5a656ed2cb76d591,0x4c992a6cd913a7469f3e2d09f0e85085468c1a546053a6fea547756ab7ad559d7accabd76162babb161490,0x952a4cb952264b8f326469b362ce9b0a7cf834683fa345f52a4ee9d375529b5a951a55a8aead5555aa9dad58411,0x1223c693262ca951264b83326409b35fce9cee7cf75427b3a341951a2c6951574a927a748e0e,0x11a3448f1e1c991064c9812a53f9729f4b96f664c773663a9b35cce9cca7ce613e7afa13ca0e,0x890e1458b06345811e3bf911dec890f24c9772a53a9729b4b96d664c673662c9b3558d,0x890e0c589023467f1e33d8f1de4890ee4c9752a537972d94c96be64c5b366239b34f8d,0x20c17f0a0be870de4588ee2c5751a2b88d19bc78cd63c769223b2912184990ba4c9592a4a7952928f,0x78eddbe7ae9f3e72fdf387efdbc07ece0c065060b085055c384a61c34f121a38910f8d,0x1c376ee9cb574e9a3b74cddbb64f1dad7af163e7aadf3e52fdf277efd28b,0x18b060c982f64c573264b59b358d1a2b6ad14b56a9db354cddaa56ed91b76e85c373ee1c1572e0a0f,0x2d58b182e56c17a964c13b2629593248cd92168ccd88],
#[0x4b972a64c93366c79f3a2cf9f128d083468c0a549fd3a4fa9d37b529bba951d55a8d2ad5675aab0ad59757acb2bd75762ba2b160e94,0x254a912e547993234d9b127ce833e7c0a13df50a0f68d079468bba549d53a6dea546556a23ab54f8f,0x11e34691222c99312549852a541972e04c98fe6cc7d366bc9d39d4f9ce27cf6f427b0a1417d1a0b68d1594a8a0a548d12,0x458b12346871e3c1912204a94fe64b773263a9b31bcd9ad674d5b3e72c9f3d58c,0x224483162c08d19fc78cfa3c77b2643b9325d4a92e254a6f2e533972d94c96c264c5f366279b3518f,0x214183121c08b15fc68af6346791e3bb9121d4990e24c96f2a4b495299cb94ba5cb59325ab993148f,0x8301fc182fa243771623a8b15c468ad6346691e3328f1d8c890b24c855264a79524d0d,0x3b76e9e3b72f1e387cf5bbf7cd5fbf6901fb081017c180b20c1570a0a28708e8c,0x6ed5ab76ed1cb866e9d3276e97bb76b5e3b50f1e257af123e7889f3d42f9f1d7ef8c8d,0xb962d60bd63260ad93154c992966c93b46691a343ed5a1e6ad490a,0xad5aa58ad4ac589d6ac4ab96235eb51305c7d82f3ac581a64c0a0a],
#[0x458b12346871e3c1912204a94fe64b773263a9b31bcd9ad674d5d3e72c9f3d58c,0x850604588fe2c57d1e33b8f1dd488ee24486f264369325aca94ca5cb57325a5993108d,0x10203f8301f4182f21c3771223a8b11c458ade345691a3338f198478ebe4485726426932518e,0x3f7eee03f71020378301b4182d61c2650e1b0890d74488b22c457162a78d14a8c,0xf5e3b7ef9d3f7ee604069060b2850564386ae2434f122248b10c8a,0x1cb870e9d3776e9abb76d1e3b62f1e307af17be7ab5fbe58fdfab80fcd8b,0xbd62b5eb55305aa182f4ec582664c12b2628d93244cd91d66cc78a],
#[0x20407f060be890ddc488ea2c473162b88d15ac68cd23c6651e3b0911d64890ae4c853264a7952490f,0x7cf5e3f7eee03f75020398305bc282ce1c365121b089117c588b22c5571a2a18d18d8d,0x76edd3c76ddebc6af9f347ef99bf7eca04059060298305389,0x3a72e5d3a70edd3776edabc76cdebc64f9e317cf583f7cbdfbf5901fa4810108c,0x68cd9b568c9b3560ddb2f6edd6b970b1d3a56edd2576ed109,0x7001b3a00d1d1860e8f2e789163e50a9f2a50f96247cb8f3e6060a],
#[0xe9cb774e9abb74d1dbb66f1db078f17bd78b5f3e58fdf2b7efd50a,0x19b264d19b16ad17b56ab5bb658e1bab72e14ba709dd394ce9d2476e8e0b,0x3260bd9315acd92c68cd5b468a5ab450d5aa66cd52b76a8dbb642ddb9f70dce0c,0x4a851a544893a3429d2204e94fa84a714a736a9397569c989],
#[0x15ab54b15a958b13ad589572c46bd6a260b8fb05e758af34c581964c098b,0x991254e912274a894a742a939f569cf2b50715a936ad51656ac90a],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
#[],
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
    (cut k=k+1 ∨ value k (cut k-1) (k-2) (k-1) < 868220928) ∧
    (stop k=119 ∨ 869619029 ≤ value k (stop k) 0 1)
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

private theorem complete (q : ℕ) (lo : 868220928≤q) (hi : q<869619029) (yes : ordered q) : q∈emitted := by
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
    868220928 ≤ q ∧ q < 869619029 ∧ ordered q := by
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
  let offset := value - 868220928
  (state.1 ||| 2 ^ offset, if state.1.testBit offset then state.2 else state.2 + 1)

private def tracks (state : ℕ × ℕ) (s : Finset ℕ) : Prop :=
  (∀ q, q ∈ s ↔ 868220928 ≤ q ∧ state.1.testBit (q - 868220928) = true) ∧
    state.2 = s.card

private theorem tracks_empty : tracks (0, 0) ∅ := by
  constructor <;> simp

private theorem tracks_push (state : ℕ × ℕ) (s : Finset ℕ) (value : ℕ)
    (valid : tracks state s) (lo : 868220928 ≤ value) : tracks (pushBit state value) (insert value s) := by
  constructor
  · intro q
    change q ∈ insert value s ↔ 868220928 ≤ q ∧
      (state.1 ||| 2 ^ (value - 868220928)).testBit (q - 868220928) = true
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
    · have bit : state.1.testBit (value - 868220928) = false := by
        cases test : state.1.testBit (value - 868220928) with
        | false => rfl
        | true => exact (seen ((valid.1 value).mpr ⟨lo, test⟩)).elim
      simp [pushBit, bit, valid.2, Finset.card_insert_of_notMem seen]

private theorem tracks_fold (xs : List ℕ) (state : ℕ × ℕ) (s : Finset ℕ)
    (valid : tracks state s) (bounded : ∀ q ∈ xs, 868220928 ≤ q) :
    tracks (xs.foldl pushBit state) (xs.toFinset ∪ s) := by
  induction xs generalizing state s with
  | nil => simpa using valid
  | cons x xs ih =>
    have low := bounded x (by simp)
    have tail : ∀ q ∈ xs, 868220928 ≤ q := fun q h => bounded q (List.mem_cons_of_mem x h)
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

private theorem law (q : ℕ) : q∈points ↔ 868220928≤q ∧ q<868220928+1398101 ∧ support q := by
  have memberships : q∈lowPoints ↔ (868220928≤q ∧ q<869619029 ∧ ordered q) := by
    rw [← emissionsEq]
    exact ⟨sound q,fun h => complete q h.1 h.2.1 h.2.2⟩
  change _ ↔ 868220928≤q ∧ q<869619029 ∧ support q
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
private theorem finalCount : state58.2 = 8029 := by decide +kernel

private theorem distinct : points.toFinset.card = 8029 := by
  have bounded : ∀ q ∈ points, 868220928 ≤ q := fun q h => ((law q).mp h).1
  have certificate := tracks_fold points state0 ∅ tracks_empty bounded
  rw [foldPoints, Finset.union_empty] at certificate
  exact certificate.2.symm.trans finalCount

set_option maxRecDepth 12000 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1
  have computed := relative_count support points 868220928 1398101 8029 1390072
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
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 868220928 + offset at total
    rw [← weight_eq i (by omega),← weight_eq j (by omega),← weight_eq k (by omega),← weight_eq l cap] at total
    exact total
  · change rowWeight i + rowWeight j + rowWeight k + rowWeight l = 868220928 + offset
    rw [weight_eq i (by omega),weight_eq j (by omega),weight_eq k (by omega),weight_eq l cap] at total
    exact total

end Grid85
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := Grid85.answer
