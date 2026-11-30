import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib


namespace FourthRep
open Finset
theorem minimum_sum (A T : Finset ℕ) (w : ℕ → ℕ) (cap : ℕ)
    (left : ∀ a ∈ A, w a ≤ cap) (right : ∀ t ∈ T \ A, cap ≤ w t)
    (card : A.card ≤ T.card) : (∑ a ∈ A, w a) ≤ ∑ t ∈ T, w t := by
  have ac := card_sdiff_add_card_inter A T
  have tc := card_sdiff_add_card_inter T A
  rw [inter_comm T A] at tc
  have diff : (A\T).card ≤ (T\A).card := by omega
  have l : (∑ a ∈ A\T, w a) ≤ (A\T).card * cap := by
    calc
      _ ≤ ∑ _a ∈ A\T, cap := sum_le_sum (fun a ha => left a (mem_sdiff.mp ha).1)
      _ = _ := by simp
  have r : (T\A).card * cap ≤ ∑ t ∈ T\A, w t := by
    calc
      _ = ∑ _t ∈ T\A, cap := by simp
      _ ≤ _ := sum_le_sum right
  have a := sum_sdiff (f:=w) (inter_subset_left (s₁:=A) (s₂:=T))
  have t := sum_sdiff (f:=w) (inter_subset_left (s₁:=T) (s₂:=A))
  rw [sdiff_inter_self_left] at a t
  rw [inter_comm T A] at t
  have dc := Nat.mul_le_mul_right cap diff
  omega

end FourthRep

namespace SparseExchangePoints

open Finset

/-- Search only subsets with the requested cardinality and cost within the remaining cap. -/
def scan (hit : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], k, _, acc => k == 0 && hit acc
  | x::xs, k, cap, acc =>
      if k = 0 then hit acc
      else if cap < k*x then false
      else scan hit xs k cap acc || scan hit xs (k-1) (cap-x) (acc+x)

/-- Every actual subset is detected. The order assumption justifies the cheap product bound. -/
theorem detects (hit : ℕ → Bool) (xs : List ℕ) (s : Finset ℕ) (k cap acc : ℕ)
    (ordered : xs.Pairwise (· ≤ ·)) (contained : s ⊆ xs.toFinset) (card : s.card = k)
    (fits : (∑ i ∈ s, i) ≤ cap) (found : hit (acc + (∑ i ∈ s, i)) = true) :
    scan hit xs k cap acc = true := by
  induction xs generalizing s k cap acc with
  | nil =>
      have empty : s = ∅ := Finset.subset_empty.mp (by simpa using contained)
      subst s
      simp only [Finset.card_empty] at card
      subst k
      simpa [scan] using found
  | cons x xs ih =>
      by_cases zero : k = 0
      · have empty : s = ∅ := Finset.card_eq_zero.mp (card.trans zero)
        subst s
        subst k
        simpa [scan] using found
      have ord := List.pairwise_cons.mp ordered
      have minEvery (t : ℕ) (ht : t ∈ s) : x ≤ t := by
        rcases List.mem_cons.mp (List.mem_toFinset.mp (contained ht)) with same | tail
        · omega
        · exact ord.1 t tail
      have lb : k*x ≤ ∑ t ∈ s, t := by
        calc
          k*x = ∑ _t ∈ s, x := by simp [card, Nat.mul_comm]
          _ ≤ _ := sum_le_sum minEvery
      have enough : ¬cap < k*x := by omega
      rw [scan,if_neg zero,if_neg enough,Bool.or_eq_true]
      by_cases picked : x ∈ s
      · right
        let t := s.erase x
        have tSub : t ⊆ xs.toFinset := by
          intro v hv
          have er := mem_erase.mp hv
          rcases List.mem_cons.mp (List.mem_toFinset.mp (contained er.2)) with eq | tail
          · exact False.elim (er.1 eq)
          · exact List.mem_toFinset.mpr tail
        have tCard : t.card = k-1 := by
          simp [t,card_erase_of_mem picked,card]
        have tSum : (∑ i ∈ t, i) + x = ∑ i ∈ s, i := sum_erase_add s (fun v => v) picked
        have tFit : (∑ i ∈ t, i) ≤ cap-x := by omega
        have tFound : hit (acc+x + (∑ i ∈ t, i))=true := by
          rw [show acc+x + (∑ i ∈ t, i) = acc + (∑ i ∈ s, i) by omega]
          exact found
        exact ih t (k-1) (cap-x) (acc+x) ord.2 tSub tCard tFit tFound
      · left
        have tail : s ⊆ xs.toFinset := by
          intro v hv
          rcases List.mem_cons.mp (List.mem_toFinset.mp (contained hv)) with eq | inside
          · exact False.elim (picked (eq ▸ hv))
          · exact List.mem_toFinset.mpr inside
        exact ih s k cap acc ord.2 tail card fits found

def rejectedDemand (pts : List ℕ) (base small : ℕ) (hit : ℕ → Bool) (u : ℕ) : Bool :=
  pts.any (fun q => decide (base+u+small ≤ q) && !(hit (q-base-u)))

private theorem excludes (base cap jA jB smallA smallB : ℕ)
    (down up qs : List ℕ) (hit : ℕ → Bool)
    (downSorted : down.Pairwise (· ≤ ·)) (upSorted : up.Pairwise (· ≤ ·))
    (upper : ∀ q ∈ qs, q ≤ base+cap)
    (floorA : ∀ a ⊆ down.toFinset, a.card=jA → smallA ≤ ∑ i ∈ a,i)
    (floorB : ∀ b ⊆ up.toFinset, b.card=jB → smallB ≤ ∑ i ∈ b,i)
    (high : scan (rejectedDemand qs base smallA hit) up jB (cap-smallA) 0 = false)
    (low : scan hit down jA (cap-smallB) 0 = false)
    (a b : Finset ℕ) (ha : a ⊆ down.toFinset) (hb : b ⊆ up.toFinset)
    (ca : a.card=jA) (cb : b.card=jB) {q : ℕ} (hq : q∈qs) :
    q ≠ base + (∑ i ∈ a,i) + (∑ i ∈ b,i) := by
  intro equality
  let ca' := ∑ i ∈ a,i
  let cb' := ∑ i ∈ b,i
  have ma : smallA ≤ ca' := floorA a ha ca
  have mb : smallB ≤ cb' := floorB b hb cb
  have qmax := upper q hq
  have eql : q = base+ca'+cb' := equality
  have hbfit : cb' ≤ cap-smallA := by omega
  have hafit : ca' ≤ cap-smallB := by omega
  have valid : hit (q-base-cb')=true := by
    cases bit : hit (q-base-cb') with
    | true => rfl
    | false =>
        have bad : rejectedDemand qs base smallA hit cb'=true := by
          apply List.any_eq_true.mpr
          exact ⟨q,hq,by simp [bit,show base+cb'+smallA≤q by omega]⟩
        have yes := detects (rejectedDemand qs base smallA hit) up b jB (cap-smallA) 0
          upSorted hb cb hbfit (by simpa only [Nat.zero_add] using bad)
        rw [high] at yes
        contradiction
  have hitA : hit ca'=true := by
    rw [show ca'=q-base-cb' by omega]
    exact valid
  have yes := detects hit down a jA (cap-smallB) 0
    downSorted ha ca hafit (by simpa only [Nat.zero_add] using hitA)
  rw [low] at yes
  contradiction

private theorem scan_reassemble (hit : Nat → Bool) (x : Nat) (xs : List Nat) (k cap acc : Nat)
    (notZero : k ≠ 0) (enough : ¬ cap < k*x)
    (skipNoHit : scan hit xs k cap acc = false)
    (takeNoHit : scan hit xs (k-1) (cap-x) (acc+x) = false) :
    scan hit (x::xs) k cap acc = false := by
  rw [scan,if_neg notZero,if_neg enough,skipNoHit,takeNoHit] <;> rfl


private def downCost : List ℕ := [7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
private def upCost : List ℕ := [2482181,4121116,5878950,7761299,8417408,10474737,11922654,12670189,16652701,22956131,24923122,25935510,28019319,35959209,39685480,46353853,47758671,50641668,55153790,61532184,66597817,71913893]
private def queries : List ℕ := [203558415,203755684,204189487,204214524,204726258,204770821,205531130,206271853,206357657,206365193,208123027,208281705,208467305,208477302,209077266,209337036,210005376,210661485,211546880,212989424,214166731,214914266]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem downOrder : downCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem upOrder : upCost.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem qBound : ∀ q ∈ queries, q ≤ 145918307+68995959 := by decide +kernel

private theorem floor (u v : Finset ℕ) (j edge ans : ℕ)
    (shape : u.card=j) (val : (∑ i ∈ u,i)=ans)
    (inside : ∀ i∈u, i≤edge) (outside : ∀ i∈v\u, edge ≤ i)
    (s : Finset ℕ) (sub : s ⊆ v) (hc : s.card=j) :
    ans ≤ ∑ i ∈ s,i := by
  rw [← val]
  exact FourthRep.minimum_sum u s id edge inside
    (fun i hi => outside i (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩))
    (by omega)


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in

/-- Search the packed sorted values using a fuel bound and exact natural-number extraction. -/
private def packedDemand (words query : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, lo, hi =>
    if lo < hi then
      let m := (lo+hi)/2
      let v := (words >>> (27*m)) &&& 134217727
      if query == v then true
      else if query < v then packedDemand words query f lo m
      else packedDemand words query f (m+1) hi
    else false

private def hit4Block0 (q : ℕ) : Bool := packedDemand 0x2d76f3c5aed58cb5d95f16ba2a12d7162a5ad8fecb58dd416b0cde2d5fbf85abe724b57b9216af5d32d5c7865ab7408b55fab16aa8772d53fd85a9c6c4b5381f96a54412d47e005a8d6c0b50cac96a17f32d35e185a66368b4b6f616963db2d2c75e5a579d0b4a69f9693c062d258445a4323cb4828a968ef1f2d1d5605a39ae8b45c3b9688df32d1169c5a21a64b438ce16813d22d0149259ffa34b3f2a8967e2df q 6 0 48
private def hit4Block1 (q : ℕ) : Bool := packedDemand 0x2dfb7945bf5accb7eb4916fae2c2df583a5bea5e0b7b80716f6ee92de76ca5bc5b94b7825416f00682dd5eea5ba6948b73b0d96e753f2dcc6445b85138b6faeb16df3312dbe0b65b7590cb6e76496dcc242db8e585b7075cb6d4de16d61a92dab4d25b48874b68c4016cf58f2d9e06e5b34ff4b6578296ca9ee2d93b205b1a69cb62d4816c489e2d884485b0fc24b6128716c07da2d80f545afd51cb5f35e96bbfb0 q 6 0 48
private def hit4Block2 (q : ℕ) : Bool := packedDemand 0x2e8d0f25d15cb8ba2764974389d2e8388c5d07008b9d466173968f2e6e4b05cd9b20b9b34e17357f32e67ba25ccbc3cb98401172c6e22e54c6a5ca4380b929df172316d2e4582a5c867e0b9069b171e83e2e3cdd25c79730b8dc48971b02c2e356d25c68d14b8bf0117165e42e2abd25c503b0b89dea970ec1d2e1beda5c1f1c8b8391d970658a2e0bb6c5c0daa4b81ae197033022e039f85c06d78b8062396fff74 q 6 0 48
private def hit4Block3 (q : ℕ) : Bool := packedDemand 0x2f18d425e2c988bc571b1789e3b2f127a25e228b0bc3c331786f902f0bb3c5e16578bc1a37978059f2ef9f705de3474bbaeab177250a2ee3ae45dc6db4bb8d66977180f2edf0f85dbcc90bb7881176d6ea2ed40fa5d9f6e0bb3a8e97674ed2ecbbc45d95000bb253c17645112ec59e65d89fecbb08431760a8b2eb88185d6b768ba87e59750e592e9f1805d39ac0ba6afd974bb5f2e956c85d28bccba3a4f174732c q 6 0 48
private def hit4Block4 (q : ℕ) : Bool := packedDemand 0x2faea8a5f56b80bead6b17d13782f9aada5f35134be632b17cb7fd2f951cc5f25b1cbe2b5597c48022f859c05f07394be081a17c10232f7d68a5eedbc4bdd98c97bb0cb2f75cac5ee3f78bdc28597b72252f6d1a25ed66e8bdac6b17b49bf2f687b25ecfb08bd8a1617b11872f61a385ec1c10bd778517ad6f82f55ea45ea8114bd451f97a68772f4921a5e83cd0bcef68979dc2c2f37d785e61548bc83ca9790513 q 6 0 48
private def hit4Block5 (q : ℕ) : Bool := packedDemand 0x30411186074a94c0e595981ba8e3032014605ca68c0a8b21812c1b30235f860457a4c088db1810dc0302053e603cfbcc055b3980a650301014a601f4b0c03bed18056ed3009aca600feacc017f01802ae830046dc6004dccbfe82d17fc6f92ff529a5fe03c4bfbdce17f685f2feca585fd8e04bfa9f997f440f2fe3a045fa9780bf4b6497e89892fcd6cc5f87bbcbf0a2a97dc60a2fb57725f67148beccbe17d7c0c q 6 0 48
private def hit4Block6 (q : ℕ) : Bool := packedDemand 0x30d247461a28a0c33a959864aef30c48686185d84c30990985f24e30bdc646174218c2d88e1859fa730ad77c615729cc2a370185443b30a4d9661427c4c25bbd1848d2c308d6c86119848c21b329842eb03081b8660ffab0c1fdf0183e6b6307cbb460f86f8c1ef8c983d79f307835260f05b4c1de9d183aa8e306e4ac60cdf1cc18db81831a57305624660a3464c13da9982727d304c1166093d58c10fcb98210b0 q 6 0 48
private def hit4Block7 (q : ℕ) : Bool := packedDemand 0x315df0c62bb7a0c5669d98abaa83155ca862ab078c5549e98a851131500326298aa4c5214c18a41733141bde625fa24c4a37e1891fef31226fa624062cc47bfb188c2e53117c44622b8d0c4546698899b6310e200621aeacc429c8188440231039d061ffb58c3f585187b01130f5d8061e71a4c3caf7987784330ef06461d6364c38f80187166530e08c861bdfb4c36d1a186d0e030d928661b0fb8c35ca3986abd3 q 6 0 48
private def hit4Block8 (q : ℕ) : Bool := packedDemand 0x3220f6c643ea14c8777299080643204e426407e24c7fa9d98fe0e331f452863dff3cc7a4e698f472831e760663ca6e0c7894e98ec62331d425663a7f58c73dab18e691931c72a46380664c6f46398dda8c31b5af66369428c6bc5f98d754331a7568634d57cc6932418d1e5d31a3a886340fdcc6775818c75cf318c4ca630ffa0c61c3718c287331826ec630397cc5e70c18b92f73165e1062cb8b0c58e0798b058c q 6 0 48
private def hit4Block9 (q : ℕ) : Bool := packedDemand 0x32c56c0658598ccb08a6195d98e32b5304655ad3cca943e9951efc32a2496653b570ca5785994aeb63290ffc6520c18ca3a1e1941643327bbee64f643cc9ebce993d3ba327773e64ec5a4c9d60899380c0326e18a64d996cc97eff192e0e8325bc8664b034cc951211926e98324d8e66487f54c8f6fb991c8b832365fc646c6b4c8ce7c1918c43322f660645c69cc8b22899161ac322b78c64532bcc8960c9911d02 q 6 0 48
private def hit4Block10 (q : ℕ) : Bool := packedDemand 0x33873bc67071b8cdf43999b8f30336e92866d7b34cda7db19b1fef336258e66c2a8ccd6bee19acd423357a8e6694deccd171919a1699334279a6684f0ccd025b199ef8c3335afc6660af0cca7da1993df03322b146632440cc51619987e43330d80c6619d0ccc158919802ac32f94e865e9fdccbcc701978a8732e526a65c8590cb8d46196c82132d2a3265a25eccb41aa996655232cc4d065973b4cb2bca9963b5b q 6 0 48
private def hit4Block11 (q : ℕ) : Bool := packedDemand 0x3412118681ea58d03d2d1a07627340e462680f920d00b6299fdc7b33fb89667eed78cfca2899f8a0433e8c0c67cd100cf95b519f197833e2a7067bc124cf673519ec99d33d70c867ac68ccf247b99e465233c51c46782944cef6fd19dd6a733ba7d2676b370cec1d699d36ed33a618e6748780ce87ed19d00c3339e442673a334ce71ea99ce130339b36c6733180ce64dd99cc3c03397ea267294bcce468c19c6294 q 6 0 48
private def hit4Block12 (q : ℕ) : Bool := packedDemand 0x34ac3746955e6cd2a9519a52a8a34a2b1a69340bcd25be19a4311f348330c6905ac0d203d19a3f279347e33a68f5054d1e7a91a3b06b347264268e42b0d1c1181a380be346e46868d9300d1a9509a34b27346871468cf8d4d1930d1a310063450536689bbccd116ff9a22b633442b286881664d0fe941a1f18a343addc6873584d0e53b9a1c4fc34355c86868da8d0cde69a1461934248a26847bfcd08ebc9a09806 q 6 0 48
private def hit4Block13 (q : ℕ) : Bool := packedDemand 0x355750c6aa6bccd549bc9aa7d47354f2286a9d478d533341aa525935463586a8b8c0d50f8c9aa19b2353e1f86a74e30d4cc569a973b5352e4c06a4b95cd4717d1a8cc8a35176a26a2adb4d442301a84be4350927e6a0af3cd4069f1a7f0e734f7cf269ea1ccd3b3a09a7649c34ec45469cd3bcd381d81a6fb8534df4c069b728cd33d6b1a63ccb34c6eec698a17cd30fad9a600b634bdd32696bd80d2bf541a57bd2 q 6 0 48
private def hit4Block14 (q : ℕ) : Bool := packedDemand 0x361806e6c24228d815a61b01ca335fe30c6bf9354d7c5c91af819535efd7e6bd6a20d7acd61af559035e5aee6bc61e8d774669aebab035d57326ba9b90d753221ae8e2935d07e66b8aa50d70d4c9ae059c35b66e46b6c334d6cb071ad752135a9c286b50488d69f7e9ace00e359b3686b2b8a0d64da11ac99d03590b106b1cb70d637c11ac2e50358002a6af8a94d5ed201abc16f35748b26ac87b0d5791f9aaf213 q 6 0 48
private def hit4Block15 (q : ℕ) : Bool := packedDemand 0x36c06046d7db74dafa1c1b5dd2d36b9cee6d7270cdad3a31b59fcc36b1fa26d4dcc0da92799b500bc369ccae6d25998da30721b45546368a39a6d0d264da111f1b4220636826f86cfb1bcd9f1111b39b9a366ea9a6cd09a0d99ce69b318b03662bb46cc4208d97a241b2f1a3365c89a6cb54d8d967a81b2ccab36594726ca73f8d93d409b2626f363a6126c6ad80d8cd559b167a33626fb86c4b4a4d88bb79b0fd4d q 6 0 48
private def hit4Block16 (q : ℕ) : Bool := packedDemand 0x37925866f1d12cde32ae1bc4d3e3788b426f10130de14189bc18a3377e3126ee12c8ddb5481bb4ce4376602c6ecb5e8dd79d09bad905375867c6ea4ddcdd0fc81b9ec02373cf846e6ac38dccd0e9b992a337305506e5f2b4dcbc1f1b95e1c372b6ee6e46e04dc8c6e1b8a931370903a6e0b604dc0ec31b8097737011126e00d44dbf1321b7d8dc36f97686deed5cdbdb2f9b7b3ba36e18d06dbbbe0db543c9b69cbd q 6 0 48
private def hit4Block17 (q : ℕ) : Bool := packedDemand 0x384eb98709d1dce118371c20b903839d42704c748e087aa9c10a00381e3ca70349cce060481c0ab66381551470207a8e034ac1c049993806e0c6fff1dcdfef839bfa2b937f149a6fc9f80df81d49beaa7737d43b86fa3f6cdf405f9be7de937cc7a26f966c8df2a5d1be374a37c4a566f85850deeb331bd455537a76306f46e74de8c639bd136f379ee6a6f3d240de740f1bcd8233799f646f27facde4ab41bc9538 q 6 0 48
private def hit4Block18 (q : ℕ) : Bool := packedDemand 0x3915ac87224b20e441d61c880d6390f4b8721727ce42bd39c7b29838f5b6071ea16ce3c8201c780b238e5eb871cb82ce3694f9c6982538cee7071940ace3219c9c6411438be8ec7166f9ce2c3cf9c5743e38ae332715b5f4e2a7e89c538f238a60ce71408b0e2805d1c4e4bc3898c567130e18e254ea1c4a6163883b1270ef274e1d6fd9c395903870b2a70df7dce1bd959c356ea386678670c79b8e18de49c2b712 q 6 0 48
private def hit4Block19 (q : ℕ) : Bool := packedDemand 0x39d923073afbe4e748f41ce207639c3e42737c324e6f4321cd987d39a6d607349154e6721c9ccaa733994b26731dd90e6223f9cc3a8239826ea7304a64e6073e9cbffb3397d3f272f9990e5eba69cbd1673973e2a72e4b04e5b2431cb47163955ca672ab5dce534dd1ca4c8639473e6728ada4e5022e1c9ff64393f41e727dfa8e4f0fa1c992a13931a74725f88ce49f3a9c9286f391fa3c723b48ce4739e9c8d826 q 6 0 48
private def hit4Block20 (q : ℕ) : Bool := packedDemand 0x3adb0fa75a82bceb23b61d615863ac28c87580a80eaed1d1d5d1c93ab44047559dcceab10f1d54a033a984c8751b29cea32969d455323a89e6e7512b20e9fd6b9d3c5553a72b1c74d4c14e995ae1d31aa73a6001674bc040e96d899d2ad253a53c7c74a5868e93ea49d260333a4917c7477bc8e8d5a41d10e333a2171c7436bcce86ac61d0a1013a1389a740b8e8e815ca9cfaa9039f3da873e1660e799b71cee606 q 6 0 48
private def hit4Block21 (q : ℕ) : Bool := packedDemand 0x3bc9b6a7781934eee4211ddc59d3bb55a4776a0b4eec4ce1dd3ad73ba05f0772c048ee50959dc800e3b8b74c7716404ee25d59dc045c3b7c3be76e4c68edbe8a1db3be23b61b4e76b7860ed67809d9d48a3b35afa7664440ecc4429d984013b2b1b076541cceca5d81d9365b3b24e88763fa38ec708f1d88c643b046fa7603688ebf5a89d7ac8e3af23e475e07dcebb3e11d749bf3ae8daa75c9d08eb8fe41d7182b q 6 0 48
private def hit4Block22 (q : ℕ) : Bool := packedDemand 0x3c9d8207935b98f268f71e494d83c8cd3a79194acf224969e3b06a3c7171878d4d80f1a74e9e3126c3c602f678bf098f17d009e2ea063c5c81678ab58cf147a89e2803a3c48118788aa18f113351e208be3c403cc787bce8f0f4aa1e1da3d3c35ef6786537cf0be399e16aaf3c2be067852708f0915a9e06e713c06dc87805d44f007eb9dfd4b63bf6e8c77e5840ef78099dec5513bd1e4e779be50ef340d1de581f q 6 0 48
private def hit4Block23 (q : ℕ) : Bool := packedDemand 0x3daae927b554e8f6995e9ecfcee3d9c9047b0b5ccf5f9139ebdd2a3d75afa7ae7bccf5bfb01eb77e63d6c3e07ad2b54f53e8d1ea715e3d4b0447a8e744f509621e9d7a33d361ee7a67990f4af401e930513d1e6007a3c6acf451731e86b073d0975c7a024e8f3f40e9e7cb2f3cf822079edb0cf39ee21e717093cde5c079b948cf35c771e6a3f13cc8c4e798dc40f2d3d51e580013ca79327945630f2884a1e4fdf3 q 6 0 48
private def hit4Block24 (q : ℕ) : Bool := packedDemand 0x3ec79dc7d780c4fad0f01f57ad33ea9b847d419ccfa63479f4a7143e9487c7d2001cfa2d879f41e3a3e7c05e7cf4460f9d9d41f3616d3e5771a7ca974cf949939f28fcd3e4fe307c991f0f92d779f254813e49d367c87124f8f0dd1f1ab073e24b287c467d8f887dc9f0e8103e1cddc7c0e7f4f7dc7c1efa8fd3df28007bcfcc4f74bef9ee698a3dcd0307b990d4f7260d1ee258f3db88f67b639e4f6c2739ed7faf q 6 0 48
private def hit4Block25 (q : ℕ) : Bool := packedDemand 0x3fd05e87f8a708ff11ce1fe21273fc055e7f80028feedd11fdd8fd3fba80a7f73ac0fee6459fdbc903fb6d2a7f44c58fe7e881fcbbde3f91b467f20814fe33b49fc4efd3f829067eca204fd90839fb110c3f60d447ec0ff4fd74ed9faa7403f4fd147e98468fd21449f9bbe53f2b4307e4e3ecfc88f71f901f33f1d9ec7e2f524fc4d661f898273efe4547df1da0fbc3f71f7829c3eeb46c7dd609cfb73b79f68bb3 q 6 0 48
private def hit4Block26 (q : ℕ) : Bool := packedDemand 0x410aee281f3de103db862072a4b40e4f4c81bfff5034848206575140ca3d4818757d02d5f6a05aa9840a47e8813089d0250852048177408f3fa811901d0222bb20402db406b47280cefa1018a6da02effd405806c80acc39014edca02609740471dc807d45d00f9e1201c56a4036dc080693f500c7e9a018adb4029b8a800ff6d000791a000c4d3ffd02c7ff8c78ffbde11ff483e3fe724e7fc6edcff64be1febad3 q 6 0 48
private def hit4Block27 (q : ℕ) : Bool := packedDemand 0x426894084a67c908dfb0211b9f942271e88444ff10887bc2108a05420b47c840813107d6c2a0f0d6e41e09c683b54d907595ca0ea3f741d4744839f3a906e971a0dc8a641b41fa83596c506ae9320d2d79419e5d48318e1105fc0f20bb9cd4174fd482e4b0105c8f220b8dc8416ad3082d42c9059082a0b1e60415c7a282b79f1056330a09e905412ee6a824f051049b5fa091ea44117b80822ac51044b82a089617 q 6 0 48
private def hit4Block28 (q : ℕ) : Bool := packedDemand 0x43d595e87839c90ef3b2a1d859843a8f1a874cc850e3bc3a1c204f437e42886f09350d9df0a1b1265435b42886ae3dd0d48f521a8cf2434eafa869be090d272621a1ac84341762864ebc90c902b219105b4320fd4863608d0c5347a17cb9342f79d485e8b210bb016a172bd942debae85b9c350b5f53a164be042bf6168554ee50aa88a21533a4429c2d2850ee250a0991a140b85427d7e484f91e109ea3ea13bf80 q 6 0 48
private def hit4Block29 (q : ℕ) : Bool := packedDemand 0x456b91e8acb321158f1f22af73145578208a8584d14ebb6a2976814529ee88a2be71144d9822822314501f0a89f5d35139b072267a7444cc8dc8988cf112fa80a25d79144b6cb68944179125df222494d74491fbe8922195123c352240e9e447cbd088f824d11e43c223b8ea446fb3c88da28511856ba22794c4437fae8858c6910acc422129db441f77c882e48d0fb9ca21f56a643ea80287d321d0f9b48a1eae04 q 6 0 48
private def hit4Block30 (q : ℕ) : Bool := packedDemand 0x477defc8ef39211d63afa3aa05247520ae8e9ed691d1f42a3a268b473011c8e5fce51c1e4a2381a1746f96a48dc1ce51b624f23694d746b17028d591d11aafbe23445da4673ff48cdde5119a831a329e1d4651ee88c849c9190500a31fe63463b4748c479a918526fa309d654611ad48c1e1b51811cf22ff7ee45ea5be8bc4d2d1772d6a2e72e645c2e548b78e011686e222cd939459ad288b3065d1648f522c63cd q 6 0 48
private def hit4Block31 (q : ℕ) : Bool := packedDemand 0x49a409093393f1266e45a4cacc4498e46a92ddda525653c24a20814931f02925ea11245b05248156248fcb6a91dd3f5239b2ba46905a48c5edc9183f6d230430a44e89d489467e91105c922102aa43f948487ddf690e08992199b0a431d5b485c41e90b70a5216cc2242a9d7484de909049121208513240c78b47f1cdc8fd9d851fb134a3eb87247d663a8fa6c091f093aa3da2e747af5028f52f591e4930a3c0cee q 6 0 48
private def hit4Block32 (q : ℕ) : Bool := packedDemand 0x4cae898995bbdd32ab6e264620b4c89a1c9901ec131f7a2262e7ec4c514449891e1d307132a603b134c070dc97e49c52f796fa5ecbd24bb00f09711d6d2e102725c1b564b7eda496dc57d2da9f7a5a0c3d4b40986967d3212cc57e2594b4e4b1c9fe962e8f52c439aa584d0b4afb48895b7de12a6982254d05f4a724dc94df5c529a6e225218694a27d569424d1d2804a824f570a49d6ea0939287926ebaba4d47f1 q 6 0 48
private def hit4Block33 (q : ℕ) : Bool := packedDemand 0x525f9aca4b343d48cbda28ed65551b92d2a355a89462deb28baee55163bcaa2c23a1447ce7a88ca2250de890a16bae542c3d6284d368508cfd0a0acab140f749a81abf85008dac9fe83653ecda927cf15b4f757989ee30e53dc25fa7a64fb4f15f7e9d90fa53a82fc274dec74e730ca9cbdb7d38c4a6270dc5b4dfef709b993e13727fda6df2314d8226a9ab6f6934cef4a69955e4d2cb629a069ed33c1b2a66d96e q 6 0 48
private def hit4Block34 (q : ℕ) : Bool := packedDemand 0x173f38eadde4305b8fe1cb49f085654419ac12b435810a8caf9fefd5ae19a2b485435662f60aaa09595433e92a702b054cb172a8f316550e3692a120d5539ff86a6bc2a94be1f2a965ec3 q 6 0 22
private def hit4 (q : ℕ) : Bool := (if q < 29136184 then (if q < 25888140 then (if q < 24708371 then (if q < 24117108 then (if q < 23838640 then hit4Block0 q else hit4Block1 q) else (if q < 24408876 then hit4Block2 q else hit4Block3 q)) else (if q < 25301168 then (if q < 25000972 then hit4Block4 q else hit4Block5 q) else (if q < 25603027 then hit4Block6 q else hit4Block7 q))) else (if q < 27301894 then (if q < 26622811 then (if q < 26287362 then hit4Block8 q else hit4Block9 q) else (if q < 27026068 then hit4Block10 q else hit4Block11 q)) else (if q < 27980307 then (if q < 27622354 then hit4Block12 q else hit4Block13 q) else (if q < 28376397 then hit4Block14 q else (if q < 28744893 then hit4Block15 q else hit4Block16 q))))) else (if q < 33471187 then (if q < 30873643 then (if q < 29939750 then (if q < 29538066 then hit4Block17 q else hit4Block18 q) else (if q < 30336518 then hit4Block19 q else hit4Block20 q)) else (if q < 31784435 then (if q < 31348767 then hit4Block21 q else hit4Block22 q) else (if q < 32341935 then hit4Block23 q else (if q < 32934835 then hit4Block24 q else hit4Block25 q)))) else (if q < 36463565 then (if q < 34848640 then (if q < 34117143 then hit4Block26 q else hit4Block27 q) else (if q < 35565060 then hit4Block28 q else hit4Block29 q)) else (if q < 38619121 then (if q < 37489902 then hit4Block30 q else hit4Block31 q) else (if q < 40294766 then hit4Block32 q else (if q < 43409091 then hit4Block33 q else hit4Block34 q))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 145918307 23576425 hit4) (upCost.drop 0) 4 45419534 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan hit4 (downCost.drop 28) 3 48752413 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan hit4 (downCost.drop 28) 2 34780532 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan hit4 (downCost.drop 27) 3 48752413 0 = false := by
  change scan hit4 (13971881 :: downCost.drop 28) 3 48752413 0 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 28) 3 48752413 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan hit4 (downCost.drop 27) 2 34802451 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan hit4 (downCost.drop 26) 3 48752413 0 = false := by
  change scan hit4 (13949962 :: downCost.drop 27) 3 48752413 0 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 27) 3 48752413 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan hit4 (downCost.drop 26) 2 34814895 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan hit4 (downCost.drop 25) 3 48752413 0 = false := by
  change scan hit4 (13937518 :: downCost.drop 26) 3 48752413 0 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 26) 3 48752413 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan hit4 (downCost.drop 25) 2 34858861 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan hit4 (downCost.drop 24) 3 48752413 0 = false := by
  change scan hit4 (13893552 :: downCost.drop 25) 3 48752413 0 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 25) 3 48752413 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan hit4 (downCost.drop 24) 2 34894312 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan hit4 (downCost.drop 23) 3 48752413 0 = false := by
  change scan hit4 (13858101 :: downCost.drop 24) 3 48752413 0 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 24) 3 48752413 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan hit4 (downCost.drop 23) 2 34957995 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan hit4 (downCost.drop 22) 3 48752413 0 = false := by
  change scan hit4 (13794418 :: downCost.drop 23) 3 48752413 0 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 23) 3 48752413 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan hit4 (downCost.drop 22) 2 35065441 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan hit4 (downCost.drop 21) 3 48752413 0 = false := by
  change scan hit4 (13686972 :: downCost.drop 22) 3 48752413 0 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 22) 3 48752413 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan hit4 (downCost.drop 21) 2 35130154 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan hit4 (downCost.drop 20) 3 48752413 0 = false := by
  change scan hit4 (13622259 :: downCost.drop 21) 3 48752413 0 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 21) 3 48752413 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan hit4 (downCost.drop 20) 2 35165531 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan hit4 (downCost.drop 19) 3 48752413 0 = false := by
  change scan hit4 (13586882 :: downCost.drop 20) 3 48752413 0 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 20) 3 48752413 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan hit4 (downCost.drop 19) 2 35242734 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan hit4 (downCost.drop 18) 3 48752413 0 = false := by
  change scan hit4 (13509679 :: downCost.drop 19) 3 48752413 0 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 19) 3 48752413 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan hit4 (downCost.drop 18) 2 35284728 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan hit4 (downCost.drop 17) 3 48752413 0 = false := by
  change scan hit4 (13467685 :: downCost.drop 18) 3 48752413 0 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 18) 3 48752413 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan hit4 (downCost.drop 17) 2 35375933 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan hit4 (downCost.drop 16) 3 48752413 0 = false := by
  change scan hit4 (13376480 :: downCost.drop 17) 3 48752413 0 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 17) 3 48752413 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan hit4 (downCost.drop 16) 2 35780505 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan hit4 (downCost.drop 15) 3 48752413 0 = false := by
  change scan hit4 (12971908 :: downCost.drop 16) 3 48752413 0 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 16) 3 48752413 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan hit4 (downCost.drop 15) 2 35923652 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan hit4 (downCost.drop 14) 3 48752413 0 = false := by
  change scan hit4 (12828761 :: downCost.drop 15) 3 48752413 0 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 15) 3 48752413 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan hit4 (downCost.drop 14) 2 36164383 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan hit4 (downCost.drop 13) 3 48752413 0 = false := by
  change scan hit4 (12588030 :: downCost.drop 14) 3 48752413 0 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 14) 3 48752413 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan hit4 (downCost.drop 13) 2 36251990 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan hit4 (downCost.drop 12) 3 48752413 0 = false := by
  change scan hit4 (12500423 :: downCost.drop 13) 3 48752413 0 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 13) 3 48752413 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan hit4 (downCost.drop 12) 2 36750254 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan hit4 (downCost.drop 11) 3 48752413 0 = false := by
  change scan hit4 (12002159 :: downCost.drop 12) 3 48752413 0 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 12) 3 48752413 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan hit4 (downCost.drop 11) 2 36862759 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan hit4 (downCost.drop 10) 3 48752413 0 = false := by
  change scan hit4 (11889654 :: downCost.drop 11) 3 48752413 0 = false
  exact scan_reassemble hit4 11889654 (downCost.drop 11) 3 48752413 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan hit4 (downCost.drop 10) 2 37228124 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan hit4 (downCost.drop 9) 3 48752413 0 = false := by
  change scan hit4 (11524289 :: downCost.drop 10) 3 48752413 0 = false
  exact scan_reassemble hit4 11524289 (downCost.drop 10) 3 48752413 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan hit4 (downCost.drop 9) 2 37637868 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan hit4 (downCost.drop 8) 3 48752413 0 = false := by
  change scan hit4 (11114545 :: downCost.drop 9) 3 48752413 0 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 9) 3 48752413 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan hit4 (downCost.drop 9) 2 37937387 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan hit4 (downCost.drop 9) 1 26822842 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan hit4 (downCost.drop 8) 2 37937387 10815026 = false := by
  change scan hit4 (11114545 :: downCost.drop 9) 2 37937387 10815026 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 9) 2 37937387 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan hit4 (downCost.drop 7) 3 48752413 0 = false := by
  change scan hit4 (10815026 :: downCost.drop 8) 3 48752413 0 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 8) 3 48752413 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan hit4 (downCost.drop 9) 2 38428840 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan hit4 (downCost.drop 9) 1 27314295 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan hit4 (downCost.drop 8) 2 38428840 10323573 = false := by
  change scan hit4 (11114545 :: downCost.drop 9) 2 38428840 10323573 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 9) 2 38428840 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan hit4 (downCost.drop 8) 1 27613814 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan hit4 (downCost.drop 7) 2 38428840 10323573 = false := by
  change scan hit4 (10815026 :: downCost.drop 8) 2 38428840 10323573 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 8) 2 38428840 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan hit4 (downCost.drop 6) 3 48752413 0 = false := by
  change scan hit4 (10323573 :: downCost.drop 7) 3 48752413 0 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 7) 3 48752413 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan hit4 (downCost.drop 9) 2 38974176 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan hit4 (downCost.drop 9) 1 27859631 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan hit4 (downCost.drop 8) 2 38974176 9778237 = false := by
  change scan hit4 (11114545 :: downCost.drop 9) 2 38974176 9778237 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 9) 2 38974176 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan hit4 (downCost.drop 8) 1 28159150 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan hit4 (downCost.drop 7) 2 38974176 9778237 = false := by
  change scan hit4 (10815026 :: downCost.drop 8) 2 38974176 9778237 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 8) 2 38974176 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan hit4 (downCost.drop 7) 1 28650603 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan hit4 (downCost.drop 6) 2 38974176 9778237 = false := by
  change scan hit4 (10323573 :: downCost.drop 7) 2 38974176 9778237 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 7) 2 38974176 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan hit4 (downCost.drop 5) 3 48752413 0 = false := by
  change scan hit4 (9778237 :: downCost.drop 6) 3 48752413 0 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 6) 3 48752413 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan hit4 (downCost.drop 9) 2 39168582 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan hit4 (downCost.drop 9) 1 28054037 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan hit4 (downCost.drop 8) 2 39168582 9583831 = false := by
  change scan hit4 (11114545 :: downCost.drop 9) 2 39168582 9583831 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 9) 2 39168582 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan hit4 (downCost.drop 8) 1 28353556 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan hit4 (downCost.drop 7) 2 39168582 9583831 = false := by
  change scan hit4 (10815026 :: downCost.drop 8) 2 39168582 9583831 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 8) 2 39168582 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan hit4 (downCost.drop 7) 1 28845009 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan hit4 (downCost.drop 6) 2 39168582 9583831 = false := by
  change scan hit4 (10323573 :: downCost.drop 7) 2 39168582 9583831 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 7) 2 39168582 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan hit4 (downCost.drop 6) 1 29390345 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan hit4 (downCost.drop 5) 2 39168582 9583831 = false := by
  change scan hit4 (9778237 :: downCost.drop 6) 2 39168582 9583831 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 6) 2 39168582 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan hit4 (downCost.drop 4) 3 48752413 0 = false := by
  change scan hit4 (9583831 :: downCost.drop 5) 3 48752413 0 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 5) 3 48752413 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan hit4 (downCost.drop 9) 2 40241833 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan hit4 (downCost.drop 9) 1 29127288 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan hit4 (downCost.drop 8) 2 40241833 8510580 = false := by
  change scan hit4 (11114545 :: downCost.drop 9) 2 40241833 8510580 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 9) 2 40241833 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan hit4 (downCost.drop 8) 1 29426807 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan hit4 (downCost.drop 7) 2 40241833 8510580 = false := by
  change scan hit4 (10815026 :: downCost.drop 8) 2 40241833 8510580 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 8) 2 40241833 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan hit4 (downCost.drop 7) 1 29918260 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan hit4 (downCost.drop 6) 2 40241833 8510580 = false := by
  change scan hit4 (10323573 :: downCost.drop 7) 2 40241833 8510580 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 7) 2 40241833 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan hit4 (downCost.drop 6) 1 30463596 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan hit4 (downCost.drop 5) 2 40241833 8510580 = false := by
  change scan hit4 (9778237 :: downCost.drop 6) 2 40241833 8510580 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 6) 2 40241833 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan hit4 (downCost.drop 5) 1 30658002 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan hit4 (downCost.drop 4) 2 40241833 8510580 = false := by
  change scan hit4 (9583831 :: downCost.drop 5) 2 40241833 8510580 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 5) 2 40241833 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan hit4 (downCost.drop 3) 3 48752413 0 = false := by
  change scan hit4 (8510580 :: downCost.drop 4) 3 48752413 0 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 4) 3 48752413 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan hit4 (downCost.drop 9) 2 40477769 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan hit4 (downCost.drop 9) 1 29363224 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan hit4 (downCost.drop 8) 2 40477769 8274644 = false := by
  change scan hit4 (11114545 :: downCost.drop 9) 2 40477769 8274644 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 9) 2 40477769 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan hit4 (downCost.drop 8) 1 29662743 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan hit4 (downCost.drop 7) 2 40477769 8274644 = false := by
  change scan hit4 (10815026 :: downCost.drop 8) 2 40477769 8274644 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 8) 2 40477769 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan hit4 (downCost.drop 7) 1 30154196 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan hit4 (downCost.drop 6) 2 40477769 8274644 = false := by
  change scan hit4 (10323573 :: downCost.drop 7) 2 40477769 8274644 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 7) 2 40477769 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan hit4 (downCost.drop 6) 1 30699532 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan hit4 (downCost.drop 5) 2 40477769 8274644 = false := by
  change scan hit4 (9778237 :: downCost.drop 6) 2 40477769 8274644 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 6) 2 40477769 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan hit4 (downCost.drop 5) 1 30893938 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan hit4 (downCost.drop 4) 2 40477769 8274644 = false := by
  change scan hit4 (9583831 :: downCost.drop 5) 2 40477769 8274644 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 5) 2 40477769 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan hit4 (downCost.drop 4) 1 31967189 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan hit4 (downCost.drop 3) 2 40477769 8274644 = false := by
  change scan hit4 (8510580 :: downCost.drop 4) 2 40477769 8274644 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 4) 2 40477769 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan hit4 (downCost.drop 2) 3 48752413 0 = false := by
  change scan hit4 (8274644 :: downCost.drop 3) 3 48752413 0 = false
  exact scan_reassemble hit4 8274644 (downCost.drop 3) 3 48752413 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan hit4 (downCost.drop 9) 2 40972146 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan hit4 (downCost.drop 9) 1 29857601 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan hit4 (downCost.drop 8) 2 40972146 7780267 = false := by
  change scan hit4 (11114545 :: downCost.drop 9) 2 40972146 7780267 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 9) 2 40972146 7780267
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan hit4 (downCost.drop 8) 1 30157120 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan hit4 (downCost.drop 7) 2 40972146 7780267 = false := by
  change scan hit4 (10815026 :: downCost.drop 8) 2 40972146 7780267 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 8) 2 40972146 7780267
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan hit4 (downCost.drop 7) 1 30648573 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan hit4 (downCost.drop 6) 2 40972146 7780267 = false := by
  change scan hit4 (10323573 :: downCost.drop 7) 2 40972146 7780267 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 7) 2 40972146 7780267
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan hit4 (downCost.drop 6) 1 31193909 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan hit4 (downCost.drop 5) 2 40972146 7780267 = false := by
  change scan hit4 (9778237 :: downCost.drop 6) 2 40972146 7780267 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 6) 2 40972146 7780267
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan hit4 (downCost.drop 5) 1 31388315 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan hit4 (downCost.drop 4) 2 40972146 7780267 = false := by
  change scan hit4 (9583831 :: downCost.drop 5) 2 40972146 7780267 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 5) 2 40972146 7780267
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan hit4 (downCost.drop 4) 1 32461566 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan hit4 (downCost.drop 3) 2 40972146 7780267 = false := by
  change scan hit4 (8510580 :: downCost.drop 4) 2 40972146 7780267 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 4) 2 40972146 7780267
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan hit4 (downCost.drop 3) 1 32697502 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan hit4 (downCost.drop 2) 2 40972146 7780267 = false := by
  change scan hit4 (8274644 :: downCost.drop 3) 2 40972146 7780267 = false
  exact scan_reassemble hit4 8274644 (downCost.drop 3) 2 40972146 7780267
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk110 : scan hit4 (downCost.drop 1) 3 48752413 0 = false := by
  change scan hit4 (7780267 :: downCost.drop 2) 3 48752413 0 = false
  exact scan_reassemble hit4 7780267 (downCost.drop 2) 3 48752413 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk111 : scan hit4 (downCost.drop 9) 2 41230899 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk112 : scan hit4 (downCost.drop 9) 1 30116354 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk113 : scan hit4 (downCost.drop 8) 2 41230899 7521514 = false := by
  change scan hit4 (11114545 :: downCost.drop 9) 2 41230899 7521514 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 9) 2 41230899 7521514
    (by decide) (by decide) down4Chunk111 down4Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk114 : scan hit4 (downCost.drop 8) 1 30415873 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk115 : scan hit4 (downCost.drop 7) 2 41230899 7521514 = false := by
  change scan hit4 (10815026 :: downCost.drop 8) 2 41230899 7521514 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 8) 2 41230899 7521514
    (by decide) (by decide) down4Chunk113 down4Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk116 : scan hit4 (downCost.drop 7) 1 30907326 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk117 : scan hit4 (downCost.drop 6) 2 41230899 7521514 = false := by
  change scan hit4 (10323573 :: downCost.drop 7) 2 41230899 7521514 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 7) 2 41230899 7521514
    (by decide) (by decide) down4Chunk115 down4Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk118 : scan hit4 (downCost.drop 6) 1 31452662 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk119 : scan hit4 (downCost.drop 5) 2 41230899 7521514 = false := by
  change scan hit4 (9778237 :: downCost.drop 6) 2 41230899 7521514 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 6) 2 41230899 7521514
    (by decide) (by decide) down4Chunk117 down4Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk120 : scan hit4 (downCost.drop 5) 1 31647068 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk121 : scan hit4 (downCost.drop 4) 2 41230899 7521514 = false := by
  change scan hit4 (9583831 :: downCost.drop 5) 2 41230899 7521514 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 5) 2 41230899 7521514
    (by decide) (by decide) down4Chunk119 down4Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk122 : scan hit4 (downCost.drop 4) 1 32720319 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk123 : scan hit4 (downCost.drop 3) 2 41230899 7521514 = false := by
  change scan hit4 (8510580 :: downCost.drop 4) 2 41230899 7521514 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 4) 2 41230899 7521514
    (by decide) (by decide) down4Chunk121 down4Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk124 : scan hit4 (downCost.drop 3) 1 32956255 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk125 : scan hit4 (downCost.drop 2) 2 41230899 7521514 = false := by
  change scan hit4 (8274644 :: downCost.drop 3) 2 41230899 7521514 = false
  exact scan_reassemble hit4 8274644 (downCost.drop 3) 2 41230899 7521514
    (by decide) (by decide) down4Chunk123 down4Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk126 : scan hit4 (downCost.drop 2) 1 33450632 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk127 : scan hit4 (downCost.drop 1) 2 41230899 7521514 = false := by
  change scan hit4 (7780267 :: downCost.drop 2) 2 41230899 7521514 = false
  exact scan_reassemble hit4 7780267 (downCost.drop 2) 2 41230899 7521514
    (by decide) (by decide) down4Chunk125 down4Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 3 48752413 0 = false := by
  change scan hit4 (7521514 :: downCost.drop 1) 3 48752413 0 = false
  exact scan_reassemble hit4 7521514 (downCost.drop 1) 3 48752413 0
    (by decide) (by decide) down4Chunk110 down4Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 145918307 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 145918307 68995959 3 4 23576425 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([7521514,7780267,8274644] : List ℕ).toFinset downCost.toFinset 3 8274644 23576425
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299] : List ℕ).toFinset upCost.toFinset 4 7761299 20243546
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up4
  · simpa only [List.drop_zero] using down4
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
