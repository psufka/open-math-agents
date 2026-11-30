import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 142718561+72195705 := by decide +kernel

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

private def hit5Block0 (q : ℕ) : Bool := packedDemand 0x181e852303cadc60776a0c0edaf181d5283035ae4605d7f0c0b02e1814d383024fc4603f970c0504d1809e3430103746019120c02efa1804da23006740600c8c0c018f418029b03003fa86007c30c00a4e17fdd002ffa3745ff0f40bfdfd917fbf5a2ff76a05fec710bfd7c217f9ac62ff0f945fdeae0bfa81517f4cac2fe95c05fd0af0bf89e917f0f1a2fe1c405fc1f70bf6f2117ede2c2fdab845fb2c60bf62b8 q 6 0 48
private def hit5Block1 (q : ℕ) : Bool := packedDemand 0x18728fc30e2fcc61b9578c3718d186b88c30d6c00619ce48c32b07186556430c8b786190d30c303fa185f7a230badc86170430c2c49c185861830aff646157500c29a0418528c23096fe4612cf98c24fb61848f1a3090e5c6119ce0c2280d1843d3e308023460f6608c1e48d183c86c3078c7460ed760c1c9d018369123066f0860c5f98c17f88182f3f43056a4060aabc8c13809182697630489f8608b698c10680 q 6 0 48
private def hit5Block2 (q : ℕ) : Bool := packedDemand 0x18b6ec63166c3062cbd40c5968818af47031518b06298390c527fd18a4bb03147718628d360c5111518a136e313bc6c6272c70c4e14e189be4031364e8626b7c8c4afec18955e83129d706253740c48800189043a311b18c62362c8c46b12188d0da31183cc622b2e8c44afd1888b50310d698621a4a8c42b0c1883622310185062007e8c3fba8187c71a30f599c61e1380c3c11b187606630ea12861d24a8c39a58 q 6 0 48
private def hit5Block3 (q : ℕ) : Bool := packedDemand 0x1908d20320b1fc64154d0c824b4190441e3207d0c6402b90c7f26218fc3c431f618463e5d80c7b7d318f4d8231e444863c6dc0c7687018ed03631d44b863a0b18c73c6b18e636631cb6846390810c70aa618dcb5c31b510c63546c8c6975c18d24e831a347c633bc30c6750418cdbe8319b34c6335670c6657618cb76e3194ac46323380c6410918c7c8e318e8946315150c6102a18c202c317b03062e6c78c5c004 q 6 0 48
private def hit5Block4 (q : ℕ) : Bool := packedDemand 0x194251a32834ec64f72b0c9ebca193c9aa3278b1864f14d0c9dac9193b0483274fc464e8280c9bab41935286326912c64ce688c98cd619313fa326061864b9070c968e0192d0f232539f864a1700c941d31927974324de186491850c91eb71922ca432443e8647d2a0c8f4ff191b9c832335586465588c8c78d191853232268cc64494a8c8920a190fa1a321efb06439810c86b88190d5a032197986431738c85b8d q 6 0 48
private def hit5Block5 (q : ℕ) : Bool := packedDemand 0x1997c36332f6206654788cca69f198fdc43314a8c66253d0cc468419887f4330a76065f39e8cbe4b7197b1ca32f0e6865d9748cb9eaf197391a32e3b8065c6490cb8275196f9ce32de36865bbfc8cb7795196dc3a32d619865a8760cb47e81968b6e32cdea06592b58cb22c6196415032c25b465784e0caebfd195c8ee32b4bc06565638cabc11195423032a0f6465410d8ca7cc9194a48a329481c6518940ca24ca q 6 0 48
private def hit5Block6 (q : ℕ) : Bool := packedDemand 0x19e280433c3290677e468cef69219de41033baf64676cce0ced80c19daab833b0c3c6750ec0ce9f2219d258233a2bb46731f00ce489519c5bf2338246c66ff4a8cdd95419b9858337102066e1010cdb32019b5f38336ae9866d3b30cd9bab19b2ed6336450466c77d0cd8e9c19ae8f43357ccc66aef68cd4c9c19a6d3a334d6dc6698ef8cd2e4019a5b3e3348fc46684948ccf0eb199d7723339e5c6667ff0cccd28 q 6 0 48
private def hit5Block7 (q : ℕ) : Bool := packedDemand 0x1a28ae4344364c687fdb8d0fe971a1c48e342ffd0685a308d0ae3b1a1578c3429d7c6848060d08d4e1a11552341e49068387d8d066411a0c7383417a90682ca78d0572a1a092ba3411cbc68209a0d03d121a065543404c0c6805ce8cff05219fd45833f6d1467e83e0cfc2f119f745033eae1867ceda8cf9a9519f32ea33e4c6c67c3d78cf832019efa4a33da43067b0920cf467d19e800e33ca9fc678c7d0cf1842 q 6 0 48
private def hit5Block8 (q : ℕ) : Bool := packedDemand 0x1a7b62234f619069eb6f0d3d3971a77b4234e4aa469c7bb0d387521a6a2d634d27c4699a8a0d333fb1a6677e34cae58698ff10d2f7ec1a5a05434b29e8694ce10d295b01a52b0434a41f069395a8d26e751a4db7a349a34c6916c38d225161a4446034832a06903308d1ff6b1a3ea9e347b69468f5800d1e4cf1a3ac063474b7468e74e8d1c3c61a37580346e8c468d4d70d1a6561a30604345e0e468b5840d1541b q 6 0 48
private def hit5Block9 (q : ℕ) : Bool := packedDemand 0x1abd45435793606af04c0d5df7f1abb7a43571a1c6adca58d5b1d11ab61d635687586acfbd0d58cd91ab059c355ea706aa8ed8d54ad51aa8066354f6b46a9e000d5380a1aa50b035431686a759b0d4e7641a99df23530e346a5f7f0d4b68d1a955de3527e546a48298d486c61a8ff6c351f9846a33a58d455321a8a01235105fc6a17ce0d427b71a834e435055e869ffed8d3ff7e1a7f54834fe86469f8a18d3ddb6 q 6 0 48
private def hit5Block10 (q : ℕ) : Bool := packedDemand 0x1b0d9f0361a3146c33d18d864cf1b09f10360ffe86c1c068d8368c1b06a6e36044006c06040d809631b0095c35fbec46bd9448d7ae931af47c035e479c6bb07a0d74cc61ae714835caea46b936f0d71e6d1ae259e35c30586b824e0d7005c1ade7b035bba986b75420d6d2eb1ada02a35b04206b55ef0d6ab021ad531835a35e86b445b8d687361ac990c35928446b23738d63b951ac65ac35878946afe778d5f79a q 6 0 48
private def hit5Block11 (q : ℕ) : Bool := packedDemand 0x1b5d6fc36b94d06d71080daaa4c1b53fda369f0446d3c700da77de1b4ea72369cfa06d30ec0da5ea11b4b42e36906ac6d1eb58da1e011b4371e36863a86cf7e30d9ee541b3a4ac366f4546cda750d9b3c51b3648a3665db86ccb040d98a9c1b2b48c3650bd06c9a1d8d91be71b2365e3645bbc6c87ba8d8ff7a1b1c3e036387106c6e448d8daf91b18bf8362e86c6c5a330d8a7fe1b12c9e36256b86c46000d8832a q 6 0 48
private def hit5Block12 (q : ℕ) : Bool := packedDemand 0x1bb51fe37656586ec9318dd73eb1bae28c375b9c06eb48d8dd54581baa20037533786ea51c8dd36ac1ba5d063748b3c6e91200dceb111b9bf7c37361f86e698b8dcaa611b952823725a546e46788dc73a41b8dc9837179746e29090dc2d1a1b850063706e946e00ea0dbe7bc1b7b21436f1acc6de0af0dbc0391b77a3c36ea50c6dc2f78db85bf1b6c9a436d217c6d9ee28db35b31b6434836c82d86d81520db0184 q 6 0 48
private def hit5Block13 (q : ℕ) : Bool := packedDemand 0x1bfc73e37f6f2c6fdc0c0dfb4be1bf67b037e95386fd2618df99731bf1f8c37df9046fbec48df678d1bea99037d529c6fa9788df4d4e1be864037cfbb46f9ea98df3af71be588237ca39c6f77118ded3871bd72f437a75e86f4e918de9c0a1bd29f437a4f646f49d28de82bd1bcf5a837979f46f22360de32891bc5b14378757c6f0e418de18671bc0590377f6446efa180dde1371bbb6a23775a106ee7e00ddaba4 q 6 0 48
private def hit5Block14 (q : ℕ) : Bool := packedDemand 0x1c50c2e389aa407130210e244f71c475f4388e0907112250e213ed1c426223883bd470d3668e1980d1c329a83863f9870c7c10e168d91c2c9fc3858f8470b0248e15fd51c2bf52385769070a4538e1478e1c27eba384f56070974b0e12e411c242b438463e87083c48e103ea1c1d5ba3838fe470715a0e0d3fe1c17e02382e7a8704e3d0e06a321c0bb043814d147027b98e02b9c1bff50e37fe1886ff8280dfe7c5 q 6 0 48
private def hit5Block15 (q : ℕ) : Bool := packedDemand 0x1caacc6394afbc7292488e524751ca37a839451e8727fbe8e4dafc1c9555c3928b687246370e47efe1c8f79a391db547232628e454101c893fe3911260721db50e421081c828ba38fcacc71f8a08e3e68e1c7b3de38f550c71e86a0e3ccde1c78f1238f0e4c71db590e3af6e1c73d3638e696c71cd0b8e36cbd1c64dc238c5290717cfb0e2f06d1c5c9ba38b92c4716b040e2c9031c56ea638aabac714f1d0e28eed q 6 0 48
private def hit5Block16 (q : ℕ) : Bool := packedDemand 0x1cfb76639f5dcc73e9568e7be431cf744239e404873c1da0e76c081ce9f9639c94b4738b420e70b321cddbfc39b6dac7366708e6c6281cd4ba839a7708734dc38e699821cd31c439a58907348888e685731cced22399c4e473378b8e6614a1ccbe3839953fc73250f8e638b41cc55e03987a4872fde68e5f3321cbe6043976fdc72e90a8e5cf3f1cb93ce3970c9872d5840e5a57a1cb1d36396184072c1cf0e580f9 q 6 0 48
private def hit5Block17 (q : ℕ) : Bool := packedDemand 0x1d56f043aa7d9c7549208ea8f9c1d50a323a9b47c752b190ea550d1d48f123a8b59c7509488ea05891d3fa123a7ae1074f5660e9e68c1d36f563a6d9e074d54b0e995991d300ec3a5c6b074b0ef0e955de1d2a0763a52518749be78e934c11d21b683a40d9c746b3f8e8ccea1d178ce3a2b6747450338e896921d10b543a20ca07423e68e831c71d060ee3a09c287404208e7fea41cfecf639fc25473f6f80e7de58 q 6 0 48
private def hit5Block18 (q : ℕ) : Bool := packedDemand 0x1da872c3b4a738768e448ed17911da00383b3e8847679ad0ecd8f51d9b1d63b32fc07661d20eca5671d9424e3b259407648c68ec89691d8c8e63b14e087629310ec4c081d895863b0f034761b090ec21f91d829b83af490475e2c88ebaaf51d7498c3ae6be875c9448eb8e491d6c5843ad8a5875a5d70eb43da1d6625c3ac911c758e668eb1be71d606403ac06087573730ead6eb1d585b83ab07b8755e6b8eabcb6 q 6 0 48
private def hit5Block19 (q : ℕ) : Bool := packedDemand 0x1dfebde3bfd1f477ef720efd5021dfa4583bf335077dee00efadf51df43063be462077c48b8ef59501de9d3a3bd39bc77a6140ef34ed1de4ec43bc7b04778bb38ef026a1de044c3bbfc18777cd88eee6741ddc32c3bb77a47769040eec5951dd5c783bab66c7755770eea3ed1dd362e3ba3bc0773e598ee4cec1dc7c2e3b88fd47703cf0ee06491dbd2f63b729d876e3400edad061db3a083b649a876b2598ed6306 q 6 0 48
private def hit5Block20 (q : ℕ) : Bool := packedDemand 0x1e675783cce8b47991090f302fe1e5e0d63cbaf0c795aee0f299851e530d83c97174791a5a0f229f71e4165c3c8064478ff198f1f9681e3e1ee3c7851478ef500f1d7261e3a5cc3c704c078de870f19dac1e30d423c58f7078ada08f159c01e292803c4e890789c518f1374e1e232e23c44c5c78870f8f0f0af1e19ef23c2a8c0784c888f093fe1e11f963c22f54783b470f072041e0aab03c0919478081b8effeba q 6 0 48
private def hit5Block21 (q : ℕ) : Bool := packedDemand 0x1ec87123d8fbe87b1bae0f624e61ec209e3d820f47af9a00f5ed281ebaa5c3d6ad607ad3d98f595761eb226c3d5c18c7aa74d8f540431ea5e623d476f07a81f58f4e9d31e989ea3d309407a52700f488061e8d6ec3d129d87a0abf0f408761e7dce23cfb6e479f59b8f3e9791e7c84e3cf2ef079da3d0f3ad831e7598a3ce621879c5ec0f3865d1e6f3ea3cd932c79b1f78f35e8a1e6ab683cd0f08799fc10f33b4f q 6 0 48
private def hit5Block22 (q : ℕ) : Bool := packedDemand 0x1f15bb63e29d947c536d0f89e041f123ba3e201607c3fd00f8760b1f0c4603e104107c207d0f83f6a1f0786e3e0abf87c13710f809361ef77223dee9c47bd2358f79e211ef35fa3ddf3ac7bb48f8f763391eec1283dd7dec7ba3418f730e71ee5c4c3dcb3547b8fbb0f71a7e1ee26083dc0c247b7b2c0f6f6471edaddc3db475c7b4e8a8f6993d1ed28f43d9d8087b38438f66b321eccec03d961247b298b8f64ef5 q 6 0 48
private def hit5Block23 (q : ℕ) : Bool := packedDemand 0x1f7e7c83ef87507ded098fbbd671f76d063ee9a207dc8c58fb8c741f6cd923ed30b47d9e888fb3a3b1f667823ec973c7d8bb50fb16041f622183ead9f87d568e8faacd01f534483ea5bac7d47b88fa6bfd1f4ce2a3e987b07d30e00fa4e831f496a03e926947d1d0b8fa2a331f44ea43e80c987cf4608f9e7701f3c9963e702b47cc6020f96fad1f2a3143e4a93c7c82898f8fc9e1f1f4f23e3bc347c70780f8c882 q 6 0 48
private def hit5Block24 (q : ℕ) : Bool := packedDemand 0x1fd8fc43fb14f47f5c8c0fea7cd1fd4f223fa8d787f4fb40fe90b21fcbf743f961e87f0ef58fe16911fc03283f801ec7efcb58fdf84a1fbce5c3f73aa47edbb38fda8dd1fb37423f607407eb3dc0fd66dc1fac2ee3f562847ea3578fd3d1a1fa463e3f417ac7e82dd8fcf6d41f9e6b03f3bac07e72670fcbdc11f971923f2cdd07e58a78fca0b21f938e43f26d647e36628fc620c1f86f103f004807dfe068fbf7da q 6 0 48
private def hit5Block25 (q : ℕ) : Bool := packedDemand 0x2034eb04067dac80cef5101785e202e098405b03080b1cd9015bc72026974404cf508098899012fc2202361a4042cf880852c100fd85201f28a403d15c806ced900d4c42019a94402a8b88050e490085cb200dc3e401b3e880342d90051e21fffcf23ffc0547fd6c30ff9d9e1ff30c63fdcd407fb1ec0ff61331febdf03fd46207fa61b0ff20a91fe39123fc64bc7f849a0fefde41fde7ce3fbb9b07f666d0fecbfe q 6 0 48
private def hit5Block26 (q : ℕ) : Bool := packedDemand 0x20a99b4414dab882945e105279720a34ae414684c8274b2104a6dd2093a2241252808248301048902208c9b241192b4821690104074b2080c2640f80f881ef0d103c4f3207521240e911881ca2c1038ef1206ae4840d56c881a8e79033e60206736840cbdf88195131032804206301240c0c3081727d102e3dd205a25c40ab8f4814a72102828d204f8264098fd4812f339023efd20473cc407aa2080eebf101cf01 q 6 0 48
private def hit5Block27 (q : ℕ) : Bool := packedDemand 0x21207604240344846775908cdc9211780a4224e7c8445971085b6721041b04206e0c840cbf108162021009024200da083fe2c107fb3720fde2641fa86c83ea6a1079e8e20ef79241d6fcc83a444907371e20e4c1841c7a4883874b907089c20de90641b41e4835a1e1069f7920c553241831a8830119905f6d120bc9824176c0882ead5105d40c20b8b76416e5c082d4ba905947820b1ec24159a2882abd19054f7f q 6 0 48
private def hit5Block28 (q : ℕ) : Bool := packedDemand 0x218cdc44318550862be590c4a752188fa043107a8861eb310c3cd3218247a4302cb48604ec10c0515217dbb442f82a485ea8490bb7f3217350642d9a208586a290af744215b9c442b40dc85639990ac707215496c42a22e08541b190a6b48214cbe642957c48525ab90a3b5c214424e4286fcc850192109d19021360e6426b11c84c8f110991d8212ecee425b68484b0bd1095a14212aede4253cf4848fbb1091c1c q 6 0 48
private def hit5Block29 (q : ℕ) : Bool := packedDemand 0x21fb5fe43f59d487de2e90f94da21ed2ee43d6a4087ad3010f397321e3a0043c499887620d90ebdc121d64aa43aa728874bc690e934d21d17a6439ef60873d0e90e58e721c98fe4390968871b3c90e12ad21c2418437497886e38610dc46721b4dee436219886b60790d54bc21aa3fc435053486977390d2af121a35ec43439148682fc90cd41b2199248432d40886589510caedc2192fa243237bc86418e10c7036 q 6 0 48
private def hit5Block30 (q : ℕ) : Bool := packedDemand 0x226a45444d359c8988fa11311362261d8244c1a74897824912d0b6225927844a7cb489470d91270ab2249eea44864348903c411200b0223e400447b42088d4bc111a461222fd6c445ecf488b7cf9114b7622291184450c44889ede11128f92224b4244485fc8888c2110f7702219cd6442fec88853af110a2662213a28441fc08883ef11106670220c32444145cc8816c31100ea12200a4043fe1bc87fa1e10ff046 q 6 0 48
private def hit5Block31 (q : ℕ) : Bool := packedDemand 0x22cd39e4596ae08b22789160cc522c1004457e3ac8af863915cbd122b7c00456eb808adac5915b36622b4ff44568dac8aceb81156cae22ad2ea4559b208ab211915399f22a68ec45430908a7e5e914f9f1229f3ce4538fac8a6fe7914d5b02298446452fdf88a5da5914a89f2292744451a3808a272211435d822848284507b808a0cc091418682275e6844ebb9c89ca6291379ef226f2c844dc23889b23391352e2 q 6 0 48
private def hit5Block32 (q : ℕ) : Bool := packedDemand 0x233a0dc46703d88cd7e0919ac452333d104665f1c8cb78891951a123235f2463c1d48c748d918d41e231741a462b3448c4d3d11893002311d80461d9508c3087918456123072cc46074448c0acd1180b4b23004ea45fd7f88bec22917cef122f93f245f1d508bdbac117a9e422f4aea45e412c8bc5a9917733c22eddf845cb7788b9001117113222e052445b80fc8b674b916cc1122d55e845a76e08b41f3916799a q 6 0 48
private def hit5Block33 (q : ℕ) : Bool := packedDemand 0x23c187c47808208ef66091dc42b23aaa2e474d9fc8e8a1191d118723a18e0473ccd88e661491cbd122395640472862c8e488411c6a5c238af92470b0f48e0d1011c17e523814ea470148c8e01ce91bed9723758ca46e9d388dbf1511b60ba236c0fc46d712c8dac2a91b40a92367f0846c91b08d614f91aa1822354002469e9d48d382a11a702823434c846846388cffce119fb5c233ee52467d81c8cf999919ddec q 6 0 48
private def hit5Block34 (q : ℕ) : Bool := packedDemand 0x243f12c48786a490f04212141ef24245de48476689082bf920def4241a97a48300e0905052920992b241308a4825610903ef012061f62408fbc480f930901c9a9203914240215c4803a7c8fe94811fb65323f55ce47e779c8fbcb391f6f9b23ece5447d8ba88f9bb191effaa23df9a847b9b608f6c4e91ed7c123d571847a5a3c8f3b6811e66e223cb0b0478e3148f18a591e29ae23c49f247891648f0e3711e1b55 q 6 0 48
private def hit5Block35 (q : ℕ) : Bool := packedDemand 0x24bb0c6496045c92ba79125724d24ac6d64957ce092ada11254c8c24a9264494e1f4928ef0925145424a1bcc4935c80926ad7124b9b02496a8a4928c20924d8f9247ed1248fd9049191b0920a3d923def9247a6b648f252891e48f123b2ae24742ea48e814c91c8c89236a842463bcc48bcd88917604122d70b2455f7c48a4fbc91474b9227941244e4ba489bee09131311224d6524495804892138910d8992205c7 q 6 0 48
private def hit5Block36 (q : ℕ) : Bool := packedDemand 0x254c9c64a9054c951e0092a139b25423184a79f5094d06a1298d08252f8a84a5a85c94b2eb929292325229c84a442e094805e928f653251332c4a25bc4942da292834382504e8c4a07dd493e38c127c63224f7fb049e1e3093c0b31277ff424efbde49d81e493aed19275afe24eab4c49ce5b0938a3a1270f5d24e05fe49b5e7c936032126a79324d14fa499b4349334b0126268e24c3a1a4986b4893082e1260810 q 6 0 48
private def hit5Block37 (q : ℕ) : Bool := packedDemand 0x25bf7fc4b7879896ef4712dda6c25baf8e4b729c496deb112db05d25b46804b58294969bf792d36cf25a34fe4b2e4b4964b6e12c91842591ec44b1fd9c963aa512c72a52589b8e4b12cec960f0012c159b25826fa4b04d3496086c12c08b4257e4c04af8dc495eaf692bcb5325776b04ae996c95d0a212b76ae256df3c4ad463095a26e12b11d4256058e4ab5ea895657c92ac325255571e4aa706095406692a71b6 q 6 0 48
private def hit5Block38 (q : ℕ) : Bool := packedDemand 0x263aa384c63a7498c1709317d7e262f0d64c5d0e098b821131567126278b24c38c9c986e80930da8c261b4b84c30d44985cb7930afe726124c44c235a898440a93085f0260ebea4c1bfe898196e130325126052f64c075509809a49300bcf260162e4bf31ec97e57092fc7ae25f6cea4bd1c20979db512f20ce25e10c44bbb02c9768fd12ecde825d55da4ba97d49740df12e817125c51184b87fc497071d92dfed4 q 6 0 48
private def hit5Block39 (q : ℕ) : Bool := packedDemand 0x26c273c4d7d5349ae720135bf2926b52c44d5e66c9ab9459356c7326a33f84d453049a82da134f253269df5c4d348989a66f3134ae7c26922644d201049a3f679347045268c5a24d179889a249c134444026883364d09fa49a1215933eac1266da084ccb0409989d293303aa265f2804cbbe6c996eea932d4ff26591104cb16c8996186932b1d826542f64ca720c994cef1326b0e2646a4e4c88988990e88131f28c q 6 0 48
private def hit5Block40 (q : ℕ) : Bool := packedDemand 0x273c2164e737389ce54d939b96227352fc4e609c49cbaff939640d272b4f04e527d49c885b1390b4f271f8704e3bbe09c5e45138a684270caa44e180ec9c15bc938114227003824dffbac9bfccb137f87126fc2f64df75649bed5a1377b8c26ef1ce4dd69bc9b9d6e13739bc26e66c44dcaf149b93381371d6c26e1caa4dbfb1c9b7655136d7ad26d5ae24dab0809b492793679e326ceb464d942d09b1984136163a q 6 0 48
private def hit5Block41 (q : ℕ) : Bool := packedDemand 0x27cc8364f9853c9f261293e4b4927c8e5a4f8f4389f07fe93dd7c527b3a6c4f65f849ec06f93d7fc627accf24f544c89e8b4913cd851279698a4f289a89e184d13c28882783ffa4efd5e49df82813bf024277b0124eee25c9dc8c513b90ae276f6b04eddc949db99793b680e276c8f24ed41a89da7be13b2fbd2763a544ec43589d85df93ae29b2758a564ea94689d446e93a70712746b924e8b1a09d075e13a0e04 q 6 0 48
private def hit5Block42 (q : ℕ) : Bool := packedDemand 0x286c10050d7594a1a1b514313a3285a23450aa5c4a14c5e1428257284a0f2508ace8a10ac0142142f283f6bc50776c8a0e369941be482831d365057570a0ae83941364f28252ba503be5ca07173140da9a2811890502268ca041059407cd0280b4c45015ef4a029d094035f52803e2c5005a2ca0028b13fe6de27f589e4fea6a89fd27a93f8ff827f18744fca2949f8e7493f03ad27d63064fa6f509f4a0f93e7332 q 6 0 48
private def hit5Block43 (q : ℕ) : Bool := packedDemand 0x28fda1251e6b38a3c84b9478bb728f07cc51da598a3aa0f9472aa328de9dc51b975ca36d9f146cc8828d8fa851b13a8a352ab9469ddd28d1bc4519e394a339e7146354128c46085187b10a2e6e8945947728b273651605f8a2a9ab9454fde28a6554514805ca288c6944ea80289cb1051380cca2640c14478c5288e6bc51101e4a209f59440e93287e4b250f8d08a1e9a3943cd6128791ba50f2128a1bc7614366fa q 6 0 48
private def hit5Block44 (q : ℕ) : Bool := packedDemand 0x29b26f25364d24a6c23114d7c3e29ae4b85358db4a6a5a794d465729a8764534bb88a6947394d264229a0f62533be68a6628b14c4af52985c4e5305c70a5fa2b94bf1b2297b37652f5c58a5e4e014bc14f297231052e09c4a5b69294b5ff429674bc52b974ca5485a14a84f8294ec9e52970b4a50cc9149e53e2935e7852681c8a4bc061492b922920d345241514a47062948d6ed2919d105232714a45a381480a79 q 6 0 48
private def hit5Block45 (q : ℕ) : Bool := packedDemand 0x2a5a2ea54b32c8a9484095278162a4d036548bf8ca9167c9522b782a41acc54817b0a8ff27951eff62a37d42546a26ca8c3699517ffb2a2ced2544b640a87d44150e8c42a1ba305431f5ca850651503efd2a04be253fb218a7e85f14fa88829f2d8453e37b0a7bdfd14f77ba29ea59653cd56ca7987614f142529d56f2539eec8a721b314e392929c6cd65385b60a708c014e0f5e29bea8c53798bca6eb1a14dcbca q 6 0 48
private def hit5Block46 (q : ℕ) : Bool := packedDemand 0x2b041f6560492cabf48e157c9c32af895855e58d8abc3a795775492aecc6455d781caba71e15749442ae839455cfc94ab98e7956f2872ad900655a7d34ab4cfc15681dd2ace49e5598ce0ab26f115637032ac440c55710f0aada92955a7e52aa7a96554cac4aa5d5715493a12a8f810551e4f0aa3c991546a252a8a9f6550da5caa18ea1541c7f2a825da54f92c8a9f1a0153c7422a76a4654dca20a9973f95309a1 q 6 0 48
private def hit5Block47 (q : ℕ) : Bool := packedDemand 0x2ba852057442a8ae864715cfdc42b9ddc4573a028ae6aaf15ccf782b921a4571ec0cae314b95c45272b85fcc5702364add5c415b89c02b708dc56d5304adaa4a95b1d082b5faea56bd7ecad700295adfc92b5b72c56b5e80ad647515a90b22b4f868567ecbcacf7b9959d6372b356ea56666bcacc86c9597ee72b2ab70564cf64ac97861591dd32b15ccc562af04ac487b1588e512b0df805614da4ac1cac1582c1c q 6 0 48
private def hit5Block48 (q : ℕ) : Bool := packedDemand 0x2c6ad9458d1b3cb198e91632cbb2c5ba0658ac54cb111f41620de22c41888587f4b4b0ec82161ccb02c38f325867c48b0cd2f16160f42c2bf9e584b12cb04e729608dce2c0cc4a5815020aff20b95fe1412bf8e5257ef428afdc0915f8ff92bef5f857d2d3caf8e9915f09662bdccea57a5a38af1cc215e34c12bc2be8577e240aef3cf95de62d2bbc4945775e8caee51795db0962bb51085768e90aec9c395d7575 q 6 0 48
private def hit5Block49 (q : ℕ) : Bool := packedDemand 0x2d29c785a4314cb485d9968e9622d1553e5a2400cb440041686b0b2d0cba65a11398b41daf1681dd92d031c25a058f0b3cf60167457d2ce272e59c02c4b37f9f966d84b2cccb08599657cb3240a1663faf2cc61f25982720b2ccd916587752cac67c5955eb8b2abc116548d92ca3fea593e3a0b265eb964c3662c96f905925c6cb249cf96484882c88948590894cb1ff0e163d9242c7af9e58e713cb1ca159635e44 q 6 0 48
private def hit5Block50 (q : ℕ) : Bool := packedDemand 0x2decc565bd2f18b7822f16ec6532dd6e785baa38cb74ce616e87ad2dc8f225b8e3a0b7008496da7d72db43625b67cf0b6c06216d7e1f2daf6925b5d7c4b6acdb96d57122da95405b526f0b69d5296d34bf2da5f505b409b4b67bf516cdff02d98fbc5b244acb63d9296c39f32d817705b00068b5e68916b92982d5ebf25aa7c70b5479096a84b72d504245a93a10b5252216a25552d3f93e5a77cbcb4e04f1697e03 q 6 0 48
private def hit5Block51 (q : ℕ) : Bool := packedDemand 0x2ebad805d73ffcbad9299759b742eb25d25d592b8bab19e175473e2ea515a5d43158ba510497451712e880785d07c7cba083e973ff8c2e7f0245cfa05cb9f10e173ddad2e787165ceadd0b9c0781737e4b2e60d9e5cb6138b956c617292f02e4dc245c9a300b923e99723e4b2e462465c88318b90de717171d72e2d9045c5519cb89a7a97123122e21bd05c32f68b82e2617033e62e00a765be727cb7c69c16f8a62 q 6 0 48
private def hit5Block52 (q : ℕ) : Bool := packedDemand 0x2f64bfe5ec4354bd87fc97af2712f59d8e5eabc20bd4f8d17a9c752f4c3cc5e97244bd223b17a2e622f3df785e683dcbcc6a797969182f2937e5e43f98bc83a5978f54a2f1d1a65e398b8bc71ac178c9402f1838c5e2fc84bc5d14978b4d42f139725e0ef54bc0a8d177e3342ef44045de4234bbae521774d8d2ee6a425dbeb5cbb7d53976d9ba2ed655a5daa180bb52dd9767e122ecadf05d83a94baf663175ea21 q 6 0 48
private def hit5Block53 (q : ℕ) : Bool := packedDemand 0x306c51a60d4a48c1a6561833d95305f13860b7f2cc1615a982180730420de6083728c0f310981937a302e16a604f5d4c09c0718103833016e126024844c0485e18001562ffb35a5fe7984bfcaf817f679b2fecc525fd28acbf95cd17f0f432fd05f05f94d2cbf186717e220c2fbf5fe5f664c8bec1ee97d46bb2fa3e245f433d4be6d9d97cd9e62f9571c5f27410be3afb97c70ff2f891cc5f0cfa4bdb7b797b37e2 q 6 0 48
private def hit5Block54 (q : ℕ) : Bool := packedDemand 0x31680c462c19c0c55cfb18a93a9314b052628dc30c507ff989f392313d60e626ed68c4cc6e98989c6311720e62217fcc42b1c1884dd330f138861d26a0c39d7f9870fe230e066261b7908c354f71869ff130cf1c8619e020c339f6186652230c97a6618f2f0c31b6b186072930c090861727d4c2e250185ac8530b449e6134738c26794984b1b9308befc6117564c1fc08183b99e30747c860e44e0c1c6ef1837d29 q 6 0 48
private def hit5Block55 (q : ℕ) : Bool := packedDemand 0x325e3a664a8c38c944761926b4032497ac64847f4c8fbb0991cd31323588864614dcc89ef61910a5e3220c3c64384bcc83ce999039dd3206e706406720c7e3c698f27d331e435a63c0300c778d498ed9b331da97663b4858c7654e18ebaa131d694c63ac0dcc7156218e0d5431b002c63595e8c6894a18d03ad319f7126331688c65f1418cae2d31888c26307c60c6025998bf59c3173cc862dce88c5b81498b409a q 6 0 48
private def hit5Block56 (q : ℕ) : Bool := packedDemand 0x33538a6669d518cd1e6519a3a25334396a66650a0ccc9699995582331e92c6633624cc35de1982db133050b86606514cc0820997a04632eaac465c6dc0cb8339996c11532d51526588814cafc44995e28332b80706568544cacf8d995780e32ae62c6555698caa1c3995347032a01d8650e7e4ca0976194067a327ecfe64fb838c9df23993b5e2327623e64e6f28c9c65999363fd326bd5064d1a34c99b7f9930fe5 q 6 0 48
private def hit5Block57 (q : ℕ) : Bool := packedDemand 0x3472b8068c783cd1842a9a2f5a93457ae268ac474d10e191a20d89343102c685f1e0d0ac279a14a923423cba6842580d055cb1a09c7f34036f46802dfccffb4119fa20833f436667debeccfbb0199ed0f433d981867b2a68cf635b99eae9c33d3e1c6798f08cef87d99d953f33ac32a6757dc0ce896919ca5fb3391fea6722f64ce371699c574e338a9526713b0cce1fd619c1f163381ffe66f8788cde23919ad3e0 q 6 0 48
private def hit5Block58 (q : ℕ) : Bool := packedDemand 0x35c7c486b8da1cd718991ae191735aeb306b483f0d68f301acf896359e04a6b3921cd664f59acc05e35820ec6ae2c0cd5c1c49ab738e356db266ada490d5a62e9ab09c235472066a8799cd507361a9f96f35379346a69280d47ea71a8c9a435053d469fcfa0d3f28f1a7bf5d34f797069eeaa4d3cc161a749f134ca3946990accd309761a6046234bbaaa696c110d284cb1a506c0349c512692f644d221589a3c3ef q 6 0 48
private def hit5Block59 (q : ℕ) : Bool := packedDemand 0x37063f46de3334dbbc429b7627f36e429a6dbcc48db6ad11b6b46c36c1cde6d6b60cdac6f81b5867636aecf66d5b044da92549b50caf369c7f26d31a24da53fc1b466b2368caba6d08550d9dfc39b39e6a366eeba6cc8ae0d9801d9b2b17636536e06c968f8d92bcc9b227ec363daba6c28974d838d29b06ecf360a96e6c12a60d822d01afaac035e57fc6bc320cd784d69aee57635d0c3c6ba0ea4d732989ae459e q 6 0 48
private def hit5Block60 (q : ℕ) : Bool := packedDemand 0x38336ec7063ee8e0bb3f1c0f5ff38179807020b38e008ae1c0100737f12c66fc9e58df8a9d9bf067937dbed86fb547cdf34251be356537c06fe6f75d28dee4199bdc24d37b7f506f63fecdeaab61bcc6063793cba6f16a80de156c9bc1c4f37814d86efd508ddf8251bbb334377070e6e9d248dd38de1ba4d85374911a6e6b6b4dccf4b1b99941373024c6e48108dc86cb1b8f89937112166e1a078dc20889b8341f q 6 0 48
private def hit5Block61 (q : ℕ) : Bool := packedDemand 0x39f725073eda0ce7cc899cf108639d41f0739e248e7387a1ce49e739b541e733fa34e612679cbc5703973cc672de5ace5ba739cb3c96395dee872b4810e53ea51c99d7439305b0725cb74e49d529c918283921222723258ce41c291c82e153900cd87201528e3e5901c7c2af38f25d071d6164e32ec69c5b63b38b0ce87150face24f059c475a5388a23271139d0e1ce171c31083385f8e870bee18e165ec9c21c7b q 6 0 48
private def hit5Block62 (q : ℕ) : Bool := packedDemand 0x3bc8c047787964eef1869ddce103bae08c774eeecede4449db8f4a3b6426e76c7a48ed3c4a9d9d9033b3782a766c7d8ec89b99d9121e3b1c78c75e6240eb96bf9d706723ae02f475b73d8eb42df1d657833ac74267568540ea9fc19d51e663a9eeb2753c984ea76861d4eae73a9b5d875353c4ea401b9d471203a862e47506db0e9f0101d3da3a3a7964674e8184e9c2e29d36d593a444b274820dce8e2ce1d0607a q 6 0 48
private def hit5Block63 (q : ℕ) : Bool := packedDemand 0x3e72bc67ccfaacf918609f16ca83e272487c4a834f7f8781efc9e33df89d67b9fa24f702b49eddd033da32ce7b3d38cf637b81ec52003d653c27ac2938f5816a1eaf2d93d5bbb87aa2434f4f1881e9b84e3d296387a36154f43e4c9e82dd43ce7d5079bdd64f2e88a9e5c1fe3c9081a791ee08f225ea9e3167a3c6013e789d3d0f11e5e1e107613c0b4e0781546cf01e801dfb5613beeb9a77d20bcef76ea1ded568 q 6 0 48
private def hit5Block64 (q : ℕ) : Bool := packedDemand 0x414dd7e826f1e504d6e82091cbf4115f1a820f31903a0fd206040940bb9b0814d61901fa78203dff3407608c809ebad012592201da6c401eb9280253750036e81ffb98c3fe9c187f951a8fecc681fd82ca3fa8efc7f50660fe87a31fcd4b73f7b3d67ecb3e8fd4dfd1fa86fd3f231187e205d8fc3bf21f848373efaefe7da47c0fb392e9f66ae33eca9da7d52c7cfa96671f505c13e947e87d145f4f9f2fe9f3e4a8 q 6 0 48
private def hit5Block65 (q : ℕ) : Bool := packedDemand 0x46c22768d7a8b91a6535233152e46152b08c00d6d17b5b3a2dfdd4457dd76895a1e912a0a4a240358447f5ce88f2c81114ae2a21e8d44427dba87f51990f63bd21eb27d43ca966872b3d90e037ca1aa08243400d6867df810ce419a17e5e742d599485a16f50b4062a15d6ce42ba2f2856e5790a3519213b0bd42694dc84bb291095504a1144e74213dd48427655079c39a0de2fa41b6666832a77506416820c7dd8 q 6 0 48
private def hit5Block66 (q : ℕ) : Bool := packedDemand 0x298499f519c3209ebaad53c729726ee2414dafa3e9939f1531bd19262cd414b70c8896329512bb29925229544a306ae935891525fe91a46c14548b06a8915b95d2197c8a41fa3647e71ae8f0459d1dc033a3b6b6a4740c908e5978d1c0060a3756ca q 6 0 29
private def hit5 (q : ℕ) : Bool := (if q < 18472428 then (if q < 15040761 then (if q < 13718555 then (if q < 13130637 then (if q < 12819032 then (if q < 12650112 then hit5Block0 q else hit5Block1 q) else (if q < 12959748 then hit5Block2 q else hit5Block3 q)) else (if q < 13421864 then (if q < 13247690 then hit5Block4 q else hit5Block5 q) else (if q < 13572162 then hit5Block6 q else hit5Block7 q))) else (if q < 14352772 then (if q < 14022554 then (if q < 13884854 then hit5Block8 q else hit5Block9 q) else (if q < 14189354 then hit5Block10 q else hit5Block11 q)) else (if q < 14673861 then (if q < 14527396 then hit5Block12 q else hit5Block13 q) else (if q < 14847725 then hit5Block14 q else hit5Block15 q)))) else (if q < 16512986 then (if q < 15728314 then (if q < 15383734 then (if q < 15195736 then hit5Block16 q else hit5Block17 q) else (if q < 15557382 then hit5Block18 q else hit5Block19 q)) else (if q < 16142069 then (if q < 15940431 then hit5Block20 q else hit5Block21 q) else (if q < 16304258 then hit5Block22 q else hit5Block23 q))) else (if q < 17374236 then (if q < 16895745 then (if q < 16698366 then hit5Block24 q else hit5Block25 q) else (if q < 17125247 then hit5Block26 q else hit5Block27 q)) else (if q < 17821766 then (if q < 17592374 then hit5Block28 q else hit5Block29 q) else (if q < 18043618 then hit5Block30 q else (if q < 18250138 then hit5Block31 q else hit5Block32 q)))))) else (if q < 23690755 then (if q < 20581892 then (if q < 19558838 then (if q < 19006919 then (if q < 18750293 then hit5Block33 q else hit5Block34 q) else (if q < 19269648 then hit5Block35 q else hit5Block36 q)) else (if q < 20050572 then (if q < 19791572 then hit5Block37 q else hit5Block38 q) else (if q < 20321850 then hit5Block39 q else hit5Block40 q))) else (if q < 21875658 then (if q < 21194490 then (if q < 20869938 then hit5Block41 q else hit5Block42 q) else (if q < 21498489 then hit5Block43 q else hit5Block44 q)) else (if q < 22555676 then (if q < 22219169 then hit5Block45 q else hit5Block46 q) else (if q < 22902133 then hit5Block47 q else (if q < 23289412 then hit5Block48 q else hit5Block49 q))))) else (if q < 27509743 then (if q < 25394473 then (if q < 24504865 then (if q < 24087138 then hit5Block50 q else hit5Block51 q) else (if q < 24852450 then hit5Block52 q else hit5Block53 q)) else (if q < 26415077 then (if q < 25903258 then hit5Block54 q else hit5Block55 q) else (if q < 26924000 then hit5Block56 q else hit5Block57 q))) else (if q < 30433402 then (if q < 28849183 then (if q < 28198302 then hit5Block58 q else hit5Block59 q) else (if q < 29498491 then hit5Block60 q else hit5Block61 q)) else (if q < 32761000 then (if q < 31380840 then hit5Block62 q else hit5Block63 q) else (if q < 34373080 then hit5Block64 q else (if q < 37181130 then hit5Block65 q else hit5Block66 q)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 142718561 12541154 hit5) (upCost.drop 0) 5 59654551 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 31) 3 43534751 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 31) 2 29562870 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 30) 3 43534751 0 = false := by
  change scan hit5 (13971881 :: downCost.drop 31) 3 43534751 0 = false
  exact scan_reassemble hit5 13971881 (downCost.drop 31) 3 43534751 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 30) 2 29584789 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 29) 3 43534751 0 = false := by
  change scan hit5 (13949962 :: downCost.drop 30) 3 43534751 0 = false
  exact scan_reassemble hit5 13949962 (downCost.drop 30) 3 43534751 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 29) 2 29597233 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 28) 3 43534751 0 = false := by
  change scan hit5 (13937518 :: downCost.drop 29) 3 43534751 0 = false
  exact scan_reassemble hit5 13937518 (downCost.drop 29) 3 43534751 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 28) 2 29641199 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 27) 3 43534751 0 = false := by
  change scan hit5 (13893552 :: downCost.drop 28) 3 43534751 0 = false
  exact scan_reassemble hit5 13893552 (downCost.drop 28) 3 43534751 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 27) 2 29676650 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 26) 3 43534751 0 = false := by
  change scan hit5 (13858101 :: downCost.drop 27) 3 43534751 0 = false
  exact scan_reassemble hit5 13858101 (downCost.drop 27) 3 43534751 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 26) 2 29740333 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 25) 3 43534751 0 = false := by
  change scan hit5 (13794418 :: downCost.drop 26) 3 43534751 0 = false
  exact scan_reassemble hit5 13794418 (downCost.drop 26) 3 43534751 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 25) 2 29847779 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 24) 3 43534751 0 = false := by
  change scan hit5 (13686972 :: downCost.drop 25) 3 43534751 0 = false
  exact scan_reassemble hit5 13686972 (downCost.drop 25) 3 43534751 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 24) 2 29912492 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 23) 3 43534751 0 = false := by
  change scan hit5 (13622259 :: downCost.drop 24) 3 43534751 0 = false
  exact scan_reassemble hit5 13622259 (downCost.drop 24) 3 43534751 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 23) 2 29947869 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 22) 3 43534751 0 = false := by
  change scan hit5 (13586882 :: downCost.drop 23) 3 43534751 0 = false
  exact scan_reassemble hit5 13586882 (downCost.drop 23) 3 43534751 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 22) 2 30025072 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 21) 3 43534751 0 = false := by
  change scan hit5 (13509679 :: downCost.drop 22) 3 43534751 0 = false
  exact scan_reassemble hit5 13509679 (downCost.drop 22) 3 43534751 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 21) 2 30067066 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 20) 3 43534751 0 = false := by
  change scan hit5 (13467685 :: downCost.drop 21) 3 43534751 0 = false
  exact scan_reassemble hit5 13467685 (downCost.drop 21) 3 43534751 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 20) 2 30158271 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 19) 3 43534751 0 = false := by
  change scan hit5 (13376480 :: downCost.drop 20) 3 43534751 0 = false
  exact scan_reassemble hit5 13376480 (downCost.drop 20) 3 43534751 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 19) 2 30562843 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 18) 3 43534751 0 = false := by
  change scan hit5 (12971908 :: downCost.drop 19) 3 43534751 0 = false
  exact scan_reassemble hit5 12971908 (downCost.drop 19) 3 43534751 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 18) 2 30705990 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 17) 3 43534751 0 = false := by
  change scan hit5 (12828761 :: downCost.drop 18) 3 43534751 0 = false
  exact scan_reassemble hit5 12828761 (downCost.drop 18) 3 43534751 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 17) 2 30946721 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 16) 3 43534751 0 = false := by
  change scan hit5 (12588030 :: downCost.drop 17) 3 43534751 0 = false
  exact scan_reassemble hit5 12588030 (downCost.drop 17) 3 43534751 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 16) 2 31034328 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 15) 3 43534751 0 = false := by
  change scan hit5 (12500423 :: downCost.drop 16) 3 43534751 0 = false
  exact scan_reassemble hit5 12500423 (downCost.drop 16) 3 43534751 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 15) 2 31532592 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 14) 3 43534751 0 = false := by
  change scan hit5 (12002159 :: downCost.drop 15) 3 43534751 0 = false
  exact scan_reassemble hit5 12002159 (downCost.drop 15) 3 43534751 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 14) 2 31645097 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 13) 3 43534751 0 = false := by
  change scan hit5 (11889654 :: downCost.drop 14) 3 43534751 0 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 14) 3 43534751 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 13) 2 32010462 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 12) 3 43534751 0 = false := by
  change scan hit5 (11524289 :: downCost.drop 13) 3 43534751 0 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 13) 3 43534751 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 12) 2 32420206 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 11) 3 43534751 0 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 3 43534751 0 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 3 43534751 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 12) 2 32719725 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 12) 1 21605180 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 11) 2 32719725 10815026 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 32719725 10815026 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 32719725 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 10) 3 43534751 0 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 3 43534751 0 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 3 43534751 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 12) 2 33211178 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 12) 1 22096633 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 11) 2 33211178 10323573 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 33211178 10323573 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 33211178 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 11) 1 22396152 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 10) 2 33211178 10323573 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 33211178 10323573 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 33211178 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 9) 3 43534751 0 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 3 43534751 0 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 3 43534751 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 12) 2 33756514 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 12) 1 22641969 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 11) 2 33756514 9778237 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 33756514 9778237 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 33756514 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 11) 1 22941488 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 10) 2 33756514 9778237 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 33756514 9778237 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 33756514 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 10) 1 23432941 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 9) 2 33756514 9778237 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 33756514 9778237 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 33756514 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 8) 3 43534751 0 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 3 43534751 0 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 3 43534751 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 12) 2 33950920 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 12) 1 22836375 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 11) 2 33950920 9583831 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 33950920 9583831 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 33950920 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 11) 1 23135894 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 10) 2 33950920 9583831 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 33950920 9583831 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 33950920 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 10) 1 23627347 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 9) 2 33950920 9583831 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 33950920 9583831 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 33950920 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 9) 1 24172683 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 8) 2 33950920 9583831 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 33950920 9583831 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 33950920 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 7) 3 43534751 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 3 43534751 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 3 43534751 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 12) 2 35024171 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 12) 1 23909626 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 11) 2 35024171 8510580 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 35024171 8510580 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 35024171 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 11) 1 24209145 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 10) 2 35024171 8510580 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 35024171 8510580 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 35024171 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 10) 1 24700598 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 9) 2 35024171 8510580 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 35024171 8510580 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 35024171 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 9) 1 25245934 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 8) 2 35024171 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 35024171 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 35024171 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 8) 1 25440340 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 7) 2 35024171 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 35024171 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 35024171 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 6) 3 43534751 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 3 43534751 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 3 43534751 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 12) 2 35260107 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 12) 1 24145562 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 11) 2 35260107 8274644 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 35260107 8274644 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 35260107 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 11) 1 24445081 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 10) 2 35260107 8274644 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 35260107 8274644 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 35260107 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 10) 1 24936534 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 9) 2 35260107 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 35260107 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 35260107 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 9) 1 25481870 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 8) 2 35260107 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 35260107 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 35260107 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 8) 1 25676276 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 7) 2 35260107 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 35260107 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 35260107 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 7) 1 26749527 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 6) 2 35260107 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 35260107 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 35260107 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 5) 3 43534751 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 3 43534751 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 3 43534751 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 12) 2 35754484 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 12) 1 24639939 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 11) 2 35754484 7780267 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 35754484 7780267 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 35754484 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 11) 1 24939458 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 10) 2 35754484 7780267 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 35754484 7780267 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 35754484 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 10) 1 25430911 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 9) 2 35754484 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 35754484 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 35754484 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 9) 1 25976247 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 8) 2 35754484 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 35754484 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 35754484 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 8) 1 26170653 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 7) 2 35754484 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 35754484 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 35754484 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 7) 1 27243904 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 6) 2 35754484 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 35754484 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 35754484 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 6) 1 27479840 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 5) 2 35754484 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 35754484 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 35754484 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 4) 3 43534751 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 3 43534751 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 3 43534751 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 12) 2 36013237 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 12) 1 24898692 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 11) 2 36013237 7521514 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 36013237 7521514 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 36013237 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 11) 1 25198211 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 10) 2 36013237 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 36013237 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 36013237 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 10) 1 25689664 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 9) 2 36013237 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 36013237 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 36013237 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 9) 1 26235000 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 8) 2 36013237 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 36013237 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 36013237 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 8) 1 26429406 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 7) 2 36013237 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 36013237 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 36013237 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 7) 1 27502657 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 6) 2 36013237 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 36013237 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 36013237 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 6) 1 27738593 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 5) 2 36013237 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 36013237 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 36013237 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 5) 1 28232970 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 4) 2 36013237 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 36013237 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 36013237 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 3) 3 43534751 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 3 43534751 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 3 43534751 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 12) 2 37737738 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 12) 1 26623193 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 11) 2 37737738 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 37737738 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 37737738 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 11) 1 26922712 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 10) 2 37737738 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 37737738 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 37737738 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 10) 1 27414165 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 9) 2 37737738 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 37737738 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 37737738 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 9) 1 27959501 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 8) 2 37737738 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 37737738 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 37737738 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 8) 1 28153907 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 7) 2 37737738 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 37737738 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 37737738 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 7) 1 29227158 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 6) 2 37737738 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 37737738 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 37737738 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 6) 1 29463094 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 5) 2 37737738 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 37737738 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 37737738 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 5) 1 29957471 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 4) 2 37737738 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 37737738 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 37737738 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan hit5 (downCost.drop 4) 1 30216224 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan hit5 (downCost.drop 3) 2 37737738 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 2 37737738 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 2 37737738 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan hit5 (downCost.drop 2) 3 43534751 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 3) 3 43534751 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 3) 3 43534751 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan hit5 (downCost.drop 12) 2 39782963 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan hit5 (downCost.drop 12) 1 28668418 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan hit5 (downCost.drop 11) 2 39782963 3751788 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 39782963 3751788 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 39782963 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan hit5 (downCost.drop 11) 1 28967937 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan hit5 (downCost.drop 10) 2 39782963 3751788 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 39782963 3751788 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 39782963 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan hit5 (downCost.drop 10) 1 29459390 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan hit5 (downCost.drop 9) 2 39782963 3751788 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 39782963 3751788 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 39782963 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan hit5 (downCost.drop 9) 1 30004726 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan hit5 (downCost.drop 8) 2 39782963 3751788 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 39782963 3751788 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 39782963 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan hit5 (downCost.drop 8) 1 30199132 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan hit5 (downCost.drop 7) 2 39782963 3751788 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 39782963 3751788 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 39782963 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan hit5 (downCost.drop 7) 1 31272383 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan hit5 (downCost.drop 6) 2 39782963 3751788 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 39782963 3751788 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 39782963 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan hit5 (downCost.drop 6) 1 31508319 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan hit5 (downCost.drop 5) 2 39782963 3751788 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 39782963 3751788 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 39782963 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan hit5 (downCost.drop 5) 1 32002696 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan hit5 (downCost.drop 4) 2 39782963 3751788 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 39782963 3751788 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 39782963 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan hit5 (downCost.drop 4) 1 32261449 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan hit5 (downCost.drop 3) 2 39782963 3751788 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 2 39782963 3751788 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 2 39782963 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan hit5 (downCost.drop 3) 1 33985950 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan hit5 (downCost.drop 2) 2 39782963 3751788 = false := by
  change scan hit5 (5797013 :: downCost.drop 3) 2 39782963 3751788 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 3) 2 39782963 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan hit5 (downCost.drop 1) 3 43534751 0 = false := by
  change scan hit5 (3751788 :: downCost.drop 2) 3 43534751 0 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 2) 3 43534751 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan hit5 (downCost.drop 12) 2 40542398 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan hit5 (downCost.drop 12) 1 29427853 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan hit5 (downCost.drop 11) 2 40542398 2992353 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 40542398 2992353 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 40542398 2992353
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan hit5 (downCost.drop 11) 1 29727372 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan hit5 (downCost.drop 10) 2 40542398 2992353 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 40542398 2992353 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 40542398 2992353
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan hit5 (downCost.drop 10) 1 30218825 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan hit5 (downCost.drop 9) 2 40542398 2992353 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 40542398 2992353 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 40542398 2992353
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan hit5 (downCost.drop 9) 1 30764161 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan hit5 (downCost.drop 8) 2 40542398 2992353 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 40542398 2992353 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 40542398 2992353
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan hit5 (downCost.drop 8) 1 30958567 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan hit5 (downCost.drop 7) 2 40542398 2992353 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 40542398 2992353 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 40542398 2992353
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan hit5 (downCost.drop 7) 1 32031818 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan hit5 (downCost.drop 6) 2 40542398 2992353 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 40542398 2992353 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 40542398 2992353
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan hit5 (downCost.drop 6) 1 32267754 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan hit5 (downCost.drop 5) 2 40542398 2992353 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 40542398 2992353 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 40542398 2992353
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan hit5 (downCost.drop 5) 1 32762131 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan hit5 (downCost.drop 4) 2 40542398 2992353 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 40542398 2992353 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 40542398 2992353
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan hit5 (downCost.drop 4) 1 33020884 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan hit5 (downCost.drop 3) 2 40542398 2992353 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 2 40542398 2992353 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 2 40542398 2992353
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan hit5 (downCost.drop 3) 1 34745385 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan hit5 (downCost.drop 2) 2 40542398 2992353 = false := by
  change scan hit5 (5797013 :: downCost.drop 3) 2 40542398 2992353 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 3) 2 40542398 2992353
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan hit5 (downCost.drop 2) 1 36790610 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan hit5 (downCost.drop 1) 2 40542398 2992353 = false := by
  change scan hit5 (3751788 :: downCost.drop 2) 2 40542398 2992353 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 2) 2 40542398 2992353
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 3 43534751 0 = false := by
  change scan hit5 (2992353 :: downCost.drop 1) 3 43534751 0 = false
  exact scan_reassemble hit5 2992353 (downCost.drop 1) 3 43534751 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 142718561 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 142718561 72195705 3 5 12541154 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([2992353,3751788,5797013] : List ℕ).toFinset downCost.toFinset 3 5797013 12541154
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408] : List ℕ).toFinset upCost.toFinset 5 8417408 28660954
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up5
  · simpa only [List.drop_zero] using down5
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
