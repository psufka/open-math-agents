import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 143873082+71041184 := by decide +kernel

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

private def hit5Block0 (q : ℕ) : Bool := packedDemand 0x28d6b2051a6dfca34721946832228ce8e45192d0ca315f514626d328bf0ba517a5d8a2ebb8145c85928b805c516c18ca2d5b5945a3f128b42985164fd8a2aa571452a2a28a02e8513f07ca27202144d4762898abe512c024a24c95144842d2884cc65105d30a205061439f7228729b050c7354a17ae4142de2f285b6c650b6d64a16626142b722285317c50a4feca13f5314275142848db2509159ca114b4942174a q 6 0 48
private def hit5Block1 (q : ℕ) : Bool := packedDemand 0x2980b9652fd6b8a5ebce14ba4b7296e5a252dbad4a5aff594b5109296946252cde14a598cf94af2f9295ba5452b12f8a553a714a920d294d60052836bca4f5f3949e6952936dd0526daf0a4bf979495f9c292b04452508b0a4a0f81493dbd292738e524ac44a4796c948de5b290baac5214668a41c2f1480d9c28ff7ac51fcc00a3f087147b7df28f2c0051e44cca3bffd147108d28e1bd051bcc74a3783c146d1e7 q 6 0 48
private def hit5Block2 (q : ℕ) : Bool := packedDemand 0x2a3fcec547d948a8e035951b8f12a351ec5464fe4a8c7711513f2a2a226f4542183ca838049506e6b2a0bea8540ecaca8176b95029c02a0027253ff214a7e18d94fc1f629f1ce453bfc30a777fa94ec84c29d6c5e53918f8a721b414e295029c3e6253868e4a6f91014ddd2329b5aec535fd64a6b5c694d489c299f16a5326eaca64b7414c781b298b56e5312718a6242a14c44712987394530b158a6095e94c0aab q 6 0 48
private def hit5Block3 (q : ℕ) : Bool := packedDemand 0x2b082ac5608b14abf015157b0632aedcf455db768aba5c49570cc62ade45455b88bcab6699156c7fa2ad4e1a55a7614ab40001567b082acf0c6558039caad3d215575be2aac5b05558598aa9d39154c7ab2a9770c552a8ecaa50eb15493202a8d7de54fef64a9f4ce153c5652a773aa54ee6a4a9d580153821c2a6b61e54cb7f8a992c695319ef2a5f28454bd718a97357952a6cb2a508f4549810ca91da595239f6 q 6 0 48
private def hit5Block4 (q : ℕ) : Bool := packedDemand 0x2bbfd8c577bd7caef64495dc8522bb5bda5759a14ae943d15d19632ba1614573efccae74ea15ca9b82b9361e5718cc0ae04ff15c03d82b802c656f8bacadf02315bdd702b7b03056eef78addc9c95bacc72b757c656e7330adcb7315b91cf2b6c92856d6844ada10b95b2a052b5e6a456b7530ad4e0d15a6ddf2b4c482568bce4acfa5f95958202b20286563c520ac736f158e4392b16156562b1acac43be1585ec6 q 6 0 48
private def hit5Block5 (q : ℕ) : Bool := packedDemand 0x2c8e1985913bb4b2262416438e72c8644c59051e8b1fecd963f5102c78daa58f158cb1d4b29638ad42c6dcfa58c10c0b159cc162a2632c5028c589ca90b130d99625a392c4947c589110cb11fea16225b22c41b365878c5cb0f03916168f62c274ea5843eccb07a8b960d0392c195ce582a7e8b05039160934a2c105da581f7d4afe9ff15fcea92bf6d1c57e5c70afc29c95f700f2be5c0257af9ccaf4b0695e6762 q 6 0 48
private def hit5Block6 (q : ℕ) : Bool := packedDemand 0x2d52c205a74658b4cd0496988262d2e5f85a5c880b4aa4c16930ee2d2225e5a40504b47f4e168c40d2d17d705a29a74b4484496851e32d0063c59fbdd8b3e59f967abe62cee41a59da5c8b3abb89674afa2ce90aa59d15fcb395b396723ed2ce429059c7140b38b7d966fee02cd3bf8599dd04b322ad96604292cbe568596fb2cb2d7da16597482cab9fc5957338b29df096514d42ca150e5941f88b2701c964b91f q 6 0 48
private def hit5Block7 (q : ℕ) : Bool := packedDemand 0x2e3e6be5c7c014b8efa8171c4b42e369725c6bb4cb8cfde1715ac32e283e45c49370b83d1717072962e0dfe25c12120b7fad096fd2dc2df3f385be68d4b7b2d516f19302dde8705bbcb8cb731be96e3bd42dc01105b7e05cb6e4e116dc8502db58a45b63704b6b8b516ce51f2d96ae45b24bd4b6421996c5d262d7f6b25af9810b5d47116b81392d6de385acf588b59e0696b0db52d5fe565ab6078b5699316aab0d q 6 0 48
private def hit5Block8 (q : ℕ) : Bool := packedDemand 0x2f3ab925e74940bcd160979a2892f2d12e5e47074bc7ae8178ba502f132665e1c898bc2adc9784d2e2f03b025dfec10bbf5f69771b2e2edd04c5dae17cbb57fd175ebeb2eb579e5d67498bab90497565582ea80d25d43054ba810c174db0b2e9b45e5d3584cba63a4974adfa2e93dc65d263f4ba34a817466ab2e858385d09b1cba075617404762e667ea5ccc540b989f0172c1a52e57f005c968dcb90de2972060b q 6 0 48
private def hit5Block9 (q : ℕ) : Bool := packedDemand 0x30351686066498c0b90618153fa3020a6a603ac4cc066b3980adfd300e8486016620c017ac1800e6b2ffcebc5fe804cbfb64297f68452fe86ac5fb6fe8bf4e0217e995f2fcf7de5f8a6d0bec4fd17d83d42fac5ce5f54f40be9ded17d36e22fa687a5f4b30cbe8e6417d16cd2fa24bc5f233acbe37bd97be23d2f78f425edd2ecbdb2ea17b5db02f64f925ec813cbd882a17aa6882f5027e5e99b68bd2be197a008b q 6 0 48
private def hit5Block10 (q : ℕ) : Bool := packedDemand 0x31488126289a64c49b03988fe7a311aeda6227bc4c44e261887edc30fec9e61fd3e8c3dbd498756bd30e5f6061b378cc347ec1868a8330cf6d8619c9a0c30136985b78930afb2e615a268c2919e1850ad030908586116ac0c22255184225f30806f06100508c1ed1a983d53d3076f9a60e96b8c1cb4b98363133053840609d44cc1345098258a6304a06a60881b8c10c049821346303fbe2607bb68c0e312181c0cf q 6 0 48
private def hit5Block11 (q : ℕ) : Bool := packedDemand 0x3263f7064a9360c9130b191f7e7323006c645a9f0c8abe81911f983222688641f964c837d818fea3d31fbd3e63ee9d8c7d65c98f808431ed70e63c36f4c77f5318e7da131cdb4c63962a4c7021798e03da31bba4463760a8c6998d98d2e3331a5982634a378c6886198d01353198bd26314c88c5fbb318bc3bc317832e62dd3e4c5841118af21c315dc0062b4150c55cba98ab6d031561d462a874cc5409e98a7226 q 6 0 48
private def hit5Block12 (q : ℕ) : Bool := packedDemand 0x339cba06731d60ce53e299ca04b339315c6724d64ce3d9f19bd7bf337064666e021ccdad5e99b524c3368d5c66cb048cd914299a729d333da5466796c0cceada999cfba3339696666ba10ccb5f49989b2a331011c661c24ccc2dcb1981ec13300d8e65d7dd4cb95e59968c1132cac1e6591d14cb10c21961edf32c39a0657e94ccad60c194b3f132949b4651d44cca33449943f7c32824d664daef4c9b47399344b0 q 6 0 48
private def hit5Block13 (q : ℕ) : Bool := packedDemand 0x34d948a69a8ce0d34b231a6942134bdde86976ab0d2e2531a5837434aaa72694df24d28b499a470963481f5468fc05cd1f44e9a3d8a23479c7068e1b40d1b76b1a34620346516068c287cd1646c9a2c78434506f668886b8d100489a1d98434309be6858988d089ce9a0fd9734178ca682e700d045099a04f8433e090867b4f30cf687b19eb6de33d597e67a9f1ccf067399d8e2533add54675af50cea3ce99ce845 q 6 0 48
private def hit5Block14 (q : ℕ) : Bool := packedDemand 0x362bb5a6c4b800d83f511affd9d35fe3c26bf6294d7ac131af1ee735dc9ea6b9ce0cd739171adeb8a35b137a6b5dd88d6b4501ad419335a6e8c6b329c4d64bc61ac65a635872e26b0a968d6123a1ac21cf357e4446aede4cd594169ab0084355798e6aa3400d53f3b1aa6c93354aed26a949c4d50aad9a9e5ae351ad726a34f8cd457d61a8aab43501fa86a002f4d3fdb41a7e34d34f04d269dbef4d3ad601a6eb32 q 6 0 48
private def hit5Block15 (q : ℕ) : Bool := packedDemand 0x380d4bc7009f0cdf61509be1b4f37c31546f7ece8deb9569bd031f379b5726f34c6cde56071bc0c36376c1686ea1bd8dd13cb9ba008a373b7246e75c38dccf5e9b9519b37268566e37dc4dbffcd9b7e4ff36faa086de7330dbbd279b76b3836e57146da69e4db481e1b6689336ccee26d8b51cdb126b1b5f50f36b75006d2fed0da0c311b3e89b3674c246cc00c8d96be61b2b34036561366c7f954d8b9551b15e9b q 6 0 48
private def hit5Block16 (q : ℕ) : Bool := packedDemand 0x39b54ac7353fece69bc79cca829399010073114d0e6181b9cbd26d3973bc4728aac0e4f8b89c9835e39301727236af0e41d951c81e3c390283a71dd668e3ba229c745ed38bf56e7163e98e2b44c9c563a138a7e3a7139f94e25cd51c49c3a38806ee70e86a8e1c0469c35980386a91070d3ccce1a6871c33d133866e3070b8978e169a39c29399384fb26709091ce11e309c22d4a38405107079fb0e0e7c01c08480 q 6 0 48
private def hit5Block17 (q : ℕ) : Bool := packedDemand 0x3c567487892090f123679e1f80a3c341a47824ba0efe7679df9b4b3bf18687794c5cef16051de27123b9c1607719e40ee1f951db7b8e3b6ae1476b465ced5a139d98c083b2d8ea76593ececaa801d940033b1d66876114dcec0d3a9d7ad433ae74f875b7b00eb47fd9d5a0cf3aab300750ccf0ea12129d2e6343a5bb5274ab7f0e8bc509d162c63a1ae367427b8ce7b4c41cebc9739d6e8473a7c9ce70bc41cdd7f4 q 6 0 48
private def hit5Block18 (q : ℕ) : Bool := packedDemand 0x3f618087eb93dcfd6fff9f8d0e63f03d407e03fdcfbbf731f711b43ed3dda7d69084fa33181f43eff3e72f5a7c95c5cf9210d1f2126d3e1ba247c2b52cf81e499ef57f03ddee087bb3fdcf70dd99edb0333d96d227afebdcf5f2789eba9a53d7477e7adc5b4f59b6f1ea3c123d31e427a3f884f474921e77ab33cdc73a79b682cf3552f1e639a63c9e82e7935210f266851e4b7143c75a8c78e3bd4f1b3f41e3061b q 6 0 48
private def hit5Block19 (q : ℕ) : Bool := packedDemand 0x44f90148998ba112dc78a24736244898aa88cb24510bbaaa1f0b7f43ccb0487736390e2ffda1a50e2427954284e8dc10932bfa125d0e4245a8e843dfb108257da0fa10441c6d1a834a685068a5220cb6da4161e3a829a481048154a086292410b40e820a9690324072050ef1409cfc88138bb1021c7aa0433a0408370a80b3165010972201ac954029d9680430c0ffd3871ff01113fdff787f66a68fe22909fc155a q 6 0 48
private def hit5Block20 (q : ℕ) : Bool := packedDemand 0x14355e327b43b74d299b899d1d552ea23425bdf464a693d894771652897b4249e86b48e58f69171d652045bda3fe57e47788d88e97d291a91b6233e57b467a0fc8c646e1182e2ea2d9afe454e71c8a78a3914e6c8a28686f q 6 0 26
private def hit5 (q : ℕ) : Bool := (if q < 25280719 then (if q < 22964066 then (if q < 21760683 then (if q < 21418471 then hit5Block0 q else hit5Block1 q) else (if q < 22166006 then hit5Block2 q else (if q < 22568646 then hit5Block3 q else hit5Block4 q))) else (if q < 23767821 then (if q < 23378207 then hit5Block5 q else hit5Block6 q) else (if q < 24249867 then hit5Block7 q else (if q < 24772747 then hit5Block8 q else hit5Block9 q)))) else (if q < 28401307 then (if q < 26428592 then (if q < 25850406 then hit5Block10 q else hit5Block11 q) else (if q < 27060293 then hit5Block12 q else (if q < 27716402 then hit5Block13 q else hit5Block14 q))) else (if q < 31655451 then (if q < 29394048 then hit5Block15 q else (if q < 30267380 then hit5Block16 q else hit5Block17 q)) else (if q < 33297754 then hit5Block18 q else (if q < 36202607 then hit5Block19 q else hit5Block20 q)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 143873082 21098794 hit5) (upCost.drop 0) 5 49942390 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 29) 3 42380230 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 29) 2 28408349 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 28) 3 42380230 0 = false := by
  change scan hit5 (13971881 :: downCost.drop 29) 3 42380230 0 = false
  exact scan_reassemble hit5 13971881 (downCost.drop 29) 3 42380230 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 28) 2 28430268 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 27) 3 42380230 0 = false := by
  change scan hit5 (13949962 :: downCost.drop 28) 3 42380230 0 = false
  exact scan_reassemble hit5 13949962 (downCost.drop 28) 3 42380230 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 27) 2 28442712 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 26) 3 42380230 0 = false := by
  change scan hit5 (13937518 :: downCost.drop 27) 3 42380230 0 = false
  exact scan_reassemble hit5 13937518 (downCost.drop 27) 3 42380230 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 26) 2 28486678 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 25) 3 42380230 0 = false := by
  change scan hit5 (13893552 :: downCost.drop 26) 3 42380230 0 = false
  exact scan_reassemble hit5 13893552 (downCost.drop 26) 3 42380230 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 25) 2 28522129 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 24) 3 42380230 0 = false := by
  change scan hit5 (13858101 :: downCost.drop 25) 3 42380230 0 = false
  exact scan_reassemble hit5 13858101 (downCost.drop 25) 3 42380230 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 24) 2 28585812 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 23) 3 42380230 0 = false := by
  change scan hit5 (13794418 :: downCost.drop 24) 3 42380230 0 = false
  exact scan_reassemble hit5 13794418 (downCost.drop 24) 3 42380230 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 23) 2 28693258 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 22) 3 42380230 0 = false := by
  change scan hit5 (13686972 :: downCost.drop 23) 3 42380230 0 = false
  exact scan_reassemble hit5 13686972 (downCost.drop 23) 3 42380230 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 22) 2 28757971 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 21) 3 42380230 0 = false := by
  change scan hit5 (13622259 :: downCost.drop 22) 3 42380230 0 = false
  exact scan_reassemble hit5 13622259 (downCost.drop 22) 3 42380230 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 21) 2 28793348 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 20) 3 42380230 0 = false := by
  change scan hit5 (13586882 :: downCost.drop 21) 3 42380230 0 = false
  exact scan_reassemble hit5 13586882 (downCost.drop 21) 3 42380230 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 20) 2 28870551 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 19) 3 42380230 0 = false := by
  change scan hit5 (13509679 :: downCost.drop 20) 3 42380230 0 = false
  exact scan_reassemble hit5 13509679 (downCost.drop 20) 3 42380230 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 19) 2 28912545 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 18) 3 42380230 0 = false := by
  change scan hit5 (13467685 :: downCost.drop 19) 3 42380230 0 = false
  exact scan_reassemble hit5 13467685 (downCost.drop 19) 3 42380230 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 18) 2 29003750 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 17) 3 42380230 0 = false := by
  change scan hit5 (13376480 :: downCost.drop 18) 3 42380230 0 = false
  exact scan_reassemble hit5 13376480 (downCost.drop 18) 3 42380230 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 17) 2 29408322 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 16) 3 42380230 0 = false := by
  change scan hit5 (12971908 :: downCost.drop 17) 3 42380230 0 = false
  exact scan_reassemble hit5 12971908 (downCost.drop 17) 3 42380230 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 16) 2 29551469 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 15) 3 42380230 0 = false := by
  change scan hit5 (12828761 :: downCost.drop 16) 3 42380230 0 = false
  exact scan_reassemble hit5 12828761 (downCost.drop 16) 3 42380230 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 15) 2 29792200 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 14) 3 42380230 0 = false := by
  change scan hit5 (12588030 :: downCost.drop 15) 3 42380230 0 = false
  exact scan_reassemble hit5 12588030 (downCost.drop 15) 3 42380230 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 14) 2 29879807 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 13) 3 42380230 0 = false := by
  change scan hit5 (12500423 :: downCost.drop 14) 3 42380230 0 = false
  exact scan_reassemble hit5 12500423 (downCost.drop 14) 3 42380230 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 13) 2 30378071 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 12) 3 42380230 0 = false := by
  change scan hit5 (12002159 :: downCost.drop 13) 3 42380230 0 = false
  exact scan_reassemble hit5 12002159 (downCost.drop 13) 3 42380230 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 12) 2 30490576 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 11) 3 42380230 0 = false := by
  change scan hit5 (11889654 :: downCost.drop 12) 3 42380230 0 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 12) 3 42380230 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 11) 2 30855941 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 10) 3 42380230 0 = false := by
  change scan hit5 (11524289 :: downCost.drop 11) 3 42380230 0 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 11) 3 42380230 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 10) 2 31265685 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 9) 3 42380230 0 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 3 42380230 0 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 3 42380230 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 10) 2 31565204 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 10) 1 20450659 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 9) 2 31565204 10815026 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 31565204 10815026 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 31565204 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 8) 3 42380230 0 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 3 42380230 0 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 3 42380230 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 10) 2 32056657 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 10) 1 20942112 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 9) 2 32056657 10323573 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32056657 10323573 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32056657 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 9) 1 21241631 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 8) 2 32056657 10323573 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32056657 10323573 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32056657 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 7) 3 42380230 0 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 3 42380230 0 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 3 42380230 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 10) 2 32601993 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 10) 1 21487448 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 9) 2 32601993 9778237 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32601993 9778237 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32601993 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 9) 1 21786967 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 8) 2 32601993 9778237 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32601993 9778237 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32601993 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 8) 1 22278420 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 7) 2 32601993 9778237 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32601993 9778237 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32601993 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 6) 3 42380230 0 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 3 42380230 0 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 3 42380230 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 10) 2 32796399 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 10) 1 21681854 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 9) 2 32796399 9583831 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 32796399 9583831 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 32796399 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 9) 1 21981373 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 8) 2 32796399 9583831 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 32796399 9583831 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 32796399 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 8) 1 22472826 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 7) 2 32796399 9583831 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 32796399 9583831 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 32796399 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 7) 1 23018162 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 6) 2 32796399 9583831 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 32796399 9583831 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 32796399 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 5) 3 42380230 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 3 42380230 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 3 42380230 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 10) 2 33869650 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 10) 1 22755105 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 9) 2 33869650 8510580 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 33869650 8510580 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 33869650 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 9) 1 23054624 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 8) 2 33869650 8510580 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 33869650 8510580 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 33869650 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 8) 1 23546077 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 7) 2 33869650 8510580 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 33869650 8510580 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 33869650 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 7) 1 24091413 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 6) 2 33869650 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 33869650 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 33869650 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 6) 1 24285819 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 5) 2 33869650 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 33869650 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 33869650 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 4) 3 42380230 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 3 42380230 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 3 42380230 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 10) 2 34105586 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 10) 1 22991041 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 9) 2 34105586 8274644 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 34105586 8274644 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 34105586 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 9) 1 23290560 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 8) 2 34105586 8274644 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 34105586 8274644 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 34105586 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 8) 1 23782013 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 7) 2 34105586 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 34105586 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 34105586 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 7) 1 24327349 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 6) 2 34105586 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 34105586 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 34105586 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 6) 1 24521755 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 5) 2 34105586 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 34105586 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 34105586 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 5) 1 25595006 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 4) 2 34105586 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 34105586 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 34105586 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 3) 3 42380230 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 3 42380230 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 3 42380230 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 10) 2 34599963 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 10) 1 23485418 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 9) 2 34599963 7780267 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 34599963 7780267 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 34599963 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 9) 1 23784937 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 8) 2 34599963 7780267 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 34599963 7780267 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 34599963 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 8) 1 24276390 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 7) 2 34599963 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 34599963 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 34599963 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 7) 1 24821726 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 6) 2 34599963 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 34599963 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 34599963 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 6) 1 25016132 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 5) 2 34599963 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 34599963 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 34599963 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 5) 1 26089383 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 4) 2 34599963 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 34599963 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 34599963 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 4) 1 26325319 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 3) 2 34599963 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 34599963 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 34599963 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 2) 3 42380230 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 3 42380230 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 3 42380230 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 10) 2 34858716 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 10) 1 23744171 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 9) 2 34858716 7521514 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 34858716 7521514 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 34858716 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 9) 1 24043690 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 8) 2 34858716 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 34858716 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 34858716 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 8) 1 24535143 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 7) 2 34858716 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 34858716 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 34858716 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 7) 1 25080479 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 6) 2 34858716 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 34858716 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 34858716 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 6) 1 25274885 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 5) 2 34858716 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 34858716 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 34858716 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 5) 1 26348136 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 4) 2 34858716 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 34858716 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 34858716 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 4) 1 26584072 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 3) 2 34858716 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 34858716 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 34858716 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 3) 1 27078449 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 2) 2 34858716 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 2 34858716 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 2 34858716 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 1) 3 42380230 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 3 42380230 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 3 42380230 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 10) 2 36583217 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 10) 1 25468672 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 9) 2 36583217 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 10) 2 36583217 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 10) 2 36583217 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 9) 1 25768191 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 8) 2 36583217 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 9) 2 36583217 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 9) 2 36583217 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 8) 1 26259644 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 7) 2 36583217 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 8) 2 36583217 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 8) 2 36583217 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 7) 1 26804980 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 6) 2 36583217 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 7) 2 36583217 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 7) 2 36583217 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 6) 1 26999386 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 5) 2 36583217 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 6) 2 36583217 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 6) 2 36583217 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 5) 1 28072637 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 4) 2 36583217 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 5) 2 36583217 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 5) 2 36583217 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 4) 1 28308573 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 3) 2 36583217 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 4) 2 36583217 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 4) 2 36583217 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 3) 1 28802950 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 2) 2 36583217 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 3) 2 36583217 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 3) 2 36583217 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan hit5 (downCost.drop 2) 1 29061703 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan hit5 (downCost.drop 1) 2 36583217 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 2) 2 36583217 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 2) 2 36583217 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 3 42380230 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 1) 3 42380230 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 1) 3 42380230 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143873082 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143873082 71041184 3 5 21098794 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([5797013,7521514,7780267] : List ℕ).toFinset downCost.toFinset 3 7780267 21098794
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
