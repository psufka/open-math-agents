import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 147901561+67012705 := by decide +kernel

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

private def hit4Block0 (q : ℕ) : Bool := packedDemand 0x32f678e65ec488cbcd0b9978b6132f0d5a65d90c0cbae5b1974cbb32de83465b8774cb5ed3196a34132ca6a06587738cb09181960eb732be3066577ca0caef78195d06632b52b26567c30caac421953237329fea4653dadcca6acd194d2c43299ad8652c4c8ca5746994a137329244065230e8ca44ca9948723328b3d0650ddacca0fac9938ff3326d09464d5e54c99246992f4c6325d42664b5164c95d1b9927d21 q 6 0 48
private def hit4Block1 (q : ℕ) : Bool := packedDemand 0x33c626a6788918cf051419e028b33bfa6c677946cceeac699dae7333a83386749de8ce84e719ced00339d4c8672c22cce4af799c8028338a0c266f71e8cdd47619ba4ac336cff066d5c1ccda7c699b3f92336732e66cd4a0cd8d8319b1861335b0d666b5718cd330d99a0507333d4d666769c0cce330999c57333380766667d38cccae3199889e332f082665cd24ccb852198c95233157c4661958ccc2cd3997bfec q 6 0 48
private def hit4Block2 (q : ℕ) : Bool := packedDemand 0x34862c268fb560d1e43d1a38b8b345dd7868b30fcd163751a2aecf3451eba689f5e8d134281a267743447da86889908d103419a1f3f034372c26866fc4d0afd19a14737341c994683024cd033b09a05ec6340998a680f6a4d01d699a020bb3402d386804690cffa1a19fe21533fa5fc67e4d40cf811f99ef80233db10e67b56c4cf682c99eb41f33d62f467a9420cf4a8699e8c9c33cb9aa6794948cf291119e4fad q 6 0 48
private def hit4Block3 (q : ℕ) : Bool := packedDemand 0x3549f646a90258d51ee01aa374635433126a85244d4b7c11a96a9a352ca8a6a534a8d49ece1a8ec46351d5ea6a23e24d42a879a834223501a2a6a0008cd3feff1a7b16034eb1a269d1224d398941a72e8334e54ce69c32ecd37aee1a6ed5134d7e2c69af690d350d31a6831534d00e06999af8d331801a5da7334af30e695ab94d2a93d1a5427f34a75c2694e054d289ea1a4f0ad349b6b069362ccd239fe1a432b6 q 6 0 48
private def hit4Block4 (q : ℕ) : Bool := packedDemand 0x360f7c66c13b48d7eeb01afdc0b35f5b666be9538d7aab39aef39a35dc27e6ba848cd733ae9ae627d35c689c6b805a4d6fbb61add05f35b9f066b72d9cd6de4e9ada6e335b469c6b650dcd6c7289ad5bff35a9f566b485c0d682001ac6b3d358d4c26b09a90d604b81abf6dd357d0a66af0518d5de271abb6f935769a86ae7b78d5a7c59ab4a24356761a6abed7cd572ac9aaba08355541a6aa909cd54a881aa6a4e q 6 0 48
private def hit4Block5 (q : ℕ) : Bool := packedDemand 0x370bb326e01158dbe9381b7d14e36f7f146de5c90dbc7599b75eec36e48ba6dc7c20db83769b67f4e36c53226d8885cdb090e1b60c2136c0f646d6df04dac11f9b5527836a1fde6d3a118da6bc89b4bcf536959f46d25ff4da35079b45b28368a6086d0e8ccda0e8e9b405a836737b86cda0c8d9658e9b2c8783652fba6ca49d8d92ef59b25937363d6486c7a1fcd8b3bd1b15bbe36285046c3c160d851781b08602 q 6 0 48
private def hit4Block6 (q : ℕ) : Bool := packedDemand 0x37f866e6fe14b0dfc1439bf67bc37eca2e6fd1a18df7be09bebfe237cd9f86f97854df1e7c1be189037c2bd66f82254dee0a31bd9ec937aa0086f4e7f8de7c661bcca9137936046f22facddc8ba1bb6a673769bf46ed15bcdda0759bb15c23761aba6ec2268dd79a29bae42e37576f06ea7820dd24a71b9e06737395186e6a0ecdcb4bc1b94edc3727dc26e492b0dc83549b903bf371c8586e372c8dc6a8a9b89567 q 6 0 48
private def hit4Block7 (q : ℕ) : Bool := packedDemand 0x38d27a071a3b60e328e11c6238738c442a718185ce2b6aa1c5487638a20947142e1ce267ab1c4be653897220712dbace253781c4a0f5388d49a71130ece21e921c3fd76387cee070f8d50e1e2d41c3bed0387584870e98f8e1cb939c36c65386a39270ce574e193cc9c31bed3860d5870b7e7ce115ad9c1f3ce383a8767073304e0c8d01c17430382a5f4702b3f4e0411d9c04c1138058fc7009410e00a849c00a9f q 6 0 48
private def hit4Block8 (q : ℕ) : Bool := packedDemand 0x39e244873bbe9ce75cec1cea16c39bd4ba736bc44e6cd0a1cd6a6739ab7ba734f128e69a681cd1eda39a0f7e730e810e617241cc150c397ed7672f3eb8e5ca469cb6de1396b69c72c6da8e5769d9caafea3955d2a7297f40e513f89ca08983938c48726941ce4c40c9c97dfa392e75a723eab8e469f99c8afca391441a721d760e4306d9c8031138fe7f471d9250e39e759c6f98338da4ec71b35f8e35d6e9c6a8fa q 6 0 48
private def hit4Block9 (q : ℕ) : Bool := packedDemand 0x3af3a3675d7b28eb9bde9d70aac3ad86ba75a0de4eb31ff1d661283ac79e27585fe4eaed921d59d193ab1c04755c248ea8f2b9d478773a8c57a7514044ea265b9d43c023a842cc7505f64ea08b59d40b853a7b26674e7a90e9b3f89d2e27e3a5adc074b328ce9527d1d2a3d83a3edce745d788e8b2f39d150ea3a1f8367415324e8133a1d025023a0423e7402410e7f13c9cf816539e96c673d0744e79e4c9cf1433 q 6 0 48
private def hit4Block10 (q : ℕ) : Bool := packedDemand 0x3bfcd5877f8218efef089dfbf993bf79e877e6230efcaf39df90ef3bf173477e25d4efbcbd1df737f3bda00077ae7e8ef3c641de4a8d3bc7dde778914cef05f39ddd16d3b9cad677377c4ee66fb1dcc38c3b981ce7729b14ee32151dc3b743b83c0876ffdccedbc679db17023b5ebca76b3b60ed5f6e9daa9e03b4f4667695ed8ed2a889d9af143b308a47651360ec9fc31d917203b22a227629164ec244e9d7f9d8 q 6 0 48
private def hit4Block11 (q : ℕ) : Bool := packedDemand 0x3d318c47a5cfd8f4739a9e8e4903d179ce7a135e8f40a1d9e80ed43cfb49279da35cf3b3c11e6e0de3ccfe2279977d0f31f309e636e73cc41e27980980f2dfe29e517233c9f1a47934714f256739e47d203c8dff07916a8cf20ec09e3f5d83c7640278ec2b0f1c12a1e373ca3c6c3ce78d32f4f1a3e29e30aaf3c3f98a7873034f0e49b9e1a5003c34010784e2b0f082941e0f6113c1b1427821998f03bde9e03fde q 6 0 48
private def hit4Block12 (q : ℕ) : Bool := packedDemand 0x3e8adb87cdf128f9bb719f2f5de3e5a1cc7cb3188f923779f217283e3ba6c7c5a9bcf8652c1f0c1cd3e124407c1be8cf830709f0608c3e073a87be3f34f7c2c81ef5de73de45367bc6840f775319eeafd43dc40dc7b6d420f6bb5b9ed64d43da9f547b53b38f6a5591ed13823da1b387b377bcf66da51eca0bb3d936cc7b20d2cf5d2f79eb341f3d5f1fc7abcea4f56dc71ea7aaa3d4cffc7a94fbcf529809ea145b q 6 0 48
private def hit4Block13 (q : ℕ) : Bool := packedDemand 0x3ff96b87fe913cffa1411ff04773fde0167f8d1c4feee9c9fdaefe3fafe6e7f3e32cfe67a79fc96fe3f8ebc27f13b50fe24ee1fc32673f858d87f02cd8fdebd91fbc89b3f5efb87eb7500fd66a29fac4d43f52a1a7e98de4fcc43e9f979d43f2bf647e4745cfc74619f8b2c13f147ee7e1ee44fc04651f7b7f53ee21467dc37f8fb78471f69e533ebf0e67d74034fae4379f5a8dc3eb42c47d6459cfabe351f5018a q 6 0 48
private def hit4Block14 (q : ℕ) : Bool := packedDemand 0x419d3648336ca1065a0da0c78fa417a5fa82e515d0599b5a0b0c5e414d90c829606904ef8da09cc6f413286e823cbe1041baf208215840fc04c81ec7ad03ca3da07734540d9a90819e3390328e0a064cc940c8a9e818d55102e5c4205a2d240b3afa816158902baea2053a8840a4b168131f05021b1b2037cc1406400880c59c9017362a02b8a8404ec1a804c1f90089c820110eb40212e2803cded0035772006999 q 6 0 48
private def hit4Block15 (q : ℕ) : Bool := packedDemand 0x43b166487211250e2e9e21c4d41438708886fedbd0df1baa1b3d784367846867e5f90ceb80a19883c431884686206210c28e0a17486b42e42bc85c71990b01622155ce442a68fc85435350a2d83a144c5e4279eb884f1bad09dda6a139724425b6a88498725092d27a124a544246aae847822108da6c2110fc9421a06a8428a5d0817e820fd41441f40d483b2ab9074b11a0e937e41cfd028393b5107105ba0d1979 q 6 0 48
private def hit4Block16 (q : ℕ) : Bool := packedDemand 0x45d43cc8ba65d51734d722e2f1f45a68a68b21d8915eeb5a2b4c6b4566edc8a9cbd114e926229a29f45263ce8a3cd051426a2227ec5844f998a89f152d1352c3a26602944bfcb889774fd12db19225abe544a7e20893c12d126d22a249ef9449322689259b9123360a242c32445c26488b1c4111423aa214b5844248968847d4d103aae2207007440afd887f3d7d0fafe8a1f376b43e11808793d2d0ee4ec21dac68 q 6 0 48
private def hit4Block17 (q : ℕ) : Bool := packedDemand 0x48e57c291c4f19230f7aa4609f848b8934916b0b922526b244470c48808e290a7d3d20fbfea41f5584829eb6902bf2520445e23f3d6247c088a8f774e11eec2023db3bc47a5c928f443651de493a3bc1ad47763648ed1f991d841c23aa1e9474ee4e8e9107d1d04faa39972e47138c48da3fb91b46a4a354f5846a74b68d42ab919eaa9a32fb95464a0628c718e91889fa230743a4600e108be510517826da2edd32 q 6 0 48
private def hit4Block18 (q : ℕ) : Bool := packedDemand 0x4e913f29cd527938499fa6f86534de27189b8630136b5e7a6cdacf4d98ba49aadae5354386268b1324ced74699d125933482926624d24c8df2c98eadf531b47126203c04c2bb8697d60f12f5722a5d68b64ba924697506a52e10f2a5a6ca94b001a695b0b892b4dd8a55554f4a9679294d18d9294ca2a51b4a24a043c4940339527d78da4dce1f499318892d6b4d25a92424b229b493aeca925013d244b2c2473136 q 6 0 48
private def hit4Block19 (q : ℕ) : Bool := packedDemand 0xb26901d5fd08d2be3bf85687216ab11475517416aa242305407952a5e00794b2116a94d49a5187e80a2892f1445fcd28815a350b1286a0e0ef1416edfa7ebcad4f95b289e6033d3c0dd6a74b9c0 q 6 0 23
private def hit4 (q : ℕ) : Bool := (if q < 30931416 then (if q < 28345858 then (if q < 27152301 then (if q < 26722284 then hit4Block0 q else hit4Block1 q) else (if q < 27538102 then hit4Block2 q else (if q < 27945550 then hit4Block3 q else hit4Block4 q))) else (if q < 29362847 then (if q < 28874087 then hit4Block5 q else hit4Block6 q) else (if q < 29796602 then hit4Block7 q else (if q < 30348339 then hit4Block8 q else hit4Block9 q)))) else (if q < 34412921 then (if q < 32117851 then (if q < 31473630 then hit4Block10 q else hit4Block11 q) else (if q < 32833930 then hit4Block12 q else (if q < 33581465 then hit4Block13 q else hit4Block14 q))) else (if q < 36625714 then (if q < 35499112 then hit4Block15 q else hit4Block16 q) else (if q < 38220086 then hit4Block17 q else (if q < 41204160 then hit4Block18 q else hit4Block19 q)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 147901561 26369055 hit4) (upCost.drop 0) 4 40643650 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan hit4 (downCost.drop 26) 3 46769159 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan hit4 (downCost.drop 26) 2 32797278 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan hit4 (downCost.drop 25) 3 46769159 0 = false := by
  change scan hit4 (13971881 :: downCost.drop 26) 3 46769159 0 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 26) 3 46769159 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan hit4 (downCost.drop 25) 2 32819197 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan hit4 (downCost.drop 24) 3 46769159 0 = false := by
  change scan hit4 (13949962 :: downCost.drop 25) 3 46769159 0 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 25) 3 46769159 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan hit4 (downCost.drop 24) 2 32831641 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan hit4 (downCost.drop 23) 3 46769159 0 = false := by
  change scan hit4 (13937518 :: downCost.drop 24) 3 46769159 0 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 24) 3 46769159 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan hit4 (downCost.drop 23) 2 32875607 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan hit4 (downCost.drop 22) 3 46769159 0 = false := by
  change scan hit4 (13893552 :: downCost.drop 23) 3 46769159 0 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 23) 3 46769159 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan hit4 (downCost.drop 22) 2 32911058 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan hit4 (downCost.drop 21) 3 46769159 0 = false := by
  change scan hit4 (13858101 :: downCost.drop 22) 3 46769159 0 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 22) 3 46769159 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan hit4 (downCost.drop 21) 2 32974741 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan hit4 (downCost.drop 20) 3 46769159 0 = false := by
  change scan hit4 (13794418 :: downCost.drop 21) 3 46769159 0 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 21) 3 46769159 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan hit4 (downCost.drop 20) 2 33082187 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan hit4 (downCost.drop 19) 3 46769159 0 = false := by
  change scan hit4 (13686972 :: downCost.drop 20) 3 46769159 0 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 20) 3 46769159 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan hit4 (downCost.drop 19) 2 33146900 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan hit4 (downCost.drop 18) 3 46769159 0 = false := by
  change scan hit4 (13622259 :: downCost.drop 19) 3 46769159 0 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 19) 3 46769159 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan hit4 (downCost.drop 18) 2 33182277 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan hit4 (downCost.drop 17) 3 46769159 0 = false := by
  change scan hit4 (13586882 :: downCost.drop 18) 3 46769159 0 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 18) 3 46769159 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan hit4 (downCost.drop 17) 2 33259480 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan hit4 (downCost.drop 16) 3 46769159 0 = false := by
  change scan hit4 (13509679 :: downCost.drop 17) 3 46769159 0 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 17) 3 46769159 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan hit4 (downCost.drop 16) 2 33301474 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan hit4 (downCost.drop 15) 3 46769159 0 = false := by
  change scan hit4 (13467685 :: downCost.drop 16) 3 46769159 0 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 16) 3 46769159 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan hit4 (downCost.drop 15) 2 33392679 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan hit4 (downCost.drop 14) 3 46769159 0 = false := by
  change scan hit4 (13376480 :: downCost.drop 15) 3 46769159 0 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 15) 3 46769159 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan hit4 (downCost.drop 14) 2 33797251 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan hit4 (downCost.drop 13) 3 46769159 0 = false := by
  change scan hit4 (12971908 :: downCost.drop 14) 3 46769159 0 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 14) 3 46769159 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan hit4 (downCost.drop 13) 2 33940398 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan hit4 (downCost.drop 12) 3 46769159 0 = false := by
  change scan hit4 (12828761 :: downCost.drop 13) 3 46769159 0 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 13) 3 46769159 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan hit4 (downCost.drop 12) 2 34181129 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan hit4 (downCost.drop 11) 3 46769159 0 = false := by
  change scan hit4 (12588030 :: downCost.drop 12) 3 46769159 0 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 12) 3 46769159 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan hit4 (downCost.drop 11) 2 34268736 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan hit4 (downCost.drop 10) 3 46769159 0 = false := by
  change scan hit4 (12500423 :: downCost.drop 11) 3 46769159 0 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 11) 3 46769159 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan hit4 (downCost.drop 10) 2 34767000 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan hit4 (downCost.drop 9) 3 46769159 0 = false := by
  change scan hit4 (12002159 :: downCost.drop 10) 3 46769159 0 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 10) 3 46769159 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan hit4 (downCost.drop 9) 2 34879505 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan hit4 (downCost.drop 8) 3 46769159 0 = false := by
  change scan hit4 (11889654 :: downCost.drop 9) 3 46769159 0 = false
  exact scan_reassemble hit4 11889654 (downCost.drop 9) 3 46769159 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan hit4 (downCost.drop 8) 2 35244870 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan hit4 (downCost.drop 7) 3 46769159 0 = false := by
  change scan hit4 (11524289 :: downCost.drop 8) 3 46769159 0 = false
  exact scan_reassemble hit4 11524289 (downCost.drop 8) 3 46769159 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan hit4 (downCost.drop 7) 2 35654614 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan hit4 (downCost.drop 6) 3 46769159 0 = false := by
  change scan hit4 (11114545 :: downCost.drop 7) 3 46769159 0 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 7) 3 46769159 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan hit4 (downCost.drop 7) 2 35954133 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan hit4 (downCost.drop 7) 1 24839588 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan hit4 (downCost.drop 6) 2 35954133 10815026 = false := by
  change scan hit4 (11114545 :: downCost.drop 7) 2 35954133 10815026 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 7) 2 35954133 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan hit4 (downCost.drop 5) 3 46769159 0 = false := by
  change scan hit4 (10815026 :: downCost.drop 6) 3 46769159 0 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 6) 3 46769159 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan hit4 (downCost.drop 7) 2 36445586 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan hit4 (downCost.drop 7) 1 25331041 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan hit4 (downCost.drop 6) 2 36445586 10323573 = false := by
  change scan hit4 (11114545 :: downCost.drop 7) 2 36445586 10323573 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 7) 2 36445586 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan hit4 (downCost.drop 6) 1 25630560 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan hit4 (downCost.drop 5) 2 36445586 10323573 = false := by
  change scan hit4 (10815026 :: downCost.drop 6) 2 36445586 10323573 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 6) 2 36445586 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan hit4 (downCost.drop 4) 3 46769159 0 = false := by
  change scan hit4 (10323573 :: downCost.drop 5) 3 46769159 0 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 5) 3 46769159 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan hit4 (downCost.drop 7) 2 36990922 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan hit4 (downCost.drop 7) 1 25876377 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan hit4 (downCost.drop 6) 2 36990922 9778237 = false := by
  change scan hit4 (11114545 :: downCost.drop 7) 2 36990922 9778237 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 7) 2 36990922 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan hit4 (downCost.drop 6) 1 26175896 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan hit4 (downCost.drop 5) 2 36990922 9778237 = false := by
  change scan hit4 (10815026 :: downCost.drop 6) 2 36990922 9778237 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 6) 2 36990922 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan hit4 (downCost.drop 5) 1 26667349 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan hit4 (downCost.drop 4) 2 36990922 9778237 = false := by
  change scan hit4 (10323573 :: downCost.drop 5) 2 36990922 9778237 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 5) 2 36990922 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan hit4 (downCost.drop 3) 3 46769159 0 = false := by
  change scan hit4 (9778237 :: downCost.drop 4) 3 46769159 0 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 4) 3 46769159 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan hit4 (downCost.drop 7) 2 37185328 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan hit4 (downCost.drop 7) 1 26070783 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan hit4 (downCost.drop 6) 2 37185328 9583831 = false := by
  change scan hit4 (11114545 :: downCost.drop 7) 2 37185328 9583831 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 7) 2 37185328 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan hit4 (downCost.drop 6) 1 26370302 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan hit4 (downCost.drop 5) 2 37185328 9583831 = false := by
  change scan hit4 (10815026 :: downCost.drop 6) 2 37185328 9583831 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 6) 2 37185328 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan hit4 (downCost.drop 5) 1 26861755 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan hit4 (downCost.drop 4) 2 37185328 9583831 = false := by
  change scan hit4 (10323573 :: downCost.drop 5) 2 37185328 9583831 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 5) 2 37185328 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan hit4 (downCost.drop 4) 1 27407091 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan hit4 (downCost.drop 3) 2 37185328 9583831 = false := by
  change scan hit4 (9778237 :: downCost.drop 4) 2 37185328 9583831 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 4) 2 37185328 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan hit4 (downCost.drop 2) 3 46769159 0 = false := by
  change scan hit4 (9583831 :: downCost.drop 3) 3 46769159 0 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 3) 3 46769159 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan hit4 (downCost.drop 7) 2 38258579 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan hit4 (downCost.drop 7) 1 27144034 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan hit4 (downCost.drop 6) 2 38258579 8510580 = false := by
  change scan hit4 (11114545 :: downCost.drop 7) 2 38258579 8510580 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 7) 2 38258579 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan hit4 (downCost.drop 6) 1 27443553 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan hit4 (downCost.drop 5) 2 38258579 8510580 = false := by
  change scan hit4 (10815026 :: downCost.drop 6) 2 38258579 8510580 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 6) 2 38258579 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan hit4 (downCost.drop 5) 1 27935006 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan hit4 (downCost.drop 4) 2 38258579 8510580 = false := by
  change scan hit4 (10323573 :: downCost.drop 5) 2 38258579 8510580 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 5) 2 38258579 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan hit4 (downCost.drop 4) 1 28480342 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan hit4 (downCost.drop 3) 2 38258579 8510580 = false := by
  change scan hit4 (9778237 :: downCost.drop 4) 2 38258579 8510580 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 4) 2 38258579 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan hit4 (downCost.drop 3) 1 28674748 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan hit4 (downCost.drop 2) 2 38258579 8510580 = false := by
  change scan hit4 (9583831 :: downCost.drop 3) 2 38258579 8510580 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 3) 2 38258579 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan hit4 (downCost.drop 1) 3 46769159 0 = false := by
  change scan hit4 (8510580 :: downCost.drop 2) 3 46769159 0 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 2) 3 46769159 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan hit4 (downCost.drop 7) 2 38494515 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan hit4 (downCost.drop 7) 1 27379970 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan hit4 (downCost.drop 6) 2 38494515 8274644 = false := by
  change scan hit4 (11114545 :: downCost.drop 7) 2 38494515 8274644 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 7) 2 38494515 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan hit4 (downCost.drop 6) 1 27679489 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan hit4 (downCost.drop 5) 2 38494515 8274644 = false := by
  change scan hit4 (10815026 :: downCost.drop 6) 2 38494515 8274644 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 6) 2 38494515 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan hit4 (downCost.drop 5) 1 28170942 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan hit4 (downCost.drop 4) 2 38494515 8274644 = false := by
  change scan hit4 (10323573 :: downCost.drop 5) 2 38494515 8274644 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 5) 2 38494515 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan hit4 (downCost.drop 4) 1 28716278 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan hit4 (downCost.drop 3) 2 38494515 8274644 = false := by
  change scan hit4 (9778237 :: downCost.drop 4) 2 38494515 8274644 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 4) 2 38494515 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan hit4 (downCost.drop 3) 1 28910684 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan hit4 (downCost.drop 2) 2 38494515 8274644 = false := by
  change scan hit4 (9583831 :: downCost.drop 3) 2 38494515 8274644 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 3) 2 38494515 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan hit4 (downCost.drop 2) 1 29983935 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan hit4 (downCost.drop 1) 2 38494515 8274644 = false := by
  change scan hit4 (8510580 :: downCost.drop 2) 2 38494515 8274644 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 2) 2 38494515 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 3 46769159 0 = false := by
  change scan hit4 (8274644 :: downCost.drop 1) 3 46769159 0 = false
  exact scan_reassemble hit4 8274644 (downCost.drop 1) 3 46769159 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 147901561 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 147901561 67012705 3 4 26369055 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([8274644,8510580,9583831] : List ℕ).toFinset downCost.toFinset 3 9583831 26369055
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
