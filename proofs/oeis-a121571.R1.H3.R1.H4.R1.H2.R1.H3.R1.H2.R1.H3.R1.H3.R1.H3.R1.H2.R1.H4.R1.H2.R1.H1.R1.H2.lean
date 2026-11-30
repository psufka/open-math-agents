import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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


private def downCost : List ℕ := [460808,1775446,2597267,2992353,3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 140121294+74792972 := by decide +kernel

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

private def hit6Block0 (q : ℕ) : Bool := packedDemand 0x16906222d1c9805a31bf0b45e26168b8082d130245a20f60b4370c1682fba2d014b859f11e8b3e01f167bfde2cf239059df810b3b0131672fea2ce499c59bdc40b372fd166dbcc2cd0d40599e200b311bc16622fc2ca9130594bcd8b28fc7164d1742c98f0859207e8b23e58164630a2c8a15c5906fa8b2014a163bc5c2c7572458dce58b1b47616338b62c61c1058acd50b13279161c30c2c375685868cf0b0c2f5 q 6 0 48
private def hit6Block1 (q : ℕ) : Bool := packedDemand 0x173437c2e53e0c5ca5100b9389b17246262e4786c5c846a0b8afc917153462e23fcc5c3e448b8799f170b4182e14a485c214b8b83c9c17051062dffdf85bf4fb0b7d87116faf722df4de45bcbc18b7828616ebd322dcd8cc5b84060b6ed7016d35142da2e8c5b41bf8b6729716c9c262d875905afa970b5e36816bb5ba2d722805ae2300b5ab3016b4e1c2d5f6485abe7f8b5121a16a06e22d3e07c5a642c0b485cf q 6 0 48
private def hit6Block2 (q : ℕ) : Bool := packedDemand 0x17c22a42f7fea85efe920bde2dc17b97a22f707bc5ed5568bd9ae217b1ce02f62f2c5ebf3a8bd760417a8c7a2f4fcb45e9eec0bd391517a43b42f452a45e77898bcebf3179cd3c2f33a0c5e5f7a8bc9a881792fb62f0ac105e08710bbf48b177e66c2eedd8c5dccf98bb89f1176feae2ed549c5da7f98bae0471758bc42eb17605d553b8ba957a17524a82ea38505d419e8ba7e7a174d24a2e8dec05d00e48b9bf2e q 6 0 48
private def hit6Block3 (q : ℕ) : Bool := packedDemand 0x184aafe30809ac60f9d90c1db5e183b54c307599860e88a0c1a167183427630669c060c2b98c14b771828542304c2bc6096378c1283c1824e34304911860877f8c0dd5818191b42ffe06c5ff5900bfe65517fbbc82ff2e345fe2098bfbfd317f5c3a2fea7ec5fc03f8bf6a7917e905c2fd1ab45f93888bf065e17e00082fbec305f7c338bedd9c17db5ee2faf1985f52278bea00f17d0bfc2f9e3085f2f788be4245 q 6 0 48
private def hit6Block4 (q : ℕ) : Bool := packedDemand 0x18fd77031f46e063d6cd0c778f118eb93431bc8006374c58c6e76618db7f431a82b8634d640c6687618c617a318b7c46316f38c617eb18c279e31826c062fb118c5dc9f18b8f443165fd462b4ec0c5560c18a9b0231531a062998d8c51dd4189c66831218a86240b38c44536188489230ff4f061fa950c3e02d187843630e92ac61aea80c33b88186696030c7078616ebc0c2d8611855e7a30a4734613e460c271bc q 6 0 48
private def hit6Block5 (q : ℕ) : Bool := packedDemand 0x19964543329814664a5d0cc947e19920963323154663ecf8cc4567197ccb032f506c65d7f20cba454197485032e55fc65a7320cb458e196673832ca81c6588060cb046e195c78232b81146569440ca4ef919448ea328746c65040f0c9ee0d193c1a23271c0064d52a0c9a37019326ea325f9e064bcb08c929fe19253523244af06481788c8fdf91914e7832163a8642a010c84ead1906d243209c10640a1f8c80297 q 6 0 48
private def hit6Block6 (q : ℕ) : Bool := packedDemand 0x1a6892034ce71c69964b0d315a91a6290834c1c00693af78d2519a1a4117a347d0e068e6958d1b1e01a32bec345ef7868b68a0d144ae1a2853e343479c685f0d8d0ad671a136543425ba867e5548cf9ae219f18b033d952c67ae9c8cf58f919eb0b233d4220679b040cf20c119df05633bdd1467593c8ce918c19d1d6c339a9fc6722c38ce407019bd6cc33669cc66b01e8cd4e2019a97ca334f9d4669c918cd0976 q 6 0 48
private def hit6Block7 (q : ℕ) : Bool := packedDemand 0x1b167e836251e46c48d18d86d6c1b01c283602e7c6bfa320d7be7d1af725035e84346bceb00d763641aeb51c35d399c6ba22e0d73c2a1ae18c635bf6386b54790d6808c1acf036359b1f46b28f08d648541ac061a357a5146aee000d5d7081ab65a235661b06aa8820d548e01aa25f23542dfc6a7dc20d4f5891a9c2e0353514c6a48dc0d3e3be1a78fde34f0a5c69e07c8d3a65d1a72cc434e059469be270d34f13 q 6 0 48
private def hit6Block8 (q : ℕ) : Bool := packedDemand 0x1bdfce237b91746f564f8de94a51bcd7de379ab3c6f273f8de2fda1bbdd5037774cc6ee1b10dda94a1bb038e3751df46ea3a68dd26601ba13da373fd4c6e55570dca39e1b88ba8370e5b06e1b638dc23661b8067236ffbe46defc78dbb1541b75fc436e4f906dbaa98db58fc1b637a836b04206d4f0b8da5d231b48970368d2f46d15298d9f99b1b3f034367db146ce9470d9cd961b395e23654dd46c7d190d8b566 q 6 0 48
private def hit6Block9 (q : ℕ) : Bool := packedDemand 0x1c6b33638d598871a8880e3268c1c642c638c84dc71848e0e2e9aa1c5853a38ab1ac71541c0e2a4421c52b1838a023c7108808e1bc151c373e03859b7070b3288e15d7b1c2a2a8384ff3c709f8b8e1007b1c1fdc2383eeb870753a8e07b081c0bb30380f1887010058e005fa1bfdb3a37f7bb46fecfa8dfb5be1bf2cca37e45386fae460df53f11be6af237ccb506f97ff0df2aa91be2bcc37c4a386f87360df0bc7 q 6 0 48
private def hit6Block10 (q : ℕ) : Bool := packedDemand 0x1d3939e3a6654874ca1d8e945421d25b2c3a4b1c47488ac8e8af8c1d11cde3a19d88742e8a8e85a701d0658e3a082a87405d68e7e0201cf7ab639eb78c73c5ba8e784b41cece1039d40a473a3cf0e717f11cdbac439b58207360858e64dfc1cc4ca6398189872f14b0e5c5321cb6882396cb3c72d2228e596d11cb24c4395f4e072bc200e560291cab7d2392ee107223d28e3fc881c7f36438f976071eabd8e3d083 q 6 0 48
private def hit6Block11 (q : ℕ) : Bool := packedDemand 0x1e2954a3c46b787870278f0d8f51e187f03c17294781bd68f008001dfcb063bb2f847760d50ee9a791dd0a643b898047706288edfd9b1dbacd43b5995076ae440ed54171da9fae3b491407692120ecec971d98b143b312b8764c3c8ec846a1d906f83b18ef47629e78ec512a1d82d363b0451875fc958ebeef51d748e23ad08107591b60eafe741d5f2ba3aaa7fc754c068ea8e781d4fbea3a912d874f8450e9da84 q 6 0 48
private def hit6Block12 (q : ℕ) : Bool := packedDemand 0x1f130f83e17a8c7c14770f819d71f001103dfe3a87be8ee8f769411eeae083dd4b107b80e88f686831ed07bc3d999b87b0a198f5acc51eae8f23d5b94c7aa6b30f547eb1ea85263d499647a8ba10f507471ea02c23d3f3747a7e250f4c48c1e95aa23d252007a3bb50f459fa1e799783cd7ce879a4178f3256a1e6159c3cbeb4c79614d8f291071e4d77c3c94564790b730f1c0481e36c163c6398878c6a00f15316 q 6 0 48
private def hit6Block13 (q : ℕ) : Bool := packedDemand 0x1ff84123fda9ac7fae978ff435e1fe528c3fc68bc7f63bc8fec7491fd70c43fac0f87f532e0fe7f4f1fcf4ae3f9d4087f396e8fe62e21fcb9ce3f88e687efc8b0fdb9681fb46c43f5fbd47eb40b0fd53191fa50ae3f436ec7e7aa78fcd8f81f8dd563f1b9787e066f0fbebc11f789683eea93c7dc8168fb4d921f4bf243e8ead07d05768fa02881f3fb8a3e7a1c07cae458f93e791f242123e3bed07c624b8f8b7e6 q 6 0 48
private def hit6Block14 (q : ℕ) : Bool := packedDemand 0x20f4c9e41e5ce083b581907560620df07841ba494836df2905eeae20b8f42415aa5c82b2ea105507f20a31644145d008289ae904fb42209d768413665c82624d104a6882087b424107fd4820045903ac16206c1f240d7de0819cf6102f2a1205b93640afc4c815d699029b69204d778408ba2081088c10159f1202410c4037220806561100c1ec2016aea402bfe880473410089702010d96401a56c8032760ffdf79 q 6 0 48
private def hit6Block15 (q : ℕ) : Bool := packedDemand 0x2236b9444559a08842d49107f4f2207acc44069d487a4fa10f164a21db90843b3f4c8763c390e769021c895443902388718e210e22e221c180643825788701bc10dd3cb21b2d2e435e49c864f3810c88c1219112a43144208614fd90bfcea217896442d4d9885979790b0a372158a7c42a3d5c84f133109dd1121389ec425807084aa7d9093d57212142e423f70c847c56108d025211240e421d728842eaf107cdf8 q 6 0 48
private def hit6Block16 (q : ℕ) : Bool := packedDemand 0x236613e46c4cbc8d7a4f11adc872356406468df888cef4f919c40323333a6465e3988cb7af11951d923299c24634b008c033f9178d5f22ec9f245b36c88b5f25916bb7522d42ba45a5cf88b3e6c915f76622bb3ec455e2908aab29915321c229a588453413c8a6415914b1d722924884522b288a3d6791465d2228c176450440c89e11f1136b06226808844cf32c8998969130d04225a624449812c88e817911c034 q 6 0 48
private def hit6Block17 (q : ℕ) : Bool := packedDemand 0x248a04a490eb3c9211f81240ef3248189c48f728491d109122a082244d1ea4895c489120f4122238424412d8487ff6890e8169215f752418270482f988904d15920385e24033cc47fe94c8ff96c91feb3c23fcbce47f738c8fe6e611f6ce823dab6247b4c548f5a6211e8db723cfd40478afa88eecb991dc52b23b5e4a475b7cc8e9fdc11d224823a3bb247404488de98e11bc321237716e46e0a108db8a791b5955 q 6 0 48
private def hit6Block18 (q : ℕ) : Bool := packedDemand 0x25ca6244b903d49707aa92ddf8e25ba2084b6a7dc96d27f92d7ce625acfd24b4e0f09669b112c267125805c24af4c6895c84892b6262255d5624ab53dc95612592a7dbf25439a64a7d71894f46a129491a25283044a45cd0946b01128c48d250d24249fa07093ee30127c32424e854a49c8318938560126cf7424d315c49a5cf0933d9f1265cad24c80ac497582492ba1e12561e124aa63e494b048926fba124b4f0 q 6 0 48
private def hit6Block19 (q : ℕ) : Bool := packedDemand 0x276d6184ed0ffc9d9bc693b2792275deb44eb33749d5ee313a7e18274d0244e89b809cf683939b9ff270ddfe4e0edc49c1b98938124226ed5e04dceca49b7c50136d64f26ca5804d8c74c9b056313605ce26c06524d796e49a76cf134c53826962524d25a349a164e133f6b5266a0564cd11bc999ae3132a4b5264e2ea4c8de0c98f584931c61126389784c624f09864f812fea1a25f17fe4be1d2c97b26712e7abb q 6 0 48
private def hit6Block20 (q : ℕ) : Bool := packedDemand 0x28d581c51a9c58a350e094689a628c69d8518081ca2e81094594d528b1dde514e9e8a2910714492a8288d5fe5110f94a1eb87143bcec2873e8050e2184a1bfeb14350292847cbc50854bca0b6ee9416b382829b9050314eca02ad694034c02804b5250036cca0045d93ffe9c27ebd884fd65bc9fa0aa13df22827af44a4f54c609e9c5993d299c279e2964f349909e521493c86b9278e9344f0c7fc9df6fb13b8c29 q 6 0 48
private def hit6Block21 (q : ℕ) : Bool := packedDemand 0x2b5e134568c538acf1449598b512b1e6ba55e1728abbb599563d962ac75805585a24aabb58954cb2f2a8a41e550a6a4a9f8b895341892a5782c54a7a98a8b50b1514f7a2a27efe544aa08a86ad995004f429ff56e53f4c38a7cbe114f24fb29de0e053b24fca6c5a714d82dd29aa62c5350ffca60edd94b70ca295905052b1b4ca54c3d9495c5c2929a8a5222588a427b81483a7328fb95251d5814a37a1c146d31b q 6 0 48
private def hit6Block22 (q : ℕ) : Bool := packedDemand 0x2d704585ab3504b520cb16a2c992d3f9d85a30334b4138916809a22ce84de59b860cb35d3b16658a92cc0c645966ac8b2ccae965085d2c9e6c058f95d8b1e7b81638e3e2c6b7d858c8574b176ec961a5a52c3459e58622dcb0bf4c16179a02c1bd8057ee878afcc9895f72242beca6457b3870af54cc15e52602bc484a5781ad4ae6f4b15cbf032b96f125729e38ae50c995c9d242b87b8456e5f14adb68195b5267 q 6 0 48
private def hit6Block23 (q : ℕ) : Bool := packedDemand 0x309fe466128564c17cce182539f304a494603b4a0c0224318014d92fcbd245f8de14bf194697cf9702f9a4c65f1c258be11ba17c1e1f2f80c085eec528bdb14297b0b4d2f5a2e85eadb60bcfeb1979394a2f1ed5e5de4634bb751d975d20b2eb534a5d61464ba17d0173ffd92e5ed065cb3dd8b9553f170493b2e0123e5bfe9d8b7b4b296f377f2de16945bbf0ccb77b2696ec3fb2dd12d85b63a80b65bc396c50af q 6 0 48
private def hit6Block24 (q : ℕ) : Bool := packedDemand 0x34cfe3e69615f4d264f19a472ab344da486897834d0e6869a1b81033f6512679359cced1b819d8600338bbc2670db50cd8b8819961d4330d46e65c1454cb7aff195b80d32b5f38655ff54ca253d1923b613231236643a584c83e17990096831cdf7663408a0c62a9b98bb520317592a62df3a0c523c698a17c6310c2fe620e9c8c41abd1878b8330f0c5c61db84cc310861861ee730acae46153db0c28a101850e3a q 6 0 48
private def hit6Block25 (q : ℕ) : Bool := packedDemand 0x1100b20a14ae32413fca880add5cff4b229f32e363d968ce7b27da8f54cf19e1375b3c12dec77cc750eb4e3d1d52ee73a7938a734ebe4e59a359cafc333938db0724679ce382bc9c3de0938670187074ba8e0e8ca9bf16fa37bbbba6f6db40ded8ec1bae1d0370ebf46df3ff4db9c049b66986369c88c6cebbacd876c61ad351c35a1bd66af3fe8d5dd7e9a9b576352f86e6a42dfcd3e2f81a79ee3 q 6 0 46
private def hit6 (q : ℕ) : Bool := (if q < 16300006 then (if q < 13437302 then (if q < 12468805 then (if q < 11830735 then hit6Block0 q else (if q < 12173102 then hit6Block1 q else hit6Block2 q)) else (if q < 12743100 then hit6Block3 q else (if q < 13107863 then hit6Block4 q else hit6Block5 q))) else (if q < 14617543 then (if q < 13848339 then hit6Block6 q else (if q < 14202214 then hit6Block7 q else hit6Block8 q)) else (if q < 15325828 then (if q < 14930051 then hit6Block9 q else hit6Block10 q) else (if q < 15815446 then hit6Block11 q else hit6Block12 q)))) else (if q < 19823291 then (if q < 17940532 then (if q < 16768889 then hit6Block13 q else (if q < 17288696 then hit6Block14 q else hit6Block15 q)) else (if q < 18569557 then hit6Block16 q else (if q < 19182832 then hit6Block17 q else hit6Block18 q))) else (if q < 22762087 then (if q < 20679721 then hit6Block19 q else (if q < 21418779 then hit6Block20 q else hit6Block21 q)) else (if q < 25497146 then (if q < 23875759 then hit6Block22 q else hit6Block23 q) else (if q < 27762403 then hit6Block24 q else hit6Block25 q)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up6 : scan (rejectedDemand queries 140121294 11577662 hit6) (upCost.drop 0) 6 63215310 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk0 : scan hit6 (downCost.drop 3) 5 35657281 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk1 : scan hit6 (downCost.drop 4) 4 33060014 2597267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk2 : scan hit6 (downCost.drop 5) 3 30067661 5589620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk3 : scan hit6 (downCost.drop 5) 2 26315873 9341408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk4 : scan hit6 (downCost.drop 4) 3 30067661 5589620 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 3 30067661 5589620 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 3 30067661 5589620
    (by decide) (by decide) down6Chunk2 down6Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk5 : scan hit6 (downCost.drop 3) 4 33060014 2597267 = false := by
  change scan hit6 (2992353 :: downCost.drop 4) 4 33060014 2597267 = false
  exact scan_reassemble hit6 2992353 (downCost.drop 4) 4 33060014 2597267
    (by decide) (by decide) down6Chunk1 down6Chunk4

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk6 : scan hit6 (downCost.drop 2) 5 35657281 0 = false := by
  change scan hit6 (2597267 :: downCost.drop 3) 5 35657281 0 = false
  exact scan_reassemble hit6 2597267 (downCost.drop 3) 5 35657281 0
    (by decide) (by decide) down6Chunk0 down6Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk7 : scan hit6 (downCost.drop 5) 4 33881835 1775446 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk8 : scan hit6 (downCost.drop 5) 3 30130047 5527234 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk9 : scan hit6 (downCost.drop 4) 4 33881835 1775446 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 4 33881835 1775446 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 4 33881835 1775446
    (by decide) (by decide) down6Chunk7 down6Chunk8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk10 : scan hit6 (downCost.drop 6) 3 30889482 4767799 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk11 : scan hit6 (downCost.drop 6) 2 25092469 10564812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk12 : scan hit6 (downCost.drop 5) 3 30889482 4767799 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 3 30889482 4767799 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 3 30889482 4767799
    (by decide) (by decide) down6Chunk10 down6Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk13 : scan hit6 (downCost.drop 6) 2 27137694 8519587 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk14 : scan hit6 (downCost.drop 6) 1 21340681 14316600 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk15 : scan hit6 (downCost.drop 5) 2 27137694 8519587 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 2 27137694 8519587 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 2 27137694 8519587
    (by decide) (by decide) down6Chunk13 down6Chunk14

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk16 : scan hit6 (downCost.drop 4) 3 30889482 4767799 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 3 30889482 4767799 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 3 30889482 4767799
    (by decide) (by decide) down6Chunk12 down6Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk17 : scan hit6 (downCost.drop 3) 4 33881835 1775446 = false := by
  change scan hit6 (2992353 :: downCost.drop 4) 4 33881835 1775446 = false
  exact scan_reassemble hit6 2992353 (downCost.drop 4) 4 33881835 1775446
    (by decide) (by decide) down6Chunk9 down6Chunk16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk18 : scan hit6 (downCost.drop 6) 3 31284568 4372713 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk19 : scan hit6 (downCost.drop 6) 2 25487555 10169726 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk20 : scan hit6 (downCost.drop 5) 3 31284568 4372713 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 3 31284568 4372713 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 3 31284568 4372713
    (by decide) (by decide) down6Chunk18 down6Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk21 : scan hit6 (downCost.drop 7) 2 27532780 8124501 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk22 : scan hit6 (downCost.drop 7) 1 20011266 15646015 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk23 : scan hit6 (downCost.drop 6) 2 27532780 8124501 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 2 27532780 8124501 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 2 27532780 8124501
    (by decide) (by decide) down6Chunk21 down6Chunk22

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk24 : scan hit6 (downCost.drop 6) 1 21735767 13921514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk25 : scan hit6 (downCost.drop 5) 2 27532780 8124501 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 2 27532780 8124501 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 2 27532780 8124501
    (by decide) (by decide) down6Chunk23 down6Chunk24

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk26 : scan hit6 (downCost.drop 4) 3 31284568 4372713 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 3 31284568 4372713 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 3 31284568 4372713
    (by decide) (by decide) down6Chunk20 down6Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk27 : scan hit6 (downCost.drop 15) 2 28292215 7365066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk28 : scan hit6 (downCost.drop 15) 1 17177670 18479611 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk29 : scan hit6 (downCost.drop 14) 2 28292215 7365066 = false := by
  change scan hit6 (11114545 :: downCost.drop 15) 2 28292215 7365066 = false
  exact scan_reassemble hit6 11114545 (downCost.drop 15) 2 28292215 7365066
    (by decide) (by decide) down6Chunk27 down6Chunk28

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk30 : scan hit6 (downCost.drop 14) 1 17477189 18180092 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk31 : scan hit6 (downCost.drop 13) 2 28292215 7365066 = false := by
  change scan hit6 (10815026 :: downCost.drop 14) 2 28292215 7365066 = false
  exact scan_reassemble hit6 10815026 (downCost.drop 14) 2 28292215 7365066
    (by decide) (by decide) down6Chunk29 down6Chunk30

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk32 : scan hit6 (downCost.drop 13) 1 17968642 17688639 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk33 : scan hit6 (downCost.drop 12) 2 28292215 7365066 = false := by
  change scan hit6 (10323573 :: downCost.drop 13) 2 28292215 7365066 = false
  exact scan_reassemble hit6 10323573 (downCost.drop 13) 2 28292215 7365066
    (by decide) (by decide) down6Chunk31 down6Chunk32

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk34 : scan hit6 (downCost.drop 12) 1 18513978 17143303 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk35 : scan hit6 (downCost.drop 11) 2 28292215 7365066 = false := by
  change scan hit6 (9778237 :: downCost.drop 12) 2 28292215 7365066 = false
  exact scan_reassemble hit6 9778237 (downCost.drop 12) 2 28292215 7365066
    (by decide) (by decide) down6Chunk33 down6Chunk34

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk36 : scan hit6 (downCost.drop 11) 1 18708384 16948897 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk37 : scan hit6 (downCost.drop 10) 2 28292215 7365066 = false := by
  change scan hit6 (9583831 :: downCost.drop 11) 2 28292215 7365066 = false
  exact scan_reassemble hit6 9583831 (downCost.drop 11) 2 28292215 7365066
    (by decide) (by decide) down6Chunk35 down6Chunk36

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk38 : scan hit6 (downCost.drop 10) 1 19781635 15875646 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk39 : scan hit6 (downCost.drop 9) 2 28292215 7365066 = false := by
  change scan hit6 (8510580 :: downCost.drop 10) 2 28292215 7365066 = false
  exact scan_reassemble hit6 8510580 (downCost.drop 10) 2 28292215 7365066
    (by decide) (by decide) down6Chunk37 down6Chunk38

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk40 : scan hit6 (downCost.drop 9) 1 20017571 15639710 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk41 : scan hit6 (downCost.drop 8) 2 28292215 7365066 = false := by
  change scan hit6 (8274644 :: downCost.drop 9) 2 28292215 7365066 = false
  exact scan_reassemble hit6 8274644 (downCost.drop 9) 2 28292215 7365066
    (by decide) (by decide) down6Chunk39 down6Chunk40

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk42 : scan hit6 (downCost.drop 8) 1 20511948 15145333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk43 : scan hit6 (downCost.drop 7) 2 28292215 7365066 = false := by
  change scan hit6 (7780267 :: downCost.drop 8) 2 28292215 7365066 = false
  exact scan_reassemble hit6 7780267 (downCost.drop 8) 2 28292215 7365066
    (by decide) (by decide) down6Chunk41 down6Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk44 : scan hit6 (downCost.drop 7) 1 20770701 14886580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk45 : scan hit6 (downCost.drop 6) 2 28292215 7365066 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 2 28292215 7365066 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 2 28292215 7365066
    (by decide) (by decide) down6Chunk43 down6Chunk44

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk46 : scan hit6 (downCost.drop 6) 1 22495202 13162079 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk47 : scan hit6 (downCost.drop 5) 2 28292215 7365066 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 2 28292215 7365066 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 2 28292215 7365066
    (by decide) (by decide) down6Chunk45 down6Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk48 : scan hit6 (downCost.drop 5) 1 24540427 11116854 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk49 : scan hit6 (downCost.drop 4) 2 28292215 7365066 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 2 28292215 7365066 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 2 28292215 7365066
    (by decide) (by decide) down6Chunk47 down6Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk50 : scan hit6 (downCost.drop 3) 3 31284568 4372713 = false := by
  change scan hit6 (2992353 :: downCost.drop 4) 3 31284568 4372713 = false
  exact scan_reassemble hit6 2992353 (downCost.drop 4) 3 31284568 4372713
    (by decide) (by decide) down6Chunk26 down6Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk51 : scan hit6 (downCost.drop 2) 4 33881835 1775446 = false := by
  change scan hit6 (2597267 :: downCost.drop 3) 4 33881835 1775446 = false
  exact scan_reassemble hit6 2597267 (downCost.drop 3) 4 33881835 1775446
    (by decide) (by decide) down6Chunk17 down6Chunk50

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk52 : scan hit6 (downCost.drop 1) 5 35657281 0 = false := by
  change scan hit6 (1775446 :: downCost.drop 2) 5 35657281 0 = false
  exact scan_reassemble hit6 1775446 (downCost.drop 2) 5 35657281 0
    (by decide) (by decide) down6Chunk6 down6Chunk51

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk53 : scan hit6 (downCost.drop 5) 4 35196473 460808 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk54 : scan hit6 (downCost.drop 6) 3 31444685 4212596 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk55 : scan hit6 (downCost.drop 6) 2 25647672 10009609 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk56 : scan hit6 (downCost.drop 5) 3 31444685 4212596 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 3 31444685 4212596 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 3 31444685 4212596
    (by decide) (by decide) down6Chunk54 down6Chunk55

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk57 : scan hit6 (downCost.drop 4) 4 35196473 460808 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 4 35196473 460808 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 4 35196473 460808
    (by decide) (by decide) down6Chunk53 down6Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk58 : scan hit6 (downCost.drop 7) 3 32204120 3453161 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk59 : scan hit6 (downCost.drop 7) 2 24682606 10974675 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk60 : scan hit6 (downCost.drop 6) 3 32204120 3453161 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 3 32204120 3453161 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 3 32204120 3453161
    (by decide) (by decide) down6Chunk58 down6Chunk59

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk61 : scan hit6 (downCost.drop 6) 2 26407107 9250174 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk62 : scan hit6 (downCost.drop 5) 3 32204120 3453161 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 3 32204120 3453161 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 3 32204120 3453161
    (by decide) (by decide) down6Chunk60 down6Chunk61

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk63 : scan hit6 (downCost.drop 15) 2 28452332 7204949 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk64 : scan hit6 (downCost.drop 15) 1 17337787 18319494 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk65 : scan hit6 (downCost.drop 14) 2 28452332 7204949 = false := by
  change scan hit6 (11114545 :: downCost.drop 15) 2 28452332 7204949 = false
  exact scan_reassemble hit6 11114545 (downCost.drop 15) 2 28452332 7204949
    (by decide) (by decide) down6Chunk63 down6Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk66 : scan hit6 (downCost.drop 14) 1 17637306 18019975 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk67 : scan hit6 (downCost.drop 13) 2 28452332 7204949 = false := by
  change scan hit6 (10815026 :: downCost.drop 14) 2 28452332 7204949 = false
  exact scan_reassemble hit6 10815026 (downCost.drop 14) 2 28452332 7204949
    (by decide) (by decide) down6Chunk65 down6Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk68 : scan hit6 (downCost.drop 13) 1 18128759 17528522 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk69 : scan hit6 (downCost.drop 12) 2 28452332 7204949 = false := by
  change scan hit6 (10323573 :: downCost.drop 13) 2 28452332 7204949 = false
  exact scan_reassemble hit6 10323573 (downCost.drop 13) 2 28452332 7204949
    (by decide) (by decide) down6Chunk67 down6Chunk68

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk70 : scan hit6 (downCost.drop 12) 1 18674095 16983186 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk71 : scan hit6 (downCost.drop 11) 2 28452332 7204949 = false := by
  change scan hit6 (9778237 :: downCost.drop 12) 2 28452332 7204949 = false
  exact scan_reassemble hit6 9778237 (downCost.drop 12) 2 28452332 7204949
    (by decide) (by decide) down6Chunk69 down6Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk72 : scan hit6 (downCost.drop 11) 1 18868501 16788780 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk73 : scan hit6 (downCost.drop 10) 2 28452332 7204949 = false := by
  change scan hit6 (9583831 :: downCost.drop 11) 2 28452332 7204949 = false
  exact scan_reassemble hit6 9583831 (downCost.drop 11) 2 28452332 7204949
    (by decide) (by decide) down6Chunk71 down6Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk74 : scan hit6 (downCost.drop 10) 1 19941752 15715529 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk75 : scan hit6 (downCost.drop 9) 2 28452332 7204949 = false := by
  change scan hit6 (8510580 :: downCost.drop 10) 2 28452332 7204949 = false
  exact scan_reassemble hit6 8510580 (downCost.drop 10) 2 28452332 7204949
    (by decide) (by decide) down6Chunk73 down6Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk76 : scan hit6 (downCost.drop 9) 1 20177688 15479593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk77 : scan hit6 (downCost.drop 8) 2 28452332 7204949 = false := by
  change scan hit6 (8274644 :: downCost.drop 9) 2 28452332 7204949 = false
  exact scan_reassemble hit6 8274644 (downCost.drop 9) 2 28452332 7204949
    (by decide) (by decide) down6Chunk75 down6Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk78 : scan hit6 (downCost.drop 8) 1 20672065 14985216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk79 : scan hit6 (downCost.drop 7) 2 28452332 7204949 = false := by
  change scan hit6 (7780267 :: downCost.drop 8) 2 28452332 7204949 = false
  exact scan_reassemble hit6 7780267 (downCost.drop 8) 2 28452332 7204949
    (by decide) (by decide) down6Chunk77 down6Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk80 : scan hit6 (downCost.drop 7) 1 20930818 14726463 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk81 : scan hit6 (downCost.drop 6) 2 28452332 7204949 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 2 28452332 7204949 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 2 28452332 7204949
    (by decide) (by decide) down6Chunk79 down6Chunk80

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk82 : scan hit6 (downCost.drop 6) 1 22655319 13001962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk83 : scan hit6 (downCost.drop 5) 2 28452332 7204949 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 2 28452332 7204949 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 2 28452332 7204949
    (by decide) (by decide) down6Chunk81 down6Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk84 : scan hit6 (downCost.drop 4) 3 32204120 3453161 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 3 32204120 3453161 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 3 32204120 3453161
    (by decide) (by decide) down6Chunk62 down6Chunk83

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk85 : scan hit6 (downCost.drop 3) 4 35196473 460808 = false := by
  change scan hit6 (2992353 :: downCost.drop 4) 4 35196473 460808 = false
  exact scan_reassemble hit6 2992353 (downCost.drop 4) 4 35196473 460808
    (by decide) (by decide) down6Chunk57 down6Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk86 : scan hit6 (downCost.drop 7) 3 32599206 3058075 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk87 : scan hit6 (downCost.drop 7) 2 25077692 10579589 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk88 : scan hit6 (downCost.drop 6) 3 32599206 3058075 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 3 32599206 3058075 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 3 32599206 3058075
    (by decide) (by decide) down6Chunk86 down6Chunk87

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk89 : scan hit6 (downCost.drop 6) 2 26802193 8855088 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk90 : scan hit6 (downCost.drop 5) 3 32599206 3058075 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 3 32599206 3058075 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 3 32599206 3058075
    (by decide) (by decide) down6Chunk88 down6Chunk89

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk91 : scan hit6 (downCost.drop 15) 2 28847418 6809863 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk92 : scan hit6 (downCost.drop 15) 1 17732873 17924408 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk93 : scan hit6 (downCost.drop 14) 2 28847418 6809863 = false := by
  change scan hit6 (11114545 :: downCost.drop 15) 2 28847418 6809863 = false
  exact scan_reassemble hit6 11114545 (downCost.drop 15) 2 28847418 6809863
    (by decide) (by decide) down6Chunk91 down6Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk94 : scan hit6 (downCost.drop 14) 1 18032392 17624889 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk95 : scan hit6 (downCost.drop 13) 2 28847418 6809863 = false := by
  change scan hit6 (10815026 :: downCost.drop 14) 2 28847418 6809863 = false
  exact scan_reassemble hit6 10815026 (downCost.drop 14) 2 28847418 6809863
    (by decide) (by decide) down6Chunk93 down6Chunk94

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk96 : scan hit6 (downCost.drop 13) 1 18523845 17133436 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk97 : scan hit6 (downCost.drop 12) 2 28847418 6809863 = false := by
  change scan hit6 (10323573 :: downCost.drop 13) 2 28847418 6809863 = false
  exact scan_reassemble hit6 10323573 (downCost.drop 13) 2 28847418 6809863
    (by decide) (by decide) down6Chunk95 down6Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk98 : scan hit6 (downCost.drop 12) 1 19069181 16588100 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk99 : scan hit6 (downCost.drop 11) 2 28847418 6809863 = false := by
  change scan hit6 (9778237 :: downCost.drop 12) 2 28847418 6809863 = false
  exact scan_reassemble hit6 9778237 (downCost.drop 12) 2 28847418 6809863
    (by decide) (by decide) down6Chunk97 down6Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk100 : scan hit6 (downCost.drop 11) 1 19263587 16393694 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk101 : scan hit6 (downCost.drop 10) 2 28847418 6809863 = false := by
  change scan hit6 (9583831 :: downCost.drop 11) 2 28847418 6809863 = false
  exact scan_reassemble hit6 9583831 (downCost.drop 11) 2 28847418 6809863
    (by decide) (by decide) down6Chunk99 down6Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk102 : scan hit6 (downCost.drop 10) 1 20336838 15320443 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk103 : scan hit6 (downCost.drop 9) 2 28847418 6809863 = false := by
  change scan hit6 (8510580 :: downCost.drop 10) 2 28847418 6809863 = false
  exact scan_reassemble hit6 8510580 (downCost.drop 10) 2 28847418 6809863
    (by decide) (by decide) down6Chunk101 down6Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk104 : scan hit6 (downCost.drop 9) 1 20572774 15084507 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk105 : scan hit6 (downCost.drop 8) 2 28847418 6809863 = false := by
  change scan hit6 (8274644 :: downCost.drop 9) 2 28847418 6809863 = false
  exact scan_reassemble hit6 8274644 (downCost.drop 9) 2 28847418 6809863
    (by decide) (by decide) down6Chunk103 down6Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk106 : scan hit6 (downCost.drop 8) 1 21067151 14590130 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk107 : scan hit6 (downCost.drop 7) 2 28847418 6809863 = false := by
  change scan hit6 (7780267 :: downCost.drop 8) 2 28847418 6809863 = false
  exact scan_reassemble hit6 7780267 (downCost.drop 8) 2 28847418 6809863
    (by decide) (by decide) down6Chunk105 down6Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk108 : scan hit6 (downCost.drop 7) 1 21325904 14331377 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk109 : scan hit6 (downCost.drop 6) 2 28847418 6809863 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 2 28847418 6809863 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 2 28847418 6809863
    (by decide) (by decide) down6Chunk107 down6Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk110 : scan hit6 (downCost.drop 6) 1 23050405 12606876 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk111 : scan hit6 (downCost.drop 5) 2 28847418 6809863 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 2 28847418 6809863 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 2 28847418 6809863
    (by decide) (by decide) down6Chunk109 down6Chunk110

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk112 : scan hit6 (downCost.drop 4) 3 32599206 3058075 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 3 32599206 3058075 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 3 32599206 3058075
    (by decide) (by decide) down6Chunk90 down6Chunk111

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk113 : scan hit6 (downCost.drop 15) 2 29606853 6050428 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk114 : scan hit6 (downCost.drop 15) 1 18492308 17164973 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk115 : scan hit6 (downCost.drop 14) 2 29606853 6050428 = false := by
  change scan hit6 (11114545 :: downCost.drop 15) 2 29606853 6050428 = false
  exact scan_reassemble hit6 11114545 (downCost.drop 15) 2 29606853 6050428
    (by decide) (by decide) down6Chunk113 down6Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk116 : scan hit6 (downCost.drop 14) 1 18791827 16865454 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk117 : scan hit6 (downCost.drop 13) 2 29606853 6050428 = false := by
  change scan hit6 (10815026 :: downCost.drop 14) 2 29606853 6050428 = false
  exact scan_reassemble hit6 10815026 (downCost.drop 14) 2 29606853 6050428
    (by decide) (by decide) down6Chunk115 down6Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk118 : scan hit6 (downCost.drop 13) 1 19283280 16374001 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk119 : scan hit6 (downCost.drop 12) 2 29606853 6050428 = false := by
  change scan hit6 (10323573 :: downCost.drop 13) 2 29606853 6050428 = false
  exact scan_reassemble hit6 10323573 (downCost.drop 13) 2 29606853 6050428
    (by decide) (by decide) down6Chunk117 down6Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk120 : scan hit6 (downCost.drop 12) 1 19828616 15828665 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk121 : scan hit6 (downCost.drop 11) 2 29606853 6050428 = false := by
  change scan hit6 (9778237 :: downCost.drop 12) 2 29606853 6050428 = false
  exact scan_reassemble hit6 9778237 (downCost.drop 12) 2 29606853 6050428
    (by decide) (by decide) down6Chunk119 down6Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk122 : scan hit6 (downCost.drop 11) 1 20023022 15634259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk123 : scan hit6 (downCost.drop 10) 2 29606853 6050428 = false := by
  change scan hit6 (9583831 :: downCost.drop 11) 2 29606853 6050428 = false
  exact scan_reassemble hit6 9583831 (downCost.drop 11) 2 29606853 6050428
    (by decide) (by decide) down6Chunk121 down6Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk124 : scan hit6 (downCost.drop 10) 1 21096273 14561008 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk125 : scan hit6 (downCost.drop 9) 2 29606853 6050428 = false := by
  change scan hit6 (8510580 :: downCost.drop 10) 2 29606853 6050428 = false
  exact scan_reassemble hit6 8510580 (downCost.drop 10) 2 29606853 6050428
    (by decide) (by decide) down6Chunk123 down6Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk126 : scan hit6 (downCost.drop 9) 1 21332209 14325072 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk127 : scan hit6 (downCost.drop 8) 2 29606853 6050428 = false := by
  change scan hit6 (8274644 :: downCost.drop 9) 2 29606853 6050428 = false
  exact scan_reassemble hit6 8274644 (downCost.drop 9) 2 29606853 6050428
    (by decide) (by decide) down6Chunk125 down6Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk128 : scan hit6 (downCost.drop 8) 1 21826586 13830695 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk129 : scan hit6 (downCost.drop 7) 2 29606853 6050428 = false := by
  change scan hit6 (7780267 :: downCost.drop 8) 2 29606853 6050428 = false
  exact scan_reassemble hit6 7780267 (downCost.drop 8) 2 29606853 6050428
    (by decide) (by decide) down6Chunk127 down6Chunk128

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk130 : scan hit6 (downCost.drop 7) 1 22085339 13571942 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk131 : scan hit6 (downCost.drop 6) 2 29606853 6050428 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 2 29606853 6050428 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 2 29606853 6050428
    (by decide) (by decide) down6Chunk129 down6Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk132 : scan hit6 (downCost.drop 6) 1 23809840 11847441 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk133 : scan hit6 (downCost.drop 5) 2 29606853 6050428 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 2 29606853 6050428 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 2 29606853 6050428
    (by decide) (by decide) down6Chunk131 down6Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk134 : scan hit6 (downCost.drop 5) 1 25855065 9802216 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk135 : scan hit6 (downCost.drop 4) 2 29606853 6050428 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 2 29606853 6050428 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 2 29606853 6050428
    (by decide) (by decide) down6Chunk133 down6Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk136 : scan hit6 (downCost.drop 3) 3 32599206 3058075 = false := by
  change scan hit6 (2992353 :: downCost.drop 4) 3 32599206 3058075 = false
  exact scan_reassemble hit6 2992353 (downCost.drop 4) 3 32599206 3058075
    (by decide) (by decide) down6Chunk112 down6Chunk135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk137 : scan hit6 (downCost.drop 2) 4 35196473 460808 = false := by
  change scan hit6 (2597267 :: downCost.drop 3) 4 35196473 460808 = false
  exact scan_reassemble hit6 2597267 (downCost.drop 3) 4 35196473 460808
    (by decide) (by decide) down6Chunk85 down6Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk138 : scan hit6 (downCost.drop 8) 3 33421027 2236254 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk139 : scan hit6 (downCost.drop 8) 2 25640760 10016521 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk140 : scan hit6 (downCost.drop 7) 3 33421027 2236254 = false := by
  change scan hit6 (7780267 :: downCost.drop 8) 3 33421027 2236254 = false
  exact scan_reassemble hit6 7780267 (downCost.drop 8) 3 33421027 2236254
    (by decide) (by decide) down6Chunk138 down6Chunk139

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk141 : scan hit6 (downCost.drop 7) 2 25899513 9757768 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk142 : scan hit6 (downCost.drop 6) 3 33421027 2236254 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 3 33421027 2236254 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 3 33421027 2236254
    (by decide) (by decide) down6Chunk140 down6Chunk141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk143 : scan hit6 (downCost.drop 8) 2 27624014 8033267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk144 : scan hit6 (downCost.drop 8) 1 19843747 15813534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk145 : scan hit6 (downCost.drop 7) 2 27624014 8033267 = false := by
  change scan hit6 (7780267 :: downCost.drop 8) 2 27624014 8033267 = false
  exact scan_reassemble hit6 7780267 (downCost.drop 8) 2 27624014 8033267
    (by decide) (by decide) down6Chunk143 down6Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk146 : scan hit6 (downCost.drop 7) 1 20102500 15554781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk147 : scan hit6 (downCost.drop 6) 2 27624014 8033267 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 2 27624014 8033267 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 2 27624014 8033267
    (by decide) (by decide) down6Chunk145 down6Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk148 : scan hit6 (downCost.drop 5) 3 33421027 2236254 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 3 33421027 2236254 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 3 33421027 2236254
    (by decide) (by decide) down6Chunk142 down6Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk149 : scan hit6 (downCost.drop 15) 2 29669239 5988042 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk150 : scan hit6 (downCost.drop 15) 1 18554694 17102587 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk151 : scan hit6 (downCost.drop 14) 2 29669239 5988042 = false := by
  change scan hit6 (11114545 :: downCost.drop 15) 2 29669239 5988042 = false
  exact scan_reassemble hit6 11114545 (downCost.drop 15) 2 29669239 5988042
    (by decide) (by decide) down6Chunk149 down6Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk152 : scan hit6 (downCost.drop 14) 1 18854213 16803068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk153 : scan hit6 (downCost.drop 13) 2 29669239 5988042 = false := by
  change scan hit6 (10815026 :: downCost.drop 14) 2 29669239 5988042 = false
  exact scan_reassemble hit6 10815026 (downCost.drop 14) 2 29669239 5988042
    (by decide) (by decide) down6Chunk151 down6Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk154 : scan hit6 (downCost.drop 13) 1 19345666 16311615 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk155 : scan hit6 (downCost.drop 12) 2 29669239 5988042 = false := by
  change scan hit6 (10323573 :: downCost.drop 13) 2 29669239 5988042 = false
  exact scan_reassemble hit6 10323573 (downCost.drop 13) 2 29669239 5988042
    (by decide) (by decide) down6Chunk153 down6Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk156 : scan hit6 (downCost.drop 12) 1 19891002 15766279 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk157 : scan hit6 (downCost.drop 11) 2 29669239 5988042 = false := by
  change scan hit6 (9778237 :: downCost.drop 12) 2 29669239 5988042 = false
  exact scan_reassemble hit6 9778237 (downCost.drop 12) 2 29669239 5988042
    (by decide) (by decide) down6Chunk155 down6Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk158 : scan hit6 (downCost.drop 11) 1 20085408 15571873 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk159 : scan hit6 (downCost.drop 10) 2 29669239 5988042 = false := by
  change scan hit6 (9583831 :: downCost.drop 11) 2 29669239 5988042 = false
  exact scan_reassemble hit6 9583831 (downCost.drop 11) 2 29669239 5988042
    (by decide) (by decide) down6Chunk157 down6Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk160 : scan hit6 (downCost.drop 10) 1 21158659 14498622 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk161 : scan hit6 (downCost.drop 9) 2 29669239 5988042 = false := by
  change scan hit6 (8510580 :: downCost.drop 10) 2 29669239 5988042 = false
  exact scan_reassemble hit6 8510580 (downCost.drop 10) 2 29669239 5988042
    (by decide) (by decide) down6Chunk159 down6Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk162 : scan hit6 (downCost.drop 9) 1 21394595 14262686 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk163 : scan hit6 (downCost.drop 8) 2 29669239 5988042 = false := by
  change scan hit6 (8274644 :: downCost.drop 9) 2 29669239 5988042 = false
  exact scan_reassemble hit6 8274644 (downCost.drop 9) 2 29669239 5988042
    (by decide) (by decide) down6Chunk161 down6Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk164 : scan hit6 (downCost.drop 8) 1 21888972 13768309 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk165 : scan hit6 (downCost.drop 7) 2 29669239 5988042 = false := by
  change scan hit6 (7780267 :: downCost.drop 8) 2 29669239 5988042 = false
  exact scan_reassemble hit6 7780267 (downCost.drop 8) 2 29669239 5988042
    (by decide) (by decide) down6Chunk163 down6Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk166 : scan hit6 (downCost.drop 7) 1 22147725 13509556 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk167 : scan hit6 (downCost.drop 6) 2 29669239 5988042 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 2 29669239 5988042 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 2 29669239 5988042
    (by decide) (by decide) down6Chunk165 down6Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk168 : scan hit6 (downCost.drop 6) 1 23872226 11785055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk169 : scan hit6 (downCost.drop 5) 2 29669239 5988042 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 2 29669239 5988042 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 2 29669239 5988042
    (by decide) (by decide) down6Chunk167 down6Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk170 : scan hit6 (downCost.drop 4) 3 33421027 2236254 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 3 33421027 2236254 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 3 33421027 2236254
    (by decide) (by decide) down6Chunk148 down6Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk171 : scan hit6 (downCost.drop 15) 2 30428674 5228607 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk172 : scan hit6 (downCost.drop 15) 1 19314129 16343152 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk173 : scan hit6 (downCost.drop 14) 2 30428674 5228607 = false := by
  change scan hit6 (11114545 :: downCost.drop 15) 2 30428674 5228607 = false
  exact scan_reassemble hit6 11114545 (downCost.drop 15) 2 30428674 5228607
    (by decide) (by decide) down6Chunk171 down6Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk174 : scan hit6 (downCost.drop 14) 1 19613648 16043633 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk175 : scan hit6 (downCost.drop 13) 2 30428674 5228607 = false := by
  change scan hit6 (10815026 :: downCost.drop 14) 2 30428674 5228607 = false
  exact scan_reassemble hit6 10815026 (downCost.drop 14) 2 30428674 5228607
    (by decide) (by decide) down6Chunk173 down6Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk176 : scan hit6 (downCost.drop 13) 1 20105101 15552180 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk177 : scan hit6 (downCost.drop 12) 2 30428674 5228607 = false := by
  change scan hit6 (10323573 :: downCost.drop 13) 2 30428674 5228607 = false
  exact scan_reassemble hit6 10323573 (downCost.drop 13) 2 30428674 5228607
    (by decide) (by decide) down6Chunk175 down6Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk178 : scan hit6 (downCost.drop 12) 1 20650437 15006844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk179 : scan hit6 (downCost.drop 11) 2 30428674 5228607 = false := by
  change scan hit6 (9778237 :: downCost.drop 12) 2 30428674 5228607 = false
  exact scan_reassemble hit6 9778237 (downCost.drop 12) 2 30428674 5228607
    (by decide) (by decide) down6Chunk177 down6Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk180 : scan hit6 (downCost.drop 11) 1 20844843 14812438 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk181 : scan hit6 (downCost.drop 10) 2 30428674 5228607 = false := by
  change scan hit6 (9583831 :: downCost.drop 11) 2 30428674 5228607 = false
  exact scan_reassemble hit6 9583831 (downCost.drop 11) 2 30428674 5228607
    (by decide) (by decide) down6Chunk179 down6Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk182 : scan hit6 (downCost.drop 10) 1 21918094 13739187 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk183 : scan hit6 (downCost.drop 9) 2 30428674 5228607 = false := by
  change scan hit6 (8510580 :: downCost.drop 10) 2 30428674 5228607 = false
  exact scan_reassemble hit6 8510580 (downCost.drop 10) 2 30428674 5228607
    (by decide) (by decide) down6Chunk181 down6Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk184 : scan hit6 (downCost.drop 9) 1 22154030 13503251 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk185 : scan hit6 (downCost.drop 8) 2 30428674 5228607 = false := by
  change scan hit6 (8274644 :: downCost.drop 9) 2 30428674 5228607 = false
  exact scan_reassemble hit6 8274644 (downCost.drop 9) 2 30428674 5228607
    (by decide) (by decide) down6Chunk183 down6Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk186 : scan hit6 (downCost.drop 8) 1 22648407 13008874 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk187 : scan hit6 (downCost.drop 7) 2 30428674 5228607 = false := by
  change scan hit6 (7780267 :: downCost.drop 8) 2 30428674 5228607 = false
  exact scan_reassemble hit6 7780267 (downCost.drop 8) 2 30428674 5228607
    (by decide) (by decide) down6Chunk185 down6Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk188 : scan hit6 (downCost.drop 7) 1 22907160 12750121 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk189 : scan hit6 (downCost.drop 6) 2 30428674 5228607 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 2 30428674 5228607 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 2 30428674 5228607
    (by decide) (by decide) down6Chunk187 down6Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk190 : scan hit6 (downCost.drop 6) 1 24631661 11025620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk191 : scan hit6 (downCost.drop 5) 2 30428674 5228607 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 2 30428674 5228607 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 2 30428674 5228607
    (by decide) (by decide) down6Chunk189 down6Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk192 : scan hit6 (downCost.drop 5) 1 26676886 8980395 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk193 : scan hit6 (downCost.drop 4) 2 30428674 5228607 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 2 30428674 5228607 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 2 30428674 5228607
    (by decide) (by decide) down6Chunk191 down6Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk194 : scan hit6 (downCost.drop 3) 3 33421027 2236254 = false := by
  change scan hit6 (2992353 :: downCost.drop 4) 3 33421027 2236254 = false
  exact scan_reassemble hit6 2992353 (downCost.drop 4) 3 33421027 2236254
    (by decide) (by decide) down6Chunk170 down6Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk195 : scan hit6 (downCost.drop 15) 2 30823760 4833521 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk196 : scan hit6 (downCost.drop 15) 1 19709215 15948066 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk197 : scan hit6 (downCost.drop 14) 2 30823760 4833521 = false := by
  change scan hit6 (11114545 :: downCost.drop 15) 2 30823760 4833521 = false
  exact scan_reassemble hit6 11114545 (downCost.drop 15) 2 30823760 4833521
    (by decide) (by decide) down6Chunk195 down6Chunk196

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk198 : scan hit6 (downCost.drop 14) 1 20008734 15648547 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk199 : scan hit6 (downCost.drop 13) 2 30823760 4833521 = false := by
  change scan hit6 (10815026 :: downCost.drop 14) 2 30823760 4833521 = false
  exact scan_reassemble hit6 10815026 (downCost.drop 14) 2 30823760 4833521
    (by decide) (by decide) down6Chunk197 down6Chunk198

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk200 : scan hit6 (downCost.drop 13) 1 20500187 15157094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk201 : scan hit6 (downCost.drop 12) 2 30823760 4833521 = false := by
  change scan hit6 (10323573 :: downCost.drop 13) 2 30823760 4833521 = false
  exact scan_reassemble hit6 10323573 (downCost.drop 13) 2 30823760 4833521
    (by decide) (by decide) down6Chunk199 down6Chunk200

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk202 : scan hit6 (downCost.drop 12) 1 21045523 14611758 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk203 : scan hit6 (downCost.drop 11) 2 30823760 4833521 = false := by
  change scan hit6 (9778237 :: downCost.drop 12) 2 30823760 4833521 = false
  exact scan_reassemble hit6 9778237 (downCost.drop 12) 2 30823760 4833521
    (by decide) (by decide) down6Chunk201 down6Chunk202

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk204 : scan hit6 (downCost.drop 11) 1 21239929 14417352 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk205 : scan hit6 (downCost.drop 10) 2 30823760 4833521 = false := by
  change scan hit6 (9583831 :: downCost.drop 11) 2 30823760 4833521 = false
  exact scan_reassemble hit6 9583831 (downCost.drop 11) 2 30823760 4833521
    (by decide) (by decide) down6Chunk203 down6Chunk204

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk206 : scan hit6 (downCost.drop 10) 1 22313180 13344101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk207 : scan hit6 (downCost.drop 9) 2 30823760 4833521 = false := by
  change scan hit6 (8510580 :: downCost.drop 10) 2 30823760 4833521 = false
  exact scan_reassemble hit6 8510580 (downCost.drop 10) 2 30823760 4833521
    (by decide) (by decide) down6Chunk205 down6Chunk206

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk208 : scan hit6 (downCost.drop 9) 1 22549116 13108165 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk209 : scan hit6 (downCost.drop 8) 2 30823760 4833521 = false := by
  change scan hit6 (8274644 :: downCost.drop 9) 2 30823760 4833521 = false
  exact scan_reassemble hit6 8274644 (downCost.drop 9) 2 30823760 4833521
    (by decide) (by decide) down6Chunk207 down6Chunk208

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk210 : scan hit6 (downCost.drop 8) 1 23043493 12613788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk211 : scan hit6 (downCost.drop 7) 2 30823760 4833521 = false := by
  change scan hit6 (7780267 :: downCost.drop 8) 2 30823760 4833521 = false
  exact scan_reassemble hit6 7780267 (downCost.drop 8) 2 30823760 4833521
    (by decide) (by decide) down6Chunk209 down6Chunk210

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk212 : scan hit6 (downCost.drop 7) 1 23302246 12355035 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk213 : scan hit6 (downCost.drop 6) 2 30823760 4833521 = false := by
  change scan hit6 (7521514 :: downCost.drop 7) 2 30823760 4833521 = false
  exact scan_reassemble hit6 7521514 (downCost.drop 7) 2 30823760 4833521
    (by decide) (by decide) down6Chunk211 down6Chunk212

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk214 : scan hit6 (downCost.drop 6) 1 25026747 10630534 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk215 : scan hit6 (downCost.drop 5) 2 30823760 4833521 = false := by
  change scan hit6 (5797013 :: downCost.drop 6) 2 30823760 4833521 = false
  exact scan_reassemble hit6 5797013 (downCost.drop 6) 2 30823760 4833521
    (by decide) (by decide) down6Chunk213 down6Chunk214

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk216 : scan hit6 (downCost.drop 5) 1 27071972 8585309 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk217 : scan hit6 (downCost.drop 4) 2 30823760 4833521 = false := by
  change scan hit6 (3751788 :: downCost.drop 5) 2 30823760 4833521 = false
  exact scan_reassemble hit6 3751788 (downCost.drop 5) 2 30823760 4833521
    (by decide) (by decide) down6Chunk215 down6Chunk216

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk218 : scan hit6 (downCost.drop 4) 1 27831407 7825874 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk219 : scan hit6 (downCost.drop 3) 2 30823760 4833521 = false := by
  change scan hit6 (2992353 :: downCost.drop 4) 2 30823760 4833521 = false
  exact scan_reassemble hit6 2992353 (downCost.drop 4) 2 30823760 4833521
    (by decide) (by decide) down6Chunk217 down6Chunk218

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk220 : scan hit6 (downCost.drop 2) 3 33421027 2236254 = false := by
  change scan hit6 (2597267 :: downCost.drop 3) 3 33421027 2236254 = false
  exact scan_reassemble hit6 2597267 (downCost.drop 3) 3 33421027 2236254
    (by decide) (by decide) down6Chunk194 down6Chunk219

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6Chunk221 : scan hit6 (downCost.drop 1) 4 35196473 460808 = false := by
  change scan hit6 (1775446 :: downCost.drop 2) 4 35196473 460808 = false
  exact scan_reassemble hit6 1775446 (downCost.drop 2) 4 35196473 460808
    (by decide) (by decide) down6Chunk137 down6Chunk220

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down6 : scan hit6 (downCost.drop 0) 5 35657281 0 = false := by
  change scan hit6 (460808 :: downCost.drop 1) 5 35657281 0 = false
  exact scan_reassemble hit6 460808 (downCost.drop 1) 5 35657281 0
    (by decide) (by decide) down6Chunk52 down6Chunk221

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row6 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=5) (cy : y.card=6) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 140121294 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 140121294 74792972 5 6 11577662 39135691 downCost upCost queries hit6 downOrder upOrder qBound
  · exact floor ([460808,1775446,2597267,2992353,3751788] : List ℕ).toFinset downCost.toFinset 5 3751788 11577662
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact floor ([2482181,4121116,5878950,7761299,8417408,10474737] : List ℕ).toFinset upCost.toFinset 6 10474737 39135691
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [List.drop_zero] using up6
  · simpa only [List.drop_zero] using down6
  · exact hx
  · exact hy
  · exact cx
  · exact cy
  · exact hq
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=6 := by omega
  exact row6 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := SparseExchangePoints.answer
