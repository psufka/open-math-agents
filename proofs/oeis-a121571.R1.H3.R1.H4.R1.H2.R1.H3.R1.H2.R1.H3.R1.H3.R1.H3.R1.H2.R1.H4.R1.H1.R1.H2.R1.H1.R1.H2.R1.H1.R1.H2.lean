import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 143179369+71734897 := by decide +kernel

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

private def hit5Block0 (q : ℕ) : Bool := packedDemand 0x183752230648ac60c5468c18a02182ea0a305cf9060b57d0c16380182c590305777860ad6f8c153851827d1030491dc6091490c11cac182340e3045cec607eb50c0ea5a181b3b430341646061d40c0afcb1813d7230224286042d80c06068180c0263012498601cad8c0346318053563009664600c7d0c0029e17fbb4c2ff30ec5fd0688bf8f5417f14d82fe145c5fb7bf0bf6cfc17ecbd82fd932c5fb1630bf5d6e q 6 0 48
private def hit5Block1 (q : ℕ) : Bool := packedDemand 0x187b8de30f2ba061e15f8c3b409187322030def4461bd098c374c1186947a30d27fc6194900c31cc2186150a30c14cc6173270c2e3c2185b99a30b6af8616d490c2d2c1185a03830b2fa46164240c2b2ac185427630a710c614a648c284ce18503ea309e5f86135030c260d8184c0e230919d8611d6c0c239cb1846964308bdf8610d810c216af1841c9430823c860f9260c1ecf7183a9b8307153860e1548c1bf85 q 6 0 48
private def hit5Block2 (q : ℕ) : Bool := packedDemand 0x18c5d2a318b6bc6314eb8c6263818c4b2e3186fa46300908c5e8e318bc7623177e3c62e3fb0c5c52018b6c26316d60062d0748c59e9718aedb43152a6c62a1390c53e7c18a77e43148740626f9a8c4dcaf189a1ba312ee486255708c496a7189290a3121b606242450c47a6d188e9be311c3486237f88c46f8d188cc2a31141786224720c43fe01887b5e310be80620eb18c41abe1883140310059461f44a0c3e3f5 q 6 0 48
private def hit5Block3 (q : ℕ) : Bool := packedDemand 0x19122da3222c4c643fd38c87b18190ea3a3218410642c8e0c83e751906ffe32089dc6408790c8103a19017f4320127063fa428c7ee8a18fd40031f8f4463e8ca0c7d00418f9aa831eec1c63cce80c7971a18f157231e0b9463adec0c7408d18e4be231c044c637b468c6d14c18d884831af000635cfd0c6ab1818d4f2831a8e78634faf0c693a318d1ec631a24e46343790c6869418cd8e43195cac632af28c64494 q 6 0 48
private def hit5Block4 (q : ℕ) : Bool := packedDemand 0x1959bf632b2b5465634a8cabbbe195657032ac8a46550d30ca9e4e194f5f4329c0c46531800ca4c131947ad4328162c64fbd78c9f68f193b47e326dfb064d62c8c9a633193477c3267d5c64c4020c985461930542325c47064b4798c95e39192b7283255a7064a8a38c94f2219282aa324fc9c649c960c9350a19255443242bec6481ca8c8e84a191c4483234cf464643a0c8bae919164403228df8644ad68c8928d q 6 0 48
private def hit5Block5 (q : ℕ) : Bool := packedDemand 0x19a9002334e5dc6693ca0cd1faf19a24d433435c8667be98ccf776199e538333c84466749d8ccd5ae199a612333417066676b0cccb8f1996b323322a846643b70cc7f4a19892c633107a46616860cc2bf3198576e3308e38660bed0cbefe4197904432f09c865c8dd0cb8da81971af432e21d065b5568cb666d196cb6a32d832c6592bf8cb1d0e196345032c1280657f2c8caf763195da8e32b967465717c0cadcc7 q 6 0 48
private def hit5Block6 (q : ℕ) : Bool := packedDemand 0x19f430833e15c867c0578cf7f2e19e88fc33d0824679f6f8cf338d19e559c33c5874677a738ceef9219dc44433b7340676c480ced77719da79433af9fc6758a18cea9c919d51c633a6738674bb90ce84d119cf58c339ca506724e98ce42cd19c7056338d6946719fc0ce300219c40a0338114866f1970cddf5c19b8de2336ee1466db7b0cdae8519b45ce3365e3466c4258cd7ebe19aef5c335d96466afa18cd4d2a q 6 0 48
private def hit5Block7 (q : ℕ) : Bool := packedDemand 0x1a3b3d034766f068ea408d1d2f11a37be8346c84c68d62f0d19ff61a31c8e346369868c1fc0d17b221a2c9e034582f468afcd8d15cc71a28f00344dfc86898028d12e841a25a5e34423e06882000d1015b1a1f94c3439ea46855408d0a68b1a137b0342277c682c760d044be1a061383408e84680f6b0d016651a0158e340103867fe4a0cff85419fd7a033f9a7867f13e0cfcae319f901a33ee40067d1eb0cfa2fa q 6 0 48
private def hit5Block8 (q : ℕ) : Bool := packedDemand 0x1a96a2c35284ec6a3ef38d47db71a8b994351015c6a1ade8d42dab1a8333835062b869fd4e0d3f97c1a7c6ec34f74b069ed040d3a2441a72fca34dd02469b86c0d36fd61a6da6234daf8069ace80d356991a6a41e34ce68c699ab18d315f91a6270e34c43886973df0d2e64c1a5949c34ad4346956710d2abbd1a5547a34a3d986947000d282941a4a47c348ebb06916198d213df1a4264e3483b9c6903b68d1f772 q 6 0 48
private def hit5Block9 (q : ℕ) : Bool := packedDemand 0x1ae4b0435c555c6b8a3d8d7105f1adf58035bd6246b76140d6d92f1ada69235b39f06b63dc0d6a39c1ad41ee35a36386b452d8d66be31acd27c35999a06b30898d64c501ac91f035913586b21188d62ea41ac4cf63586b1c6b0d1c0d5e3091abaf6c35741d86ae5878d5a2591ab42723563a346ac2748d56b9c1aacc8835559546aa5050d525121aa3ff63544e746a7ce60d4dfb41a9a204352faac6a5cab0d4b831 q 6 0 48
private def hit5Block10 (q : ℕ) : Bool := packedDemand 0x1b36df2366c7886cca390d9622a1b2aaf43652cf46ca3b58d923941b1e4fe363c1686c74240d8dfbd1b1b72e3634f0c6c58080d8acb61b157a036275186c4e5d8d8916b1b10f7c361d8e46c3ac08d85f851b09980361327c6c25748d845461b07630360db946c1aa58d832ef1b04872360837c6bf30d8d7cb7f1af62e435e55c86bca8d8d794021af19e435e2f446bc5ce8d77ab51aee59835d59d46b9e320d72a81 q 6 0 48
private def hit5Block11 (q : ℕ) : Bool := packedDemand 0x1b83db237032706df8f70dbe8651b7b9aa36f72a46de7000dbc0fb1b75e9636e8b8c6dcb190db86e51b6fc1e36d8a206dac1d0db3cef1b665e436cc0706d8e210db0be51b6161236c1bb46d4f628da90051b5199836a1f786d43bd0da60d11b4b9ec3696f646d2c208da57cd1b4af4236956706d204f8da3f861b46eaa368d5406d13470da26391b432a436843c86cffc08d9fbe21b3c5aa3676fc46ced560d9cbf6 q 6 0 48
private def hit5Block12 (q : ℕ) : Bool := packedDemand 0x1bdd5f437b4fbc6f65068dec7371bd83be37aec786f51800de9d721bd0d26379f8206f3dcb0de78f11bc9cb63788f9c6f0e448de1c6d1bc279837831c86efbba8ddd2f41bb454c3766b486ec2330dd76f61bae78a375bb346eae5e8dd4c081ba83ee374f2406e99b10dd19001ba18aa373aaac6e749c8dcde861b9a3ce37334ec6e64660dcc4d61b97f02372ee2c6e57550dca7661b92d26372494c6e49078dc64b5 q 6 0 48
private def hit5Block13 (q : ℕ) : Bool := packedDemand 0x1c2fb44385ec80709fe28e129bf1c250de3847c0870801c8e0f69c1c1dce6383a2347072f40e0d6501c1a7563833dac7065528e0b63b1c164323822028703dd60e064001c08f86380749470073e0e0032a1bfcbec37f4d8c6fe26c8dfbe201bf3b9837e56e86fc9bf8df917a1bf21b437e38706fc4848df7d6b1bedd1237da4c46fb3878df59421beae2837d33dc6fa10b8df30ac1be45d037c5a286f79e28deeb2a q 6 0 48
private def hit5Block14 (q : ℕ) : Bool := packedDemand 0x1c8524c39070fc720a628e413df1c7f63038fe5e871ef6f0e3cee31c775a838ee79871da678e3b4ae1c75ef438e5d7c71c51c8e387941c6fa2238d945c71a7150e34d051c67f0238c957c7185448e2fd811c5ea0238b8df07171620e2de841c55f4638ab9c07151470e28d911c4f0dc389a690712ceb0e24dd61c4906638904f87117e38e22cb91c40b58387ed7c70e73b8e1c4e21c368be386965470cc2f8e18e8a q 6 0 48
private def hit5Block15 (q : ℕ) : Bool := packedDemand 0x1ce6c1e39c6fb4737fcb0e6fe411cdc2e639b09b8735f3c0e6a4fe1cd29f839a2988732e558e65afe1cc771c3988718730a408e60f891cbf028397c86472f5a90e5d0ed1cba1c63970fa072ddce0e59d5f1cb323e396392072c4c28e581611cab8d63952de872a52d0e544001ca8576394d0147297050e519f11ca19a839328e4725ec48e4a2ed1c9397c3924bc87245408e486411c8b5743916a387221d30e43bd2 q 6 0 48
private def hit5Block16 (q : ℕ) : Bool := packedDemand 0x1d38ee23a688a074c8848e98bf61d30f863a60f3474b7430e969fc1d29aa03a471747484178e8f6b21d1dbce3a3b1d4746b6e0e8ccfa1d194483a31330745adc0e8a5ed1d132f63a226007440878e851481d08d2a3a1199c7422100e82ce51d03eb43a05ae47407af8e7fa621cff43c39fdbf873f8d48e7de6c1cfb31c39f578473e5000e7bd8d1cf4c6839e964c73d1730e79be51cf261e39e1ba073ba558e744e4 q 6 0 48
private def hit5Block17 (q : ℕ) : Bool := packedDemand 0x1d9497a3b241f87641e80ec7e551d8e3da3b1730c762df38ec56821d89b583b0eee8761bbd0ec33471d865683b0c894760d050ebfaf61d7d0c63af8eec75d6ea0eb917d1d720c83ad51547596560eb21ef1d6064c3abe624757b158eaf1601d5d1de3ab64f4756b4c0eacf1e1d595bc3aae4a0755a830ea95a41d4fd323a96f5075299c8ea51b81d482703a8c87075184d8ea2f461d422d23a82c3c75030b8e9e8a7 q 6 0 48
private def hit5Block18 (q : ℕ) : Bool := packedDemand 0x1df9dcc3bf273c77ca868ef91351df18e43bdb7e877b43f8ef632a1debeb03bd410477a5878ef46ed1de77023bcdbc87797aa0ef1cde1de108e3bc00d477759c0eee5201dd9a4c3ba8d40774fd58ee8d6e1dd125c3b9a16c7723498ee383b1dc4e523b856d076fdf18ede1cb1db79da3b6e92076ce6c0ed7ffe1dac6dc3b509b87686bb0ed006e1d9ccd23b396c47671978ece1711d9b83e3b30ed07656390eca57b q 6 0 48
private def hit5Block19 (q : ℕ) : Bool := packedDemand 0x1e5b9863cae2947941fe0f267a51e493043c8891c78fe858f1f4961e3e4e23c79c1478ec740f1c07a1e34ba63c67d7478cf690f195fc1e313aa3c5e14078bbcc0f16e031e2b4503c4e3f0789c790f137621e2685e3c48bd8788f6d0f1012e1e167123c2c9a4784e318f096191e125ea3c1d38c78308b8f05b311e0b1183c15dcc781f3d8f028df1e04c3c3c09334780bb70f012761e015f83bfec0477f7280efee3f q 6 0 48
private def hit5Block20 (q : ℕ) : Bool := packedDemand 0x1eb61823d6adb07ad4a38f598aa1eb28d43d64d447ab25e8f55a041ea5f003d3e4607a7a028f4efd21e9d7b83d367307a69058f4b55f1e95cf63d27a007a44c18f4846c1e8bd823d110947a1a848f432331e857723d0771c7a07b10f40dfc1e812083ceb9d879d28a8f3a4c81e724383ce3b8c79c3b48f363f51e6be1a3cd679079acdc0f3467b1e686903cd06747999078f3222b1e63e943cbec7879705c8f2df68 q 6 0 48
private def hit5Block21 (q : ℕ) : Bool := packedDemand 0x1f0ade03e126007c22170f818a11f029023e0449c7c00960f7f5dc1efd7be3df99907be2690f7c3f61ef7fb43def4d47bd8880f79fc51ef3f123de6d587bcbb00f788aa1eeaf643dd41c87b8af18f70e891edf3183dbe1cc7b78b18f6f0421edbe4c3db1a847b57af8f6a0d51ed27323d9e7207b2fd80f65ed41ecb2de3d942647b1f538f635121ec362e3d7f78c7afed98f5eecc1ebd6a03d79aa07aee630f5b5b9 q 6 0 48
private def hit5Block22 (q : ℕ) : Bool := packedDemand 0x1f7924c3ee98d47dc66e0fb7a851f6e8163ed6fb47dab2f8fb36f51f663bc3eb8a007d6abb0fac6f91f53ea03ea5d8c7d4af10fa70561f4d0883e990107d2dc98fa53bf1f459643e8af307d14858fa27ba1f4260a3e80cd87d01280f9f57d1f3e27a3e7b13c7ce8e98f9ccbc1f38a843e688987ccce08f97dc31f2cc2e3e593c87cb0298f949da1f1ece23e3a0347c52bf0f895961f120b63e1ad207c2de80f8592b q 6 0 48
private def hit5Block23 (q : ℕ) : Bool := packedDemand 0x1fdb9723fb4be87f66d10fecc041fd7b663fac5a07f50b68fe8c701fd0eb23f97a087f27cd8fe47771fc89a43f8ba987f105a0fe1f8f1fc249e3f8482c7ef0ae0fd9ed51fb2a123f632607ec42c0fd80fa1fab9a23f572947e928c0fcff431f9fc163f360d87e6b090fcbceb1f942023f270f87e46280fc86e91f89e383f136a87e24e38fc36581f863583f09dd87e110f0fc1ffc1f820023efec107dee790fbdbd5 q 6 0 48
private def hit5Block24 (q : ℕ) : Bool := packedDemand 0x20550d640a90fc8144ed10289d0204dcde4099664812cb9102520c2049ece4091cd4810bb71021414203f750407e32480e371901c5c120367fa4062e5c80c193101535f20231a04044dec8088bb1010e18201f8f2403ed80807a28100f32f201ce16403884c8066661009686200e7824014fac8020409002f162003c084005a2880034790000941ffd8f63ff21c47fd61a0ff97711fe45223fc11887f7d158feeec9 q 6 0 48
private def hit5Block25 (q : ℕ) : Bool := packedDemand 0x20c25dc41818f482fef8905cc1320b8238416b3e882d491105a6d420b1f92416179c82bd8a105682e20abdb4415653082a7e1905426d20a7f90414e788829aaf10534cb20a146a4140c948280e8104fd0d209cba44136284826680904afeb20924f64117a0082029e903ef3c207a9b440f20bc81df95903beff207395c40e02c081bdad9036340206bbd640d37a481a1a79033354206323e40c4fac817d8e102c988 q 6 0 48
private def hit5Block26 (q : ℕ) : Bool := packedDemand 0x2132a18425dbe884baed1095e68212b31442525ac8492bf1090699211fa30423c19c84761a108e83e211a5ee42339b4845a2a9088cd2210c2de4214a2084292c108316b21029f0420297883de09907b5b920f549a41e870883c7c29078b4520f079641dcf4083b90a90750df20e88ee41ce9488397389070aa520e140841b2958835f82106bc5f20d3dde41a01788332039064cb420c93ec418e51483136f90622e9 q 6 0 48
private def hit5Block27 (q : ℕ) : Bool := packedDemand 0x21a38184345b608688bc90d10602194e584329b7c86465e90c71e7218e2b8431a218862e2f90c4ada2189444431157c8604f610c092e2180d7242ffa5485f42090bc8ae217826842e5c9485c30990b68a32168eda42c4414857fc010af8a8215d3f042b94008550b810a9c59214ed5c429ccd48533cb90a436e2148108428ec24851ada10a20f12143b3242865dc8504be109ef682138cc6426dea884cfab1099a5e q 6 0 48
private def hit5Block28 (q : ℕ) : Bool := packedDemand 0x220cde84409758880bfd110092a21ff51443f60dc87e34790fc40921f45d843e56c087bdef90f719221ec38e43d4ac0879e7490f04bd21dfff443bc38c87745f90ec3c921d6bf043acb608756c190eab5e21d3fe443a6d8c874ab410e64a621cc2da4397b00872e0d90e319721c58dc438107086fa5a90df1e921be3be4376f8c86ebe390dcda821b7436436ddd886d9a190da09721b1734435836086a31e10d2dd0 q 6 0 48
private def hit5Block29 (q : ℕ) : Bool := packedDemand 0x2272ff244dc9b489b426113682022624b844c2618897bca112f354225de4244bb7fc897595912d5e422590cc44ae3b88953dc912a43d2252d0044a3efc893384912499922425e2447a1b488f089911cc16223640a446932488c9391118af82230d70445b93088ac839113d5922262bc44454248886c91110343221f4da443b7d888681e910c6e922183e2442fd308857a8110a1dc2213ada442210c8841a59106b34 q 6 0 48
private def hit5Block30 (q : ℕ) : Bool := packedDemand 0x22f470845e3a1c8bb7641175eda22ea0a045cc2f48b94a191721a622e39e245c71448b8a33117134d22e086c45be8008b725c916bc2322c9a1e458b9dc8b060d916097f22c08d0457acb88ae210915b50a22b4630456660c8ac480115625422a9f8245490d48a890c1150fdd22a04da453f46c8a7dca914e58f22948ba4527d188a3b1111458b2228b0ec451510c8a282691438a12286ef8450719089dd4b913997a q 6 0 48
private def hit5Block31 (q : ℕ) : Bool := packedDemand 0x2374f6c46e2f9c8dc34791b7139236d4aa46d9ec08dad2d11b455d236857046d01188d898591afdbf235e11c46b66848d6c3e11a39e723435ce46856488cfebb919d6ec233996a466e0c08ccc4e9199123233207a46635f08cbaec11959ee2327fac464d9108c9896919310c232114c4641a5c8c6544118ae4b23145be462577c8c38af9186793230be444616b888c17ad917f7a222fe99845f7b408be84a917cfb9 q 6 0 48
private def hit5Block32 (q : ℕ) : Bool := packedDemand 0x23ff5ee47f3e5c8fdc2e11f9f8b23f04ea47d94148fb0ac11f1e8623e2a0a47c4b288f842a11f000823da0b6479e43c8f367511e6a4523cb6c64795cc08f299d11e448423c8254478c1d48f0aec91e0c4c23c0bbc4773c608ee6d311db1a823b5a7a4766c008ec98b91d76c923aed8047571908e863991cd6f123996a647305088e608b11caaa623932da472612c8e44c491c627c2382bbc46fad688df20011bcf03 q 6 0 48
private def hit5Block33 (q : ℕ) : Bool := packedDemand 0x248cf2c4912610921e6a12409cc247f57e48f3e8891e178923bb1d247470e48e504091bc6292369ae246b9b648ce52c9199fc9230b93246130848b7f30914c661228500244e898489883c912ee7922211b24419b848822c090fc5a921ee4b243231c4863ba490a99e9212c302423e7c4845db4905f88120be2a2416fa0481fe10903caf12077ec240ebce48161c4902acd92052f62409b3c480c5909006361200755 q 6 0 48
private def hit5Block34 (q : ℕ) : Bool := packedDemand 0x25000b449f900c93e4f9127c5e024f45ca49e77b493bcdb127796924e410849c5fa4938319926f6cc24de7ec49b6778936b43126d26424d9f7e49b09a4935aad126a85524d367049962749317f39262ec724c24ee496c49492c76a125897c24b0eb4495dd7c92b6a11256a9d24a8b7e4950ccc928afc1250d9324a16ea4942d1492846812500ac249d4b04936da49266f2924c34b24966a0492794c924c9e1246ea6 q 6 0 48
private def hit5Block35 (q : ℕ) : Bool := packedDemand 0x25781004aef6a895dd8292ba9d025732e64ae51ec95c8eb12b63062565a3e4ac6968958a8412aea842559a284aa1a54953d6c92a7576254e0c64a9b0c095341d12a4e6925468a24a76c7c94ea7c929d284253a4a84a6ed2494d8b3929a7df25314b44a6158894c0069297de8252dbda4a59fc894956a1292a4925242e64a455309485a092903c7252061e4a311cc94616c928bfa62515cda4a0fc009419b112818c6 q 6 0 48
private def hit5Block36 (q : ℕ) : Bool := packedDemand 0x2600c9a4bfdafc97f25112fcfa525f4ad24be906097c52392f71db25edb364bd22b097958012f0e3225e172c4bbb51497631c12eb72125d42b44b9c64c97354192e646b25c23e84b832e496fed612dea4b25bcf4c4b7287896e2ef12da67425b12544b5e0e496bb6392d683d25ab5924b5596896a09812d3c3825a73264b47f84968e1192ce2b9258c9f84b090209605ce92bfba2257e2704af9e4c95eae692bccf7 q 6 0 48
private def hit5Block37 (q : ℕ) : Bool := packedDemand 0x2682a444d023389a01db933da932677a464ce744899c06a93368692665b824cc918099835a13305fc265b2064cb1718996149932b15a26542ec4c9e9a49936fb9325c05264a4e04c907b49904571320347263e8604c79bc098da411319e7c262ba944c560cc9891b8931093a261f3724c3db8c9878c7130f069261b2e64c355449869561307384260e1be4c1499c98196a13031b426056b44c08ef4980f341301564 q 6 0 48
private def hit5Block38 (q : ℕ) : Bool := packedDemand 0x271488e4e286889c4e7693887f027108644e082749c0a70937fba526f52f64de4f309bc60b9376b2a26eb8264dd651c9ba20e937434126e7e4a4dcd4189b83fa936cfbd26d2a5c4da3f649b3c6b93677be26cbce24d924a89b0745135d04926b597a4d669889a9449135208026a2fea4d3b5c49a7424134e81c269a0024d2c23c9a44c113488a6268e6a04d1bc749a35939346006268b8e24d121889a23ba13427b5 q 6 0 48
private def hit5Block39 (q : ℕ) : Bool := packedDemand 0x27ad6ac4f4e1c49e85f193d068b279d4a24f36ce89e659f93cc55927981aa4f301089e387213c5ef2278b0f04f155749e1db113c0b9b27792244ee85a49dc85a13b7a4f27690e24ec8cc89d86bc13b0c27275e6ac4eb56a89d5f6593ab6402750d264e955509d2a7f93a2e4727442aa4e79e3c9ced6f139d29227308804e6066c9cbd0193974c8272a4b44e53ed49ca5cc9392ded2722e1c4e43a0c9c7e87138ded6 q 6 0 48
private def hit5Block40 (q : ℕ) : Bool := packedDemand 0x2854e6850a61a8a13802142238a283fd24507f4f4a0ec5e941cee52838d0050706f4a0d6341410271281ca025024b18a0444794083af280f7bc5018578a0260b940229b27fd9cc4ff773c9fe99b13fc48027f7f984fef3889fcea793f95d527f0bb44fdc3749fb5e313f2d3927e35f84fc5af09f62e493e8c6f27d17264f9e5d89f25a793e47d627c55444f8603c9f04c293de27827bbb004f760ac9ee00813d70bd q 6 0 48
private def hit5Block41 (q : ℕ) : Bool := packedDemand 0x28f46e251dcea8a39daf147312128e5cc651c3b40a384bc147075628dda7c51b789ca36716146c3c228d16e251a2d04a33e2d146743628cd4a85196d94a321a39463e4f28c77545189b68a3106f9461e3a28bff525179e48a2de8714542ed28a4c3e5143c50a27627944e9aa289a3665133c38a260dc144b9472891300511e9a4a2328e94457ec28864ac50f772ca1c4561437cf0286dc8e50d5094a188c5142dd36 q 6 0 48
private def hit5Block42 (q : ℕ) : Bool := packedDemand 0x29a99e6534ba3ca694e614d147729a15ca53372a8a66d9c14cbf3a2995a36531aa00a6133b94c019929792da52f12a8a5c43c94b700e296c02652c9f6ca5927894b23702960abc52bf790a57b2394ae7ee2956d3252a824ca53f6594a77f3294bec25289620a4f940149e0bc293aa20526ff3ca4cc6114936f52923bd252391f8a4645b148a0802911d745221790a439f91486fb22909586520b54ca414721480c1d q 6 0 48
private def hit5Block43 (q : ℕ) : Bool := packedDemand 0x2a49b60548af44a9138215215cb2a34cbc5468ee4a8c47715186492a2cf705452d84a898a815124142a231e6544290ca8708a150c1bb2a1794854238b8a83fa39506d412a0bc5454157fca8231a150413c2a07384540dc74a814e394fea7f29f7ff653e5d14a7c8f814f79d529ed48e53d6cc0a7a2ed14f2efb29e33fc53af0d0a7568e94e9fdd29c6a86538aaa4a6d95314d8b9929ae800535c4d0a6b89514d621d q 6 0 48
private def hit5Block44 (q : ℕ) : Bool := packedDemand 0x2ae1bd855bc220ab6fcb956de252adb48455b3e6cab6113956a88e2ad40f855a6e70ab45bf9566d6d2ac75105582288ab0243155f5bc2abcdb45578008aae6ab155c7702ab1194555cbecaaad479553d1f2aa4fbc5540344aa51c015481b82a8f8cc55132e4aa264695415002a7eada54fb7cca9ebfe953d7c12a7a71c54f3e60a9e07115388aa2a6e85854bcc9ca973b5952ce2f2a546da54a469ca9446895276df q 6 0 48
private def hit5Block45 (q : ℕ) : Bool := packedDemand 0x2bb5f805763c4caec5cb95d7c802ba7938574692cae7b0a15cd11c2b99f8e572511cae461195c563c2b89d84570fb1cae14e515c24b32b7a9f656ea52cad8df015b05da2b6087856bd494ad687e15ac4a82b57f2256a5c28ad492b15a58ec2b4af8e568910cacca6e95985c62b2bc3a5653000ac6e07958d9392b17e42562d408ac580515887f12b0e5e85610d1cac0a95158015e2afbcda55e3a18ab98be1572cb9 q 6 0 48
private def hit5Block46 (q : ℕ) : Bool := packedDemand 0x2c7dbe258e5c50b1c38c9637caf2c6f41458d19f0b1a11e1631d4d2c5e92e58b5c9cb15c4b16275fb2c48c68588112cb101d5961e15a2c3452e5861fecb0bc0016163032c2bb96584f378b099ab16115d12c221b258438d0b04b5c1603d752c0171e57fe2a4affb9b95fd0432bebaf857d455cafa00615f37a72be51e257c0700af48d515e7f6d2bcb66c5793e98af27bd15e40d12bc2fda577c380aee1e795dbb5e q 6 0 48
private def hit5Block47 (q : ℕ) : Bool := packedDemand 0x2d4c8f45a9317cb5167696a1b0a2d40bc05a70f48b4aa221692bde2d1fa665a2525cb44298168825a2d0bc465a10ef8b3fe2b167be4b2cf5e6859e836cb3c8e21677fa52ce7f1259cc380b37c809669fcf2cd335259a5cd0b33c5e16676172cce682599b7a4b328d79664f0a2cc853059906d0b3194e9662cb72cc4f40597e994b2f7f1165d7e82cb7fac596248cb2b98e96531eb2ca0760593e048b262851648a90 q 6 0 48
private def hit5Block48 (q : ℕ) : Bool := packedDemand 0x2e05a325bfcb3cb7f94f96fd1b22df554a5be8160b7ced996f760a2de9de05bc1a74b7725f16ee2192dd9d705bb1fdcb7552596e936c2dd15c25b97298b72d9a16e3f362dc414a5b81138b6cd0096d49692da70685b45c5cb6843a96cf7842d9e0145b3803cb66d0a16cd5a52d977065b28db0b63c7416c76432d7fd8e5af4118b5d2c216b8ae82d6cc145ad82e0b59fe596b36432d652365ac62f8b589e316a69cf q 6 0 48
private def hit5Block49 (q : ℕ) : Bool := packedDemand 0x2ec2e145d813b4bae999975d1de2eb470c5d653f0bab6f797568f72ea81bc5d4af84ba33b39742fda2e83bee5d02334ba03f8973ea692e78d7e5ce9c00b9cb89173946d2e6b3bc5cd5224b99e37173265a2e5cf685ca63bcb942a397261102e4836e5c81f78b8ffa1971ed422e3c1965c77898b8eda8171c1382e3737c5c6dc64b8d910971accc2e329625c4cf34b88689170db2c2e133f45c22214b82a4e1704585 q 6 0 48
private def hit5Block50 (q : ℕ) : Bool := packedDemand 0x2fd348e5f72718bee39097da9b12faaeec5f55544be780417cb1962f937b85f224c0be42eb17c75212f8b50a5f12a28be225217c358d2f7e1285ef5f0cbddd5697b0fff2f610ce5ec1708bd6f0c97a8b722f4d15a5e8d5b4bd1803179fb7b2f35e025e62824bcc45a178f94e2f1a34a5e25964bc46f41785f932f0bc425e1088cbc11c9178073b2eef5e05dd2d0cbb94631771a042ede5ee5da44a8bb3dea9763eb3 q 6 0 48
private def hit5Block51 (q : ℕ) : Bool := packedDemand 0x30be702616f668c2db10185a62530a78b26145c40c27e55984ed943092cb8611ae68c23410984389230870b460ff9a0c1d8f71838ba1306a04260cbc10c183fb982eb8a305c5fe60acd48c1486a98281be30361fe605f7dcc0a71818145cb30103786010680c0197b98007da2fff6525ff58e8bfd0f317f97e92fee1b85fdc000bfb5f217f5d1a2fe87965fcd2d0bf976717eff212fdf8f85fb07b4bf5e4c17ea47d q 6 0 48
private def hit5Block52 (q : ℕ) : Bool := packedDemand 0x319dcee6339818c65b1f98cadda319522e6324f08c6425598c5bf5318ad40630fa14c6177b98c07dd317d39662e6c18c5c07218b6338316879c62c27d4c577ac98ac5293154878629f4bcc51af218a0256313fc2c627649cc4b8e598931d53125e606244700c45fc29881fcb310334a61fe2e0c3f4d0987d1ab30f996661f2838c3e14a187b29930f593c61ea0bcc3915e187054c30cf01c61975c8c30546185fba5 q 6 0 48
private def hit5Block53 (q : ℕ) : Bool := packedDemand 0x32b0fda6560f44cab3129954f4632a99426551aecca9bd2195170e32a0fee6536768ca5e35193cbd8327289664db4f8c99a61193321d326295a64a3080c945659924d7a323d91c6471604c8b1da19125a932240a864444f4c8841c990983e3209ab46404da0c7ff3598fb90d31f414263c67f4c7784098eda7b31d706063a6524c74b8998e700631cd61c6393678c71dbf98e2c6831bf1c8634c7c4c6857218cfe72 q 6 0 48
private def hit5Block54 (q : ℕ) : Bool := packedDemand 0x33e938467ceaaccf857219efc5a33daa9a67aa0f0cf00c719dfeb833bb502676d624ce9d5499cbbe73391b70670581cce002699beda13376ad266ea454cd8a1519b0581335001c669d1c0cd282399a428a3342caa6680560ccd1c7199947733226e46640ddccc773d1989a003313356661cbcccc36fd997c8ec32f880865f0a48cbdf57997a69432f2e0c65d6ee8cb74799968d3732cb31a6595da0cb05651959df3 q 6 0 48
private def hit5Block55 (q : ℕ) : Bool := packedDemand 0x352995e6a50a40d49ecc1a8a2b835047ec6a011ecd400d29a7dd6e34efc2c69dee84d3ae949a73d9634e6c3869cb9fcd394951a7110f34cdb2069863d0d30b2c1a5f08e34bd03a69771fcd2e0f19a5b85634a10dc6920becd23dc09a46b86348cb166918470d2222a9a401ba34661f668c597cd183321a2f167345692468a7260d0faa31a1c19c34243c4683af80d06e8b1a0b7553416960682ca84d048121a041e9 q 6 0 48
private def hit5Block56 (q : ℕ) : Bool := packedDemand 0x366810a6ca9694d94b471b29139364f23c6c860e8d902c71b1f09136302066c58058d89c849b12c1736253e46c21314d8383e9b05a77360328a6bfac28d7e6cd1afac6435e0cce6ba95ecd742f41ae7e6e35cdce66b99024d70e509ae04a735bb7e26b6fa04d6cff81ad5eaa35abaaa6b46530d65bbf9ac9662358deaa6b06ac0d5fc199aba96e35726d06ad48d8d5a7c89ab1fe4355caaa6a66954d4b4ce9a966c7 q 6 0 48
private def hit5Block57 (q : ℕ) : Bool := packedDemand 0x37cfcd86f8ef8cdecb019bd6d9d37a92226f519b0de4a131bc087b377e8d86efcdf8dde1e89bb147337526dc6ea1ec8dd373b1b9edf737369706e5eb18dc84aa1b907ff37102b66e07e38dc06999b7fe7136faec86df345cdbb0211b72d5d36df6ee6db3d08db60159b6ba4536d6f406da1fccdb26b21b5bdfe36b2caa6d54a60da91689b5144736a04c86d3b4e8da74211b4ab2c368f6fe6cdb228d9b4da1b3457d q 6 0 48
private def hit5Block58 (q : ℕ) : Bool := packedDemand 0x39a52d47344d90e66c0c1ccd23239986367326164e63ede9cc655139634a272c00bce55eca1c958723916240722b9ece448859c8087e38f31e071dc228e3b4761c741df38d440e717da14e28e639c4bd683892cb6711c58ce2366f9c4348e387ced870f27f0e1baa11c2956c384f5a0709ab54e1194e9c210203840212707056ce098251c1260d381fcc8703f508e0618c1c0baa738115c07014144dfaac29beae33 q 6 0 48
private def hit5Block59 (q : ℕ) : Bool := packedDemand 0x3b7f12e76db3b0ed9a5a1d9ff593b2a4d0765344cec9a7c1d8ad593b0db8a761009cebf2e61d7cd603ae7bf475c5944eb6d829d6c6083acd07c758ceccea60409d487423a8325e7505a28e9b8469d2d0fb3a5681a74aa7b8e905b59d20a163a3b77c7424220e812bb9cffe6a39ff2e473f53b8e7bedb1cf4f7b39e641673a6520e71bbd9ce165e39bdea2737a964e6f2821cde2df39ba5c873733a4e6bc179cd6918 q 6 0 48
private def hit5Block60 (q : ℕ) : Bool := packedDemand 0x3e19eee7be27a0f7b52a9ef62db3de99ca7b90c5cf712631edfdb93db37d87b525d4f66efa9ecdca03d91bb67b0da8cf5945c9ea64a03d462387a88814f474741e8c1db3d179c679dda04f37eb09e6d4fb3cc22be797b36cf2b3b41e549f83c843b27900918f1fd661e3ead13c7aba878e0414f16d841e2b0463c486287874134f0ba489e125cc3c06d4077fbd44ef64869deb9f63baf80a775cde8eea1e69dc0e72 q 6 0 48
private def hit5Block61 (q : ℕ) : Bool := packedDemand 0x41884cc82f927105d100a0a3cdf4132dc48265635041835a06daf240d5656816875502bd6420575d0406cd6e80ad1c50152e420214b74034f0a804d2f9001cf91fefc013fda9a07f8b5f8fe76741fcd7eb3f9507c7edcb8cfda18e1fad2643f3db827e63354fcb2e41f8b1843f08c087dd3188fb48641f67ac23ec7eec7d8e640fb039f1f5ccaf3e9a3c67d093c8f9c9f91f37ef53e421087c5e5b8f8b7ee1f1402f q 6 0 48
private def hit5Block62 (q : ℕ) : Bool := packedDemand 0x47cf6988f9993d1e13c4a3af22e470619e8d4257d1a3c2fa346362465fc808c9776d187c5ca304ec245e12668bb889916e13122c0d2645342a08a3ed4d1431afa26f5cc449cd6687981c90f1ca0a1cfb50439e5be8730c610dc6dea1ae0cc4346daa86331790bdfb9217aa7542e995685693b90a7f78a13987a425f0c684bbf61096015a10dddf41f498483df6d507bc5ea0ecec641d92e283ac55906b11520ca8b5 q 6 0 48
private def hit5Block63 (q : ℕ) : Bool := packedDemand 0x291419750bb3109cf8ab538ee93267da394ccea2e9777ef52e391525bc5394a8fc789470931282e9524b214c494f69e91968f5227a8da3fb93d q 6 0 17
private def hit5 (q : ℕ) : Bool := (if q < 18599683 then (if q < 15156452 then (if q < 13760370 then (if q < 13144717 then (if q < 12837877 then (if q < 12697477 then hit5Block0 q else hit5Block1 q) else (if q < 12993684 then hit5Block2 q else hit5Block3 q)) else (if q < 13454634 then (if q < 13294791 then hit5Block4 q else hit5Block5 q) else (if q < 13607674 then hit5Block6 q else hit5Block7 q))) else (if q < 14443701 then (if q < 14101121 then (if q < 13940785 then hit5Block8 q else hit5Block9 q) else (if q < 14273526 then hit5Block10 q else hit5Block11 q)) else (if q < 14782090 then (if q < 14609194 then hit5Block12 q else hit5Block13 q) else (if q < 14957522 then hit5Block14 q else hit5Block15 q)))) else (if q < 16707273 then (if q < 15916904 then (if q < 15508859 then (if q < 15329447 then hit5Block16 q else hit5Block17 q) else (if q < 15724095 then hit5Block18 q else hit5Block19 q)) else (if q < 16275755 then (if q < 16102841 then hit5Block20 q else hit5Block21 q) else (if q < 16505813 then hit5Block22 q else hit5Block23 q))) else (if q < 17640912 then (if q < 17179369 then (if q < 16959880 then hit5Block24 q else hit5Block25 q) else (if q < 17406558 then hit5Block26 q else hit5Block27 q)) else (if q < 18061690 then (if q < 17853236 then hit5Block28 q else hit5Block29 q) else (if q < 18337721 then hit5Block30 q else hit5Block31 q))))) else (if q < 23751119 then (if q < 20803773 then (if q < 19647735 then (if q < 19164838 then (if q < 18876245 then hit5Block32 q else hit5Block33 q) else (if q < 19404998 then hit5Block34 q else hit5Block35 q)) else (if q < 20195253 then (if q < 19928420 then hit5Block36 q else hit5Block37 q) else (if q < 20504278 then hit5Block38 q else hit5Block39 q))) else (if q < 22181599 then (if q < 21498909 then (if q < 21159222 then hit5Block40 q else hit5Block41 q) else (if q < 21848605 then hit5Block42 q else hit5Block43 q)) else (if q < 22920030 then (if q < 22490297 then hit5Block44 q else hit5Block45 q) else (if q < 23366288 then hit5Block46 q else hit5Block47 q)))) else (if q < 27879111 then (if q < 25557925 then (if q < 24526515 then (if q < 24135045 then hit5Block48 q else hit5Block49 q) else (if q < 25076861 then hit5Block50 q else hit5Block51 q)) else (if q < 26582515 then (if q < 26017394 then hit5Block52 q else hit5Block53 q) else (if q < 27279849 then hit5Block54 q else hit5Block55 q))) else (if q < 31198834 then (if q < 29273651 then (if q < 28525949 then hit5Block56 q else hit5Block57 q) else (if q < 30239000 then hit5Block58 q else hit5Block59 q)) else (if q < 34384053 then (if q < 32587823 then hit5Block60 q else hit5Block61 q) else (if q < 37730621 then hit5Block62 q else hit5Block63 q))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 143179369 12541154 hit5) (upCost.drop 0) 5 59193743 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 31) 3 43073943 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 31) 2 29102062 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 30) 3 43073943 0 = false := by
  change scan hit5 (13971881 :: downCost.drop 31) 3 43073943 0 = false
  exact scan_reassemble hit5 13971881 (downCost.drop 31) 3 43073943 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 30) 2 29123981 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 29) 3 43073943 0 = false := by
  change scan hit5 (13949962 :: downCost.drop 30) 3 43073943 0 = false
  exact scan_reassemble hit5 13949962 (downCost.drop 30) 3 43073943 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 29) 2 29136425 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 28) 3 43073943 0 = false := by
  change scan hit5 (13937518 :: downCost.drop 29) 3 43073943 0 = false
  exact scan_reassemble hit5 13937518 (downCost.drop 29) 3 43073943 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 28) 2 29180391 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 27) 3 43073943 0 = false := by
  change scan hit5 (13893552 :: downCost.drop 28) 3 43073943 0 = false
  exact scan_reassemble hit5 13893552 (downCost.drop 28) 3 43073943 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 27) 2 29215842 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 26) 3 43073943 0 = false := by
  change scan hit5 (13858101 :: downCost.drop 27) 3 43073943 0 = false
  exact scan_reassemble hit5 13858101 (downCost.drop 27) 3 43073943 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 26) 2 29279525 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 25) 3 43073943 0 = false := by
  change scan hit5 (13794418 :: downCost.drop 26) 3 43073943 0 = false
  exact scan_reassemble hit5 13794418 (downCost.drop 26) 3 43073943 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 25) 2 29386971 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 24) 3 43073943 0 = false := by
  change scan hit5 (13686972 :: downCost.drop 25) 3 43073943 0 = false
  exact scan_reassemble hit5 13686972 (downCost.drop 25) 3 43073943 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 24) 2 29451684 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 23) 3 43073943 0 = false := by
  change scan hit5 (13622259 :: downCost.drop 24) 3 43073943 0 = false
  exact scan_reassemble hit5 13622259 (downCost.drop 24) 3 43073943 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 23) 2 29487061 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 22) 3 43073943 0 = false := by
  change scan hit5 (13586882 :: downCost.drop 23) 3 43073943 0 = false
  exact scan_reassemble hit5 13586882 (downCost.drop 23) 3 43073943 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 22) 2 29564264 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 21) 3 43073943 0 = false := by
  change scan hit5 (13509679 :: downCost.drop 22) 3 43073943 0 = false
  exact scan_reassemble hit5 13509679 (downCost.drop 22) 3 43073943 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 21) 2 29606258 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 20) 3 43073943 0 = false := by
  change scan hit5 (13467685 :: downCost.drop 21) 3 43073943 0 = false
  exact scan_reassemble hit5 13467685 (downCost.drop 21) 3 43073943 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 20) 2 29697463 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 19) 3 43073943 0 = false := by
  change scan hit5 (13376480 :: downCost.drop 20) 3 43073943 0 = false
  exact scan_reassemble hit5 13376480 (downCost.drop 20) 3 43073943 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 19) 2 30102035 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 18) 3 43073943 0 = false := by
  change scan hit5 (12971908 :: downCost.drop 19) 3 43073943 0 = false
  exact scan_reassemble hit5 12971908 (downCost.drop 19) 3 43073943 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 18) 2 30245182 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 17) 3 43073943 0 = false := by
  change scan hit5 (12828761 :: downCost.drop 18) 3 43073943 0 = false
  exact scan_reassemble hit5 12828761 (downCost.drop 18) 3 43073943 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 17) 2 30485913 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 16) 3 43073943 0 = false := by
  change scan hit5 (12588030 :: downCost.drop 17) 3 43073943 0 = false
  exact scan_reassemble hit5 12588030 (downCost.drop 17) 3 43073943 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 16) 2 30573520 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 15) 3 43073943 0 = false := by
  change scan hit5 (12500423 :: downCost.drop 16) 3 43073943 0 = false
  exact scan_reassemble hit5 12500423 (downCost.drop 16) 3 43073943 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 15) 2 31071784 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 14) 3 43073943 0 = false := by
  change scan hit5 (12002159 :: downCost.drop 15) 3 43073943 0 = false
  exact scan_reassemble hit5 12002159 (downCost.drop 15) 3 43073943 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 14) 2 31184289 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 13) 3 43073943 0 = false := by
  change scan hit5 (11889654 :: downCost.drop 14) 3 43073943 0 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 14) 3 43073943 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 13) 2 31549654 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 12) 3 43073943 0 = false := by
  change scan hit5 (11524289 :: downCost.drop 13) 3 43073943 0 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 13) 3 43073943 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 12) 2 31959398 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 11) 3 43073943 0 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 3 43073943 0 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 3 43073943 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 12) 2 32258917 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 12) 1 21144372 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 11) 2 32258917 10815026 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 32258917 10815026 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 32258917 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 10) 3 43073943 0 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 3 43073943 0 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 3 43073943 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 12) 2 32750370 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 12) 1 21635825 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 11) 2 32750370 10323573 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 32750370 10323573 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 32750370 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 11) 1 21935344 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 10) 2 32750370 10323573 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 32750370 10323573 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 32750370 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 9) 3 43073943 0 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 3 43073943 0 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 3 43073943 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 12) 2 33295706 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 12) 1 22181161 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 11) 2 33295706 9778237 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 33295706 9778237 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 33295706 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 11) 1 22480680 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 10) 2 33295706 9778237 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 33295706 9778237 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 33295706 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 10) 1 22972133 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 9) 2 33295706 9778237 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 33295706 9778237 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 33295706 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 8) 3 43073943 0 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 3 43073943 0 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 3 43073943 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 12) 2 33490112 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 12) 1 22375567 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 11) 2 33490112 9583831 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 33490112 9583831 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 33490112 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 11) 1 22675086 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 10) 2 33490112 9583831 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 33490112 9583831 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 33490112 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 10) 1 23166539 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 9) 2 33490112 9583831 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 33490112 9583831 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 33490112 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 9) 1 23711875 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 8) 2 33490112 9583831 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 33490112 9583831 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 33490112 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 7) 3 43073943 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 3 43073943 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 3 43073943 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 12) 2 34563363 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 12) 1 23448818 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 11) 2 34563363 8510580 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 34563363 8510580 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 34563363 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 11) 1 23748337 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 10) 2 34563363 8510580 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 34563363 8510580 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 34563363 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 10) 1 24239790 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 9) 2 34563363 8510580 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 34563363 8510580 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 34563363 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 9) 1 24785126 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 8) 2 34563363 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 34563363 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 34563363 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 8) 1 24979532 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 7) 2 34563363 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 34563363 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 34563363 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 6) 3 43073943 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 3 43073943 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 3 43073943 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 12) 2 34799299 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 12) 1 23684754 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 11) 2 34799299 8274644 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 34799299 8274644 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 34799299 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 11) 1 23984273 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 10) 2 34799299 8274644 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 34799299 8274644 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 34799299 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 10) 1 24475726 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 9) 2 34799299 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 34799299 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 34799299 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 9) 1 25021062 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 8) 2 34799299 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 34799299 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 34799299 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 8) 1 25215468 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 7) 2 34799299 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 34799299 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 34799299 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 7) 1 26288719 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 6) 2 34799299 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 34799299 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 34799299 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 5) 3 43073943 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 3 43073943 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 3 43073943 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 12) 2 35293676 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 12) 1 24179131 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 11) 2 35293676 7780267 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 35293676 7780267 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 35293676 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 11) 1 24478650 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 10) 2 35293676 7780267 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 35293676 7780267 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 35293676 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 10) 1 24970103 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 9) 2 35293676 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 35293676 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 35293676 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 9) 1 25515439 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 8) 2 35293676 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 35293676 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 35293676 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 8) 1 25709845 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 7) 2 35293676 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 35293676 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 35293676 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 7) 1 26783096 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 6) 2 35293676 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 35293676 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 35293676 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 6) 1 27019032 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 5) 2 35293676 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 35293676 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 35293676 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 4) 3 43073943 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 3 43073943 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 3 43073943 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 12) 2 35552429 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 12) 1 24437884 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 11) 2 35552429 7521514 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 35552429 7521514 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 35552429 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 11) 1 24737403 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 10) 2 35552429 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 35552429 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 35552429 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 10) 1 25228856 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 9) 2 35552429 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 35552429 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 35552429 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 9) 1 25774192 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 8) 2 35552429 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 35552429 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 35552429 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 8) 1 25968598 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 7) 2 35552429 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 35552429 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 35552429 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 7) 1 27041849 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 6) 2 35552429 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 35552429 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 35552429 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 6) 1 27277785 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 5) 2 35552429 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 35552429 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 35552429 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 5) 1 27772162 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 4) 2 35552429 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 35552429 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 35552429 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 3) 3 43073943 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 3 43073943 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 3 43073943 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 12) 2 37276930 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 12) 1 26162385 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 11) 2 37276930 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 37276930 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 37276930 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 11) 1 26461904 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 10) 2 37276930 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 37276930 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 37276930 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 10) 1 26953357 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 9) 2 37276930 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 37276930 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 37276930 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 9) 1 27498693 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 8) 2 37276930 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 37276930 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 37276930 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 8) 1 27693099 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 7) 2 37276930 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 37276930 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 37276930 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 7) 1 28766350 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 6) 2 37276930 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 37276930 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 37276930 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 6) 1 29002286 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 5) 2 37276930 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 37276930 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 37276930 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 5) 1 29496663 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 4) 2 37276930 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 37276930 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 37276930 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan hit5 (downCost.drop 4) 1 29755416 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan hit5 (downCost.drop 3) 2 37276930 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 2 37276930 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 2 37276930 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan hit5 (downCost.drop 2) 3 43073943 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 3) 3 43073943 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 3) 3 43073943 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan hit5 (downCost.drop 12) 2 39322155 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan hit5 (downCost.drop 12) 1 28207610 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan hit5 (downCost.drop 11) 2 39322155 3751788 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 39322155 3751788 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 39322155 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan hit5 (downCost.drop 11) 1 28507129 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan hit5 (downCost.drop 10) 2 39322155 3751788 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 39322155 3751788 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 39322155 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan hit5 (downCost.drop 10) 1 28998582 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan hit5 (downCost.drop 9) 2 39322155 3751788 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 39322155 3751788 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 39322155 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan hit5 (downCost.drop 9) 1 29543918 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan hit5 (downCost.drop 8) 2 39322155 3751788 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 39322155 3751788 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 39322155 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan hit5 (downCost.drop 8) 1 29738324 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan hit5 (downCost.drop 7) 2 39322155 3751788 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 39322155 3751788 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 39322155 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan hit5 (downCost.drop 7) 1 30811575 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan hit5 (downCost.drop 6) 2 39322155 3751788 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 39322155 3751788 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 39322155 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan hit5 (downCost.drop 6) 1 31047511 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan hit5 (downCost.drop 5) 2 39322155 3751788 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 39322155 3751788 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 39322155 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan hit5 (downCost.drop 5) 1 31541888 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan hit5 (downCost.drop 4) 2 39322155 3751788 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 39322155 3751788 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 39322155 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan hit5 (downCost.drop 4) 1 31800641 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan hit5 (downCost.drop 3) 2 39322155 3751788 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 2 39322155 3751788 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 2 39322155 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan hit5 (downCost.drop 3) 1 33525142 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan hit5 (downCost.drop 2) 2 39322155 3751788 = false := by
  change scan hit5 (5797013 :: downCost.drop 3) 2 39322155 3751788 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 3) 2 39322155 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk170 : scan hit5 (downCost.drop 1) 3 43073943 0 = false := by
  change scan hit5 (3751788 :: downCost.drop 2) 3 43073943 0 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 2) 3 43073943 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk171 : scan hit5 (downCost.drop 12) 2 40081590 2992353 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk172 : scan hit5 (downCost.drop 12) 1 28967045 14106898 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk173 : scan hit5 (downCost.drop 11) 2 40081590 2992353 = false := by
  change scan hit5 (11114545 :: downCost.drop 12) 2 40081590 2992353 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 12) 2 40081590 2992353
    (by decide) (by decide) down5Chunk171 down5Chunk172

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk174 : scan hit5 (downCost.drop 11) 1 29266564 13807379 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk175 : scan hit5 (downCost.drop 10) 2 40081590 2992353 = false := by
  change scan hit5 (10815026 :: downCost.drop 11) 2 40081590 2992353 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 11) 2 40081590 2992353
    (by decide) (by decide) down5Chunk173 down5Chunk174

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk176 : scan hit5 (downCost.drop 10) 1 29758017 13315926 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk177 : scan hit5 (downCost.drop 9) 2 40081590 2992353 = false := by
  change scan hit5 (10323573 :: downCost.drop 10) 2 40081590 2992353 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 10) 2 40081590 2992353
    (by decide) (by decide) down5Chunk175 down5Chunk176

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk178 : scan hit5 (downCost.drop 9) 1 30303353 12770590 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk179 : scan hit5 (downCost.drop 8) 2 40081590 2992353 = false := by
  change scan hit5 (9778237 :: downCost.drop 9) 2 40081590 2992353 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 9) 2 40081590 2992353
    (by decide) (by decide) down5Chunk177 down5Chunk178

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk180 : scan hit5 (downCost.drop 8) 1 30497759 12576184 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk181 : scan hit5 (downCost.drop 7) 2 40081590 2992353 = false := by
  change scan hit5 (9583831 :: downCost.drop 8) 2 40081590 2992353 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 8) 2 40081590 2992353
    (by decide) (by decide) down5Chunk179 down5Chunk180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk182 : scan hit5 (downCost.drop 7) 1 31571010 11502933 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk183 : scan hit5 (downCost.drop 6) 2 40081590 2992353 = false := by
  change scan hit5 (8510580 :: downCost.drop 7) 2 40081590 2992353 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 7) 2 40081590 2992353
    (by decide) (by decide) down5Chunk181 down5Chunk182

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk184 : scan hit5 (downCost.drop 6) 1 31806946 11266997 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk185 : scan hit5 (downCost.drop 5) 2 40081590 2992353 = false := by
  change scan hit5 (8274644 :: downCost.drop 6) 2 40081590 2992353 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 6) 2 40081590 2992353
    (by decide) (by decide) down5Chunk183 down5Chunk184

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk186 : scan hit5 (downCost.drop 5) 1 32301323 10772620 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk187 : scan hit5 (downCost.drop 4) 2 40081590 2992353 = false := by
  change scan hit5 (7780267 :: downCost.drop 5) 2 40081590 2992353 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 5) 2 40081590 2992353
    (by decide) (by decide) down5Chunk185 down5Chunk186

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk188 : scan hit5 (downCost.drop 4) 1 32560076 10513867 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk189 : scan hit5 (downCost.drop 3) 2 40081590 2992353 = false := by
  change scan hit5 (7521514 :: downCost.drop 4) 2 40081590 2992353 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 4) 2 40081590 2992353
    (by decide) (by decide) down5Chunk187 down5Chunk188

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk190 : scan hit5 (downCost.drop 3) 1 34284577 8789366 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk191 : scan hit5 (downCost.drop 2) 2 40081590 2992353 = false := by
  change scan hit5 (5797013 :: downCost.drop 3) 2 40081590 2992353 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 3) 2 40081590 2992353
    (by decide) (by decide) down5Chunk189 down5Chunk190

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk192 : scan hit5 (downCost.drop 2) 1 36329802 6744141 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk193 : scan hit5 (downCost.drop 1) 2 40081590 2992353 = false := by
  change scan hit5 (3751788 :: downCost.drop 2) 2 40081590 2992353 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 2) 2 40081590 2992353
    (by decide) (by decide) down5Chunk191 down5Chunk192

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 3 43073943 0 = false := by
  change scan hit5 (2992353 :: downCost.drop 1) 3 43073943 0 = false
  exact scan_reassemble hit5 2992353 (downCost.drop 1) 3 43073943 0
    (by decide) (by decide) down5Chunk170 down5Chunk193

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143179369 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143179369 71734897 3 5 12541154 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := SparseExchangePoints.answer
