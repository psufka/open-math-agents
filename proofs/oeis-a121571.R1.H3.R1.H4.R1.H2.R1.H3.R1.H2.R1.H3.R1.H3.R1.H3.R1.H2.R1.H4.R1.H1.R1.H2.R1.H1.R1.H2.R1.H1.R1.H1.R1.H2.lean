import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [3751788,5797013,7521514,7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 143574455+71339811 := by decide +kernel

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

private def hit5Block0 (q : ℕ) : Bool := packedDemand 0x2104a4041ff33883f6b3907ea9b20fd52241f525483e83c907c65a20f659a41ec0a083d5fa907994920f089841d6628839f77107268220e297c41c3e28838515907091220d3fbc41a7e448342b79066a9920cd41c41984e0832a88906438c20c85a8418f84483014f10601e020bfed6417dd1c82f079905c16020b73cc4163f5c82bf62905615520a803e41426dc827c19104f15a209c55441376c8824d11104950b q 6 0 48
private def hit5Block1 (q : ℕ) : Bool := packedDemand 0x216542042c36ec85832210afbf5215e63e42b9aa085647790abf9b215754642adff885540110a9a8e2152c3e42a03d4853dfe90a63e6214bf4c4287a2085085610a01dc213e67842743a484dfa0909bcbb213373c426398884ba489096a44212b4f24252d88849acd908fd6f211f158423a6548470b8908bc7b2115d54422ae2884531a908a4102113148422505484470d1085d58210b43e4215dc8842a669082a49 q 6 0 48
private def hit5Block2 (q : ℕ) : Bool := packedDemand 0x21df63e43bd734877a2390ede4121d3a1e43a5fe087376a10e516421ca25043933d487247f90e315321c605c438545886d9a490d922c21b2156435ac7c86b07f10d60d221a161c43408e086782310cec06219cfa64339ac48671ee90cce962198230432c68086503590c9cef2191e6443221c4862fdd90c424b218174642f847c85ece290bc4c8217556e42e75ec85c59210b83aa216fed442d9bf885a8dc90b360b q 6 0 48
private def hit5Block3 (q : ℕ) : Bool := packedDemand 0x22602b044bfd2489619d112a6fd225372244a3a448935089126045224afa84494e50891406911f054223dafc4475e0888e4a3911c86b223386c4461ce488b3bd111578c2229204444a5bc8890fa9111a582222b46444540c88868c1110bff221f9d0443cac8886eb5910b4d52208b824409ca4880266910023121ffa3443f8f8087de6990fadbc21f379443e48d487c0d910f5b0621e90e643c739c87856510f088f q 6 0 48
private def hit5Block4 (q : ℕ) : Bool := packedDemand 0x22edee445d54588b8292916cfa322d880a45ae7d08b5ce4116a35822d243e45a43f48b411d9165b2e22c1d2045790308aee59115c7b522b40d045612648abfa091569eb22ac60e45581888aa9861153e0f22a76d4454e3e08a85de914f671229d280453494c8a689711432992282732450391089fb14913cf9e2278ace44ec38889c8a791389d522711de44e18b889b74511352a0226711044cbbd88994ef91329be q 6 0 48
private def hit5Block5 (q : ℕ) : Bool := packedDemand 0x2362fe046c407c8d5be111ab6dc2356104469e0d88d390811a709e234dd32469448c8d272691a4ba82348ca0468a8588d028f11a0007233e75246721248cd887119983d232f64e46576dc8cad0511917382321b6e4642df08c8083118f8ba231921a461c7048c32ce11862f7230a82a4613f888c25f61183d3623073b8460a49c8c074591804fe22ffd2045f1f288be32c117aa5a22f4bde45e4ec88bc5e49176f7b q 6 0 48
private def hit5Block6 (q : ℕ) : Bool := packedDemand 0x23e7ce247cef948f875511f064523e084e47c0fdc8f80c111ef95e23dc61447b506c8f634b91ebbfd23d580447a5c148f48f711e675823cc09047908d88f1ac311e027e23be6e247721508eddd191db3cf23b387247633088eb8bb91d626023aab1a474c7f48e965591d044523a046c47361f88e48bf11c7db2238d9fc4716b048e2b4091c19cd2380b1c47005888df8b391be6fd237148046e1e6c8da5f791b24e2 q 6 0 48
private def hit5Block7 (q : ℕ) : Bool := packedDemand 0x246cd3e48d82909191c312322fb246344a48c37f89181f9922fc79245f78248af494915dc5922b8582454e3e488dec891160a1221178243f21848772d490e152121be92243372e4865a7c90b934121721b242326c484426c907f72920ef7e241d9504834a4090679c120cb1624190e2482ec6c905706120a10724127d4481453c90144c9202779240165247ea75c8fc3c311f822e23f001847dc0448fb2fa11f634f q 6 0 48
private def hit5Block8 (q : ℕ) : Bool := packedDemand 0x24ea6f649d3c30939cf112734ea24e648a49c624c938a6a926db6b24cbb5c49872e8930227925f45424bd3d4497811492e73f925c5a924b7264496d97092d9db925a28224b244a49634b492c5441255bb824a4ba24944c309286dd124e3362498b8c491fd1c9239c59246e28248d22a4919388923076124471b2485a0648f4f4491e6d5923cb36247960c48ecfec91d50c923a091247061848df85091bc5f923769a q 6 0 48
private def hit5Block9 (q : ℕ) : Bool := packedDemand 0x255e4d64abbe5495752012ae91b255a44a4ab380c9565af12a6c36254d3224a92c649515c312a2a6625448184a871bc950b8d12a0e16253fdfe4a7bdc494eeaa129c8572533c364a6732894c17c9296a8d252cc9a4a505789491d912906e425208904a397dc945f75128afd325134184a1a91494319a9285d1d250154c4a015ac93fb2f127e2fd24fc0b049f0b4093df481279f2624f03b849dc3ac93b7bc92760ef q 6 0 48
private def hit5Block10 (q : ℕ) : Bool := packedDemand 0x25e214e4bb988c97707d12ee0ce25d91664baa50497411a12e815825cd8044b99f3c9731ec92e58b825caa464b9045097201312e206725c1ba84b8060096fe3492dd34525b6baa4b6571096bcc392d611b25a4ce64b47448967fb312cfeae259a36a4b2f9e0965da292caa0c25934504b1cc6c96335492c54b725896444b0ea7c9600b012bfbf9257d9c44af7e8895d69a12b972e256abf84ad4394958e1192b01ec q 6 0 48
private def hit5Block11 (q : ℕ) : Bool := packedDemand 0x268340e4cf810499e9c8133cb44266f9e44cde93499b95a9336d7a26696184cd219c99a225933269f2661f804cc1cd4997ae0132d78826539f24ca6950994acf93280a2264f9c84c8653c9906c9931f457263445a4c631f898c26493163dc262a98a4c547e4989e679313bf32626fae4c4b6e0988053930c86f2611bc04c2222c9838c49307070260ae464c1077098039e12fc8fb25f4ade4be4c509790a212f1932 q 6 0 48
private def hit5Block12 (q : ℕ) : Bool := packedDemand 0x272275c4e43db89c5f3d9388521271088a4e1c8a09c2200938408827046a84e043049c011b937db2a26fac644df43749bdc61137696f26ec8104dcc48c9b824a936ff3d26dc6064db4fb09b61f8936be0b26d730e4dae3d09b34cb13657a426ca2544d9383c9b1a0a136044d26b83884d6686c9ac4b3135730126a82464d46f909a831513504d9269d8104d339709a5bbe934aef2268fe8a4d138189a26d893426f9 q 6 0 48
private def hit5Block13 (q : ℕ) : Bool := packedDemand 0x27d94ca4fb1f009f5d3513eb1f927d04644f9cc6c9f2ee793e509e27c56104f759f49ec0af13d75a227acdf24f5335c9e851e13cd5e82793fcc4f244709e345b13c1c3c277ee884efd7bc9de8b793bc7972777e644eee9bc9dd28d13afb23275bb664ea2de09d40a093a7c61274e9204e968409d226493a1b4d273cb304e75a049ce5f4139bd3227370fc4e6d6509ccb009398e87272fd184e5a63c9cb23c13925eb q 6 0 48
private def hit5Block14 (q : ℕ) : Bool := packedDemand 0x2879b8450ee204a1c8ba1432fa72862d3650b74c0a160b414299322850ed8509fa58a13652142686428486ea5089814a110cb14204cf2833846505b170a09a0814129d32824e2a5041e08a081151410008281cbe05035b64a0636f140bc7428108465020fcca03a861406ce8280c60c501505ca01dfc940370128068b85007e30a00cc894016ec27ff0b64ff81109fdae013f3b9f27e3da24fc1f189f728093ee25c q 6 0 48
private def hit5Block15 (q : ℕ) : Bool := packedDemand 0x292c5f25254f88a49f4614927ad2922560522d398a452e7948988f2905bea5208d6ca3d5ac147844b28ed96451da798a3b4ee1475acf28e8b4a51c9d04a3913f1470d2928e072e51b5570a369f5146b7ec28d4b9a5198cc8a30f94945fa4b28b843e516f570a2c09594568c028ab18a5148234a28ed19451c22289fc20513da58a2777c944e0a02895e965126514a23bbe94470a5288b02651078e8a1f599143d96e q 6 0 48
private def hit5Block16 (q : ℕ) : Bool := packedDemand 0x29bdc3e5379a94a6e85794dd07329b98805372128a6dcca14d815c29ad9bc533af64a6700e94cc6e1299383e5322964a640c194c6f912988cc4530920ca60fdb14c0e7d2973e2052e71aca5c0d014b7efb296c0d452d104ca5950114b1cc6296234a52c0bd4a56ce314aba6d2956aac52a1b80a53bfc94a65f3294adb85293ac4a51f7314a39ee29464e8528bf3ca5113c949e331293715a5263fdca4c5511497287 q 6 0 48
private def hit5Block17 (q : ℕ) : Bool := packedDemand 0x2a6ad9e54d12c8a96a60952d1eb2a56fa654ab6d0a9545e15280a32a4d74c548efe4a906ee151fa102a3ae3e5461ce0a89517151256b2a20d3c543a4e8a86c24950d6d72a1a5e85432134a85d6c950a1402a1325c5425138a84218950661f2a066745400550a7fe9c14fee6e29fbf1853f62d0a7e30414fc02229f02f853daeb4a7a9a094f35d129e412053be60ca74e1914e7a6a29cea3053915aca7229f94e0db2 q 6 0 48
private def hit5Block18 (q : ℕ) : Bool := packedDemand 0x2b2ac5c5652824ac9c5f15930592b24346563e9c8ac452e158781f2b0a7d05612160ac241615839832b0213e55fa648abde40957b4102af50e455e1f14abc22495775322ae6a9c55c4bf4ab7763156c9ce2ad90f255a33e4ab426a9564eee2ac8ee8558dde4ab113e1561d652ab9b5a55687f4aa8a49154fe8c2a9f9dc553b75caa64d7154bd5a2a970865523ef0aa4584154519e2a8a0f255073d4a9c6c79537e78 q 6 0 48
private def hit5Block19 (q : ℕ) : Bool := packedDemand 0x2c07694580e998b015a796025692c040a457fcc5caff44a15fd09a2bf711057e0754afb5e795f2a9d2bdf8c457bc310af5ede15e83422bbcd465763f18aebfe595d75612bae578574fcb8ae9d7715d15ff2b9da925733f64ae58a415c6ead2b87dcc56ff3f4adfe2e95bda0c2b7369256e02b4adb85915b5bb52b6acfa56cd640ad960415b0e832b6131656c1b98ad47b515a36272b40882567c56cacf7f4959c8f5 q 6 0 48
private def hit5Block20 (q : ℕ) : Bool := packedDemand 0x2cd686a59a7078b338cd1666ef52cbeef259723e0b2cf1b165839a2cabd7859565a8b29c3e9652ef52ca439a59445c0b2863c16462812c8ba585911444b212cf96413bc2c7fd2458ef210b1a67b16324902c5ebca58a3524b13ef11627b0c2c4adaa588f1c0b0fa84161b6fd2c34fcc5866634b0c53b16178572c27076584a648b078d996098812c124b65823f98b038b71606ec92c0d7e65819a6cb0253096047bc q 6 0 48
private def hit5Block21 (q : ℕ) : Bool := packedDemand 0x2d7b2fa5af5b60b5ea0116bb9ea2d764e05aebf2cb5d56996ba57e2d71ac65acb1fcb582e216ad3de2d525585aa04dcb526a716a3e372d44b965a7ae04b4f5a8969ca642d346ae5a66428b4cb329696ebc2d28f445a3fd3cb46eb8168dacb2d18ed45a302a4b4517e9688c1e2d107265a15560b429f316837e82d032ae59ff400b3c959967421b2ce61cc59c3f24b38093966f0362cdd17859b6304b36963166ce57 q 6 0 48
private def hit5Block22 (q : ℕ) : Bool := packedDemand 0x2e594ae5ca3c2cb9434d17258452e4ada65c8eb54b90e22171ffed2e2e7445c50fd4b890bc17112b62e1d7525c22770b83a4397037652e01f785bff67cb7e5f296fca902df38705be36b8b7b35096f61a92de73205bc924cb7300c96e288c2dc2d525b805fcb7005196de31b2db7ee25b67ec8b6c7e216d8d1f2daa5205b534ecb69a9016d1f0c2d9c0cc5b24684b63efc96c59c22d874d25b00240b5fbfa96be5f4 q 6 0 48
private def hit5Block23 (q : ℕ) : Bool := packedDemand 0x2f3e7b65e73bb0bccd4c179909b2f2d31c5e5a2c8bcb24b17955cc2f278fa5e4b598bc93c0178f7d32f1ea5c5e2ea7cbc5aa51789d2f2f125f25df09e0bbdfe9977a2632eea0505dd380cbb745d176aa482ed291c5da0788bb3f441766dd32eca66e5d90cf0bb1eab1762e3f2ebd28c5d741d4bad9af97508b12ea02325d3f9d0ba6b6597484242e8c2be5d0b87cba145c173f42d2e74f665ce0aecb9c0b3172f200 q 6 0 48
private def hit5Block24 (q : ℕ) : Bool := packedDemand 0x30424ae607c5a8c0f129981ca5d3038aca6070b00c0dda3181ab4b3034aa06068384c08db7180fdfe300e1806015890c0019f17ff4572ffd8665fed930bfd76917f9ed72fe6a165fc3f08bf7aae97ee6462fd1e1c5f99130bf306997e31442fc62185f7dc68bed55017d84532fa91a65f49ed8be805497ce43c2f9b7625f2b010be44c397c7a702f753625eddaa4bda37117b3e7d2f4f4dc5e8e948bd15d497a008c q 6 0 48
private def hit5Block25 (q : ℕ) : Bool := packedDemand 0x31332a66244abcc47499988d32d31161c462247ecc447e298868b8310c7806211940c41a18988251a30fe32c61caa8cc381cb186f72430dce5261b7ae0c35778986a68c30d439261a31d0c33eae98654a730c9ea4618dcdcc313d4986008f30bc4fa6164ee0c2bccb1855bea30a79006140a9cc27405984bddb30939dc611d784c2174b183fb08307ed9060f4764c1b53e9832a873064fc460c29c8c15c1b982187d q 6 0 48
private def hit5Block26 (q : ℕ) : Bool := packedDemand 0x32524ba649ae94c93356991c19e323796c646ed10c8dbb09919f463231f7064551b0c870d299085e9320a47e6414068c801be18f96a531f013e63df20cc7af6b98f47f831e8aa663cfdb4c7982b18f0fc031e015263b4a30c75a8e18dc48a31b19fa63597c0c696ba18d2acf31a1abe6321348c641be98c462c317ca8062ef8ccc5ae3318b1e5b316320c62c27bcc5807598a90f03148c186283068c4fb8e989b1bf q 6 0 48
private def hit5Block27 (q : ℕ) : Bool := packedDemand 0x33a535a6743c44ce7f8b19cea193395a886725528cdf6fc19bba4e336352866b9248cd6ae419ab0073355ac466aad4ccd446b19a3a9b33284e8664cd74cc81cb198f50c3319bfe66283b8cbfd20197f76a32fa66665eb8eccb99ad996b49932d0cd46583ae4cafc7f995e65332b5c36656871cca866e194fe33328f180651b488ca247c9943b3c3281e0e64fe828c9ce201938d29326184864bf0a4c9739619292b2 q 6 0 48
private def hit5Block28 (q : ℕ) : Bool := packedDemand 0x34eac0e69c47f8d358189a68f1434cd00e6984d88d2f8729a5a22034b18346952ba0d2a4219a51896349bc0e68e4c1cd1b1279a35f793468ac268ced08d19b251a29b6a3443950687f4b4d0fd2b9a1d620342ed90685d14cd0aaed9a136483425d9c6849cc4d090ee1a109c1340cc846804698d0078519fe94033fc19e67f54c4cfdd4a99fb10833e0240679eeb4cf3a1999e643833cbc7a6796738cf1e8399dfa6c q 6 0 48
private def hit5Block29 (q : ℕ) : Bool := packedDemand 0x36160a46c20294d8230b1afb6b035f1e0e6bd2d28d78dc19af0cf935df62c6bb97b0d7707a1aea3de35ce8626b594f0d6b1331ad3e2f35a726e6b2795cd647a01ac89eb358e3a06b043b0d5ff201abe943356f36a6ad6320d598dd9ab24c935645486a9f5dcd534979aa532935423ee6a78ef0d4e3261a9a516351fe326a278b4d43f4d1a87720350ce4a6a172ecd40aa99a7fd5934fa94669edcccd3cc511a7575c q 6 0 48
private def hit5Block30 (q : ℕ) : Bool := packedDemand 0x378e7046f18e1cde15a79bc08d2377f3766eee834dd947e1bb1ebf375ee2c6ebd7d0dd5de51bab35937507246e9240cdca71b9b8a6e5370ee3c6e0d254dbc75a9b7664f36e83866dcfc78db466c1b6012d36bda3c6d7b0c0dade419b50d2536918406d20190da33941b3e6a93675ad46cdcde0d981031b300b1364f41a6c86100d902f29b1f723363a02c6c71724d8ac7a1b1260f361e8526c31fd0d85c6e9b0b2f7 q 6 0 48
private def hit5Block31 (q : ℕ) : Bool := packedDemand 0x393e4487273680e4bb341c9482d392557a72247e8e418169c80f1038fd00671f8c2ce3eedb1c7db9138f972c71f166ce3b8709c761ca38e443871c3058e368651c6cae438d779a71a442ce33b379c65e0338a2606713e384e25b231c3512438553a470a9cb4e144de9c201303832344705a4f0e0b0cf1c13a9138135726ffbcdcdf8abc9beb61a37d1e1a6f9a854df32c89be2d4037bc03c6f70ab8deb6fa1bc8e1e q 6 0 48
private def hit5Block32 (q : ℕ) : Bool := packedDemand 0x3bb9d0c775e6dcee69dd1dca8f83b8778c76f23fcedb6a19db1e7e3b45ea4767a00cec60df9d8b2a83aee96e75db0b0eb9e3f9d607243abe2927559678ea96b31d3f80b3a6963474d1714e996d51d2a60b3a4ccee748e364e8ef3f1d1c6123a26d587443c0ce869db9d0beba3a0c1e0740b194e75c999ce7ff439c23c27383cf0e6b49f9ccc9ad399597e7328a80e6020e9cc02c8397a8e072a24e8e50f149c9f71c q 6 0 48
private def hit5Block33 (q : ℕ) : Bool := packedDemand 0x3e47d6c7c51450f844bd1f073743e070507c0c908f7fff81efc5613dd952a7b87690f6c6521ed77a73d8126c7adc880f5b4471eb38e13d590527a60a68f4b1839e95b8d3d28b2e7a0ef24f40ebc1e7f66b3cf293c79d089cf36b539e6d5523cd0d1a798bd54f290b59e45d523c8539c7906adcf170cd1e2ba8d3c56b2a785bcccf07b099e0cdad3c0142277f9634efb00d1df42aa3bc3516777ebe0eef9bf1dde383 q 6 0 48
private def hit5Block34 (q : ℕ) : Bool := packedDemand 0x4228aba83e7681077bd1a0d912c419e22a833a229065c6ea0ad6914133ae8825d99d04b8b7a08c7784118446822a82103ad6e206a16740c7630817753902cd59a0435914071f2880e38fd01148ea00d3a440147ba7fe6a1cffb9bd1ff6e823fabed27f2b48cfe4f3d1fc0d693f7406e7ecb5c0fd19521f8f4b33f19b047e098c0fb72cd1f6d09d3ed41e07d5ae54fa9de71f4cb163e7cce67ce161cf9af3d1f2aa36 q 6 0 48
private def hit5Block35 (q : ℕ) : Bool := packedDemand 0x4ffa4749b76d7d35eaec261d2eb4c0db9295f61bd2b356e255bdeb49ceddc92eebf9252aee24519fe488e8029014bbd1f76e6a39b1ef470e7fc8e17c051b101da34eae046453028bc0845173888a2e5c14459ede48b15a351578b5a2a477445203ca8a36b6113dd8a22605d8447340488bd015112e08a20ee7e43dbeca86164910c18f9a16f40242dd72285aef290ac337a14d97e4285f0e84b144108dc12211a327 q 6 0 48
private def hit5Block36 (q : ℕ) : Bool := packedDemand 0x28b3a49 q 6 0 1
private def hit5 (q : ℕ) : Bool := (if q < 22249080 then (if q < 19357935 then (if q < 18033086 then (if q < 17511947 then (if q < 17312329 then hit5Block0 q else hit5Block1 q) else (if q < 17762447 then hit5Block2 q else hit5Block3 q)) else (if q < 18556130 then (if q < 18313083 then hit5Block4 q else hit5Block5 q) else (if q < 18834255 then hit5Block6 q else (if q < 19101338 then hit5Block7 q else hit5Block8 q)))) else (if q < 20522475 then (if q < 19863858 then (if q < 19595756 then hit5Block9 q else hit5Block10 q) else (if q < 20195065 then hit5Block11 q else hit5Block12 q)) else (if q < 21223790 then (if q < 20898396 then hit5Block13 q else hit5Block14 q) else (if q < 21590663 then hit5Block15 q else (if q < 21892530 then hit5Block16 q else hit5Block17 q))))) else (if q < 26383026 then (if q < 23848436 then (if q < 23087036 then (if q < 22661365 then hit5Block18 q else hit5Block19 q) else (if q < 23514711 then hit5Block20 q else hit5Block21 q)) else (if q < 24772748 then (if q < 24310272 then hit5Block22 q else hit5Block23 q) else (if q < 25303165 then hit5Block24 q else (if q < 25801151 then hit5Block25 q else hit5Block26 q)))) else (if q < 30013212 then (if q < 27744092 then (if q < 27130476 then hit5Block27 q else hit5Block28 q) else (if q < 28357367 then hit5Block29 q else (if q < 29134366 then hit5Block30 q else hit5Block31 q))) else (if q < 32680502 then (if q < 31318915 then hit5Block32 q else hit5Block33 q) else (if q < 34710311 then hit5Block34 q else (if q < 42678857 then hit5Block35 q else hit5Block36 q))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 143574455 17070315 hit5) (upCost.drop 0) 5 54269496 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 30) 3 42678857 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 30) 2 28706976 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 29) 3 42678857 0 = false := by
  change scan hit5 (13971881 :: downCost.drop 30) 3 42678857 0 = false
  exact scan_reassemble hit5 13971881 (downCost.drop 30) 3 42678857 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 29) 2 28728895 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 28) 3 42678857 0 = false := by
  change scan hit5 (13949962 :: downCost.drop 29) 3 42678857 0 = false
  exact scan_reassemble hit5 13949962 (downCost.drop 29) 3 42678857 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 28) 2 28741339 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 27) 3 42678857 0 = false := by
  change scan hit5 (13937518 :: downCost.drop 28) 3 42678857 0 = false
  exact scan_reassemble hit5 13937518 (downCost.drop 28) 3 42678857 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 27) 2 28785305 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 26) 3 42678857 0 = false := by
  change scan hit5 (13893552 :: downCost.drop 27) 3 42678857 0 = false
  exact scan_reassemble hit5 13893552 (downCost.drop 27) 3 42678857 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 26) 2 28820756 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 25) 3 42678857 0 = false := by
  change scan hit5 (13858101 :: downCost.drop 26) 3 42678857 0 = false
  exact scan_reassemble hit5 13858101 (downCost.drop 26) 3 42678857 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 25) 2 28884439 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 24) 3 42678857 0 = false := by
  change scan hit5 (13794418 :: downCost.drop 25) 3 42678857 0 = false
  exact scan_reassemble hit5 13794418 (downCost.drop 25) 3 42678857 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 24) 2 28991885 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 23) 3 42678857 0 = false := by
  change scan hit5 (13686972 :: downCost.drop 24) 3 42678857 0 = false
  exact scan_reassemble hit5 13686972 (downCost.drop 24) 3 42678857 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 23) 2 29056598 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 22) 3 42678857 0 = false := by
  change scan hit5 (13622259 :: downCost.drop 23) 3 42678857 0 = false
  exact scan_reassemble hit5 13622259 (downCost.drop 23) 3 42678857 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 22) 2 29091975 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 21) 3 42678857 0 = false := by
  change scan hit5 (13586882 :: downCost.drop 22) 3 42678857 0 = false
  exact scan_reassemble hit5 13586882 (downCost.drop 22) 3 42678857 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 21) 2 29169178 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 20) 3 42678857 0 = false := by
  change scan hit5 (13509679 :: downCost.drop 21) 3 42678857 0 = false
  exact scan_reassemble hit5 13509679 (downCost.drop 21) 3 42678857 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 20) 2 29211172 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 19) 3 42678857 0 = false := by
  change scan hit5 (13467685 :: downCost.drop 20) 3 42678857 0 = false
  exact scan_reassemble hit5 13467685 (downCost.drop 20) 3 42678857 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 19) 2 29302377 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 18) 3 42678857 0 = false := by
  change scan hit5 (13376480 :: downCost.drop 19) 3 42678857 0 = false
  exact scan_reassemble hit5 13376480 (downCost.drop 19) 3 42678857 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 18) 2 29706949 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 17) 3 42678857 0 = false := by
  change scan hit5 (12971908 :: downCost.drop 18) 3 42678857 0 = false
  exact scan_reassemble hit5 12971908 (downCost.drop 18) 3 42678857 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 17) 2 29850096 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 16) 3 42678857 0 = false := by
  change scan hit5 (12828761 :: downCost.drop 17) 3 42678857 0 = false
  exact scan_reassemble hit5 12828761 (downCost.drop 17) 3 42678857 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 16) 2 30090827 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 15) 3 42678857 0 = false := by
  change scan hit5 (12588030 :: downCost.drop 16) 3 42678857 0 = false
  exact scan_reassemble hit5 12588030 (downCost.drop 16) 3 42678857 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 15) 2 30178434 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 14) 3 42678857 0 = false := by
  change scan hit5 (12500423 :: downCost.drop 15) 3 42678857 0 = false
  exact scan_reassemble hit5 12500423 (downCost.drop 15) 3 42678857 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 14) 2 30676698 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 13) 3 42678857 0 = false := by
  change scan hit5 (12002159 :: downCost.drop 14) 3 42678857 0 = false
  exact scan_reassemble hit5 12002159 (downCost.drop 14) 3 42678857 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 13) 2 30789203 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 12) 3 42678857 0 = false := by
  change scan hit5 (11889654 :: downCost.drop 13) 3 42678857 0 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 13) 3 42678857 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 12) 2 31154568 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 11) 3 42678857 0 = false := by
  change scan hit5 (11524289 :: downCost.drop 12) 3 42678857 0 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 12) 3 42678857 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 11) 2 31564312 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 10) 3 42678857 0 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 3 42678857 0 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 3 42678857 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 11) 2 31863831 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 11) 1 20749286 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 10) 2 31863831 10815026 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 31863831 10815026 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 31863831 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 9) 3 42678857 0 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 3 42678857 0 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 3 42678857 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 11) 2 32355284 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 11) 1 21240739 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 10) 2 32355284 10323573 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 32355284 10323573 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 32355284 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 10) 1 21540258 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 9) 2 32355284 10323573 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 32355284 10323573 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 32355284 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 8) 3 42678857 0 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 3 42678857 0 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 3 42678857 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 11) 2 32900620 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 11) 1 21786075 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 10) 2 32900620 9778237 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 32900620 9778237 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 32900620 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 10) 1 22085594 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 9) 2 32900620 9778237 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 32900620 9778237 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 32900620 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 9) 1 22577047 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 8) 2 32900620 9778237 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 32900620 9778237 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 32900620 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 7) 3 42678857 0 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 3 42678857 0 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 3 42678857 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 11) 2 33095026 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 11) 1 21980481 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 10) 2 33095026 9583831 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 33095026 9583831 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 33095026 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 10) 1 22280000 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 9) 2 33095026 9583831 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 33095026 9583831 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 33095026 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 9) 1 22771453 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 8) 2 33095026 9583831 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 33095026 9583831 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 33095026 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 8) 1 23316789 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 7) 2 33095026 9583831 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 33095026 9583831 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 33095026 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 6) 3 42678857 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 3 42678857 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 3 42678857 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 11) 2 34168277 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 11) 1 23053732 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 10) 2 34168277 8510580 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 34168277 8510580 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 34168277 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 10) 1 23353251 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 9) 2 34168277 8510580 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 34168277 8510580 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 34168277 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 9) 1 23844704 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 8) 2 34168277 8510580 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 34168277 8510580 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 34168277 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 8) 1 24390040 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 7) 2 34168277 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 34168277 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 34168277 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 7) 1 24584446 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 6) 2 34168277 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 34168277 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 34168277 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 5) 3 42678857 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 42678857 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 42678857 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 11) 2 34404213 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 11) 1 23289668 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 10) 2 34404213 8274644 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 34404213 8274644 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 34404213 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 10) 1 23589187 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 9) 2 34404213 8274644 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 34404213 8274644 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 34404213 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 9) 1 24080640 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 8) 2 34404213 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 34404213 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 34404213 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 8) 1 24625976 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 7) 2 34404213 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 34404213 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 34404213 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 7) 1 24820382 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 6) 2 34404213 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 34404213 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 34404213 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 6) 1 25893633 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 5) 2 34404213 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 34404213 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 34404213 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 4) 3 42678857 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 42678857 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 42678857 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 11) 2 34898590 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 11) 1 23784045 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 10) 2 34898590 7780267 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 34898590 7780267 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 34898590 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 10) 1 24083564 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 9) 2 34898590 7780267 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 34898590 7780267 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 34898590 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 9) 1 24575017 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 8) 2 34898590 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 34898590 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 34898590 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 8) 1 25120353 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 7) 2 34898590 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 34898590 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 34898590 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 7) 1 25314759 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 6) 2 34898590 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 34898590 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 34898590 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 6) 1 26388010 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 5) 2 34898590 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 34898590 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 34898590 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 5) 1 26623946 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 4) 2 34898590 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 34898590 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 34898590 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 3) 3 42678857 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 42678857 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 42678857 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 11) 2 35157343 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 11) 1 24042798 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 10) 2 35157343 7521514 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 35157343 7521514 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 35157343 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 10) 1 24342317 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 9) 2 35157343 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 35157343 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 35157343 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 9) 1 24833770 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 8) 2 35157343 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 35157343 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 35157343 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 8) 1 25379106 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 7) 2 35157343 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 35157343 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 35157343 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 7) 1 25573512 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 6) 2 35157343 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 35157343 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 35157343 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 6) 1 26646763 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 5) 2 35157343 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 35157343 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 35157343 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 5) 1 26882699 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 4) 2 35157343 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 35157343 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 35157343 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 4) 1 27377076 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 3) 2 35157343 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 35157343 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 35157343 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 2) 3 42678857 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 3 42678857 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 3 42678857 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 11) 2 36881844 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 11) 1 25767299 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 10) 2 36881844 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 36881844 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 36881844 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 10) 1 26066818 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 9) 2 36881844 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 36881844 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 36881844 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 9) 1 26558271 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 8) 2 36881844 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 36881844 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 36881844 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 8) 1 27103607 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 7) 2 36881844 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 36881844 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 36881844 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 7) 1 27298013 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 6) 2 36881844 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 36881844 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 36881844 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 6) 1 28371264 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 5) 2 36881844 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 36881844 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 36881844 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 5) 1 28607200 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 4) 2 36881844 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 36881844 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 36881844 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 4) 1 29101577 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 3) 2 36881844 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 36881844 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 36881844 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan hit5 (downCost.drop 3) 1 29360330 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan hit5 (downCost.drop 2) 2 36881844 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 2 36881844 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 2 36881844 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan hit5 (downCost.drop 1) 3 42678857 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 3 42678857 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 3 42678857 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan hit5 (downCost.drop 11) 2 38927069 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan hit5 (downCost.drop 11) 1 27812524 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan hit5 (downCost.drop 10) 2 38927069 3751788 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 38927069 3751788 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 38927069 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan hit5 (downCost.drop 10) 1 28112043 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan hit5 (downCost.drop 9) 2 38927069 3751788 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 38927069 3751788 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 38927069 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan hit5 (downCost.drop 9) 1 28603496 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan hit5 (downCost.drop 8) 2 38927069 3751788 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 38927069 3751788 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 38927069 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan hit5 (downCost.drop 8) 1 29148832 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan hit5 (downCost.drop 7) 2 38927069 3751788 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 38927069 3751788 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 38927069 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan hit5 (downCost.drop 7) 1 29343238 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan hit5 (downCost.drop 6) 2 38927069 3751788 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 38927069 3751788 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 38927069 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan hit5 (downCost.drop 6) 1 30416489 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan hit5 (downCost.drop 5) 2 38927069 3751788 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 38927069 3751788 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 38927069 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan hit5 (downCost.drop 5) 1 30652425 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan hit5 (downCost.drop 4) 2 38927069 3751788 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 38927069 3751788 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 38927069 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan hit5 (downCost.drop 4) 1 31146802 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan hit5 (downCost.drop 3) 2 38927069 3751788 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 38927069 3751788 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 38927069 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan hit5 (downCost.drop 3) 1 31405555 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan hit5 (downCost.drop 2) 2 38927069 3751788 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 2 38927069 3751788 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 2 38927069 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan hit5 (downCost.drop 2) 1 33130056 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan hit5 (downCost.drop 1) 2 38927069 3751788 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 2 38927069 3751788 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 2 38927069 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 3 42678857 0 = false := by
  change scan hit5 (3751788 :: downCost.drop 1) 3 42678857 0 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 1) 3 42678857 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143574455 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143574455 71339811 3 5 17070315 28660954 downCost upCost queries hit5 downOrder upOrder qBound
  · exact floor ([3751788,5797013,7521514] : List ℕ).toFinset downCost.toFinset 3 7521514 17070315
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
