import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private theorem qBound : ∀ q ∈ queries, q ≤ 143113647+71800619 := by decide +kernel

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

private def hit5Block0 (q : ℕ) : Bool := packedDemand 0x20f7a3241e7ea483c08c10764c120e9adc41d2ac0839cff907279920e474641c4ea083837b906feab20d999a41b07588356da106a9dc20d4f1c41a420c8343509067bce20cd1d04197e50832d03106507d20c864e4190208831d4e106361820c6b0a4182bbc8301ef906028a20bfb8e4179a3082ecad905cdbb20b614a4164cd482af9d10505f7209dfec4135650826474904bfe52097f7241275a08240b51047c15 q 6 0 48
private def hit5Block1 (q : ℕ) : Bool := packedDemand 0x216435642c794c858d1890b0a36215e04442b1c74855c3210aa010215363042a5718853bda10a7694214be44429691085251290a26382140ea6427f74884f890909ecee213d1f04274ec484e793909b50f2131b1842588a484a9a11095312212644a42456c884858c108bccd2116ce6422ac1c84513e108903f21117fe4221214843a4510872cf210a33242114c4841d861082f2b21016be4202af883e588107bfbe q 6 0 48
private def hit5Block2 (q : ℕ) : Bool := packedDemand 0x21d9cc443aeb54875c1810eb3fd21d42a243a31508730c910e46f621c5d144387318870bc910e123321c22344369f9886d3cc90d8d7721ae542435c85886b4a010d5d1921a97284352b7086a30c90d0aa621a13d04341dcc867fa790ce8fb21992d043307b8864bef90c86cd218d2ba431209c8608df90c003a217f2c442faac885f2dd10ba22a2173a2642ddda085b9f790b6851216885042d04f8859de190b366e q 6 0 48
private def hit5Block3 (q : ℕ) : Bool := packedDemand 0x2238f464470aac88e003111b00a223452c446789c88c47e9118405222d7dc4459eb888934811118b422213c8443ed10886c78910c74922189864428e98884b351107c99220e4984418a048829b51103da32200aee44002d087f8ce90fe97921f890643edac887d9c910fae3d21f583043e82b087ce0e90f962221ecac043d889c87afbd10f5cd521e64a243cb4a087826b10ef56f21de54643bca64876e4e90ed881 q 6 0 48
private def hit5Block4 (q : ℕ) : Bool := packedDemand 0x22ab2d845564c08aaa7e915510722a72b6454e0d88a8e8f114bb51229346845262cc8a39939146906228d1b44504c588a0520113f84e227e81c44fbf6c89f75c913ebe5227ad3c44f248089dcd4113a87322749ee44e5ce889c83c91367c322694a644c4eac897493912e1cd22599a044acafc8952c1912932c225176444a1dc889378311259c12247c26448c860890ae19120e4c22407fa447ec9c88f758111d0f7 q 6 0 48
private def hit5Block5 (q : ℕ) : Bool := packedDemand 0x232d09a4657f708cadce1193015231f0b8463d6188c6fc5118d14f231a0e646290f88c47a09186f82230bf2846144288c18bb91829fd23044c046076ac8c0e859181520230280e46013c08bfd5d117e57322f79ba45d37248b97989170cd522e147245c14888b75f4116c4db22d6b8845a8f488b4d1e91689ba22cc61c45941ec8b127791612d222c212e4580c9c8afeea915fc4f22bcc92456945c8ad00011576dc q 6 0 48
private def hit5Block6 (q : ℕ) : Bool := packedDemand 0x23b56c0476689c8ecc8291d8a4323ac66c4745a608e760a11ce4ba2399f7a472a1c08e465091c8749238e3e6471ac3c8e343511c5b142388c2e4710dc88e208011c13c5237fcf246fc5208ded2d91bd936236754246c6e848d8b2611afe31235af4c46b35bc8d5c7511a995723523ba46a43dc8d471b11a7692234b55046902408d1b7f11a31e7234638c46825808d03a8919cb422335e0a4668e648ccb4c9197219 q 6 0 48
private def hit5Block7 (q : ℕ) : Bool := packedDemand 0x242f14c485da8490ac959215655242a760485396090990f1210d26242101e483eec4906828920b916241408a4820cbc9032df92062122403e8048056fc9009c2120090e240018447f44548fbce491f6da423ed5fe47d70748fabf511f53f423e8a7c47d07908f989791f169323e1a0c47c1a608f67e911ece6023d64c447ab7dc8f4ddd11e93d123cef06479dde88f2e8f11e0d2d23baf5647730348ee0fe11dc1d0 q 6 0 48
private def hit5Block8 (q : ℕ) : Bool := packedDemand 0x24c02cc497ac4892ee11925ce9f24b880a496d02892cf8692599f624adec0495a14092a51f1253d8e24a150c493ede492682e124c3ab24977ae4929104924a65124797f248d4d04917654921d0292434b3248189a49028f891f04312399862470b7448dd41891b1649235e8924643aa48c36589184b5122f96f245de0a48a49209147d192253f724459d44887fe0910c13921bfca2437dc8486e22890c01f1217a18 q 6 0 48
private def hit5Block9 (q : ℕ) : Bool := packedDemand 0x25409024a80f2494e296929c39325380c04a6bc9c949fdd129341c25233004a4045094725e928caac2518d344a28e7c944f539287a70250f4464a084f8940c5192806ed24fef0c49fd2c093ed4c127d74024fa63c49f41e493e191927b61424f521e49e6fc893acab92730a124e5f0249c4cc49358ef9268f8e24d146c49a2050933c0c9266dfc24cd6ae49919e49321f692616b224c1c9a49830bc9305ff926098a q 6 0 48
private def hit5Block10 (q : ℕ) : Bool := packedDemand 0x25bc6e64b596d896926112d0c57259f8b84b3c7c896742692cd6872599b624b304e8965f3212cbbbf25955144b268b4964a9a92c9290258c7804b0b764960d8a12c15c2257d67c4af373895c3a792b7b93256ec604adc47495b67512b68f42569e464acd42c956dec92ad5b3255a67c4ab4c38955e0192ab22125551324aa2c5095430e12a80c7254fd444a9ba9c95345612a2b8e25456064a888b4950b0312a0bfb q 6 0 48
private def hit5Block11 (q : ℕ) : Bool := packedDemand 0x262e87c4c5c66498a990931338e26264dc4c4b05098923b9311f222622c3c4c41c1c987bbc930e55c261a0be4c2988c9852691308b01260e52a4c1b9549824b31302bba2601dd84c0314097f6ff92fc6f225f6fb64be885097b92692f6b3d25eca4a4bc4ab89786b992efe6625dd60a4bba18097656c12ec69825d4e5c4ba2790973c7992e778125cd1ee4b96e0c972b8a12e41ea25c79e44b8e93497104d92e1cdd q 6 0 48
private def hit5Block12 (q : ℕ) : Bool := packedDemand 0x26b12c04d5d0289ab7eb9356be126ac1804d574ac9aa48e135482e26a50de4d457709a84c41350471269b69a4d2f7749a4ee6134818f268d2464d0b9ec9a128d134076e2680d6c4cf66f499e340133c34d26764284ce88c099bd919336eb1266b97e4cd4ca899a153933096826608024cbd3a89973d5132b53c2653e6c4c97810992c76932242b26413e84c7e9cc98fbce931f248263e2464c768b498eb05931d366 q 6 0 48
private def hit5Block13 (q : ℕ) : Bool := packedDemand 0x274eb044e94c509d283793a4c532745d4e4e85f209d079e939fdc8273bf204e694049cd12e1399da727311544e613b09c90ab939159b271f8be4e2a8d49c4a431388cd1270d7c84e173349c2d0093844d727087f64e0ff7c9c1ae013808af26fa0ee4de57a09bc849937799126ef0f04dd7cac9ba4f21370f4426da2064dab5dc9b4d8e136294c26c42744d862bc9af715935e90226bd1ac4d742ec9ad8a49358a3c q 6 0 48
private def hit5Block14 (q : ℕ) : Bool := packedDemand 0x27e91204fcad709f8c6493f0a3f27dc6644fb78e89f6c7293ec0ca27ce2ee4f9b0409f1c9593e0c9d27c0e8a4f7ac2c9eedfa13dcbf927b8c264f7063c9ee07e13d719e27abf584f564c89eab0b93d3c1c27a18aa4f327309e511193c916e278f6124f124ac9e11f613c0e3227819c24efd0409deb3213bbf852776df44ee1d349dab0713b55b92765e024ec883c9d742493adb98275a6984ea13e89d412a93a7abd q 6 0 48
private def hit5Block15 (q : ℕ) : Bool := packedDemand 0x28ab14c514cc40a26f429448966288fb54511bc04a22a6f9441244287bbe050e9fb8a1cc9214370be286488850bfd30a17efb942d9772859f3e50b1ce8a1613b942ad22284065650796eca0c9c0141894928308d2505f260a0b10c1414cd128246aa503b680a06f44940d3f02818a745030218a05ece1409e092812d1e5021a50a038cb9406c802805be65006ed8a00bbb13fc68327f1a524fe31349fbd1813f4c09 q 6 0 48
private def hit5Block16 (q : ℕ) : Bool := packedDemand 0x29342745263dd0a4c34f14974ac292e0d85252df4a49706949299e29219ae52290aca43a321483c1829063b6520bc74a407c51480a32290102051fb7e0a3ef70947cee628f88f851e30aca3c5fd9477d1428ee9e051dac38a3ae0f947440128e7e1251cf190a393ca147219928e3de851c018ca37426146bdc828c874e5189b64a307e7145ed0928bd4c851749b4a2e7e4145c27228b740251628e8a2bd9194565d7 q 6 0 48
private def hit5Block17 (q : ℕ) : Bool := packedDemand 0x29f412e53cd7f4a795b194eb36029d18a6539d2e8a738f714e71e429cc5ae53936b4a717a494e2a8629c2a625382e7ca6eeb214ddbf229b7fe8536b754a6b59d14d273129a04a6533289ca662b214c8933298e1905318334a6144a94c25ab29848545301860a5ff4f14bf701297d15052edd4ca5d0a694b7f85296f15a52d806ca5932114af33a295c2ec52b5728a5604494a997c2946f5e5287a8ca4f29c149c970 q 6 0 48
private def hit5Block18 (q : ℕ) : Bool := packedDemand 0x2a912c8551d398a9f9f0953e8252a79dd254e909ca9c930953898b2a6ef3254d39a8a9964595327be2a62d0a54a9c60a9523995289a82a50e06549a1c8a9260d952320a2a4499c54866b4a9057e951e1ce2a384ea546f578a8c77415180012a2dbf65457b90a8ab5c95146ee2a283ec544e9f0a89beb9512a812a1d67254302d4a84bff95092aa2a0f51e541ac04a82df515046942a05f6a5406ae0a7de7714fadd7 q 6 0 48
private def hit5Block19 (q : ℕ) : Bool := packedDemand 0x2b31156565ceb8aca20095915e42b204305637c9cac47a015832362b05ae65603a98abf8a1157e0512afbdbe55f6bf0abe82a957c2e12af529055e84d8abce2b1578c392aedc4e55ced08ab84ae15705402adecec55b9e50ab705e156ce102ad905455a2610ab39da9565b492ac7bb2558a260ab00c5955a43a2ab04e4555f480aaa6b99554d472aa2b74553d89caa7756954d8b72a9b0f65535120aa6829154c19c q 6 0 48
private def hit5Block20 (q : ℕ) : Bool := packedDemand 0x2bf004e57d6fc0afa83015f50342be831657c629caf78cd15ec4892bd783057ac1e8af47e695e8c512bcfa74578f558af0d8295df6ce2bba3ac5774204aeca8095d8cdd2baadec5753df0ae9fc095d2a842ba4ada57356d4ae550295c1c9a2b80d2857013d8adfaef95bd1b62b78ac456f012cadcbe215b93102b6b34c56d6204ad927e95a95972b50d005697b5cad265d159dcc92b3b3e6566ff6cacdade159b0c4 q 6 0 48
private def hit5Block21 (q : ℕ) : Bool := packedDemand 0x2cdb14459b0240b344ee96673d72cc654a59811a8b2fc66165c5c42cb1694593baacb24be716487d32c8fad2591eb10b2239b16442f62c83c0e58fd544b1ebf0963b9502c6ed6a58d1bb8b1828296304652c5c42858a8d44b1445a96278ba2c4c77a5897a14b11ecc16234102c42d16588464cb1077716197722c27c5e5843124b07cb1960f7f12c1a1fa58178d8b0290896040c62c070c2580a6acb0013d15f9264 q 6 0 48
private def hit5Block22 (q : ℕ) : Bool := packedDemand 0x2d917445b19b10b630b916c40852d86dfa5b0a754b60cbc16c14802d6d5125ad94d0b5a68c96b2da72d637885ac1a68b5624616a54fe2d459305a7f7b4b4caa896985ea2d306285a57b74b4a23c168fd102d17e0a5a2bfb8b450ca968927e2d100be5a1010cb418cd167f9bb2cf411259e698cb3cbf716779762ceeda259dcfecb3b75196752692ce9f8859d0d48b3a13716733572ce5ae259ca168b37d8f966f09c q 6 0 48
private def hit5Block23 (q : ℕ) : Bool := packedDemand 0x2e55b0c5ca55acb91a439720dcc2e3b7cc5c66ad0b8c49f97155562e28c7e5c4b74cb879c4970f3592e1a4d85c2ad7cb850891709e6d2e0ed885c13ea8b803ab96fe5782dfc5a65bf3dc8b7e45896fab052df284c5be2e6cb7aeb016f5bee2de7fe05bc857cb7828416e9abb2dc94465b8e3b8b70be896e092f2dbf07c5b7c310b6f06496ddace2dbacbe5b6f0f4b6d21316d79a22daedfa5b3fe04b6688016ca63e q 6 0 48
private def hit5Block24 (q : ℕ) : Bool := packedDemand 0x2f20fea5e1eea8bc25fe97829802f0357c5dfcec4bbc8f21777c8f2ee7eda5dc5f10bb82d3976d3ed2eda5305da9100bb4adb1766ea92ecd3625d90660bb164d97568212ea61285d47ac4ba84c397508ab2e9d6465d31de4ba53dd17497cc2e92a4e5d16a60ba2aa19743d282e84e285cfa1b8b9ccd497386012e6c3945cd09c4b9844c172fffd2e5dbf85cb8614b96f70172dc0a2e583e45cae9e0b95be9972b2db q 6 0 48
private def hit5Block25 (q : ℕ) : Bool := packedDemand 0x300bba86011214c01ab71802f882ffffb65fff4d8bfe15397fbd522ff4a6e5fe6c04bf654017ec7db2fd54d65f960c0bf2b0597df0c22fb64a05f67258bec4f517d86902faebb65f56cfcbea5a217d455e2fa6c8e5f3c538be6c3e97cbb672f821725f02484be033e17bded32f718585eda59cbd9b1397b30c02f5f86a5eabeecbd456197a896e2f3f4105e7497cbccb899798ea22f2c09a5e57b6cbca16e979244c q 6 0 48
private def hit5Block26 (q : ℕ) : Bool := packedDemand 0x31166a6622b560c4547498823763100c0c61de320c3af161870b4630df8be61bd0ecc35f2a186b6da30d4dbe618f44cc30be5185fd6530bdc9c6165c58c2b62a18568db30a7298614e450c27f91184b2a830918b6611436cc217df18408b1307d88860f8ee4c1da06183918f30704f060ac6e4c13f589824eea3048d0a60609d8c0a12d18133b13021128603ef8cc06b7a180a2a03013146601c658c0385d1806c9e q 6 0 48
private def hit5Block27 (q : ℕ) : Bool := packedDemand 0x31ee18063daf20c7a72c18f3c3931e5a4463be678c7195598e0b9e31bfe58637bcc4c6f36018db6f931b5d28636a744c6ca3e18d856531ab95e6355d68c69f9f98d2fb131a112e633aa14c64de018c819e318c7e46311220c6055798bf0133178bc662e93d8c5bef498b369e316062062bfb40c56cf098a7285314651e628bfa8c5093d189c03f312410a624697cc47cb9188ea5b311a4ca62335b4c46564188c34e q 6 0 48
private def hit5Block28 (q : ℕ) : Bool := packedDemand 0x3314e9c6625f00cc2e3a197e9ad32f1be265d691ccbac111970b8432d3d5a65a229ccb424599666df32ca000659356ccb23ba996385e32c2f9065822c4caed4a195bd2432999246525414ca36fc194357c32865ae650559cc9c66d1938b853269c6864bb520c9631d992646e3244cc66488438c908fb99208f332331f06453850c88a11190ff25321738e642856cc80d5b98ff13b31fb66a63ee3a8c7cd0198f97cd q 6 0 48
private def hit5Block29 (q : ℕ) : Bool := packedDemand 0x34584ac6888a70d0f64d1a1ddd0343701e686d5a8d0d9ad9a190de342854668129f0d01db29a00b9e33ffa2867f581ccfd47b19f024833dfee467b6ceccf5b2199e3b6333b794267639c8ce8b6099d0107339dcb6672d88cce54e799c14e43380c7666e0320cdba9519b5101336868866c5c3ccd810919aa4483352a6266850b0cd0218999ef3433335746666994ccb9d69996eb5331934c66312f8cc61a6198bf69 q 6 0 48
private def hit5Block30 (q : ℕ) : Bool := packedDemand 0x35954506b25088d629781ac504b358413c6af983cd54d879aa6a57354cf026a935a4d521a51aa3e5235346e46a492c0d4829a9a9025f351bc506a1fb40d43e2d9a85de33507ca06a0db58d4179c9a829e4350239269db928d38cd71a7171234de29069ba35cd36e9c9a6c29d34d722069824a0d2c1da9a57c3b34ad8806959914d2b0eb1a5450f34a04e8690c6d4d20b8c9a4071e347e44268ed530d1cea91a2f600 q 6 0 48
private def hit5Block31 (q : ℕ) : Bool := packedDemand 0x36c2a026d80c78daf6fa1b5e8fc36b57cc6d5f0e4da36a21b46a6e3688c6e6d104fcd9d32f9b3974836723e66cde760d98c7a1b30648365e2966ca06f4d930681b239c336459a26c8aab0d8c2bf9b17137362b6626c467fcd875e21b0ce543615a3c6c01c84d7d31a9af86a235efe506bdbcb4d7b2619af1d5b35e0ac26bb72acd75f9d9aea0aa35cbec86b9783cd70d031adb83935b2e386b5c03cd68db51acf8ed q 6 0 48
private def hit5Block32 (q : ℕ) : Bool := packedDemand 0x3844d8e707fc78e0fefe1c1c3d238376c27062e68e0a8859c0563f37f5dda6fdfc98df9e4e9be96bd37cdcae6f9272cdf23931bd94e037a126a6f3d498de7a1c1bcc48b3782a5a6ee50a0ddc4361bb6f30375dd626ead5c8dd3dc01ba0a0e37411726e60854dc90241b90ded371fe566e36078dc66e89b860fc3705c2e6dff0c4dbe7fe1b7c0e536f75fe6dee168dbc4569b74e1e36d7d706da5c3cdb29a91b6238b q 6 0 48
private def hit5Block33 (q : ℕ) : Bool := packedDemand 0x39e2e3073bc02ce775899cee5be39dc73273b4e78e766d19ce78e939cd3a4738a890e70a0f1cdd8d239ba5d87370f54e6cc899cd7e7739acc167306c2ce600749cbbe4e394b258726c768e4d79a9c991c5392127072266a8e438a21c869a6390853271e8b04e37b9f9c61d8138b7c447165c54e2b90e9c56d9938a6a90713a098e2655b1c475fc3872c4c70dee28e1b5c79c3335738621b470c070ce1610a9c23104 q 6 0 48
private def hit5Block34 (q : ℕ) : Bool := packedDemand 0x3c44d0c784dd68f078059dfc9c73bf7560779f2fcef3a1a1de44873ba1e58773e544ee36d31dc356e3b600267694c88ed26e69da35b23b35c26765b9fceca0709d8e6863b19c34760fad0ec0b859d7dbbf3af8d8475da3e0eb9a369d5c13b3ab0ff875467a4ea8ba21d471473a7a36a74ed31ce9d5541d30c253a615a074b71e0e8c8a11d126313a1fe48743e8b0e86ad41d07e703a0a06a740cb14e7cd011cf3835 q 6 0 48
private def hit5Block35 (q : ℕ) : Bool := packedDemand 0x3ed9ad27d74a74fa92d61f494ac3e8ff5e7cc44f8f93d141f270963e481d27c740c4f845511f06b0f3e0c72a7c1367cf7a1e89ef25803ddfce67ba7298f725179eddeaf3dbbab47b63a54f69bae9ec29733d6cab47acc758f5915f9e9e9a23d3852a7a6f674f43b9d9e7fe1b3cfab6a79c4864f376ca9e668223cc95647948a4cf281801e4fb863c9d7167935a38f240df9e3dbc23c7620078d0f38f168839e2754b q 6 0 48
private def hit5Block36 (q : ℕ) : Bool := packedDemand 0x423bd3284295f1083f37a10797741f9f0083f28ad07d90820e62e441b52de8350c810672ab20ca2bb4167b3282a5e71054b23a09312540fb75881eaf95035147a067b8240ced148119dc501da95a03a6824062ae280aa0fd011abc2013aac3fff9767ff5628ff971c1fdeda23fbb14a7f6a3e0fe39ce9fc43d63f7a63c7ebb9ecfd46c79fa66823f3647c7e51af8fc268e1f791823eef6f87dd00c0fb9d251f707f8 q 6 0 48
private def hit5Block37 (q : ℕ) : Bool := packedDemand 0x4b98be6955fbd92961832515de4498440c92df02523ad7ba45f5d548173ee8fdf0191fb384a3d2843477e5d08e4c6251b050ca35791946ac8388cffbe919af4aa31f9734629ef88c027b517f17022ec31c45a1bc08aa882914fe06a29641944fed0c8979db50fb09621f39fb43bf814877ce650ee1e921c8e77437c30c86cde3d0ce68c218c02c431565e86135950b52d4215ffab429326884fe47509f849213c0e5 q 6 0 48
private def hit5Block38 (q : ℕ) : Bool := packedDemand 0x52484a2a1b69093a71b3a72dde04d1b5e699dd7452f703ba5d72e4 q 6 0 8
private def hit5 (q : ℕ) : Bool := (if q < 22331804 then (if q < 19270026 then (if q < 17944823 then (if q < 17512046 then (if q < 17285054 then hit5Block0 q else hit5Block1 q) else (if q < 17750145 then hit5Block2 q else hit5Block3 q)) else (if q < 18444825 then (if q < 18183900 then hit5Block4 q else hit5Block5 q) else (if q < 18727376 then hit5Block6 q else (if q < 18971160 then hit5Block7 q else hit5Block8 q)))) else (if q < 20609725 then (if q < 19799261 then (if q < 19532795 then hit5Block9 q else hit5Block10 q) else (if q < 20042598 then hit5Block11 q else (if q < 20286012 then hit5Block12 q else hit5Block13 q))) else (if q < 21325271 then (if q < 20925449 then hit5Block14 q else hit5Block15 q) else (if q < 21612912 then hit5Block16 q else (if q < 21999063 then hit5Block17 q else hit5Block18 q))))) else (if q < 26787689 then (if q < 24294107 then (if q < 23040612 then (if q < 22655172 then hit5Block19 q else hit5Block20 q) else (if q < 23523484 then hit5Block21 q else (if q < 23897662 then hit5Block22 q else hit5Block23 q))) else (if q < 25193630 then (if q < 24716364 then hit5Block24 q else hit5Block25 q) else (if q < 25740110 then hit5Block26 q else (if q < 26187725 then hit5Block27 q else hit5Block28 q)))) else (if q < 30357557 then (if q < 28113133 then (if q < 27457024 then hit5Block29 q else hit5Block30 q) else (if q < 28713867 then hit5Block31 q else (if q < 29503748 then hit5Block32 q else hit5Block33 q))) else (if q < 32966648 then (if q < 31618379 then hit5Block34 q else hit5Block35 q) else (if q < 34848997 then hit5Block36 q else (if q < 39678692 then hit5Block37 q else hit5Block38 q))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up5 : scan (rejectedDemand queries 143113647 17070315 hit5) (upCost.drop 0) 5 54730304 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk0 : scan hit5 (downCost.drop 30) 3 43139665 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk1 : scan hit5 (downCost.drop 30) 2 29167784 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk2 : scan hit5 (downCost.drop 29) 3 43139665 0 = false := by
  change scan hit5 (13971881 :: downCost.drop 30) 3 43139665 0 = false
  exact scan_reassemble hit5 13971881 (downCost.drop 30) 3 43139665 0
    (by decide) (by decide) down5Chunk0 down5Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk3 : scan hit5 (downCost.drop 29) 2 29189703 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk4 : scan hit5 (downCost.drop 28) 3 43139665 0 = false := by
  change scan hit5 (13949962 :: downCost.drop 29) 3 43139665 0 = false
  exact scan_reassemble hit5 13949962 (downCost.drop 29) 3 43139665 0
    (by decide) (by decide) down5Chunk2 down5Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk5 : scan hit5 (downCost.drop 28) 2 29202147 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk6 : scan hit5 (downCost.drop 27) 3 43139665 0 = false := by
  change scan hit5 (13937518 :: downCost.drop 28) 3 43139665 0 = false
  exact scan_reassemble hit5 13937518 (downCost.drop 28) 3 43139665 0
    (by decide) (by decide) down5Chunk4 down5Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk7 : scan hit5 (downCost.drop 27) 2 29246113 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk8 : scan hit5 (downCost.drop 26) 3 43139665 0 = false := by
  change scan hit5 (13893552 :: downCost.drop 27) 3 43139665 0 = false
  exact scan_reassemble hit5 13893552 (downCost.drop 27) 3 43139665 0
    (by decide) (by decide) down5Chunk6 down5Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk9 : scan hit5 (downCost.drop 26) 2 29281564 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk10 : scan hit5 (downCost.drop 25) 3 43139665 0 = false := by
  change scan hit5 (13858101 :: downCost.drop 26) 3 43139665 0 = false
  exact scan_reassemble hit5 13858101 (downCost.drop 26) 3 43139665 0
    (by decide) (by decide) down5Chunk8 down5Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk11 : scan hit5 (downCost.drop 25) 2 29345247 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk12 : scan hit5 (downCost.drop 24) 3 43139665 0 = false := by
  change scan hit5 (13794418 :: downCost.drop 25) 3 43139665 0 = false
  exact scan_reassemble hit5 13794418 (downCost.drop 25) 3 43139665 0
    (by decide) (by decide) down5Chunk10 down5Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk13 : scan hit5 (downCost.drop 24) 2 29452693 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk14 : scan hit5 (downCost.drop 23) 3 43139665 0 = false := by
  change scan hit5 (13686972 :: downCost.drop 24) 3 43139665 0 = false
  exact scan_reassemble hit5 13686972 (downCost.drop 24) 3 43139665 0
    (by decide) (by decide) down5Chunk12 down5Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk15 : scan hit5 (downCost.drop 23) 2 29517406 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk16 : scan hit5 (downCost.drop 22) 3 43139665 0 = false := by
  change scan hit5 (13622259 :: downCost.drop 23) 3 43139665 0 = false
  exact scan_reassemble hit5 13622259 (downCost.drop 23) 3 43139665 0
    (by decide) (by decide) down5Chunk14 down5Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk17 : scan hit5 (downCost.drop 22) 2 29552783 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk18 : scan hit5 (downCost.drop 21) 3 43139665 0 = false := by
  change scan hit5 (13586882 :: downCost.drop 22) 3 43139665 0 = false
  exact scan_reassemble hit5 13586882 (downCost.drop 22) 3 43139665 0
    (by decide) (by decide) down5Chunk16 down5Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk19 : scan hit5 (downCost.drop 21) 2 29629986 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk20 : scan hit5 (downCost.drop 20) 3 43139665 0 = false := by
  change scan hit5 (13509679 :: downCost.drop 21) 3 43139665 0 = false
  exact scan_reassemble hit5 13509679 (downCost.drop 21) 3 43139665 0
    (by decide) (by decide) down5Chunk18 down5Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk21 : scan hit5 (downCost.drop 20) 2 29671980 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk22 : scan hit5 (downCost.drop 19) 3 43139665 0 = false := by
  change scan hit5 (13467685 :: downCost.drop 20) 3 43139665 0 = false
  exact scan_reassemble hit5 13467685 (downCost.drop 20) 3 43139665 0
    (by decide) (by decide) down5Chunk20 down5Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk23 : scan hit5 (downCost.drop 19) 2 29763185 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk24 : scan hit5 (downCost.drop 18) 3 43139665 0 = false := by
  change scan hit5 (13376480 :: downCost.drop 19) 3 43139665 0 = false
  exact scan_reassemble hit5 13376480 (downCost.drop 19) 3 43139665 0
    (by decide) (by decide) down5Chunk22 down5Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk25 : scan hit5 (downCost.drop 18) 2 30167757 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk26 : scan hit5 (downCost.drop 17) 3 43139665 0 = false := by
  change scan hit5 (12971908 :: downCost.drop 18) 3 43139665 0 = false
  exact scan_reassemble hit5 12971908 (downCost.drop 18) 3 43139665 0
    (by decide) (by decide) down5Chunk24 down5Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk27 : scan hit5 (downCost.drop 17) 2 30310904 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk28 : scan hit5 (downCost.drop 16) 3 43139665 0 = false := by
  change scan hit5 (12828761 :: downCost.drop 17) 3 43139665 0 = false
  exact scan_reassemble hit5 12828761 (downCost.drop 17) 3 43139665 0
    (by decide) (by decide) down5Chunk26 down5Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk29 : scan hit5 (downCost.drop 16) 2 30551635 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk30 : scan hit5 (downCost.drop 15) 3 43139665 0 = false := by
  change scan hit5 (12588030 :: downCost.drop 16) 3 43139665 0 = false
  exact scan_reassemble hit5 12588030 (downCost.drop 16) 3 43139665 0
    (by decide) (by decide) down5Chunk28 down5Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk31 : scan hit5 (downCost.drop 15) 2 30639242 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk32 : scan hit5 (downCost.drop 14) 3 43139665 0 = false := by
  change scan hit5 (12500423 :: downCost.drop 15) 3 43139665 0 = false
  exact scan_reassemble hit5 12500423 (downCost.drop 15) 3 43139665 0
    (by decide) (by decide) down5Chunk30 down5Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk33 : scan hit5 (downCost.drop 14) 2 31137506 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk34 : scan hit5 (downCost.drop 13) 3 43139665 0 = false := by
  change scan hit5 (12002159 :: downCost.drop 14) 3 43139665 0 = false
  exact scan_reassemble hit5 12002159 (downCost.drop 14) 3 43139665 0
    (by decide) (by decide) down5Chunk32 down5Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk35 : scan hit5 (downCost.drop 13) 2 31250011 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk36 : scan hit5 (downCost.drop 12) 3 43139665 0 = false := by
  change scan hit5 (11889654 :: downCost.drop 13) 3 43139665 0 = false
  exact scan_reassemble hit5 11889654 (downCost.drop 13) 3 43139665 0
    (by decide) (by decide) down5Chunk34 down5Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk37 : scan hit5 (downCost.drop 12) 2 31615376 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk38 : scan hit5 (downCost.drop 11) 3 43139665 0 = false := by
  change scan hit5 (11524289 :: downCost.drop 12) 3 43139665 0 = false
  exact scan_reassemble hit5 11524289 (downCost.drop 12) 3 43139665 0
    (by decide) (by decide) down5Chunk36 down5Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk39 : scan hit5 (downCost.drop 11) 2 32025120 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk40 : scan hit5 (downCost.drop 10) 3 43139665 0 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 3 43139665 0 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 3 43139665 0
    (by decide) (by decide) down5Chunk38 down5Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk41 : scan hit5 (downCost.drop 11) 2 32324639 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk42 : scan hit5 (downCost.drop 11) 1 21210094 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk43 : scan hit5 (downCost.drop 10) 2 32324639 10815026 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 32324639 10815026 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 32324639 10815026
    (by decide) (by decide) down5Chunk41 down5Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk44 : scan hit5 (downCost.drop 9) 3 43139665 0 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 3 43139665 0 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 3 43139665 0
    (by decide) (by decide) down5Chunk40 down5Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk45 : scan hit5 (downCost.drop 11) 2 32816092 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk46 : scan hit5 (downCost.drop 11) 1 21701547 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk47 : scan hit5 (downCost.drop 10) 2 32816092 10323573 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 32816092 10323573 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 32816092 10323573
    (by decide) (by decide) down5Chunk45 down5Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk48 : scan hit5 (downCost.drop 10) 1 22001066 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk49 : scan hit5 (downCost.drop 9) 2 32816092 10323573 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 32816092 10323573 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 32816092 10323573
    (by decide) (by decide) down5Chunk47 down5Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk50 : scan hit5 (downCost.drop 8) 3 43139665 0 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 3 43139665 0 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 3 43139665 0
    (by decide) (by decide) down5Chunk44 down5Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk51 : scan hit5 (downCost.drop 11) 2 33361428 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk52 : scan hit5 (downCost.drop 11) 1 22246883 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk53 : scan hit5 (downCost.drop 10) 2 33361428 9778237 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 33361428 9778237 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 33361428 9778237
    (by decide) (by decide) down5Chunk51 down5Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk54 : scan hit5 (downCost.drop 10) 1 22546402 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk55 : scan hit5 (downCost.drop 9) 2 33361428 9778237 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 33361428 9778237 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 33361428 9778237
    (by decide) (by decide) down5Chunk53 down5Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk56 : scan hit5 (downCost.drop 9) 1 23037855 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk57 : scan hit5 (downCost.drop 8) 2 33361428 9778237 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 33361428 9778237 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 33361428 9778237
    (by decide) (by decide) down5Chunk55 down5Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk58 : scan hit5 (downCost.drop 7) 3 43139665 0 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 3 43139665 0 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 3 43139665 0
    (by decide) (by decide) down5Chunk50 down5Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk59 : scan hit5 (downCost.drop 11) 2 33555834 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk60 : scan hit5 (downCost.drop 11) 1 22441289 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk61 : scan hit5 (downCost.drop 10) 2 33555834 9583831 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 33555834 9583831 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 33555834 9583831
    (by decide) (by decide) down5Chunk59 down5Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk62 : scan hit5 (downCost.drop 10) 1 22740808 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk63 : scan hit5 (downCost.drop 9) 2 33555834 9583831 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 33555834 9583831 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 33555834 9583831
    (by decide) (by decide) down5Chunk61 down5Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk64 : scan hit5 (downCost.drop 9) 1 23232261 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk65 : scan hit5 (downCost.drop 8) 2 33555834 9583831 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 33555834 9583831 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 33555834 9583831
    (by decide) (by decide) down5Chunk63 down5Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk66 : scan hit5 (downCost.drop 8) 1 23777597 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk67 : scan hit5 (downCost.drop 7) 2 33555834 9583831 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 33555834 9583831 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 33555834 9583831
    (by decide) (by decide) down5Chunk65 down5Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk68 : scan hit5 (downCost.drop 6) 3 43139665 0 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 3 43139665 0 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 3 43139665 0
    (by decide) (by decide) down5Chunk58 down5Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk69 : scan hit5 (downCost.drop 11) 2 34629085 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk70 : scan hit5 (downCost.drop 11) 1 23514540 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk71 : scan hit5 (downCost.drop 10) 2 34629085 8510580 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 34629085 8510580 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 34629085 8510580
    (by decide) (by decide) down5Chunk69 down5Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk72 : scan hit5 (downCost.drop 10) 1 23814059 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk73 : scan hit5 (downCost.drop 9) 2 34629085 8510580 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 34629085 8510580 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 34629085 8510580
    (by decide) (by decide) down5Chunk71 down5Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk74 : scan hit5 (downCost.drop 9) 1 24305512 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk75 : scan hit5 (downCost.drop 8) 2 34629085 8510580 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 34629085 8510580 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 34629085 8510580
    (by decide) (by decide) down5Chunk73 down5Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk76 : scan hit5 (downCost.drop 8) 1 24850848 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk77 : scan hit5 (downCost.drop 7) 2 34629085 8510580 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 34629085 8510580 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 34629085 8510580
    (by decide) (by decide) down5Chunk75 down5Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk78 : scan hit5 (downCost.drop 7) 1 25045254 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk79 : scan hit5 (downCost.drop 6) 2 34629085 8510580 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 34629085 8510580 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 34629085 8510580
    (by decide) (by decide) down5Chunk77 down5Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk80 : scan hit5 (downCost.drop 5) 3 43139665 0 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 3 43139665 0 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 3 43139665 0
    (by decide) (by decide) down5Chunk68 down5Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk81 : scan hit5 (downCost.drop 11) 2 34865021 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk82 : scan hit5 (downCost.drop 11) 1 23750476 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk83 : scan hit5 (downCost.drop 10) 2 34865021 8274644 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 34865021 8274644 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 34865021 8274644
    (by decide) (by decide) down5Chunk81 down5Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk84 : scan hit5 (downCost.drop 10) 1 24049995 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk85 : scan hit5 (downCost.drop 9) 2 34865021 8274644 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 34865021 8274644 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 34865021 8274644
    (by decide) (by decide) down5Chunk83 down5Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk86 : scan hit5 (downCost.drop 9) 1 24541448 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk87 : scan hit5 (downCost.drop 8) 2 34865021 8274644 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 34865021 8274644 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 34865021 8274644
    (by decide) (by decide) down5Chunk85 down5Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk88 : scan hit5 (downCost.drop 8) 1 25086784 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk89 : scan hit5 (downCost.drop 7) 2 34865021 8274644 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 34865021 8274644 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 34865021 8274644
    (by decide) (by decide) down5Chunk87 down5Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk90 : scan hit5 (downCost.drop 7) 1 25281190 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk91 : scan hit5 (downCost.drop 6) 2 34865021 8274644 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 34865021 8274644 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 34865021 8274644
    (by decide) (by decide) down5Chunk89 down5Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk92 : scan hit5 (downCost.drop 6) 1 26354441 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk93 : scan hit5 (downCost.drop 5) 2 34865021 8274644 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 34865021 8274644 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 34865021 8274644
    (by decide) (by decide) down5Chunk91 down5Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk94 : scan hit5 (downCost.drop 4) 3 43139665 0 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 3 43139665 0 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 3 43139665 0
    (by decide) (by decide) down5Chunk80 down5Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk95 : scan hit5 (downCost.drop 11) 2 35359398 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk96 : scan hit5 (downCost.drop 11) 1 24244853 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk97 : scan hit5 (downCost.drop 10) 2 35359398 7780267 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 35359398 7780267 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 35359398 7780267
    (by decide) (by decide) down5Chunk95 down5Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk98 : scan hit5 (downCost.drop 10) 1 24544372 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk99 : scan hit5 (downCost.drop 9) 2 35359398 7780267 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 35359398 7780267 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 35359398 7780267
    (by decide) (by decide) down5Chunk97 down5Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk100 : scan hit5 (downCost.drop 9) 1 25035825 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk101 : scan hit5 (downCost.drop 8) 2 35359398 7780267 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 35359398 7780267 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 35359398 7780267
    (by decide) (by decide) down5Chunk99 down5Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk102 : scan hit5 (downCost.drop 8) 1 25581161 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk103 : scan hit5 (downCost.drop 7) 2 35359398 7780267 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 35359398 7780267 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 35359398 7780267
    (by decide) (by decide) down5Chunk101 down5Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk104 : scan hit5 (downCost.drop 7) 1 25775567 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk105 : scan hit5 (downCost.drop 6) 2 35359398 7780267 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 35359398 7780267 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 35359398 7780267
    (by decide) (by decide) down5Chunk103 down5Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk106 : scan hit5 (downCost.drop 6) 1 26848818 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk107 : scan hit5 (downCost.drop 5) 2 35359398 7780267 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 35359398 7780267 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 35359398 7780267
    (by decide) (by decide) down5Chunk105 down5Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk108 : scan hit5 (downCost.drop 5) 1 27084754 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk109 : scan hit5 (downCost.drop 4) 2 35359398 7780267 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 35359398 7780267 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 35359398 7780267
    (by decide) (by decide) down5Chunk107 down5Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk110 : scan hit5 (downCost.drop 3) 3 43139665 0 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 3 43139665 0 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 3 43139665 0
    (by decide) (by decide) down5Chunk94 down5Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk111 : scan hit5 (downCost.drop 11) 2 35618151 7521514 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk112 : scan hit5 (downCost.drop 11) 1 24503606 18636059 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk113 : scan hit5 (downCost.drop 10) 2 35618151 7521514 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 35618151 7521514 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 35618151 7521514
    (by decide) (by decide) down5Chunk111 down5Chunk112

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk114 : scan hit5 (downCost.drop 10) 1 24803125 18336540 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk115 : scan hit5 (downCost.drop 9) 2 35618151 7521514 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 35618151 7521514 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 35618151 7521514
    (by decide) (by decide) down5Chunk113 down5Chunk114

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk116 : scan hit5 (downCost.drop 9) 1 25294578 17845087 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk117 : scan hit5 (downCost.drop 8) 2 35618151 7521514 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 35618151 7521514 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 35618151 7521514
    (by decide) (by decide) down5Chunk115 down5Chunk116

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk118 : scan hit5 (downCost.drop 8) 1 25839914 17299751 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk119 : scan hit5 (downCost.drop 7) 2 35618151 7521514 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 35618151 7521514 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 35618151 7521514
    (by decide) (by decide) down5Chunk117 down5Chunk118

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk120 : scan hit5 (downCost.drop 7) 1 26034320 17105345 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk121 : scan hit5 (downCost.drop 6) 2 35618151 7521514 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 35618151 7521514 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 35618151 7521514
    (by decide) (by decide) down5Chunk119 down5Chunk120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk122 : scan hit5 (downCost.drop 6) 1 27107571 16032094 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk123 : scan hit5 (downCost.drop 5) 2 35618151 7521514 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 35618151 7521514 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 35618151 7521514
    (by decide) (by decide) down5Chunk121 down5Chunk122

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk124 : scan hit5 (downCost.drop 5) 1 27343507 15796158 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk125 : scan hit5 (downCost.drop 4) 2 35618151 7521514 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 35618151 7521514 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 35618151 7521514
    (by decide) (by decide) down5Chunk123 down5Chunk124

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk126 : scan hit5 (downCost.drop 4) 1 27837884 15301781 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk127 : scan hit5 (downCost.drop 3) 2 35618151 7521514 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 35618151 7521514 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 35618151 7521514
    (by decide) (by decide) down5Chunk125 down5Chunk126

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk128 : scan hit5 (downCost.drop 2) 3 43139665 0 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 3 43139665 0 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 3 43139665 0
    (by decide) (by decide) down5Chunk110 down5Chunk127

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk129 : scan hit5 (downCost.drop 11) 2 37342652 5797013 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk130 : scan hit5 (downCost.drop 11) 1 26228107 16911558 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk131 : scan hit5 (downCost.drop 10) 2 37342652 5797013 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 37342652 5797013 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 37342652 5797013
    (by decide) (by decide) down5Chunk129 down5Chunk130

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk132 : scan hit5 (downCost.drop 10) 1 26527626 16612039 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk133 : scan hit5 (downCost.drop 9) 2 37342652 5797013 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 37342652 5797013 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 37342652 5797013
    (by decide) (by decide) down5Chunk131 down5Chunk132

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk134 : scan hit5 (downCost.drop 9) 1 27019079 16120586 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk135 : scan hit5 (downCost.drop 8) 2 37342652 5797013 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 37342652 5797013 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 37342652 5797013
    (by decide) (by decide) down5Chunk133 down5Chunk134

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk136 : scan hit5 (downCost.drop 8) 1 27564415 15575250 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk137 : scan hit5 (downCost.drop 7) 2 37342652 5797013 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 37342652 5797013 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 37342652 5797013
    (by decide) (by decide) down5Chunk135 down5Chunk136

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk138 : scan hit5 (downCost.drop 7) 1 27758821 15380844 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk139 : scan hit5 (downCost.drop 6) 2 37342652 5797013 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 37342652 5797013 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 37342652 5797013
    (by decide) (by decide) down5Chunk137 down5Chunk138

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk140 : scan hit5 (downCost.drop 6) 1 28832072 14307593 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk141 : scan hit5 (downCost.drop 5) 2 37342652 5797013 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 37342652 5797013 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 37342652 5797013
    (by decide) (by decide) down5Chunk139 down5Chunk140

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk142 : scan hit5 (downCost.drop 5) 1 29068008 14071657 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk143 : scan hit5 (downCost.drop 4) 2 37342652 5797013 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 37342652 5797013 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 37342652 5797013
    (by decide) (by decide) down5Chunk141 down5Chunk142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk144 : scan hit5 (downCost.drop 4) 1 29562385 13577280 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk145 : scan hit5 (downCost.drop 3) 2 37342652 5797013 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 37342652 5797013 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 37342652 5797013
    (by decide) (by decide) down5Chunk143 down5Chunk144

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk146 : scan hit5 (downCost.drop 3) 1 29821138 13318527 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk147 : scan hit5 (downCost.drop 2) 2 37342652 5797013 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 2 37342652 5797013 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 2 37342652 5797013
    (by decide) (by decide) down5Chunk145 down5Chunk146

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk148 : scan hit5 (downCost.drop 1) 3 43139665 0 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 3 43139665 0 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 3 43139665 0
    (by decide) (by decide) down5Chunk128 down5Chunk147

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk149 : scan hit5 (downCost.drop 11) 2 39387877 3751788 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk150 : scan hit5 (downCost.drop 11) 1 28273332 14866333 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk151 : scan hit5 (downCost.drop 10) 2 39387877 3751788 = false := by
  change scan hit5 (11114545 :: downCost.drop 11) 2 39387877 3751788 = false
  exact scan_reassemble hit5 11114545 (downCost.drop 11) 2 39387877 3751788
    (by decide) (by decide) down5Chunk149 down5Chunk150

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk152 : scan hit5 (downCost.drop 10) 1 28572851 14566814 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk153 : scan hit5 (downCost.drop 9) 2 39387877 3751788 = false := by
  change scan hit5 (10815026 :: downCost.drop 10) 2 39387877 3751788 = false
  exact scan_reassemble hit5 10815026 (downCost.drop 10) 2 39387877 3751788
    (by decide) (by decide) down5Chunk151 down5Chunk152

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk154 : scan hit5 (downCost.drop 9) 1 29064304 14075361 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk155 : scan hit5 (downCost.drop 8) 2 39387877 3751788 = false := by
  change scan hit5 (10323573 :: downCost.drop 9) 2 39387877 3751788 = false
  exact scan_reassemble hit5 10323573 (downCost.drop 9) 2 39387877 3751788
    (by decide) (by decide) down5Chunk153 down5Chunk154

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk156 : scan hit5 (downCost.drop 8) 1 29609640 13530025 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk157 : scan hit5 (downCost.drop 7) 2 39387877 3751788 = false := by
  change scan hit5 (9778237 :: downCost.drop 8) 2 39387877 3751788 = false
  exact scan_reassemble hit5 9778237 (downCost.drop 8) 2 39387877 3751788
    (by decide) (by decide) down5Chunk155 down5Chunk156

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk158 : scan hit5 (downCost.drop 7) 1 29804046 13335619 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk159 : scan hit5 (downCost.drop 6) 2 39387877 3751788 = false := by
  change scan hit5 (9583831 :: downCost.drop 7) 2 39387877 3751788 = false
  exact scan_reassemble hit5 9583831 (downCost.drop 7) 2 39387877 3751788
    (by decide) (by decide) down5Chunk157 down5Chunk158

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk160 : scan hit5 (downCost.drop 6) 1 30877297 12262368 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk161 : scan hit5 (downCost.drop 5) 2 39387877 3751788 = false := by
  change scan hit5 (8510580 :: downCost.drop 6) 2 39387877 3751788 = false
  exact scan_reassemble hit5 8510580 (downCost.drop 6) 2 39387877 3751788
    (by decide) (by decide) down5Chunk159 down5Chunk160

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk162 : scan hit5 (downCost.drop 5) 1 31113233 12026432 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk163 : scan hit5 (downCost.drop 4) 2 39387877 3751788 = false := by
  change scan hit5 (8274644 :: downCost.drop 5) 2 39387877 3751788 = false
  exact scan_reassemble hit5 8274644 (downCost.drop 5) 2 39387877 3751788
    (by decide) (by decide) down5Chunk161 down5Chunk162

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk164 : scan hit5 (downCost.drop 4) 1 31607610 11532055 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk165 : scan hit5 (downCost.drop 3) 2 39387877 3751788 = false := by
  change scan hit5 (7780267 :: downCost.drop 4) 2 39387877 3751788 = false
  exact scan_reassemble hit5 7780267 (downCost.drop 4) 2 39387877 3751788
    (by decide) (by decide) down5Chunk163 down5Chunk164

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk166 : scan hit5 (downCost.drop 3) 1 31866363 11273302 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk167 : scan hit5 (downCost.drop 2) 2 39387877 3751788 = false := by
  change scan hit5 (7521514 :: downCost.drop 3) 2 39387877 3751788 = false
  exact scan_reassemble hit5 7521514 (downCost.drop 3) 2 39387877 3751788
    (by decide) (by decide) down5Chunk165 down5Chunk166

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk168 : scan hit5 (downCost.drop 2) 1 33590864 9548801 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5Chunk169 : scan hit5 (downCost.drop 1) 2 39387877 3751788 = false := by
  change scan hit5 (5797013 :: downCost.drop 2) 2 39387877 3751788 = false
  exact scan_reassemble hit5 5797013 (downCost.drop 2) 2 39387877 3751788
    (by decide) (by decide) down5Chunk167 down5Chunk168

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down5 : scan hit5 (downCost.drop 0) 3 43139665 0 = false := by
  change scan hit5 (3751788 :: downCost.drop 1) 3 43139665 0 = false
  exact scan_reassemble hit5 3751788 (downCost.drop 1) 3 43139665 0
    (by decide) (by decide) down5Chunk148 down5Chunk169

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=5) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 143113647 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 143113647 71800619 3 5 17070315 28660954 downCost upCost queries hit5 downOrder upOrder qBound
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=5 := by omega
  exact row5 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
