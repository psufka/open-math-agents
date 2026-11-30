import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


private def downCost : List ℕ := [7780267,8274644,8510580,9583831,9778237,10323573,10815026,11114545,11524289,11889654,12002159,12500423,12588030,12828761,12971908,13376480,13467685,13509679,13586882,13622259,13686972,13794418,13858101,13893552,13937518,13949962,13971881,13998153,14005355,14022967,14035512,14041599,14044070,14048035,14051996,14052897,14054678,14055301,14055496,14055725,14055783,14055834]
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
private theorem qBound : ∀ q ∈ queries, q ≤ 147642808+67271458 := by decide +kernel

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

private def hit4Block0 (q : ℕ) : Bool := packedDemand 0x2f7d60c5ef6c2cbde30717bc0f72f712725ed64b4bd8d7d17ad8282f59d4e5eb07d8bd4e8397a5eb62f4bcc25e8dea4bd195897a23e72f38bdc5e63688bcc45d17987482f306ca5e5ad28bcb08a1795bbc2f260d65e481c0bc8b03178ada92f121265e237b8bc383f17851ed2f03c865e07078bbe7c01779da22eef0c65dd8aa4bbb0ac1774ca32ee77dc5dcab6cbb90a917713fc2ee22ae5dc2dc4bb7e2d176dbc4 q 6 0 48
private def hit4Block1 (q : ℕ) : Bool := packedDemand 0x304247e607a624c0e60c981981e3027db660490fcc0873c180ff613019f3460309c8c05d271808787300f9da601b3c8c0019317fdddd2ff8c885ff0de0bfe1b717fb4612ff3e6e5fd74a4bf993397eff5f2fddb365fb14d4bf3c5d97e526e2fc5bdc5f86ec4bf0b7717ddabd2fb64ae5f5e87cbeabd117d488b2fa74645f36380be688797cca372f8ef985f11310be1c9317c33002f829fa5f0484cbe064c17c0740 q 6 0 48
private def hit4Block2 (q : ℕ) : Bool := packedDemand 0x30c8f6261900dcc315209862a0530c4ba46188770c2f6f9985c67030b184c6162fd8c2b58498543fc30a735e613d6c4c271f5984db153099246613138cc24ffa1847e15308f290611a03cc230a7183f8a2307ebfa60f6234c1dcfe1839da53070ca460e0e50c1ae439833358305cd3060b81c8c168c5982bf8530560dc60a8730c14c3c182938030521b660a2584c13e059827966304e6d6609bbf0c12a6d1823cc3 q 6 0 48
private def hit4Block3 (q : ℕ) : Bool := packedDemand 0x31656fa62c4594c583a318b024e315b46a62b14e0c53fed18a676e313c19462724c4c4e32d989b74e31344486268520c4c1e01897efd312c02c6250b30c4a02b98931db31260d2624877cc48a35989024c311f5a4623ccd4c476f0188d5c53117f62620c918c40f4f187ddaa30fb61c61f14fcc3daa2187acd330f426a61e1a64c3be861877a2230ee94e61d6a3cc3a98a9874b7830deb8861b4ff0c36755186cd24 q 6 0 48
private def hit4Block4 (q : ℕ) : Bool := packedDemand 0x321437c641a8c4c8254f190432432059e4640a2fcc812649901613320040863f855cc7eeed98fcec431f92ba63e829cc7c19b98f485831e46c063c882cc76f0118e92a531cf86a639abf0c72d8c18e340b31bf71e637e3a8c6edbd18dbce931b4124635b890c6ac0f18d16ec31a288e6344754c6724d18cb35b3195660632a82cc6462718c2a81317d8ec62f9c84c5ec0518bcf0631760c262e7910c5af8598b2e53 q 6 0 48
private def hit4Block5 (q : ℕ) : Bool := packedDemand 0x32d59f0659bf88cb201a995daf732b989c65684c4caca401953b3d32a6280654b9a8ca8519995095732a0a766537488ca64129949878328d4b66516d10ca2b4799455ef3287ba8650ce78c9ed1f993ca443276a8e64d8c74c9b03c19345b9326499864bf6fcc97866992eea83251f7264a257cc92ee99924aed32492f6648d4ccc911439921f2d323bbf6646bf00c8c92819189eb322e2346455010c868cb990a1ea q 6 0 48
private def hit4Block6 (q : ℕ) : Bool := packedDemand 0x33898d066ecab4cdd34419ba3e333719b066df888cdbcb719b56f13369eee66cfdf0cd736d99ad49e33560ce66a5808cd230899a108f33409e266805e0ccf222199d1e9333a3626670c9cccce0d19991cd332968a66493e0cc7909998e97833190b66631614cc6016998a3f3331429c6624fe0cc42709987efb330f8ac661e790cc26549982a2c330243465e0ad0cbad859974a5632e2e9c65b9e1ccb6e6a196c71a q 6 0 48
private def hit4Block7 (q : ℕ) : Bool := packedDemand 0x34489c668909b8d111fb1a21507343f9d2687d530d0f7fb9a1d7dc343909c68684d0d09a2e9a11a3b341f91e6837f04d06e929a0a34c3411160681cba4d0219119fcf3b33f375a67e5db4cfad5c99f49c833e849c67cc94ccf962c19f27e933e1b8e67c2c88cf659619ec88733cb1b8677df20ceee9619dcd3133b7244676e0d0ced97e19d920f33b110e675ed7cceb58119d660a33ac6ca672f04cce4f5199c5824 q 6 0 48
private def hit4Block8 (q : ℕ) : Bool := packedDemand 0x350cd7a6a095dcd412111a7e01934f767669df930d370be9a6bf0034d735669a8640d3410f1a6703b34cb62269968d4d318ca9a6190334bf2886979ac4d2d6111a58eb234aa4c8694e7e0d26bc59a4b354348b444691461cd21fc31a4306a3485b286904df0d204ae9a40465347cdea68f5358d1e2df9a38611345ea0068bab0cd165a41a2c872345863468a9b80d1521d9a297c93450f9c689fd74d127cb1a24513 q 6 0 48
private def hit4Block9 (q : ℕ) : Bool := packedDemand 0x35d0fa26b9743cd721399ae335735c61026b8a81cd706251ae075235ac4866b5756cd6ac031ad3feb35a60ba6b37c1cd66edb1ac824a3588fa06b09b8cd5ffeb1abf2e4357e17e6ae9084d5a5c91ab374a35647d26ac8510d58e941aaff7c355d13a6ab8048d558eb9aab06535528ce6a9d758d539989aa597f354ab826a734d0d4b6241a95da63528a766a4d500d496d11a92ad63520d2a6a38db8d4670c9a8cb74 q 6 0 48
private def hit4Block10 (q : ℕ) : Bool := packedDemand 0x3692b626d1e30cda37521b44193367a0426cf3b30d9d03a1b3980f36690506cb996cd96a001b293e4364b43c6c954f8d913879b1f42a363d45a6c70c80d8e1221b1be283635ebc6c66690d8cb079b186f836302246c53b00d8a1361b11431361ed826c177f8d82e911b0196535ff8626bfa678d7ed8a1afb40735f5e1e6bea6e8d7d3ca9af919f35e84986bcf394d796e71aeee2035db0346bab324d74e671ae96e8 q 6 0 48
private def hit4Block11 (q : ℕ) : Bool := packedDemand 0x3798fac6f220a0de282d1bbf7173778a626ef103cddd9259bb89e537702e86ed46b4dd8b8f1bb11c9375f35c6e9c83cdd0e291ba14d837409ba6e7fb88dcfd399b9aa82372ea006e514e4dc81581b8db0737194a46e2bed8dc4fdd9b88abe370b9a06e137a4dc22e29b82cf43701fbc6dfe1a4dbc74e9b75af336d7bbc6daece4db454f1b6853736ca1586d92fe0daeef29b5db4036ab4766d539fcda9aa19b4e319 q 6 0 48
private def hit4Block12 (q : ℕ) : Bool := packedDemand 0x3880f9470ff580e1dafc1c377ed386ea9070d69f4e1abec1c33947385d50470aca8ce12fde9c250d63845f727082d44e104561c1fb56383680e7064628e0a1629c12cbf381d71a702f548e046e19c07eac37f086a6fd74a0dfa05d9bf383037e67586fc220cdf800f1befb5b37dcc0c6fb5bbcdf571c9be90c937c781e6f74ca0dedea69bd9afc37ab8726f50674de98d11bd176d379f2d46f3da00de6b769bccf73 q 6 0 48
private def hit4Block13 (q : ℕ) : Bool := packedDemand 0x3955b3c72a6eece543489ca819939489067285920e50a6b1c9f8d8392c02a724ecdce481859c8fe48391842e722c498e455e89c8a9ac39133627224ed8e42e871c83efc3905fca71fc0dce3ed189c7d61538f70d271ec644e3cf729c798ff38f13d071d7c98e3a2451c72c1e38e34b471c3ab8e37cb69c6d26038c3c387179a3ce2e37e1c5bf8238b08c27159bc4e2a2dd9c49fbe388e9f8710fb48e20f9f9c417c5 q 6 0 48
private def hit4Block14 (q : ℕ) : Bool := packedDemand 0x3a65eb474c1bd0e982729d2e2683a5593274a50b4e8ee8f1d1a1d23a319aa74574a0e8a74f1d12f0b3a24f22744466ce87d401d02cc53a042127401f34e7f4be1cfc26f39f0e9c73d8288e7a7079cf0e2b39dbff873a8aace750ab1ce529139c3564737ed64e6dc729cd97c839af5b4735c2ece6b3371cced6f3998d687328a2ce64a671cc6899398a73872fd748e5f35d9cb57553965f5872bb110e5629b9cac03f q 6 0 48
private def hit4Block15 (q : ℕ) : Bool := packedDemand 0x3b876bc76fb264edc7ee1db518b3b654fc76bf5b4ed5b0f1da763a3b4ad7e7694fa4ed17d91da0aba3b39bca7663f68ecc0619d963533b22230761ace0ec2abf1d842d23b07ef0760bb0cec0a139d80a9a3b0085875ff918ebe5fa1d791653aeb56475b54fceb64d09d6bf643ad2f7675a5a64eaf4d41d568a33aab1507550eacea776e1d4478a3a8326a7505f0cea09f01d3fbc53a7aa7474dd098e99f121d33492 q 6 0 48
private def hit4Block16 (q : ℕ) : Bool := packedDemand 0x3c8d4fc790ca7cf1ecb69e3d3473c7a1a478ec968f1d7da9e38b4d3c7115078e0ec0f1bf2d9e37c363c6d87678d9900f161609e2acbb3c4d712788f538f118d81e217143c3fd5078710b8f06c161e0d0b23c1816e782d934f059d41e099863c0add6780b8d4f008629dff2343bed72077c270cef74531dec1993bd633c77a7284ef367a1de4a773bc8fa47768754eebb899dd37993ba648e7742784ee83e91dc971a q 6 0 48
private def hit4Block17 (q : ℕ) : Bool := packedDemand 0x3dc8b847b81c70f6bf919ed66b73d9b3ec7b35d44f657d41ec403b3d80df87b00654f5e6851eb5b983d6b4867ab4e7cf538e91ea50b53d462447a8a6a0f509d91e9f5213d3650c7a42790f475c99e8c4863d13f507a1bf84f4315c9e84d643d0208479fa264f3d2611e7a36d3ceea2a79d9a2cf3aa541e73f7e3ce750c79bf5c0f2f7c31e5bece3cb77f07965f04f2c9649e52b6d3c9efd2793a348f265b11e47927 q 6 0 48
private def hit4Block18 (q : ℕ) : Bool := packedDemand 0x3f2de567e3d12cfc24ce9f76f0b3eed3487dba27cfb61d39f6bf233ec73607d827a4fae7fb9f55d303e97a327d2d238fa42709f462643e8a7447d14d34fa164a9f3828e3e6f0a27cd42a0f98aae1f30cd13e5ba487ca8a54f909979f1a7c93e2d2f07c55e54f8a1359f1418f3e27ae67c4190cf8802e9f0d0b03e19c167c24df0f847139f0760c3df31607bc9b80f775df9eee66a3dd9c9e7b9b5acf72d5f9ee46b0 q 6 0 48
private def hit4Block19 (q : ℕ) : Bool := packedDemand 0x408bb5e811716901df0ea0397104066a8680bdce101716620227324039ff480686fd00b8fc200eb8c401842080226fd0034512004195400793a80094a1000f969fffdf73ff94e67feed70ff754e9fed0013fd800c7fade54ff43e71fe563a3faf67c7f5b254fea9399fd0fd83f9b7087f29608fe4b5c1fc6e523f7f7167eeaad8fd81b21fb00bf3f5c69e7ea4450fcf59a1f9c2ce3f376607e66e74fcca119f98428 q 6 0 48
private def hit4Block20 (q : ℕ) : Bool := packedDemand 0x42426f084430e9086e39a10cde94214db8841aeed07e2df20f871841e4c5883bfc7d072fa3a0e4adb41ba3b8836fcc106c37c20ce5b9418543e830506505e973a0ba4ac4170e7882d9819056004a0a6b8f4148904828fe29051c0820a28154137c92826564d04c81f2097823412d12a824b525048c26208ba8241051ee81dbe09038962a07093340db30c81aada5033467205233f40a0ca28140eb1027e19204e63c q 6 0 48
private def hit4Block21 (q : ℕ) : Bool := packedDemand 0x44379328867ca510bef9a20770a4409ffa8810009101582a1fee3043fac6c87cc0e50f977221dec3f43b9384875ebf50e5b7221c7449438890486cecb10d8a0fa1b0f27433eb0a8653e950c939fa19000e4309b90860fc7d0be10ea17b9ac42f5c1c85e27950b670aa16548a42c9a20858f4550b140c215d34942b4f328540a290a617b2149558428452284f1b5509c995a12bd6f42511c884a18fd0938a12124195 q 6 0 48
private def hit4Block22 (q : ℕ) : Bool := packedDemand 0x465ef388cb3fcd194a53a328c36464b8de8c8878118938a2307a2345fa0588bcfcb1179517a2e65b545b8a1a8b6558116925422ce602458800a8af7c6515dfc322bb80c45530908a94ba914f88ea29d00045351e68a67a991498e8a28e30c4519a0c8a246e91445ea228892f450b3048a07bcd1369f9a26b9d144cee6c894f865128b862251214448d03a8918b21122556a23c220446a52488ca8b1117dc0a22420c q 6 0 48
private def hit4Block23 (q : ℕ) : Bool := packedDemand 0x499123292c8fdd258f5124b0687494236c927f2e524dbada499eef4912f2e920e73523fb99246921048bd57c917a06522a10e244a28a488f6fa90cc08d20fb83241cff9483960290699f5209085241039a47f77d08fed1b91fd239a3f3aa747df5f28fa52a91f34f423e36e047bf96c8f627bd1e4791a3a82af47500148e508651c968e238fd6f46f90288dbb9591b2179235b8fb46a0d6a8d19bed19fce4a338702 q 6 0 48
private def hit4Block24 (q : ℕ) : Bool := packedDemand 0x4f81cdc9e2b2053c3e5d277475f4e90c009cde451398326a720b814e2bd209c33641385c49a6ea97a4dcf39a9b28fcd35af3226b37574d506269a85e4d34312ba679e3e4ceb746997da0532a8422634afd4c5420c9856ddd309df2261346a4c0294c9797da92df9ca25ab5a34b51ce496520412c534525738f74ad180c9569d8d2a0a51a53ffa64a743b894703812845c2a4f4d9449e8a1293c557126e51324d3310 q 6 0 48
private def hit4Block25 (q : ℕ) : Bool := packedDemand 0x2cd96c858727b6b08bae55c15e62b037de54db5dca98d3c55217b529b72df53469dca631d6d481900a8e177d51964b6a30219144be02287767d50da100a0abdb940502aa7d7390 q 6 0 21
private def hit4 (q : ℕ) : Bool := (if q < 29628357 then (if q < 26658586 then (if q < 25611556 then (if q < 24905536 then hit4Block0 q else (if q < 25312451 then hit4Block1 q else hit4Block2 q)) else (if q < 25898579 then hit4Block3 q else (if q < 26255850 then hit4Block4 q else hit4Block5 q))) else (if q < 27839348 then (if q < 27023396 then hit4Block6 q else (if q < 27411731 then hit4Block7 q else hit4Block8 q)) else (if q < 28631833 then (if q < 28219112 then hit4Block9 q else hit4Block10 q) else (if q < 29151091 then hit4Block11 q else hit4Block12 q)))) else (if q < 33129512 then (if q < 31233818 then (if q < 30064703 then hit4Block13 q else (if q < 30618770 then hit4Block14 q else hit4Block15 q)) else (if q < 31750439 then hit4Block16 q else (if q < 32392880 then hit4Block17 q else hit4Block18 q))) else (if q < 35799564 then (if q < 33875516 then hit4Block19 q else (if q < 34750869 then hit4Block20 q else hit4Block21 q)) else (if q < 38613776 then (if q < 36931330 then hit4Block22 q else hit4Block23 q) else (if q < 41776016 then hit4Block24 q else hit4Block25 q)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def up4 : scan (rejectedDemand queries 147642808 24565491 hit4) (upCost.drop 0) 4 42705967 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk0 : scan hit4 (downCost.drop 27) 3 47027912 0 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk1 : scan hit4 (downCost.drop 27) 2 33056031 13971881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk2 : scan hit4 (downCost.drop 26) 3 47027912 0 = false := by
  change scan hit4 (13971881 :: downCost.drop 27) 3 47027912 0 = false
  exact scan_reassemble hit4 13971881 (downCost.drop 27) 3 47027912 0
    (by decide) (by decide) down4Chunk0 down4Chunk1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk3 : scan hit4 (downCost.drop 26) 2 33077950 13949962 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk4 : scan hit4 (downCost.drop 25) 3 47027912 0 = false := by
  change scan hit4 (13949962 :: downCost.drop 26) 3 47027912 0 = false
  exact scan_reassemble hit4 13949962 (downCost.drop 26) 3 47027912 0
    (by decide) (by decide) down4Chunk2 down4Chunk3

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk5 : scan hit4 (downCost.drop 25) 2 33090394 13937518 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk6 : scan hit4 (downCost.drop 24) 3 47027912 0 = false := by
  change scan hit4 (13937518 :: downCost.drop 25) 3 47027912 0 = false
  exact scan_reassemble hit4 13937518 (downCost.drop 25) 3 47027912 0
    (by decide) (by decide) down4Chunk4 down4Chunk5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk7 : scan hit4 (downCost.drop 24) 2 33134360 13893552 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk8 : scan hit4 (downCost.drop 23) 3 47027912 0 = false := by
  change scan hit4 (13893552 :: downCost.drop 24) 3 47027912 0 = false
  exact scan_reassemble hit4 13893552 (downCost.drop 24) 3 47027912 0
    (by decide) (by decide) down4Chunk6 down4Chunk7

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk9 : scan hit4 (downCost.drop 23) 2 33169811 13858101 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk10 : scan hit4 (downCost.drop 22) 3 47027912 0 = false := by
  change scan hit4 (13858101 :: downCost.drop 23) 3 47027912 0 = false
  exact scan_reassemble hit4 13858101 (downCost.drop 23) 3 47027912 0
    (by decide) (by decide) down4Chunk8 down4Chunk9

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk11 : scan hit4 (downCost.drop 22) 2 33233494 13794418 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk12 : scan hit4 (downCost.drop 21) 3 47027912 0 = false := by
  change scan hit4 (13794418 :: downCost.drop 22) 3 47027912 0 = false
  exact scan_reassemble hit4 13794418 (downCost.drop 22) 3 47027912 0
    (by decide) (by decide) down4Chunk10 down4Chunk11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk13 : scan hit4 (downCost.drop 21) 2 33340940 13686972 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk14 : scan hit4 (downCost.drop 20) 3 47027912 0 = false := by
  change scan hit4 (13686972 :: downCost.drop 21) 3 47027912 0 = false
  exact scan_reassemble hit4 13686972 (downCost.drop 21) 3 47027912 0
    (by decide) (by decide) down4Chunk12 down4Chunk13

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk15 : scan hit4 (downCost.drop 20) 2 33405653 13622259 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk16 : scan hit4 (downCost.drop 19) 3 47027912 0 = false := by
  change scan hit4 (13622259 :: downCost.drop 20) 3 47027912 0 = false
  exact scan_reassemble hit4 13622259 (downCost.drop 20) 3 47027912 0
    (by decide) (by decide) down4Chunk14 down4Chunk15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk17 : scan hit4 (downCost.drop 19) 2 33441030 13586882 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk18 : scan hit4 (downCost.drop 18) 3 47027912 0 = false := by
  change scan hit4 (13586882 :: downCost.drop 19) 3 47027912 0 = false
  exact scan_reassemble hit4 13586882 (downCost.drop 19) 3 47027912 0
    (by decide) (by decide) down4Chunk16 down4Chunk17

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk19 : scan hit4 (downCost.drop 18) 2 33518233 13509679 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk20 : scan hit4 (downCost.drop 17) 3 47027912 0 = false := by
  change scan hit4 (13509679 :: downCost.drop 18) 3 47027912 0 = false
  exact scan_reassemble hit4 13509679 (downCost.drop 18) 3 47027912 0
    (by decide) (by decide) down4Chunk18 down4Chunk19

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk21 : scan hit4 (downCost.drop 17) 2 33560227 13467685 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk22 : scan hit4 (downCost.drop 16) 3 47027912 0 = false := by
  change scan hit4 (13467685 :: downCost.drop 17) 3 47027912 0 = false
  exact scan_reassemble hit4 13467685 (downCost.drop 17) 3 47027912 0
    (by decide) (by decide) down4Chunk20 down4Chunk21

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk23 : scan hit4 (downCost.drop 16) 2 33651432 13376480 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk24 : scan hit4 (downCost.drop 15) 3 47027912 0 = false := by
  change scan hit4 (13376480 :: downCost.drop 16) 3 47027912 0 = false
  exact scan_reassemble hit4 13376480 (downCost.drop 16) 3 47027912 0
    (by decide) (by decide) down4Chunk22 down4Chunk23

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk25 : scan hit4 (downCost.drop 15) 2 34056004 12971908 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk26 : scan hit4 (downCost.drop 14) 3 47027912 0 = false := by
  change scan hit4 (12971908 :: downCost.drop 15) 3 47027912 0 = false
  exact scan_reassemble hit4 12971908 (downCost.drop 15) 3 47027912 0
    (by decide) (by decide) down4Chunk24 down4Chunk25

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk27 : scan hit4 (downCost.drop 14) 2 34199151 12828761 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk28 : scan hit4 (downCost.drop 13) 3 47027912 0 = false := by
  change scan hit4 (12828761 :: downCost.drop 14) 3 47027912 0 = false
  exact scan_reassemble hit4 12828761 (downCost.drop 14) 3 47027912 0
    (by decide) (by decide) down4Chunk26 down4Chunk27

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk29 : scan hit4 (downCost.drop 13) 2 34439882 12588030 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk30 : scan hit4 (downCost.drop 12) 3 47027912 0 = false := by
  change scan hit4 (12588030 :: downCost.drop 13) 3 47027912 0 = false
  exact scan_reassemble hit4 12588030 (downCost.drop 13) 3 47027912 0
    (by decide) (by decide) down4Chunk28 down4Chunk29

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk31 : scan hit4 (downCost.drop 12) 2 34527489 12500423 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk32 : scan hit4 (downCost.drop 11) 3 47027912 0 = false := by
  change scan hit4 (12500423 :: downCost.drop 12) 3 47027912 0 = false
  exact scan_reassemble hit4 12500423 (downCost.drop 12) 3 47027912 0
    (by decide) (by decide) down4Chunk30 down4Chunk31

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk33 : scan hit4 (downCost.drop 11) 2 35025753 12002159 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk34 : scan hit4 (downCost.drop 10) 3 47027912 0 = false := by
  change scan hit4 (12002159 :: downCost.drop 11) 3 47027912 0 = false
  exact scan_reassemble hit4 12002159 (downCost.drop 11) 3 47027912 0
    (by decide) (by decide) down4Chunk32 down4Chunk33

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk35 : scan hit4 (downCost.drop 10) 2 35138258 11889654 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk36 : scan hit4 (downCost.drop 9) 3 47027912 0 = false := by
  change scan hit4 (11889654 :: downCost.drop 10) 3 47027912 0 = false
  exact scan_reassemble hit4 11889654 (downCost.drop 10) 3 47027912 0
    (by decide) (by decide) down4Chunk34 down4Chunk35

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk37 : scan hit4 (downCost.drop 9) 2 35503623 11524289 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk38 : scan hit4 (downCost.drop 8) 3 47027912 0 = false := by
  change scan hit4 (11524289 :: downCost.drop 9) 3 47027912 0 = false
  exact scan_reassemble hit4 11524289 (downCost.drop 9) 3 47027912 0
    (by decide) (by decide) down4Chunk36 down4Chunk37

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk39 : scan hit4 (downCost.drop 8) 2 35913367 11114545 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk40 : scan hit4 (downCost.drop 7) 3 47027912 0 = false := by
  change scan hit4 (11114545 :: downCost.drop 8) 3 47027912 0 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 8) 3 47027912 0
    (by decide) (by decide) down4Chunk38 down4Chunk39

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk41 : scan hit4 (downCost.drop 8) 2 36212886 10815026 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk42 : scan hit4 (downCost.drop 8) 1 25098341 21929571 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk43 : scan hit4 (downCost.drop 7) 2 36212886 10815026 = false := by
  change scan hit4 (11114545 :: downCost.drop 8) 2 36212886 10815026 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 8) 2 36212886 10815026
    (by decide) (by decide) down4Chunk41 down4Chunk42

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk44 : scan hit4 (downCost.drop 6) 3 47027912 0 = false := by
  change scan hit4 (10815026 :: downCost.drop 7) 3 47027912 0 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 7) 3 47027912 0
    (by decide) (by decide) down4Chunk40 down4Chunk43

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk45 : scan hit4 (downCost.drop 8) 2 36704339 10323573 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk46 : scan hit4 (downCost.drop 8) 1 25589794 21438118 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk47 : scan hit4 (downCost.drop 7) 2 36704339 10323573 = false := by
  change scan hit4 (11114545 :: downCost.drop 8) 2 36704339 10323573 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 8) 2 36704339 10323573
    (by decide) (by decide) down4Chunk45 down4Chunk46

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk48 : scan hit4 (downCost.drop 7) 1 25889313 21138599 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk49 : scan hit4 (downCost.drop 6) 2 36704339 10323573 = false := by
  change scan hit4 (10815026 :: downCost.drop 7) 2 36704339 10323573 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 7) 2 36704339 10323573
    (by decide) (by decide) down4Chunk47 down4Chunk48

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk50 : scan hit4 (downCost.drop 5) 3 47027912 0 = false := by
  change scan hit4 (10323573 :: downCost.drop 6) 3 47027912 0 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 6) 3 47027912 0
    (by decide) (by decide) down4Chunk44 down4Chunk49

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk51 : scan hit4 (downCost.drop 8) 2 37249675 9778237 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk52 : scan hit4 (downCost.drop 8) 1 26135130 20892782 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk53 : scan hit4 (downCost.drop 7) 2 37249675 9778237 = false := by
  change scan hit4 (11114545 :: downCost.drop 8) 2 37249675 9778237 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 8) 2 37249675 9778237
    (by decide) (by decide) down4Chunk51 down4Chunk52

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk54 : scan hit4 (downCost.drop 7) 1 26434649 20593263 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk55 : scan hit4 (downCost.drop 6) 2 37249675 9778237 = false := by
  change scan hit4 (10815026 :: downCost.drop 7) 2 37249675 9778237 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 7) 2 37249675 9778237
    (by decide) (by decide) down4Chunk53 down4Chunk54

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk56 : scan hit4 (downCost.drop 6) 1 26926102 20101810 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk57 : scan hit4 (downCost.drop 5) 2 37249675 9778237 = false := by
  change scan hit4 (10323573 :: downCost.drop 6) 2 37249675 9778237 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 6) 2 37249675 9778237
    (by decide) (by decide) down4Chunk55 down4Chunk56

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk58 : scan hit4 (downCost.drop 4) 3 47027912 0 = false := by
  change scan hit4 (9778237 :: downCost.drop 5) 3 47027912 0 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 5) 3 47027912 0
    (by decide) (by decide) down4Chunk50 down4Chunk57

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk59 : scan hit4 (downCost.drop 8) 2 37444081 9583831 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk60 : scan hit4 (downCost.drop 8) 1 26329536 20698376 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk61 : scan hit4 (downCost.drop 7) 2 37444081 9583831 = false := by
  change scan hit4 (11114545 :: downCost.drop 8) 2 37444081 9583831 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 8) 2 37444081 9583831
    (by decide) (by decide) down4Chunk59 down4Chunk60

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk62 : scan hit4 (downCost.drop 7) 1 26629055 20398857 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk63 : scan hit4 (downCost.drop 6) 2 37444081 9583831 = false := by
  change scan hit4 (10815026 :: downCost.drop 7) 2 37444081 9583831 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 7) 2 37444081 9583831
    (by decide) (by decide) down4Chunk61 down4Chunk62

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk64 : scan hit4 (downCost.drop 6) 1 27120508 19907404 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk65 : scan hit4 (downCost.drop 5) 2 37444081 9583831 = false := by
  change scan hit4 (10323573 :: downCost.drop 6) 2 37444081 9583831 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 6) 2 37444081 9583831
    (by decide) (by decide) down4Chunk63 down4Chunk64

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk66 : scan hit4 (downCost.drop 5) 1 27665844 19362068 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk67 : scan hit4 (downCost.drop 4) 2 37444081 9583831 = false := by
  change scan hit4 (9778237 :: downCost.drop 5) 2 37444081 9583831 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 5) 2 37444081 9583831
    (by decide) (by decide) down4Chunk65 down4Chunk66

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk68 : scan hit4 (downCost.drop 3) 3 47027912 0 = false := by
  change scan hit4 (9583831 :: downCost.drop 4) 3 47027912 0 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 4) 3 47027912 0
    (by decide) (by decide) down4Chunk58 down4Chunk67

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk69 : scan hit4 (downCost.drop 8) 2 38517332 8510580 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk70 : scan hit4 (downCost.drop 8) 1 27402787 19625125 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk71 : scan hit4 (downCost.drop 7) 2 38517332 8510580 = false := by
  change scan hit4 (11114545 :: downCost.drop 8) 2 38517332 8510580 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 8) 2 38517332 8510580
    (by decide) (by decide) down4Chunk69 down4Chunk70

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk72 : scan hit4 (downCost.drop 7) 1 27702306 19325606 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk73 : scan hit4 (downCost.drop 6) 2 38517332 8510580 = false := by
  change scan hit4 (10815026 :: downCost.drop 7) 2 38517332 8510580 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 7) 2 38517332 8510580
    (by decide) (by decide) down4Chunk71 down4Chunk72

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk74 : scan hit4 (downCost.drop 6) 1 28193759 18834153 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk75 : scan hit4 (downCost.drop 5) 2 38517332 8510580 = false := by
  change scan hit4 (10323573 :: downCost.drop 6) 2 38517332 8510580 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 6) 2 38517332 8510580
    (by decide) (by decide) down4Chunk73 down4Chunk74

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk76 : scan hit4 (downCost.drop 5) 1 28739095 18288817 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk77 : scan hit4 (downCost.drop 4) 2 38517332 8510580 = false := by
  change scan hit4 (9778237 :: downCost.drop 5) 2 38517332 8510580 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 5) 2 38517332 8510580
    (by decide) (by decide) down4Chunk75 down4Chunk76

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk78 : scan hit4 (downCost.drop 4) 1 28933501 18094411 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk79 : scan hit4 (downCost.drop 3) 2 38517332 8510580 = false := by
  change scan hit4 (9583831 :: downCost.drop 4) 2 38517332 8510580 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 4) 2 38517332 8510580
    (by decide) (by decide) down4Chunk77 down4Chunk78

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk80 : scan hit4 (downCost.drop 2) 3 47027912 0 = false := by
  change scan hit4 (8510580 :: downCost.drop 3) 3 47027912 0 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 3) 3 47027912 0
    (by decide) (by decide) down4Chunk68 down4Chunk79

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk81 : scan hit4 (downCost.drop 8) 2 38753268 8274644 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk82 : scan hit4 (downCost.drop 8) 1 27638723 19389189 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk83 : scan hit4 (downCost.drop 7) 2 38753268 8274644 = false := by
  change scan hit4 (11114545 :: downCost.drop 8) 2 38753268 8274644 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 8) 2 38753268 8274644
    (by decide) (by decide) down4Chunk81 down4Chunk82

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk84 : scan hit4 (downCost.drop 7) 1 27938242 19089670 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk85 : scan hit4 (downCost.drop 6) 2 38753268 8274644 = false := by
  change scan hit4 (10815026 :: downCost.drop 7) 2 38753268 8274644 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 7) 2 38753268 8274644
    (by decide) (by decide) down4Chunk83 down4Chunk84

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk86 : scan hit4 (downCost.drop 6) 1 28429695 18598217 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk87 : scan hit4 (downCost.drop 5) 2 38753268 8274644 = false := by
  change scan hit4 (10323573 :: downCost.drop 6) 2 38753268 8274644 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 6) 2 38753268 8274644
    (by decide) (by decide) down4Chunk85 down4Chunk86

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk88 : scan hit4 (downCost.drop 5) 1 28975031 18052881 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk89 : scan hit4 (downCost.drop 4) 2 38753268 8274644 = false := by
  change scan hit4 (9778237 :: downCost.drop 5) 2 38753268 8274644 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 5) 2 38753268 8274644
    (by decide) (by decide) down4Chunk87 down4Chunk88

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk90 : scan hit4 (downCost.drop 4) 1 29169437 17858475 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk91 : scan hit4 (downCost.drop 3) 2 38753268 8274644 = false := by
  change scan hit4 (9583831 :: downCost.drop 4) 2 38753268 8274644 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 4) 2 38753268 8274644
    (by decide) (by decide) down4Chunk89 down4Chunk90

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk92 : scan hit4 (downCost.drop 3) 1 30242688 16785224 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk93 : scan hit4 (downCost.drop 2) 2 38753268 8274644 = false := by
  change scan hit4 (8510580 :: downCost.drop 3) 2 38753268 8274644 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 3) 2 38753268 8274644
    (by decide) (by decide) down4Chunk91 down4Chunk92

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk94 : scan hit4 (downCost.drop 1) 3 47027912 0 = false := by
  change scan hit4 (8274644 :: downCost.drop 2) 3 47027912 0 = false
  exact scan_reassemble hit4 8274644 (downCost.drop 2) 3 47027912 0
    (by decide) (by decide) down4Chunk80 down4Chunk93

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk95 : scan hit4 (downCost.drop 8) 2 39247645 7780267 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk96 : scan hit4 (downCost.drop 8) 1 28133100 18894812 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk97 : scan hit4 (downCost.drop 7) 2 39247645 7780267 = false := by
  change scan hit4 (11114545 :: downCost.drop 8) 2 39247645 7780267 = false
  exact scan_reassemble hit4 11114545 (downCost.drop 8) 2 39247645 7780267
    (by decide) (by decide) down4Chunk95 down4Chunk96

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk98 : scan hit4 (downCost.drop 7) 1 28432619 18595293 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk99 : scan hit4 (downCost.drop 6) 2 39247645 7780267 = false := by
  change scan hit4 (10815026 :: downCost.drop 7) 2 39247645 7780267 = false
  exact scan_reassemble hit4 10815026 (downCost.drop 7) 2 39247645 7780267
    (by decide) (by decide) down4Chunk97 down4Chunk98

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk100 : scan hit4 (downCost.drop 6) 1 28924072 18103840 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk101 : scan hit4 (downCost.drop 5) 2 39247645 7780267 = false := by
  change scan hit4 (10323573 :: downCost.drop 6) 2 39247645 7780267 = false
  exact scan_reassemble hit4 10323573 (downCost.drop 6) 2 39247645 7780267
    (by decide) (by decide) down4Chunk99 down4Chunk100

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk102 : scan hit4 (downCost.drop 5) 1 29469408 17558504 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk103 : scan hit4 (downCost.drop 4) 2 39247645 7780267 = false := by
  change scan hit4 (9778237 :: downCost.drop 5) 2 39247645 7780267 = false
  exact scan_reassemble hit4 9778237 (downCost.drop 5) 2 39247645 7780267
    (by decide) (by decide) down4Chunk101 down4Chunk102

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk104 : scan hit4 (downCost.drop 4) 1 29663814 17364098 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk105 : scan hit4 (downCost.drop 3) 2 39247645 7780267 = false := by
  change scan hit4 (9583831 :: downCost.drop 4) 2 39247645 7780267 = false
  exact scan_reassemble hit4 9583831 (downCost.drop 4) 2 39247645 7780267
    (by decide) (by decide) down4Chunk103 down4Chunk104

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk106 : scan hit4 (downCost.drop 3) 1 30737065 16290847 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk107 : scan hit4 (downCost.drop 2) 2 39247645 7780267 = false := by
  change scan hit4 (8510580 :: downCost.drop 3) 2 39247645 7780267 = false
  exact scan_reassemble hit4 8510580 (downCost.drop 3) 2 39247645 7780267
    (by decide) (by decide) down4Chunk105 down4Chunk106

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk108 : scan hit4 (downCost.drop 2) 1 30973001 16054911 = false := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4Chunk109 : scan hit4 (downCost.drop 1) 2 39247645 7780267 = false := by
  change scan hit4 (8274644 :: downCost.drop 2) 2 39247645 7780267 = false
  exact scan_reassemble hit4 8274644 (downCost.drop 2) 2 39247645 7780267
    (by decide) (by decide) down4Chunk107 down4Chunk108

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def down4 : scan hit4 (downCost.drop 0) 3 47027912 0 = false := by
  change scan hit4 (7780267 :: downCost.drop 1) 3 47027912 0 = false
  exact scan_reassemble hit4 7780267 (downCost.drop 1) 3 47027912 0
    (by decide) (by decide) down4Chunk94 down4Chunk109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row4 (x y : Finset ℕ) (hx : x ⊆ downCost.toFinset)
    (hy : y ⊆ upCost.toFinset) (cx : x.card=3) (cy : y.card=4) {q : ℕ} (hq : q∈queries) :
    ¬ (q = 147642808 + (∑ i ∈ x, i) + (∑ i ∈ y, i)) := by
  apply excludes 147642808 67271458 3 4 24565491 20243546 downCost upCost queries hit4 downOrder upOrder qBound
  · exact floor ([7780267,8274644,8510580] : List ℕ).toFinset downCost.toFinset 3 8510580 24565491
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
theorem answer : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x y hx hy same lo hi q hq
  have rank : y.card=4 := by omega
  exact row4 x y hx hy (by omega) rank hq

end SparseExchangePoints

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SparseExchangePoints.answer
